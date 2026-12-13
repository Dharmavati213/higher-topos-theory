"""Replay the two published Book locks around PR #100 in independent jobs."""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import tomllib

MATHLIB = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
TOOLCHAIN = "leanprover/lean4:v4.36.0"
# Book commit, lean-formalizations commit. Each endpoint owns its tests.
ENDPOINTS = {
    "before": ("30469fb831bfb8f3c86cef67acfb0a5b70465509", "b668436f52f9046edac72c8a1fc0d683043ac957"),
    "after": ("dda0d2c93b927335cff6886ef9c6289bec81b6e6", "c41355ff417f00e66e5de44f0f9481c575bf66ba"),
}


def git(directory, *args):
    return subprocess.check_output(["git", "-C", directory, *args], text=True).strip()


def check_tree(path, expected):
    if Path(git(path, "rev-parse", "--show-toplevel")) != path.absolute():
        raise ValueError(f"expected an independent checkout at {path}")
    if git(path, "rev-parse", "HEAD") != expected or git(path, "status", "--porcelain"):
        raise ValueError(f"expected a clean checkout at {expected} in {path}")


def check_lock(root, shared):
    if (root / "lean-toolchain").read_text().strip() != TOOLCHAIN:
        raise ValueError("wrong Lean toolchain")
    requirements = tomllib.loads((root / "lakefile.toml").read_text())["require"]
    manifest = json.loads((root / "lake-manifest.json").read_text())
    packages = {p["name"].strip("«»"): p for p in manifest["packages"]}
    if len(packages) != len(manifest["packages"]) or manifest["packagesDir"] != ".lake/packages":
        raise ValueError("ambiguous package directory or names")
    for name, rev in [("mathlib", MATHLIB), ("lean-formalizations", shared)]:
        spec = next(p for p in requirements if p["name"] == name)
        lock = packages[name]
        if lock["rev"] != rev or lock["inputRev"] != rev or spec["rev"] != rev:
            raise ValueError(f"wrong {name} revision")
        if lock["url"] != spec["git"]:
            raise ValueError(f"wrong {name} remote")
    for name, p in packages.items():
        if p["type"] != "git" or not re.fullmatch("[0-9a-f]{40}", p["rev"]):
            raise ValueError(f"expected a git pin for {name}")
    return packages


def check_resolved(root, packages):
    for name, p in packages.items():
        path = root / ".lake/packages" / name
        check_tree(path, p["rev"])
        if git(path, "remote", "get-url", "origin").removesuffix(".git") != p["url"].removesuffix(".git"):
            raise ValueError(f"unexpected remote for {name}")
        print(f"{name}  {p['url'].removesuffix('.git')}/commit/{p['rev']}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("endpoint", choices=ENDPOINTS)
    parser.add_argument("checkout", type=Path)
    args = parser.parse_args()
    root = args.checkout.resolve()
    book, shared = ENDPOINTS[args.endpoint]
    check_tree(root, book)
    if (root / ".lake").exists():
        raise ValueError("start from a fresh Book checkout without .lake")
    print(f"https://github.com/higher-category-formalization/higher-topos-theory/commit/{book}", flush=True)
    packages = check_lock(root, shared)
    # Pair this genuine Book lock with the other endpoint's expected revision.
    wrong = ENDPOINTS["after" if args.endpoint == "before" else "before"][1]
    try:
        check_lock(root, wrong)
    except ValueError as err:
        if str(err) != "wrong lean-formalizations revision":
            raise
        print("Rejected mismatched shared pin before running Lake", flush=True)
    else:
        raise ValueError("mismatched lock was accepted")

    def lake(*args):
        print("lake", *args, flush=True)
        subprocess.run(["lake", *args], cwd=root, check=True)

    # Lake clones into this checkout. Avoid fetching the entire Mathlib cache.
    os.environ["MATHLIB_NO_CACHE_ON_UPDATE"] = "1"
    version = subprocess.check_output(["lake", "env", "lean", "--version"], cwd=root, text=True)
    print(version, flush=True)
    if f"version {TOOLCHAIN.split(':v')[1]}," not in version:
        raise ValueError("wrong resolved Lean version")
    check_tree(root, book)
    check_resolved(root, packages)
    imports = set()
    for folder in [root / "HigherToposTheory", root / ".lake/packages/lean-formalizations/LeanFormalizations"]:
        for file in folder.rglob("*.lean"):
            imports.update(re.findall(r"^(?:(?:public|private|meta) )*import (?:all )?(Mathlib\.[\w.]+)\s*$",
                                      file.read_text(), re.MULTILINE))
    if not imports:
        raise ValueError("no Mathlib imports found")
    lake("exe", "cache", "get", *sorted(imports))
    lake("--wfail", "build")
    check_tree(root, book)
    check_resolved(root, packages)
    lake("env", "lean", "-DwarningAsError=true", "tests/SimplicialJoin.lean")
    if args.endpoint == "after":
        lake("env", "lean", "-DwarningAsError=true", "tests/SimplicialJoinStructure.lean")
    check_tree(root, book)
    check_resolved(root, packages)


if __name__ == "__main__":
    main()
