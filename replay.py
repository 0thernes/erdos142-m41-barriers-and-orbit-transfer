"""Compile from source with no local oleans in the import path. Requires Python 3.10+."""
from collections import Counter
from graphlib import TopologicalSorter
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
ORBIT = ROOT / "orbit-transfer/lean"
COUNT = ROOT / "raw-count-17/lean/CountDoubling.lean"
MATHLIB = "56a005855ea17e0b0958f73ec801ae140b0a1679"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def require(value, message):
    if not value:
        raise ValueError(message)


def reports(source, output):
    requests = re.findall(r"^#print axioms\s+(\S+)", source, re.M)
    received = []
    for line in output.splitlines():
        dep = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]+)\]", line)
        free = re.fullmatch(r"'([^']+)' does not depend on any axioms", line)
        if dep:
            require(set(dep[2].split(", ")) <= AXIOMS, line)
        if dep or free:
            name = (dep or free)[1]
            options = [k for k in requests if name == k or name.endswith("." + k)]
            require(len(options) == 1, "Unexpected declaration " + name)
            received.append(options[0])
        else:
            require(not line.strip(), "Unexpected diagnostic " + line)
    require(requests and Counter(requests) == Counter(received), "Incomplete axiom reports")
    return len(received)


def plan(full):
    files = list(ORBIT.glob("*.lean")) + [COUNT] if full else [ORBIT / "Rank17.lean", COUNT]
    modules = {f.stem: f for f in files}
    require(len(modules) == (31 if full else 2), "Module inventory changed")
    order = TopologicalSorter()
    for name, path in modules.items():
        deps = re.findall(r"^import (\S+)", path.read_text(encoding="utf8"), re.M)
        order.add(name, *(d for d in deps if d in modules))
    return [modules[n] for n in order.static_order()]


def replay(mathlib=None):
    dependencies = []
    if mathlib:
        lib = mathlib.resolve(strict=True)
        pin = subprocess.check_output(["git", "-C", str(lib), "rev-parse", "HEAD"], text=True).strip()
        require(pin == MATHLIB, "Wrong Mathlib commit")
        for d in [lib, *sorted((lib / ".lake/packages").iterdir())]:
            location = d / ".lake/build/lib/lean"
            if location.is_dir():
                dependencies.append(location)
        require((lib / ".lake/build/lib/lean/Mathlib").is_dir(), "Build Mathlib first")
    files = plan(bool(mathlib))
    with tempfile.TemporaryDirectory(prefix="m41-") as scratch:
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [scratch, *dependencies])),
                   LEAN_NUM_THREADS="1", ELAN_TOOLCHAIN="leanprover/lean4:v4.35.0")

        def run(*args):
            result = subprocess.run(args, cwd=scratch, env=env, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT, encoding="utf8")
            print(result.stdout, end="", flush=True)
            result.check_returncode()
            return result.stdout

        require("version 4.35.0," in run("lean", "--version"), "Expected Lean 4.35.0")
        total = 0
        for path in files:
            print("Building", path.name, flush=True)
            shutil.copyfile(path, Path(scratch) / path.name)
            text = run("lean", "-j1", "-DwarningAsError=true", "-o", path.stem + ".olean", path.name)
            total += reports(path.read_text(encoding="utf8"), text)
            run("leanchecker", "--fresh", path.stem)
        require(total == (74 if mathlib else 7), "Changed declaration count")
        print(f"Passed {len(files)} modules and {total} dependency reports.")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--mathlib", type=Path, help="Include all 30 orbit modules using a built Mathlib checkout")
    replay(cli.parse_args().mathlib)
