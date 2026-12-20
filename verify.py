"""Fail closed on incomplete manifests, dangling local links or changed proof inventories."""
from pathlib import Path
from hashlib import sha256
import re
import subprocess
from urllib.parse import unquote, urlsplit
import replay

ROOT = Path(__file__).resolve().parent
MANIFEST = "CHECKSUMS.sha256"


def verify():
    tracked = set(subprocess.check_output(["git", "ls-files", "-z"], cwd=ROOT).decode().split("\0")[:-1])
    tracked.remove(MANIFEST)
    seen = set()
    for line in (ROOT / MANIFEST).read_text(encoding="utf8").splitlines():
        digest, name = line.split("  ", 1)
        if name in seen or name not in tracked or (ROOT / name).is_symlink():
            raise ValueError("Unexpected manifest entry " + name)
        if sha256((ROOT / name).read_bytes()).hexdigest() != digest:
            raise ValueError("Digest mismatch for " + name)
        seen.add(name)
    if tracked != seen:
        raise ValueError("Missing records " + repr(tracked - seen))
    for name in sorted(tracked):
        path = ROOT / name
        if name.endswith(".md"):
            for link in re.findall(r"\]\(([^)]+)\)", path.read_text(encoding="utf8")):
                url = urlsplit(link)
                if url.scheme == "https" or not url.path:
                    continue
                target = (path.parent / unquote(url.path)).resolve().relative_to(ROOT).as_posix()
                if target not in tracked:
                    raise ValueError(f"Missing link in {name}: {link}")
        if name.endswith(".lean"):
            if re.search(r"\b(sorry|admit|axiom|native_decide|implemented_by|unsafe)\b",
                         path.read_text(encoding="utf8")):
                raise ValueError("Review proof source " + name)
    counts = [sum(f.startswith(d+"/lean/") and f.endswith(".lean") for f in tracked)
              for d in ("orbit-transfer", "r21-separation", "raw-count-17")]
    if counts != [30, 5, 2]:
        raise ValueError(f"Lean inventory changed: {counts}")
    replay.plan(True)
    print(f"Verified {len(seen)} tracked files, local Markdown paths and Lean inventory {counts}.")


def negative_controls():
    request = "#print axioms span"
    good = "'Rank17.span' depends on axioms: [propext]"
    replay.reports(request, good)
    tests = ["", good + "\n" + good, good.replace("span","other"),
             good.replace("propext","sorryAx"), good.replace("propext","untrusted")]
    for bad in tests:
        try:
            replay.reports(request, bad)
        except ValueError:
            continue
        raise RuntimeError("Accepted invalid dependency report")
    print("Five malformed or untrusted Lean reports rejected.")


if __name__ == "__main__":
    negative_controls()
    verify()
