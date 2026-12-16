"""Reproduce the source comparison with Git and Python, without a network request."""

import argparse
import hashlib
import shutil
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PATCH = ROOT / "verification" / "changes.diff"


def snapshot(directory):
    return {
        p.relative_to(directory).as_posix(): p.read_bytes()
        for p in sorted(directory.rglob("*.lean"))
    }


def fingerprint(files):
    digest = hashlib.sha256()
    for path in sorted(files):
        digest.update(path.encode() + b"\0" + hashlib.sha256(files[path]).digest())
    return digest.hexdigest()


def breakdown(data):
    # Only the three changed files need classification. They contain no string
    # literals with comment delimiters. Lean permits nested block comments.
    code = comments = blanks = depth = 0
    for line in data.decode("utf-8").splitlines():
        rest = line.strip()
        content = ""
        while rest:
            if depth == 0 and rest.startswith("--"):
                break
            if rest.startswith("/-"):
                depth += 1
                rest = rest[2:]
            elif depth and rest.startswith("-/"):
                depth -= 1
                rest = rest[2:]
            else:
                if not depth:
                    content += rest[0]
                rest = rest[1:]
        if content.strip():
            code += 1
        elif line.strip():
            comments += 1
        else:
            blanks += 1
    if depth:
        raise ValueError("Unclosed block comment")
    return code, comments, blanks


def compare(upstream):
    before = snapshot(upstream)
    after = snapshot(ROOT / "src")
    for title, files in (("Compact upstream", before), ("RH only", after)):
        lines = sum(len(data.splitlines()) for data in files.values())
        print(f"{title:18} {len(files):>4} files  {lines:>8,} lines")
    if (
        fingerprint(before)
        != "6a987f7e6994544e5289465a7580bcd953b767d3cb51be8c794e91172b34cdc8"
    ):
        raise SystemExit("Upstream source differs from the pinned revision.")
    if (
        fingerprint(after)
        != "259a286a586fcd38158b7537300dd9cfd75a33961ee67c93cacc20d2dfb2c3dc"
    ):
        raise SystemExit("The working source differs from the published comparison.")
    delta = [0, 0, 0]
    print("\nNet reductions           code    comments    blank")
    for path in sorted(before.keys() | after.keys()):
        old, new = before.get(path, b""), after.get(path, b"")
        if old == new:
            continue
        diff = [a - b for a, b in zip(breakdown(old), breakdown(new))]
        delta = [a + b for a, b in zip(delta, diff)]
        print(f"{path:22} {diff[0]:>6} {diff[1]:>11} {diff[2]:>8}")
    print(f"{'Total':22} {delta[0]:>6} {delta[1]:>11} {delta[2]:>8}")
    if delta != [17, 10, 11]:
        raise SystemExit("Unexpected source comparison.")
    print(f"\n{sum(delta)} fewer lines. {delta[2]} of them were blank.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--upstream", type=Path, help="Path to grh-compact/src at 72fead10"
    )
    args = parser.parse_args()
    if args.upstream:
        compare(args.upstream)
        return
    with tempfile.TemporaryDirectory() as directory:
        temp = Path(directory)
        shutil.copytree(ROOT / "src", temp / "src")
        subprocess.run(["git", "apply", "--reverse", str(PATCH)], cwd=temp, check=True)
        compare(temp / "src")


if __name__ == "__main__":
    main()
