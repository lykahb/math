"""Build stand-alone Zenodo supplements from a fixed Git revision (Python 3.10+)."""
import argparse
from hashlib import sha256
from pathlib import Path, PurePosixPath
import posixpath
import subprocess
from tempfile import TemporaryDirectory
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parents[1]
PAPERS = {
    "separable-factorizations": "run-bounds",
    "two-factor-recognition": "recognition",
    "shared-unknot": "shared-unknot",
}
HISTORICAL = "projects/separable-factorizations/preprint/run-bounds-supplement-2026-12-07.zip"


def git(*args):
    return subprocess.check_output(["git", "-C", ROOT, *args])


def tree(commit):
    entries = {}
    for row in git("ls-tree", "-rz", commit).split(b"\0"):
        if row:
            metadata, filename = row.split(b"\t", 1)
            mode, kind, oid = metadata.decode().split()
            if kind == "blob":
                entries[filename.decode()] = (mode, oid)
    return entries


def contents(path, entries):
    seen = set()
    while path not in seen:
        seen.add(path)
        mode, oid = entries[path]
        data = git("cat-file", "blob", oid)
        if mode != "120000":
            return mode, data
        target = data.decode()
        path = posixpath.normpath(posixpath.join(posixpath.dirname(path), target))
        if PurePosixPath(path).is_absolute() or path.startswith("../") or path not in entries:
            raise ValueError(f"Symlink leaves the source tree or has no target: {target}")
    raise ValueError(f"Symlink cycle at {path}")


def package(project, commit, entries, out):
    prefix = f"projects/{project}"
    names = {p for p in entries if p.startswith(prefix + "/") and p != HISTORICAL}
    names.add("LICENSE")
    if project != "separable-factorizations":
        names.add("shared/preprint.typ")
    files = {name: contents(name, entries) for name in names}
    paper = PAPERS[project]
    required = ["lakefile.toml", "lean-toolchain", "lake-manifest.json", "Challenge.lean",
                "Solution.lean", "comparator.json", "formalization.yaml", "README.md",
                "preprint/README.md", f"preprint/{paper}.typ", f"preprint/{paper}.pdf"]
    missing = [name for name in required if f"{prefix}/{name}" not in files]
    if missing:
        raise ValueError(f"{project} at {commit} lacks release files: {', '.join(missing)}")
    # Keep repository paths intact so the Lake project, relative Typst imports
    # and reproduction commands work identically in an extracted archive.
    readme = f"""# {project} supplement

[Manuscript]({prefix}/preprint/{paper}.pdf) · [Proofs and evidence]({prefix}/README.md) · [Reproduction guide]({prefix}/preprint/README.md)

The source is commit `{commit}` in [lykahb/math](https://github.com/lykahb/math).
Run `lake build` in `{prefix}` with the pinned Lean toolchain. The independently stated theorems are in [Challenge.lean]({prefix}/Challenge.lean). The [formalization metadata]({prefix}/formalization.yaml) gives their scope, sources, and review status. Run `shasum -a 256 -c SHA256SUMS` from the directory containing this README to verify the extracted files.

The [MIT license](LICENSE) applies to repository code and proofs. The published counting manuscript and its original deposit carry [CC BY 4.0](https://doi.org/10.5281/zenodo.24955912).
"""
    files["README.md"] = ("100644", readme.encode())
    sums = "".join(f"{sha256(data).hexdigest()}  {name}\n"
                   for name, (_, data) in sorted(files.items()))
    files["SHA256SUMS"] = ("100644", sums.encode())
    archive_name = f"{project}-{commit[:12]}.zip"
    with TemporaryDirectory(dir=out) as scratch:
        temporary = Path(scratch) / archive_name
        with ZipFile(temporary, "w") as archive:
            for name, (mode, data) in sorted(files.items()):
                info = ZipInfo(f"{project}-{commit[:12]}/{name}", (1980, 1, 1, 0, 0, 0))
                info.create_system = 3
                info.external_attr = int(mode, 8) << 16
                archive.writestr(info, data, compress_type=ZIP_DEFLATED, compresslevel=9)
        result = out / archive_name
        temporary.replace(result)
    print(f"{sha256(result.read_bytes()).hexdigest()}  {result.name}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--revision", default="HEAD", help="commit or ref to package (default HEAD)")
    parser.add_argument("--output", type=Path, default=ROOT / "dist")
    parser.add_argument("--project", choices=PAPERS, help="build only this project's supplement")
    args = parser.parse_args()
    commit = git("rev-parse", "--verify", "--end-of-options", args.revision + "^{commit}").decode().strip()
    entries = tree(commit)
    args.output.mkdir(parents=True, exist_ok=True)
    for project in ([args.project] if args.project else PAPERS):
        package(project, commit, entries, args.output)


if __name__ == "__main__":
    main()
