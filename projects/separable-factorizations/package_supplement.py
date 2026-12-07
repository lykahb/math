"""Build the dated review archive from its explicit publication inventory."""
from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZIP_DEFLATED, ZipFile

PROJECT = Path(__file__).resolve().parent
ARCHIVE = PROJECT / "preprint/run-bounds-supplement-2026-12-07.zip"
FILES = """\
README.md
code/Cargo.lock
code/Cargo.toml
code/census.py
code/check_run_grid.py
code/obstruction.py
code/paper_refutations.py
code/run_grid.py
code/simple_representatives.rs
code/two_rounds.rs
code/verify_obstruction.py
data/census.tsv
data/obstruction-12.json
data/obstruction-16.json
data/obstruction-17.json
data/obstruction-18-mod19.json
data/obstruction-18.json
data/obstruction-19.json
data/obstruction-20-three-runs.json
data/obstruction-20.json
data/obstruction-21.json
data/obstruction-22.json
data/run-grid-check.tsv
data/run-grid.json
data/simple-orbits.tsv
lake-manifest.json
lakefile.toml
lean-toolchain
lean/BoundaryCores.lean
lean/BoundaryCounts.lean
lean/BoundaryInflation.lean
lean/BoundaryPatterns.lean
lean/Deletion.lean
lean/FourRuns.lean
lean/LocalClauses.lean
lean/Obstruction.lean
lean/OrdinaryCounts.lean
lean/PaperTheorems.lean
lean/Round.lean
lean/RunBox.lean
lean/RunGrid.lean
lean/certificates/core18.cnf
lean/certificates/core18.lrat
lean/certificates/core20.cnf
lean/certificates/core20.lrat
lean/certificates/core22.cnf
lean/certificates/core22.lrat
preprint/README.md
preprint/run-bounds.pdf
preprint/run-bounds.typ
""".splitlines()


def main():
    with TemporaryDirectory(dir=ARCHIVE.parent) as directory:
        temporary = Path(directory) / ARCHIVE.name
        with ZipFile(temporary, "w", compression=ZIP_DEFLATED) as archive:
            for name in FILES:
                archive.write(PROJECT / name, f"run-bounds-supplement/{name}")
        temporary.replace(ARCHIVE)


if __name__ == "__main__":
    main()
