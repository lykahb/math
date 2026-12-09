"""Regenerate the three published refutations and the length-12 registry replay."""
import argparse
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from verify_obstruction import clauses_for


CASES = ("12", "18-mod19", "22", "20-three-runs")


def refute(solver, clauses, variables, scratch):
    formula = scratch / "input.cnf"
    trace = scratch / "proof.lrat"
    formula.write_text(
        f"p cnf {variables} {len(clauses)}\n"
        + "".join(" ".join(map(str, row)) + " 0\n" for row in clauses)
    )
    result = subprocess.run([solver, "--lrat", "--no-binary", "-q", formula, trace],
                            capture_output=True, text=True)
    if result.returncode != 20:
        raise RuntimeError(f"Expected UNSAT, got {result.returncode}\n{result.stdout}\n{result.stderr}")
    return formula.read_text(), trace.read_text()


def input_dependencies(clauses, trace):
    """Work backwards from the empty clause. Every trimmed formula is re-solved."""
    needed = set()
    for line in reversed(trace.splitlines()):
        fields = line.split()
        if fields[1] == "d":
            continue
        values = list(map(int, fields))
        clause_end = values.index(0, 1)
        if clause_end == 1 or values[0] in needed:
            needed.discard(values[0])
            needed.update(abs(i) for i in values[clause_end + 1:-1])
    return [c for i, c in enumerate(clauses, 1) if i in needed]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="directory for .cnf and .lrat pairs")
    parser.add_argument("--solver", type=Path, help="CaDiCaL with LRAT support (default: pinned Lean toolchain)")
    args = parser.parse_args()
    solver = args.solver
    if solver is None:
        lean = subprocess.check_output(["elan", "which", "lean"], text=True).strip()
        solver = Path(lean).with_name("cadical")
    data = Path(__file__).resolve().parents[1] / "data"
    args.output.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory() as tmp:
        for tag in CASES:
            target = json.loads((data / f"obstruction-{tag}.json").read_text())["obstruction"]
            clauses, variables = clauses_for(target)
            # Eight pruning passes bound regeneration time. The final UNSAT
            # check and Lean proof apply to whichever clauses remain.
            for _ in range(8):
                _, trace = refute(solver, clauses, variables, Path(tmp))
                smaller = input_dependencies(clauses, trace)
                if len(smaller) == len(clauses):
                    break
                clauses = smaller
            formula, trace = refute(solver, clauses, variables, Path(tmp))
            name = f"core{len(target)}"
            (args.output / f"{name}.cnf").write_text(formula)
            (args.output / f"{name}.lrat").write_text(trace)
            print(f"{name}: {variables} variables, {len(clauses)} clauses")


if __name__ == "__main__":
    main()
