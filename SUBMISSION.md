# Registry submissions and Zenodo supplements

Use one public commit of [lykahb/math](https://github.com/lykahb/math) for all three entries. Each row is a separate Lake project with its own independently stated Challenge, proved Solution, metadata and Comparator configuration. Palomar assesses the compared theorems and their mathematical interest. A successful local check establishes neither registration nor editorial review. [Submission standard](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md)

| Selected project | Comparator path (relative to repository root) | Proposed registry scope |
| --- | --- | --- |
| [projects/separable-factorizations](projects/separable-factorizations/) | `projects/separable-factorizations/comparator.json` | Theorem 1 in full. Both pattern characterizations, the three-factor upper bounds in both boxes, and the binomial counts. |
| [projects/two-factor-recognition](projects/two-factor-recognition/) | `projects/two-factor-recognition/comparator.json` | Executable binary recognition. Soundness, completeness conditional on a balanced refinement, and explicit work and stack bounds. Unconditional completeness still requires the planar construction. |
| [projects/shared-unknot](projects/shared-unknot/) | `projects/shared-unknot/comparator.json` | Sharp counting threshold and quadratic shared preparation for Morse diagrams under the stated knot-pool and diagram-census hypotheses. The topological interpretation has a written proof. |

The metadata path in each row is the selected project followed by `/formalization.yaml`. Use the full output of `git rev-parse HEAD` for the revision after making that commit public. The formalization metadata records Borys Lykakh as author and responsible maintainer, describes Codex's contributions, and maps each compared declaration to its source. [Submission instructions](https://palomar-registry.org/how-to-submit)

## Replay a proof

In any selected project run the following with its pinned Lean 4.36.0 toolchain. The registry-style sandboxed comparison runs on Linux with bubblewrap. Each Challenge intentionally leaves its compared theorem statements as holes. The independently compiled Solution has complete proofs.

```sh
lake build
lake comparator
```

The local verification used the pinned Lean kernel, con-ron and NanoDa. For an independent Linux replay of that checker set, run the following after `lake build` in the selected project. The temporary configuration is local to this check. Palomar sets its own checker configuration during intake.

```sh
config=$(mktemp)
python3 - "$config" <<'PYTHON'
import json, sys
from pathlib import Path
config = json.loads(Path("comparator.json").read_text())
config.pop("enable_nanoda", None)
config["external_kernels"] = {"con-ron": ["con-ron"], "nanoda": ["nanoda_bin"]}
Path(sys.argv[1]).write_text(json.dumps(config))
PYTHON
lake env lake comparator --config "$config"
```

The per-project reproduction guides give the Python, Rust and Typst commands for the corresponding paper. The three projects depend only on the Lean standard library. The counting proofs ship the original CNF/LRAT certificates, a translator and the translated Lean proofs, so a standard build needs neither an external SAT solver nor a Python step.

## Build a supplement

From the repository root, run the following commands. The builder reads Git objects at the chosen revision, so uncommitted files and private research notes cannot enter the ZIPs.

```sh
python3 tools/package_supplements.py --revision HEAD
```

The three archives appear in `dist/` with a short commit ID in each filename and the full commit ID in the enclosed README. To select one, add `--project shared-unknot` (or another project directory name). Each ZIP includes the PDF, Typst source, project guide, Lean project, metadata, computational evidence, license and SHA-256 inventory. The working manuscripts include their shared Typst settings. The recognition ZIP carries an ordinary copy of its shared Python verifier. After extracting, run `shasum -a 256 -c SHA256SUMS` from the archive's top directory and run the guide's commands from the enclosed project directory. Files have fixed ZIP timestamps and are written in sorted order.

## Published baseline and rights

The original counting supplement is the [Zenodo 1.0 deposit](https://doi.org/10.5281/zenodo.24955912), distributed under CC BY 4.0. Zenodo lists one file, `run-bounds-supplement-2026-12-07.zip`, with MD5 `3b420c150987bbb5701afaa1bb7c7ee2`. The [archived copy](projects/separable-factorizations/preprint/run-bounds-supplement-2026-12-07.zip) has SHA-256 `779a4e5feec385d9b91b06f20d9f262a4b1c35b744d7481bb876b2ae2a07fea5`. It contains the published PDF and the original Lean replay. The current counting supplement identifies the revised proof software by its Git revision. MIT applies to repository code and proofs. The original publication retains its deposited terms. [MIT license](LICENSE)
