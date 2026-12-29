# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic recomputation for `transitive-tournament-five`. | Sections 1, 2, 4, 6, 7 | 10 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for standalone `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output, with the records that are named below. They ended without an error and gave the recorded text files here again byte for byte.
The timed runs used Python 3.11.2.
The Python import scan found no third-party imports.

## Records that are not here as they were

A program below also reads records of how the paper was made. We do not publish them as they are. The program was run with them, ended without an error and gave its recorded output; with the files of this folder alone it stops where it reads them.

- `compute.py` reads `checks/proofs_r17.out`, of which the copy here differs, see Checksums
- `compute.py` reads `checks/threshold.out`, of which the copy here differs, see Checksums
- `compute.py` reads `checks/lean-receipt.json`, not in this folder

A folder that the paper names is here inside `paper/`: `checks/` is `paper/checks/`.

The paper also names files that are not here. Not complete, or not here at all: `checks/`.

## Copies with changes

Read by `compute.py`:

- `checks/threshold.out`: a copy; our tags of the working step are taken out. SHA-256 of the original: `a4fd04f4de64bd1f2d46f40be601802af41fe0d02d0f9ea00d62583f75cadd81`; of this copy: `05d3d7a473cb8feba70e030bbe634adb899b386dca19560dbdb889006d1b117e`.
- `checks/proofs_r17.out`: a copy; our tags of the working step are taken out. SHA-256 of the original: `a2b96042af34992e25db5062fb8df8a4ebfff2307c21e57284a95ca9574322e1`; of this copy: `edb5bacaf8a7505689fa6d641db5e45b1d228c769c17f18f72e7503aa10a6eb4`.

These files belong to the edition 2026-12-29-v7 of the paper.

## Checksums

`SHA256SUMS` covers the files in this folder and its subfolders except this `README.md` and `SHA256SUMS` itself. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `03e7fe4819e4406a2813bb0f5d14ee91dc82c1a5fce5d27ff9fb9f2708358db1`; of this copy: `b28861be92411077c7cf87c841510af1657f86825d6714a8fd2586da1f8d331d`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `5578a23615177f555320f150c94aa2c9e13c7e4a982bcbbb709a754b1b91abf1`; of this copy: `5ed4857b29129e76e61fdac0cadfffec920caf0bb12b533b98408cf656c1ee2f`.
- `trust-boundary.json`: internal keys are left out and files are named as they lie in this folder; the checksums inside it are those of the originals. SHA-256 of the original: `91f597f6000387a321f276c829d689d6b66fc1f6ae8bc8b314aaeaf999b66dd3`; of this copy: `17ac3663dcc46bba165f91d1b8ba3626028130ec3975f0ac002f47433708d538`.
