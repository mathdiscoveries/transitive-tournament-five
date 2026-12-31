# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/checks/lean_imports.py` | List the XYXAvoid modules with their audited declarations and imports. | not named in the text | not run for this page |
| `paper/compute.py` | Hermetic recomputation for `transitive-tournament-five`. | Sections 1, 2, 4, 6, 7 | 10 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for standalone `compute.py` scripts. | not named in the text | used by `compute.py` |

## How to run

Start Python programs with `python3` from the directory containing the program.
The timed programs ran in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte.
The timed runs used Python 3.11.2.
The Python import scan found no third-party imports.

A folder that the paper names is here inside `paper/`: `checks/` is `paper/checks/`.

The paper also names files that are not here. Not complete, or not here at all: `checks/`.

## Copies with changes

Read by `compute.py`:

- `checks/threshold.out`: a copy; our tags of the working step are taken out. SHA-256 of the original: `a4fd04f4de64bd1f2d46f40be601802af41fe0d02d0f9ea00d62583f75cadd81`; of this copy: `05d3d7a473cb8feba70e030bbe634adb899b386dca19560dbdb889006d1b117e`.
- `checks/proofs_r17.out`: a copy; our tags of the working step are taken out. SHA-256 of the original: `a2b96042af34992e25db5062fb8df8a4ebfff2307c21e57284a95ca9574322e1`; of this copy: `edb5bacaf8a7505689fa6d641db5e45b1d228c769c17f18f72e7503aa10a6eb4`.

These files belong to the edition 2026-12-30-v12 of the paper.
<!-- edition folder 2026-12-30-v10 -->

## Checksums

`SHA256SUMS` covers the files in this folder and its subfolders except this `README.md` and `SHA256SUMS` itself. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `checks/lean-receipt.json`: the record as the Lean package here holds it. SHA-256 of the original: `958b1915536bc3ed7756db3407b21a85cef9b93088d9403780686ba24f9b2f32`; of this copy: `998afe5efd9d7923e0faa36b6aeb5afaf6d29fea5a8ba4a7473ef26238912f23`.
- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `8ed0a5b1984058614c3dbb309bb761571b830f7c00a7ec4388ed3c6c42f6dda0`; of this copy: `94274495bb59b5b22f2d86f6a784d26e22d7c057838312f7e10991029e03eabd`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `5578a23615177f555320f150c94aa2c9e13c7e4a982bcbbb709a754b1b91abf1`; of this copy: `5ed4857b29129e76e61fdac0cadfffec920caf0bb12b533b98408cf656c1ee2f`.
- `trust-boundary.json`: internal keys are left out and files are named as they lie in this folder; the checksums inside it are those of the originals; a witness that the Lean receipt of this package lists as checked is marked `verified`; the original has `pending_replay` there. SHA-256 of the original: `8d3d8694b27dff066c728d74700c659a4c4d4ed99c15d85902975ca108f7a3c0`; of this copy: `4917f096bec1343d61e5d0469f62a6d81f7a44054de30ebce86e83fc5abd0231`.
