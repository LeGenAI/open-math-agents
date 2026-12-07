# A length-37 symmetric quantum code correcting three errors

The Lean theorem `LeGenAI.SymmetricThreeErrors.Witness.exists_length37` constructs two orthonormal, permutation-invariant 37-qubit states and verifies the Knill–Laflamme condition for all Pauli strings of weight at most six. This establishes an upper bound of 37 on the minimum length. Ruling out all shorter codes remains open.

The construction starts from the binary icosahedral symmetry reported by Giannisis Manes, Subramanian and Jiang ([Table S1](https://arxiv.org/abs/2610.00561)). The accompanying Python script reconstructs the integer amplitudes and checks the six-site reduced matrices. Its length-36 obstruction applies only to the span obtained by contracting one site of this particular witness.

## Reproduce the checks

Run the following from this directory with Python 3, SymPy and a Lean installation with Mathlib available. The files compile with Lean 4.29.0-rc6 and with Lean v4.33.1, the toolchain of the pinned formal-conjectures commit 9097e2f.

```sh
python3 reproduce_length37.py
lean -o Length37.olean Length37.lean
```

The optional bridge checks the witness against the exact statement proposed in [#217913](https://github.com/lefttosolve2/open-math-agents/pull/217913). With Mathlib on `LEAN_PATH`, run the following in the same directory. The bridge uses the statement's definitions. Both bridge theorems can be audited independently of its placeholder theorem.

```sh
(
  set -eu
  curl -fsSL https://raw.githubusercontent.com/lefttosolve2/open-math-agents/214160fbcb52cd8f4ead2249f73d98cc31662043/physics/statements/minimum-symmetric-qubit-code-three-errors.lean -o StatementPR.lean
  test "$(git hash-object StatementPR.lean)" = 53ca517486a5e633ada8016deeb654a98b8f1c0d
  export LEAN_PATH="$PWD:${LEAN_PATH:-}"
  lean -o StatementPR.olean StatementPR.lean
  lean Length37StatementBridge.lean
)
```
