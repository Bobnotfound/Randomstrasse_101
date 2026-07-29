# Proof of Randomstrasse 101 19(a) in Lean

This repository contains a Lean 4 formalization of a proof about complex phase
retrieval, i.e. Randomstrasse 101 19(a).

In phase retrieval, a complex vector `x` must be recovered from the squared
absolute values of the entries of `|A x|`.

Vectors that differ only by a global complex phase are regarded as equivalent.
The main question studied here is whether this measurement map is injective
when `A` has `4M - 5` rows.

## What is formalized?

The project verifies the main ingredients of the proof:

- a Hermitian-matrix criterion for failure of injectivity;
- the tangent space at the diagonal matrix `Q0 = diag(1, -1, 0, ..., 0)`;
- the slice `Sigma` and its tangent space;
- the null cone and its separation property;
- the real dimension `4M - 5` of the tangent space of the slice;
- the construction of an open set of non-injective measurement matrices;
- the resulting probability statement for Gaussian measurement matrices;
- a transfer of the probability statement to the Grassmannian model.

## File structure

The proof is divided into numbered files in `PhaseRetrieval/`:

```text
_00_Core.lean
_01_Lemma31.lean
_02_Slice.lean
_03_NullCone.lean
_04_Lemma41.lean
_05_Lemma51.lean
_06_Lemma52.lean
_07_Proposition53.lean
_08_Lemma61.lean
_09_ProbTrans.lean
```

The root file `PhaseRetrieval.lean` only imports the final module. The experimental file `Scratch.lean` is not part of the formal proof. The pdf file `ProogOnly.pdf` contains the rough proof of the conjecture.

## Building the project

The project uses Lean `4.32.0`. From the repository root, run:

```text
lake build
```

The complete project currently builds without `sorry`, `admit`, or custom
`axiom` declarations.
