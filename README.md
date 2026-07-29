# Lean Formalization of Phase Retrieval

This project uses Lean 4 and mathlib to formalize results about phase retrieval
over the complex numbers. The development covers:

- the rank-at-most-two Hermitian matrix criterion for non-injectivity;
- the tangent space at
  \(Q_0=\operatorname{diag}(1,-1,0,\ldots,0)\);
- the slice \(\Sigma\), the null cone, and its separation property;
- the real dimension \(4M-5\) of the tangent space of the slice;
- a local open neighborhood of non-injective measurement matrices;
- probability conclusions in the Gaussian and Grassmannian models.

The proof is divided into numbered modules in `PhaseRetrieval/`, from
`_00_Core.lean` through `_09_ProbTrans.lean`, following the structure of the
paper. The root file `PhaseRetrieval.lean` is an import-only umbrella module.

The project uses Lean `4.32.0`. Build it from the project root with:

```text
lake build
```

All proofs currently compile without `sorry`, `admit`, or custom `axiom`
declarations.
