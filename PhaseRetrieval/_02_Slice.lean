import PhaseRetrieval._01_Lemma31
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The transverse slice at `Q₀`

This file formalizes the slice used after Lemma 3.1:

`Σ = {Q ∈ R₂ | tr (Q Q₀) = tr (Q₀²) = 2}`.

Its tangent space at `Q₀` is the kernel of the trace pairing on
`T_{Q₀} R₂`, and has real dimension `4M - 5`.
-/

set_option maxHeartbeats 1200000

open Matrix

namespace PhaseRetrieval

section Slice

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The rank-exactly-two Hermitian stratum `R₂`. -/
def RankTwoHermitianStratum
    (Q : Matrix (AmbientIndex κ) (AmbientIndex κ) ℂ) : Prop :=
  Q.IsHermitian ∧ Q.rank = 2

/-- The slice from the paper, defined using its exact trace equation. -/
def Sigma (Q : Matrix (AmbientIndex κ) (AmbientIndex κ) ℂ) : Prop :=
  RankTwoHermitianStratum Q ∧ Matrix.trace (Q * tangentQ₀) = 2

/-- Intrinsic, curve-defined tangent vectors to the slice `Σ` at `Q₀`.
The Hermitian condition records that the ambient real vector space is the
space of Hermitian matrices, as in the paper and in `RankTwoTangentAtQ₀`. -/
def SigmaTangentAtQ₀
    (H : Matrix (AmbientIndex κ) (AmbientIndex κ) ℂ) : Prop :=
  H.IsHermitian ∧
    ∃ γ : ℝ → Matrix (AmbientIndex κ) (AmbientIndex κ) ℂ, ∃ ε : ℝ,
      0 < ε ∧
      γ 0 = tangentQ₀ ∧
      HasFDerivAt γ (velocityMap H) 0 ∧
      ∀ t, |t| < ε → Sigma (γ t)

/-- The real trace-pairing functional `H ↦ Re tr(H Q₀)`. -/
noncomputable def sliceTraceFunctional :
    Matrix (AmbientIndex κ) (AmbientIndex κ) ℂ →ₗ[ℝ] ℝ where
  toFun H :=
    (H (Sum.inl supportZero) (Sum.inl supportZero)).re -
      (H (Sum.inl supportOne) (Sum.inl supportOne)).re
  map_add' H K := by
    simp only [Matrix.add_apply, Complex.add_re]
    ring
  map_smul' r H := by
    simp only [Matrix.smul_apply, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      RingHom.id_apply]
    ring

omit [DecidableEq κ] in
lemma trace_mul_tangentQ₀
    (H : Matrix (AmbientIndex κ) (AmbientIndex κ) ℂ) :
    Matrix.trace (H * tangentQ₀) =
      H (Sum.inl supportZero) (Sum.inl supportZero) -
        H (Sum.inl supportOne) (Sum.inl supportOne) := by
  classical
  simp [Matrix.trace, Matrix.mul_apply, tangentQ₀, tangentBase,
    Fintype.sum_sum_type, supportZero, supportOne]
  ring

omit [DecidableEq κ] in
lemma sliceTraceFunctional_eq_re_trace
    (H : Matrix (AmbientIndex κ) (AmbientIndex κ) ℂ) :
    sliceTraceFunctional H = (Matrix.trace (H * tangentQ₀)).re := by
  rw [trace_mul_tangentQ₀]
  rfl

omit [DecidableEq κ] in
lemma trace_tangentQ₀_sq :
    Matrix.trace
      ((tangentQ₀ (κ := κ)) * (tangentQ₀ (κ := κ))) = 2 := by
  rw [trace_mul_tangentQ₀]
  norm_num [tangentQ₀, tangentBase, supportZero, supportOne]

lemma tangentQ₀_mem_rankTwoHermitianStratum :
    RankTwoHermitianStratum (κ := κ) tangentQ₀ := by
  have hzero :
      tangentCurve (κ := κ) 0 0 0 = tangentQ₀ :=
    tangentCurve_zero 0 0
  rw [← hzero]
  exact ⟨tangentCurve_isHermitian Matrix.isHermitian_zero 0 0,
    tangentCurve_rank_eq_two_of_det_ne_zero 0 0 0
      (tangentCore_det_zero_ne 0)⟩

lemma tangentQ₀_mem_sigma :
    Sigma (κ := κ) tangentQ₀ := by
  exact ⟨tangentQ₀_mem_rankTwoHermitianStratum, trace_tangentQ₀_sq⟩

/-- The trace functional restricted to `T_{Q₀} R₂`. -/
noncomputable def sliceTraceMap :
    tangentBlockSubmodule (κ := κ) →ₗ[ℝ] ℝ :=
  (sliceTraceFunctional (κ := κ)).domRestrict
    (tangentBlockSubmodule (κ := κ))

/-- The tangent space `T_{Q₀} Σ`, as a subspace of `T_{Q₀} R₂`. -/
noncomputable def sigmaTangentSpace :
    Submodule ℝ (tangentBlockSubmodule (κ := κ)) :=
  LinearMap.ker (sliceTraceMap (κ := κ))

lemma mem_sigmaTangentSpace_iff
    (H : tangentBlockSubmodule (κ := κ)) :
    H ∈ sigmaTangentSpace (κ := κ) ↔
      sliceTraceFunctional H.1 = 0 := by
  rfl

omit [Fintype κ] [DecidableEq κ] in
lemma hermitian_diag_im_eq_zero
    {H : Matrix (AmbientIndex κ) (AmbientIndex κ) ℂ}
    (hH : H.IsHermitian) (i : AmbientIndex κ) :
    (H i i).im = 0 := by
  have h := hH.apply i i
  have hi := congrArg Complex.im h
  have hi' : -(H i i).im = (H i i).im := by
    simpa using hi
  linarith

lemma tangentBlock_isHermitian
    (H : tangentBlockSubmodule (κ := κ)) :
    H.1.IsHermitian := by
  exact (blockForm_implies_tangent
    ((mem_tangentBlockSubmodule_iff H.1).mp H.2)).1

lemma trace_mul_tangentQ₀_im_eq_zero
    (H : tangentBlockSubmodule (κ := κ)) :
    (Matrix.trace (H.1 * tangentQ₀)).im = 0 := by
  rw [trace_mul_tangentQ₀]
  simp [hermitian_diag_im_eq_zero (tangentBlock_isHermitian H)]

/-- On Hermitian tangent vectors, the real functional vanishes exactly when
the complex trace pairing from the paper vanishes. -/
lemma sliceTraceFunctional_eq_zero_iff_trace
    (H : tangentBlockSubmodule (κ := κ)) :
    sliceTraceFunctional H.1 = 0 ↔
      Matrix.trace (H.1 * tangentQ₀) = 0 := by
  rw [sliceTraceFunctional_eq_re_trace]
  constructor
  · intro hre
    apply Complex.ext
    · simpa using hre
    · simpa using trace_mul_tangentQ₀_im_eq_zero H
  · intro h
    rw [h]
    rfl

/-- The formula in the paper:
`T_{Q₀} Σ = {H ∈ T_{Q₀} R₂ | tr(H Q₀) = 0}`. -/
theorem mem_sigmaTangentSpace_iff_trace
    (H : tangentBlockSubmodule (κ := κ)) :
    H ∈ sigmaTangentSpace (κ := κ) ↔
      Matrix.trace (H.1 * tangentQ₀) = 0 := by
  rw [mem_sigmaTangentSpace_iff,
    sliceTraceFunctional_eq_zero_iff_trace]

omit [DecidableEq κ] in
/-- In the block notation `H = [[P, Bᴴ], [B, 0]]`, the slice condition is
precisely equality of the two real diagonal entries of `P`. -/
lemma trace_tangentBlock_eq_zero_iff_diagonal_eq
    (P : Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix κ (Fin 2) ℂ) :
    Matrix.trace
        (Matrix.fromBlocks P Bᴴ B 0 * tangentQ₀) = 0 ↔
      P supportZero supportZero = P supportOne supportOne := by
  rw [trace_mul_tangentQ₀]
  simp [supportZero, supportOne, sub_eq_zero]

lemma trace_tangentCurve_eq_two
    {P : Matrix (Fin 2) (Fin 2) ℂ} {B : Matrix κ (Fin 2) ℂ}
    (hdiag : P supportZero supportZero =
      P supportOne supportOne) (t : ℝ) :
    Matrix.trace (tangentCurve P B t * tangentQ₀) = 2 := by
  rw [trace_mul_tangentQ₀]
  change
    ((tangentCurve P B t).submatrix Sum.inl Sum.inl)
        supportZero supportZero -
      ((tangentCurve P B t).submatrix Sum.inl Sum.inl)
        supportOne supportOne = 2
  rw [tangentCurve_topLeft]
  simp only [tangentCore, Matrix.add_apply, Matrix.smul_apply]
  rw [hdiag]
  norm_num [tangentBase, supportZero, supportOne]

/-- Linear-algebraic characterization inside the curve-defined tangent space
of the rank-two stratum from Lemma 3.1. -/
theorem sigma_tangent_characterization
    (H : Matrix (AmbientIndex κ) (AmbientIndex κ) ℂ) :
    (∃ hH : H ∈ tangentBlockSubmodule (κ := κ),
        (⟨H, hH⟩ : tangentBlockSubmodule (κ := κ)) ∈
          sigmaTangentSpace (κ := κ)) ↔
      RankTwoTangentAtQ₀ H ∧ Matrix.trace (H * tangentQ₀) = 0 := by
  constructor
  · rintro ⟨hH, hs⟩
    exact ⟨(tangent_space_at_Q₀ H).mpr
      ((mem_tangentBlockSubmodule_iff H).mp hH),
      (mem_sigmaTangentSpace_iff_trace ⟨H, hH⟩).mp hs⟩
  · rintro ⟨hTan, hTrace⟩
    have hH : H ∈ tangentBlockSubmodule (κ := κ) :=
      (mem_tangentBlockSubmodule_iff H).mpr
        ((tangent_space_at_Q₀ H).mp hTan)
    exact ⟨hH,
      (mem_sigmaTangentSpace_iff_trace ⟨H, hH⟩).mpr hTrace⟩

lemma sliceTraceFunctional_eq_zero_of_sigma_curve
    {H : Matrix (AmbientIndex κ) (AmbientIndex κ) ℂ}
    {γ : ℝ → Matrix (AmbientIndex κ) (AmbientIndex κ) ℂ} {ε : ℝ}
    (hε : 0 < ε)
    (hγ : HasFDerivAt γ (velocityMap H) 0)
    (hSigma : ∀ t, |t| < ε → Sigma (γ t)) :
    sliceTraceFunctional H = 0 := by
  let i₀ : AmbientIndex κ := Sum.inl supportZero
  let i₁ : AmbientIndex κ := Sum.inl supportOne
  have hdiff :
      HasFDerivAt (fun t ↦ γ t i₀ i₀ - γ t i₁ i₁)
        (((1 : ℝ →L[ℝ] ℝ).smulRight (H i₀ i₀)) -
          ((1 : ℝ →L[ℝ] ℝ).smulRight (H i₁ i₁))) 0 :=
    (hasFDerivAt_entry hγ i₀ i₀).sub
      (hasFDerivAt_entry hγ i₁ i₁)
  have hevent :
      (fun t ↦ γ t i₀ i₀ - γ t i₁ i₁) =ᶠ[nhds (0 : ℝ)]
        (fun _ ↦ (2 : ℂ)) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with t ht
    have hs := (hSigma t (by simpa [Real.dist_eq] using ht)).2
    rw [trace_mul_tangentQ₀] at hs
    exact hs
  have hconst :
      HasFDerivAt (fun _ : ℝ ↦ (2 : ℂ)) (0 : ℝ →L[ℝ] ℂ) 0 :=
    hasFDerivAt_const (x := (0 : ℝ)) (c := (2 : ℂ))
  have hdiffZero :
      HasFDerivAt (fun t ↦ γ t i₀ i₀ - γ t i₁ i₁)
        (0 : ℝ →L[ℝ] ℂ) 0 :=
    hconst.congr_of_eventuallyEq hevent
  have hderiv :
      ((1 : ℝ →L[ℝ] ℝ).smulRight (H i₀ i₀)) -
          ((1 : ℝ →L[ℝ] ℝ).smulRight (H i₁ i₁)) =
        (0 : ℝ →L[ℝ] ℂ) :=
    hdiff.unique hdiffZero
  have heval := congrArg (fun L : ℝ →L[ℝ] ℂ ↦ L 1) hderiv
  have hentry : H i₀ i₀ - H i₁ i₁ = 0 := by
    simpa [i₀, i₁] using heval
  have hre := congrArg Complex.re hentry
  simpa [sliceTraceFunctional, i₀, i₁] using hre

/-- Every curve-defined tangent vector to `Σ` belongs to the trace kernel. -/
theorem sigmaCurveTangent_implies_mem_sigmaTangentSpace
    {H : Matrix (AmbientIndex κ) (AmbientIndex κ) ℂ}
    (hH : SigmaTangentAtQ₀ H) :
    ∃ hmem : H ∈ tangentBlockSubmodule (κ := κ),
      (⟨H, hmem⟩ : tangentBlockSubmodule (κ := κ)) ∈
        sigmaTangentSpace (κ := κ) := by
  rcases hH with ⟨hHerm, γ, ε, hε, hzero, hγ, hSigma⟩
  have hRankTangent : RankTwoTangentAtQ₀ H :=
    ⟨hHerm, γ, ε, hε, hzero, hγ,
      fun t ht ↦ (hSigma t ht).1⟩
  have hmem : H ∈ tangentBlockSubmodule (κ := κ) :=
    (mem_tangentBlockSubmodule_iff H).mpr
      ((tangent_space_at_Q₀ H).mp hRankTangent)
  refine ⟨hmem, (mem_sigmaTangentSpace_iff ⟨H, hmem⟩).mpr ?_⟩
  exact sliceTraceFunctional_eq_zero_of_sigma_curve hε hγ hSigma

/-- Every vector in the trace kernel is realized by an actual differentiable
curve that remains in `Σ` near `Q₀`. -/
theorem mem_sigmaTangentSpace_implies_sigmaCurveTangent
    {H : Matrix (AmbientIndex κ) (AmbientIndex κ) ℂ}
    (hH : ∃ hmem : H ∈ tangentBlockSubmodule (κ := κ),
      (⟨H, hmem⟩ : tangentBlockSubmodule (κ := κ)) ∈
        sigmaTangentSpace (κ := κ)) :
    SigmaTangentAtQ₀ H := by
  obtain ⟨hmem, hs⟩ := hH
  have htrace :
      Matrix.trace (H * tangentQ₀) = 0 :=
    (mem_sigmaTangentSpace_iff_trace ⟨H, hmem⟩).mp hs
  obtain ⟨P, B, hP, hPB⟩ :=
    (mem_tangentBlockSubmodule_iff H).mp hmem
  subst H
  have hdiag :
      P supportZero supportZero = P supportOne supportOne :=
    (trace_tangentBlock_eq_zero_iff_diagonal_eq P B).mp htrace
  have hevent :
      ∀ᶠ t in nhds (0 : ℝ), (tangentCore P t).det ≠ 0 :=
    (tangentCore_det_continuousAt P).eventually_ne
      (tangentCore_det_zero_ne P)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hevent
  refine ⟨(blockForm_implies_tangent
      ⟨P, B, hP, rfl⟩).1,
    tangentCurve P B, ε, hε, tangentCurve_zero P B,
    tangentCurve_hasFDerivAt P B, ?_⟩
  intro t ht
  exact ⟨⟨tangentCurve_isHermitian hP B t,
      tangentCurve_rank_eq_two_of_det_ne_zero P B t
        (hball (by simpa [Real.dist_eq] using ht))⟩,
    trace_tangentCurve_eq_two hdiag t⟩

/-- The missing bridge: the intrinsic curve-defined tangent space of `Σ`
is exactly the kernel subspace used for the dimension computation. -/
theorem sigma_curve_tangent_iff_kernel
    (H : Matrix (AmbientIndex κ) (AmbientIndex κ) ℂ) :
    SigmaTangentAtQ₀ H ↔
      ∃ hmem : H ∈ tangentBlockSubmodule (κ := κ),
        (⟨H, hmem⟩ : tangentBlockSubmodule (κ := κ)) ∈
          sigmaTangentSpace (κ := κ) :=
  ⟨sigmaCurveTangent_implies_mem_sigmaTangentSpace,
    mem_sigmaTangentSpace_implies_sigmaCurveTangent⟩

lemma tangentQ₀_mem_tangentBlockSubmodule :
    tangentQ₀ ∈ tangentBlockSubmodule (κ := κ) := by
  rw [mem_tangentBlockSubmodule_iff]
  refine ⟨tangentBase, 0, tangentBase_isHermitian, ?_⟩
  simp [tangentQ₀]

noncomputable def tangentQ₀InTangent :
    tangentBlockSubmodule (κ := κ) :=
  ⟨tangentQ₀, tangentQ₀_mem_tangentBlockSubmodule⟩

lemma sliceTraceMap_tangentQ₀ :
    sliceTraceMap (tangentQ₀InTangent (κ := κ)) = 2 := by
  norm_num [sliceTraceMap, tangentQ₀InTangent, sliceTraceFunctional,
    tangentQ₀, tangentBase, supportZero, supportOne]

lemma sliceTraceMap_surjective :
    Function.Surjective (sliceTraceMap (κ := κ)) := by
  intro r
  refine ⟨(r / 2) • tangentQ₀InTangent (κ := κ), ?_⟩
  rw [LinearMap.map_smul, sliceTraceMap_tangentQ₀]
  norm_num

/-- `T_{Q₀} Σ` is a codimension-one subspace of `T_{Q₀} R₂`. -/
theorem finrank_sigmaTangentSpace :
    Module.finrank ℝ (sigmaTangentSpace (κ := κ)) =
      3 + 4 * Fintype.card κ := by
  have hrange :
      LinearMap.range (sliceTraceMap (κ := κ)) = ⊤ :=
    LinearMap.range_eq_top.mpr sliceTraceMap_surjective
  have h :=
    (sliceTraceMap (κ := κ)).finrank_range_add_finrank_ker
  rw [hrange, finrank_top, Module.finrank_self,
    finrank_tangentBlockSubmodule] at h
  change Module.finrank ℝ (LinearMap.ker (sliceTraceMap (κ := κ))) =
    3 + 4 * Fintype.card κ
  omega

omit [DecidableEq κ] in
/-- In the paper's notation `M = card κ + 2`, the dimension is `4M - 5`. -/
theorem sigma_tangent_dimension_eq_four_M_sub_five :
    3 + 4 * Fintype.card κ =
      4 * (Fintype.card κ + 2) - 5 := by
  omega

theorem finrank_sigmaTangentSpace_eq_four_M_sub_five :
    Module.finrank ℝ (sigmaTangentSpace (κ := κ)) =
      4 * (Fintype.card κ + 2) - 5 := by
  rw [finrank_sigmaTangentSpace,
    sigma_tangent_dimension_eq_four_M_sub_five]

end Slice

end PhaseRetrieval
