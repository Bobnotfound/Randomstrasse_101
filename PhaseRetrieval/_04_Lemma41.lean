import PhaseRetrieval._03_NullCone

/-!
# Lemma 4.1: null-cone separation
-/

set_option maxHeartbeats 1200000

open Matrix
open scoped ComplexOrder

namespace PhaseRetrieval

section NullConeSeparation

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The open part of the null cone used in Section 4 of the paper:
the common modulus of the first two coordinates is positive. -/
def separatingNullCone : Set (AmbientIndex κ → ℂ) :=
  {φ | φ ∈ zeroCone ∧ φ (Sum.inl supportZero) ≠ 0}

/-- Evaluation of a matrix on a vector: `φᴴ H φ`. -/
def matrixQuadratic
    (φ : AmbientIndex κ → ℂ)
    (H : Matrix (AmbientIndex κ) (AmbientIndex κ) ℂ) : ℂ :=
  star φ ⬝ᵥ (H *ᵥ φ)

def splitVector (w : Fin 2 → ℂ) (z : κ → ℂ) :
    AmbientIndex κ → ℂ :=
  Sum.elim w z

def nullDirectionOne : Fin 2 → ℂ := ![1, 1]
def nullDirectionI : Fin 2 → ℂ := ![1, Complex.I]
def nullDirectionNegOne : Fin 2 → ℂ := ![1, -1]
def nullDirectionNegI : Fin 2 → ℂ := ![1, -Complex.I]

omit [DecidableEq κ] in
lemma splitVector_mem_separatingNullCone_one (z : κ → ℂ) :
    splitVector nullDirectionOne z ∈ separatingNullCone (κ := κ) := by
  constructor
  · rw [mem_zeroCone_iff, nullConeQuadratic_eq]
    simp [splitVector, nullDirectionOne, supportZero, supportOne]
  · simp [splitVector, nullDirectionOne, supportZero]

omit [DecidableEq κ] in
lemma splitVector_mem_separatingNullCone_I (z : κ → ℂ) :
    splitVector nullDirectionI z ∈ separatingNullCone (κ := κ) := by
  constructor
  · rw [mem_zeroCone_iff, nullConeQuadratic_eq]
    simp [splitVector, nullDirectionI, supportZero, supportOne]
  · simp [splitVector, nullDirectionI, supportZero]

omit [DecidableEq κ] in
lemma splitVector_mem_separatingNullCone_negOne (z : κ → ℂ) :
    splitVector nullDirectionNegOne z ∈
      separatingNullCone (κ := κ) := by
  constructor
  · rw [mem_zeroCone_iff, nullConeQuadratic_eq]
    simp [splitVector, nullDirectionNegOne, supportZero, supportOne]
  · simp [splitVector, nullDirectionNegOne, supportZero]

omit [DecidableEq κ] in
lemma splitVector_mem_separatingNullCone_negI (z : κ → ℂ) :
    splitVector nullDirectionNegI z ∈
      separatingNullCone (κ := κ) := by
  constructor
  · rw [mem_zeroCone_iff, nullConeQuadratic_eq]
    simp [splitVector, nullDirectionNegI, supportZero, supportOne]
  · simp [splitVector, nullDirectionNegI, supportZero]

omit [DecidableEq κ] in
lemma matrixQuadratic_fromBlocks
    (P : Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix κ (Fin 2) ℂ)
    (w : Fin 2 → ℂ) (z : κ → ℂ) :
    matrixQuadratic (splitVector w z) (Matrix.fromBlocks P Bᴴ B 0) =
      star w ⬝ᵥ (P *ᵥ w) +
      star z ⬝ᵥ (B *ᵥ w) +
      star (B *ᵥ w) ⬝ᵥ z := by
  classical
  have hsum :
      (∑ i, star (w 0) * (star (B i 0) * z i)) +
          (∑ i, star (w 1) * (star (B i 1) * z i)) =
        ∑ i, (star (w 0) * star (B i 0) * z i +
          star (w 1) * star (B i 1) * z i) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp [matrixQuadratic, splitVector, dotProduct, Matrix.mulVec,
    Fintype.sum_sum_type]
  ring_nf
  simp_rw [Finset.mul_sum]
  linear_combination hsum

omit [DecidableEq κ] in
lemma blockAction_eq_zero_of_vanishing
    (P : Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix κ (Fin 2) ℂ)
    (w : Fin 2 → ℂ)
    (hw : ∀ z : κ → ℂ,
      splitVector w z ∈ separatingNullCone (κ := κ))
    (hvanish : ∀ φ ∈ separatingNullCone (κ := κ),
      matrixQuadratic φ (Matrix.fromBlocks P Bᴴ B 0) = 0) :
    B *ᵥ w = 0 := by
  let v : κ → ℂ := B *ᵥ w
  have hzero := hvanish (splitVector w 0) (hw 0)
  have hv := hvanish (splitVector w v) (hw v)
  rw [matrixQuadratic_fromBlocks] at hzero hv
  simp only [star_zero, dotProduct_zero, zero_dotProduct, add_zero] at hzero
  change
    star w ⬝ᵥ (P *ᵥ w) +
      star v ⬝ᵥ v + star v ⬝ᵥ v = 0 at hv
  have hnorm : star v ⬝ᵥ v = 0 := by
    linear_combination (hv - hzero) / 2
  have : v = 0 := dotProduct_star_self_eq_zero.mp hnorm
  exact this

omit [DecidableEq κ] in
lemma offDiagonalBlock_eq_zero
    (P : Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix κ (Fin 2) ℂ)
    (hvanish : ∀ φ ∈ separatingNullCone (κ := κ),
      matrixQuadratic φ (Matrix.fromBlocks P Bᴴ B 0) = 0) :
    B = 0 := by
  have hOne : B *ᵥ nullDirectionOne = 0 :=
    blockAction_eq_zero_of_vanishing P B nullDirectionOne
      splitVector_mem_separatingNullCone_one hvanish
  have hI : B *ᵥ nullDirectionI = 0 :=
    blockAction_eq_zero_of_vanishing P B nullDirectionI
      splitVector_mem_separatingNullCone_I hvanish
  ext a j
  have eOne := congrFun hOne a
  have eI := congrFun hI a
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at eOne eI
  norm_num [nullDirectionOne] at eOne
  norm_num [nullDirectionI] at eI
  have hfactor : B a 1 * (Complex.I - 1) = 0 := by
    linear_combination eI - eOne
  have hne : (Complex.I - 1 : ℂ) ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    norm_num at hi
  have hOneEntry : B a 1 = 0 :=
    (mul_eq_zero.mp hfactor).resolve_right hne
  have hZeroEntry : B a 0 = 0 := by
    linear_combination eOne - hOneEntry
  fin_cases j
  · exact hZeroEntry
  · exact hOneEntry

omit [DecidableEq κ] in
lemma diagonalBlock_eq_real_smul_tangentBase
    (P : Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix κ (Fin 2) ℂ)
    (hP : P.IsHermitian)
    (hvanish : ∀ φ ∈ separatingNullCone (κ := κ),
      matrixQuadratic φ (Matrix.fromBlocks P Bᴴ B 0) = 0) :
    ∃ a : ℝ, P = a • tangentBase := by
  have qOne := hvanish (splitVector nullDirectionOne 0)
    (splitVector_mem_separatingNullCone_one 0)
  have qI := hvanish (splitVector nullDirectionI 0)
    (splitVector_mem_separatingNullCone_I 0)
  have qNegOne := hvanish (splitVector nullDirectionNegOne 0)
    (splitVector_mem_separatingNullCone_negOne 0)
  have qNegI := hvanish (splitVector nullDirectionNegI 0)
    (splitVector_mem_separatingNullCone_negI 0)
  rw [matrixQuadratic_fromBlocks] at qOne qI qNegOne qNegI
  simp only [star_zero, dotProduct_zero, zero_dotProduct, add_zero] at qOne
  simp only [star_zero, dotProduct_zero, zero_dotProduct, add_zero] at qI
  simp only [star_zero, dotProduct_zero, zero_dotProduct, add_zero] at qNegOne
  simp only [star_zero, dotProduct_zero, zero_dotProduct, add_zero] at qNegI
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two] at qOne
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two] at qI
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two] at qNegOne
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two] at qNegI
  norm_num [nullDirectionOne] at qOne
  norm_num [nullDirectionI] at qI
  norm_num [nullDirectionNegOne] at qNegOne
  norm_num [nullDirectionNegI] at qNegI
  have hoffsum : P 0 1 + P 1 0 = 0 := by
    linear_combination (qOne - qNegOne) / 2
  have hfactor :
      (2 * Complex.I) * (P 0 1 - P 1 0) = 0 := by
    linear_combination qI - qNegI
  have hcoeff : (2 * Complex.I : ℂ) ≠ 0 := by
    norm_num [Complex.ext_iff]
  have hoffdiff : P 0 1 - P 1 0 = 0 :=
    (mul_eq_zero.mp hfactor).resolve_left hcoeff
  have hp01 : P 0 1 = 0 := by
    linear_combination (hoffsum + hoffdiff) / 2
  have hp10 : P 1 0 = 0 := by
    linear_combination (hoffsum - hoffdiff) / 2
  have hdiag : P 0 0 + P 1 1 = 0 := by
    linear_combination qOne - hp01 - hp10
  have hp00im : (P 0 0).im = 0 := by
    have h := hP.apply 0 0
    have hi := congrArg Complex.im h
    have hi' : -(P 0 0).im = (P 0 0).im := by
      simpa using hi
    linarith
  let a : ℝ := (P 0 0).re
  have hp00 : P 0 0 = (a : ℂ) := by
    apply Complex.ext
    · rfl
    · simpa [a] using hp00im
  refine ⟨a, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j
  · simp [tangentBase, hp00]
  · simp [tangentBase, hp01]
  · simp [tangentBase, hp10]
  · have hp11 : P 1 1 = -(a : ℂ) := by
      linear_combination hdiag - hp00
    simp [tangentBase, hp11, Complex.real_smul]

omit [DecidableEq κ] in
lemma separatingNullCone_subset_puncturedZeroCone :
    separatingNullCone (κ := κ) ⊆ puncturedZeroCone := by
  intro φ hφ
  rw [mem_puncturedZeroCone_iff]
  refine ⟨hφ.1, ?_⟩
  intro hzero
  subst φ
  exact hφ.2 rfl

/-- Lemma 4.1, first assertion: null-cone evaluations separate the tangent
space modulo the scaling direction `ℝ Q₀`. -/
theorem null_cone_separation
    {H : Matrix (AmbientIndex κ) (AmbientIndex κ) ℂ}
    (hTangent : RankTwoTangentAtQ₀ H)
    (hvanish : ∀ φ ∈ separatingNullCone (κ := κ),
      matrixQuadratic φ H = 0) :
    ∃ a : ℝ, H = a • tangentQ₀ := by
  obtain ⟨P, B, hP, hblock⟩ :=
    (tangent_space_at_Q₀ H).mp hTangent
  subst H
  have hB : B = 0 :=
    offDiagonalBlock_eq_zero P B hvanish
  obtain ⟨a, hPa⟩ :=
    diagonalBlock_eq_real_smul_tangentBase P B hP hvanish
  refine ⟨a, ?_⟩
  rw [hB, hPa]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [tangentQ₀, Matrix.smul_apply, Complex.real_smul]

/-- The same conclusion using the literal punctured cone `S \ {0}` defined
in the notation section.  This follows because the Section 4 cone is a
subset of it. -/
theorem punctured_null_cone_separation
    {H : Matrix (AmbientIndex κ) (AmbientIndex κ) ℂ}
    (hTangent : RankTwoTangentAtQ₀ H)
    (hvanish : ∀ φ ∈ puncturedZeroCone (κ := κ),
      matrixQuadratic φ H = 0) :
    ∃ a : ℝ, H = a • tangentQ₀ := by
  apply null_cone_separation hTangent
  intro φ hφ
  exact hvanish φ (separatingNullCone_subset_puncturedZeroCone hφ)

/-- Lemma 4.1, second assertion: after imposing the transverse slice
condition, the scaling ambiguity disappears. -/
theorem null_cone_separation_on_sigma
    {H : Matrix (AmbientIndex κ) (AmbientIndex κ) ℂ}
    (hSigmaTangent : SigmaTangentAtQ₀ H)
    (hvanish : ∀ φ ∈ separatingNullCone (κ := κ),
      matrixQuadratic φ H = 0) :
    H = 0 := by
  obtain ⟨hmem, hs⟩ :=
    sigmaCurveTangent_implies_mem_sigmaTangentSpace hSigmaTangent
  have hTangent : RankTwoTangentAtQ₀ H :=
    (tangent_space_at_Q₀ H).mpr
      ((mem_tangentBlockSubmodule_iff H).mp hmem)
  obtain ⟨a, ha⟩ := null_cone_separation hTangent hvanish
  have htrace :
      Matrix.trace (H * tangentQ₀) = 0 :=
    (mem_sigmaTangentSpace_iff_trace ⟨H, hmem⟩).mp hs
  rw [ha, trace_mul_tangentQ₀] at htrace
  norm_num [tangentQ₀, tangentBase, Matrix.smul_apply,
    Complex.real_smul, supportZero, supportOne] at htrace
  have ha0 : a = 0 := by
    exact_mod_cast htrace
  rw [ha, ha0, zero_smul]

/-- Version of the second assertion for the literal punctured cone. -/
theorem punctured_null_cone_separation_on_sigma
    {H : Matrix (AmbientIndex κ) (AmbientIndex κ) ℂ}
    (hSigmaTangent : SigmaTangentAtQ₀ H)
    (hvanish : ∀ φ ∈ puncturedZeroCone (κ := κ),
      matrixQuadratic φ H = 0) :
    H = 0 := by
  apply null_cone_separation_on_sigma hSigmaTangent
  intro φ hφ
  exact hvanish φ (separatingNullCone_subset_puncturedZeroCone hφ)

end NullConeSeparation

end PhaseRetrieval
