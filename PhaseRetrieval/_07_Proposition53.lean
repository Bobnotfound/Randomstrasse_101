import PhaseRetrieval._06_Lemma52
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Proposition 5.3: a witness frame

We intersect the two open dense loci constructed in Lemmas 5.1 and 5.2.
At a tuple in their intersection, the null-cone evaluation map on
`V = T_{Q₀} Σ` is a real-linear isomorphism and the associated sensing
matrix has full column rank.  Every row vector annihilates `Q₀`, giving
the required non-injectivity witness.
-/

set_option maxHeartbeats 800000

open Matrix
open scoped ComplexOrder Topology

namespace PhaseRetrieval

noncomputable section

section WitnessFrame

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The evaluation map in Proposition 5.3,
`H ↦ (φᵢᴴ H φᵢ)ᵢ`, regarded as a real-linear map. -/
noncomputable def proposition53EvaluationMap
    (Φ : SliceBasisIndex (κ := κ) →
      SeparatingNullVector (κ := κ)) :
    SliceTangentV (κ := κ) →ₗ[ℝ]
      (SliceBasisIndex (κ := κ) → ℝ) :=
  LinearMap.pi (fun i ↦ nullConeEvaluation (Φ i).1)

@[simp] theorem proposition53EvaluationMap_apply
    (Φ : SliceBasisIndex (κ := κ) →
      SeparatingNullVector (κ := κ))
    (H : SliceTangentV (κ := κ))
    (i : SliceBasisIndex (κ := κ)) :
    proposition53EvaluationMap Φ H i =
      (matrixQuadratic (Φ i).1 H.1.1).re :=
  rfl

/-- In coordinates of `sliceTangentRealBasis`, the evaluation map is
exactly multiplication by `lemma51EvaluationMatrix`. -/
theorem proposition53EvaluationMap_eq_mulVec
    (Φ : SliceBasisIndex (κ := κ) →
      SeparatingNullVector (κ := κ))
    (H : SliceTangentV (κ := κ)) :
    proposition53EvaluationMap Φ H =
      lemma51EvaluationMatrix Φ *ᵥ
        (sliceTangentRealBasis (κ := κ)).equivFun H := by
  classical
  funext i
  change nullConeEvaluation (Φ i).1 H =
    ∑ j, lemma51EvaluationMatrix Φ i j *
      (sliceTangentRealBasis (κ := κ)).equivFun H j
  calc
    nullConeEvaluation (Φ i).1 H =
        nullConeEvaluation (Φ i).1
          (∑ j, (sliceTangentRealBasis (κ := κ)).equivFun H j •
            sliceTangentRealBasis (κ := κ) j) := by
      rw [(sliceTangentRealBasis (κ := κ)).sum_equivFun H]
    _ = ∑ j, lemma51EvaluationMatrix Φ i j *
          (sliceTangentRealBasis (κ := κ)).equivFun H j := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [map_smul]
      simp only [lemma51EvaluationMatrix, smul_eq_mul]
      ring

/-- A nonzero evaluation determinant makes the evaluation map an
isomorphism, with precisely the pointwise formula from the paper. -/
noncomputable def proposition53EvaluationEquiv
    (Φ : SliceBasisIndex (κ := κ) →
      SeparatingNullVector (κ := κ))
    (hΔ : lemma51Delta Φ ≠ 0) :
    SliceTangentV (κ := κ) ≃ₗ[ℝ]
      (SliceBasisIndex (κ := κ) → ℝ) := by
  classical
  let A := lemma51EvaluationMatrix Φ
  have hunitDet : IsUnit A.det :=
    isUnit_iff_ne_zero.mpr hΔ
  have hunitA : IsUnit A :=
    (Matrix.isUnit_iff_isUnit_det _).mpr hunitDet
  have hinjA : Function.Injective A.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr hunitA
  let eA :
      (SliceBasisIndex (κ := κ) → ℝ) ≃ₗ[ℝ]
        (SliceBasisIndex (κ := κ) → ℝ) :=
    LinearEquiv.ofInjectiveEndo A.mulVecLin hinjA
  exact (sliceTangentRealBasis (κ := κ)).equivFun.trans eA

@[simp] theorem proposition53EvaluationEquiv_apply
    (Φ : SliceBasisIndex (κ := κ) →
      SeparatingNullVector (κ := κ))
    (hΔ : lemma51Delta Φ ≠ 0)
    (H : SliceTangentV (κ := κ))
    (i : SliceBasisIndex (κ := κ)) :
    proposition53EvaluationEquiv Φ hΔ H i =
      (matrixQuadratic (Φ i).1 H.1.1).re := by
  classical
  change
    (lemma51EvaluationMatrix Φ *ᵥ
      (sliceTangentRealBasis (κ := κ)).equivFun H) i =
        (matrixQuadratic (Φ i).1 H.1.1).re
  rw [← proposition53EvaluationMap_eq_mulVec Φ H]
  rfl

/-- The precise `Q₀` kernel-witness assertion used when Proposition 5.3
invokes Lemma 2.1. -/
def Proposition53Q₀Witness
    (Φ : SliceBasisIndex (κ := κ) →
      SeparatingNullVector (κ := κ)) : Prop :=
  (tangentQ₀ (κ := κ)).IsHermitian ∧
  (tangentQ₀ (κ := κ)).rank = 2 ∧
  tangentQ₀ (κ := κ) ≠ 0 ∧
  ∀ i, matrixQuadratic (Φ i).1 (tangentQ₀ (κ := κ)) = 0

omit [DecidableEq κ] in
lemma matrixQuadratic_tangentQ₀_eq_nullConeQuadratic
    (φ : AmbientIndex κ → ℂ) :
    matrixQuadratic φ (tangentQ₀ (κ := κ)) =
      nullConeQuadratic φ := by
  classical
  rw [nullConeQuadratic_eq]
  simp [matrixQuadratic, tangentQ₀, tangentBase, dotProduct,
    Matrix.mulVec, Fintype.sum_sum_type, supportZero, supportOne]
  ring

theorem proposition53Q₀Witness
    (Φ : SliceBasisIndex (κ := κ) →
      SeparatingNullVector (κ := κ)) :
    Proposition53Q₀Witness Φ := by
  classical
  have hstratum :=
    tangentQ₀_mem_rankTwoHermitianStratum (κ := κ)
  refine ⟨hstratum.1, hstratum.2, ?_, ?_⟩
  · intro hzero
    have hentry := congrFun (congrFun hzero
      (Sum.inl supportZero)) (Sum.inl supportZero)
    norm_num [tangentQ₀, tangentBase, supportZero] at hentry
  · intro i
    have hi : (Φ i).1 ∈ zeroCone (κ := κ) :=
      (Φ i).2.1
    rw [mem_zeroCone_iff] at hi
    rw [matrixQuadratic_tangentQ₀_eq_nullConeQuadratic]
    exact hi

/-- Proposition 5.3 (witness frame). -/
theorem proposition53_witness_frame :
    ∃ Φ : SliceBasisIndex (κ := κ) →
        SeparatingNullVector (κ := κ),
      (∃ e :
          SliceTangentV (κ := κ) ≃ₗ[ℝ]
            (SliceBasisIndex (κ := κ) → ℝ),
        ∀ H i, e H i =
          (matrixQuadratic (Φ i).1 H.1.1).re) ∧
      Lemma52FullColumnRank Φ ∧
      Proposition53Q₀Witness Φ := by
  classical
  let U :=
    {Φ : SliceBasisIndex (κ := κ) →
        SeparatingNullVector (κ := κ) |
      lemma51Delta Φ ≠ 0}
  have hUne : U.Nonempty := by
    exact ⟨lemma51NullTuple (κ := κ), lemma51_delta_ne_zero⟩
  have hinter :
      (U ∩
        {Φ : SliceBasisIndex (κ := κ) →
            SeparatingNullVector (κ := κ) |
          Lemma52FullColumnRank Φ}).Nonempty := by
    have hdense := dense_lemma52FullColumnRank (κ := κ)
    rw [dense_iff_inter_open] at hdense
    exact hdense U
      isOpen_lemma51Delta_ne_zero hUne
  obtain ⟨Φ, hΔ, hfull⟩ := hinter
  refine ⟨Φ, ?_, hfull, proposition53Q₀Witness Φ⟩
  exact ⟨proposition53EvaluationEquiv Φ hΔ,
    proposition53EvaluationEquiv_apply Φ hΔ⟩

end WitnessFrame

end

end PhaseRetrieval
