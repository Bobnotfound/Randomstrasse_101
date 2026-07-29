import PhaseRetrieval._04_Lemma41
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Linear

/-!
# Lemma 5.1: a nonzero null-cone evaluation determinant
-/

set_option maxHeartbeats 100000

open Matrix
open scoped Topology

namespace PhaseRetrieval

noncomputable section

section EvaluationBasis

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The real vector space `V = T_{Q₀} Σ`.  This is kept opaque so that
typeclass search does not repeatedly unfold the full kernel construction. -/
noncomputable def SliceTangentV :
    Submodule ℝ (tangentBlockSubmodule (κ := κ)) :=
  sigmaTangentSpace (κ := κ)

/-- The finite index set of a canonical real basis of `V`. -/
abbrev SliceBasisIndex :=
  Module.Basis.ofVectorSpaceIndex ℝ (SliceTangentV (κ := κ))

/-- A fixed real basis `(H₁, ..., H_N)` of `V`. -/
noncomputable def sliceTangentRealBasis :
    Module.Basis (SliceBasisIndex (κ := κ)) ℝ (SliceTangentV (κ := κ)) :=
  Module.Basis.ofVectorSpace ℝ (SliceTangentV (κ := κ))

theorem sliceBasisIndex_card :
    Fintype.card (SliceBasisIndex (κ := κ)) =
      3 + 4 * Fintype.card κ := by
  rw [← Module.finrank_eq_card_basis sliceTangentRealBasis,
    SliceTangentV, finrank_sigmaTangentSpace]

/-- The real evaluation functional `H ↦ Re(φᴴHφ)` on `V`. -/
noncomputable def nullConeEvaluation
    (φ : AmbientIndex κ → ℂ) :
    SliceTangentV (κ := κ) →ₗ[ℝ] ℝ where
  toFun H := (matrixQuadratic φ H.1.1).re
  map_add' H K := by
    simp [matrixQuadratic, Matrix.add_mulVec]
  map_smul' r H := by
    simp [matrixQuadratic, Matrix.smul_mulVec, dotProduct_smul,
      Complex.real_smul]

@[simp] lemma nullConeEvaluation_apply
    (φ : AmbientIndex κ → ℂ) (H : SliceTangentV (κ := κ)) :
    nullConeEvaluation φ H = (matrixQuadratic φ H.1.1).re :=
  rfl

/-- Null-cone vectors in the open subset used by Lemma 4.1. -/
abbrev SeparatingNullVector :=
  {φ : AmbientIndex κ → ℂ // φ ∈ separatingNullCone}

noncomputable def nullConeEvaluationFamily
    (φ : SeparatingNullVector (κ := κ)) :
    Module.Dual ℝ (SliceTangentV (κ := κ)) :=
  nullConeEvaluation φ.1

lemma matrixQuadratic_eq_zero_of_evaluation_eq_zero
    (H : SliceTangentV (κ := κ)) (φ : AmbientIndex κ → ℂ)
    (h : nullConeEvaluation φ H = 0) :
    matrixQuadratic φ H.1.1 = 0 := by
  apply Complex.ext
  · simpa [nullConeEvaluation] using h
  · simpa [matrixQuadratic] using
      (tangentBlock_isHermitian H.1).im_star_dotProduct_mulVec_self φ

theorem iInf_ker_nullConeEvaluationFamily :
    (⨅ φ : SeparatingNullVector (κ := κ),
      LinearMap.ker (nullConeEvaluationFamily φ)) = ⊥ := by
  rw [eq_bot_iff]
  intro H hH
  have hvanish :
      ∀ φ ∈ separatingNullCone (κ := κ),
        matrixQuadratic φ H.1.1 = 0 := by
    intro φ hφ
    let φ' : SeparatingNullVector (κ := κ) := ⟨φ, hφ⟩
    have hmem :
        H ∈ LinearMap.ker (nullConeEvaluationFamily φ') :=
      (Submodule.mem_iInf
        (fun ψ : SeparatingNullVector (κ := κ) ↦
          LinearMap.ker (nullConeEvaluationFamily ψ))).mp hH φ'
    exact matrixQuadratic_eq_zero_of_evaluation_eq_zero H φ
      (LinearMap.mem_ker.mp hmem)
  have hcurve : SigmaTangentAtQ₀ H.1.1 :=
    mem_sigmaTangentSpace_implies_sigmaCurveTangent
      ⟨H.1.2, by simpa [SliceTangentV] using H.2⟩
  have hzero : H.1.1 = 0 :=
    null_cone_separation_on_sigma hcurve hvanish
  apply Subtype.ext
  apply Subtype.ext
  exact hzero

set_option maxHeartbeats 500000 in
theorem span_range_nullConeEvaluationFamily :
    Submodule.span ℝ
        (Set.range (nullConeEvaluationFamily (κ := κ))) = ⊤ := by
  let W : Submodule ℝ (Module.Dual ℝ (SliceTangentV (κ := κ))) :=
    Submodule.span ℝ
      (Set.range (nullConeEvaluationFamily (κ := κ)))
  have hco : W.dualCoannihilator = ⊥ := by
    rw [eq_bot_iff]
    intro H hH
    have hk :
        H ∈ ⨅ φ : SeparatingNullVector (κ := κ),
          LinearMap.ker (nullConeEvaluationFamily φ) := by
      apply (Submodule.mem_iInf
        (fun φ : SeparatingNullVector (κ := κ) ↦
          LinearMap.ker (nullConeEvaluationFamily φ))).mpr
      intro φ
      rw [LinearMap.mem_ker]
      exact (Submodule.mem_dualCoannihilator H).mp hH
        (nullConeEvaluationFamily φ)
        (Submodule.subset_span (Set.mem_range_self φ))
    rw [iInf_ker_nullConeEvaluationFamily] at hk
    exact hk
  change W = ⊤
  apply Submodule.eq_top_of_finrank_eq
  have hdim :=
    Subspace.finrank_add_finrank_dualCoannihilator_eq
      (K := ℝ) (V := SliceTangentV (κ := κ)) W
  rw [hco, finrank_bot, add_zero] at hdim
  exact hdim.trans
    (Subspace.dual_finrank_eq
      (K := ℝ) (V := SliceTangentV (κ := κ))).symm

/-- The set of all null-cone evaluation functionals in `V*`. -/
abbrev NullConeEvaluationSet :=
  Set.range (nullConeEvaluationFamily (κ := κ))

/-- An index set for a basis of `V*` extracted from the null-cone
evaluations. -/
abbrev SelectedEvaluationIndex :=
  (linearIndepOn_empty ℝ id).extend
    (Set.empty_subset (NullConeEvaluationSet (κ := κ)))

/-- A basis of `V*` all of whose elements are null-cone evaluations. -/
noncomputable def selectedEvaluationBasis :
    Module.Basis (SelectedEvaluationIndex (κ := κ)) ℝ
      (Module.Dual ℝ (SliceTangentV (κ := κ))) :=
  Module.Basis.ofSpan (by
    rw [span_range_nullConeEvaluationFamily])

lemma selectedEvaluationBasis_mem_range
    (j : SelectedEvaluationIndex (κ := κ)) :
    selectedEvaluationBasis (κ := κ) j ∈
      Set.range (nullConeEvaluationFamily (κ := κ)) := by
  apply Module.Basis.ofSpan_subset
    (show ⊤ ≤ Submodule.span ℝ
      (Set.range (nullConeEvaluationFamily (κ := κ))) by
        rw [span_range_nullConeEvaluationFamily])
  exact Set.mem_range_self j

/-- A null-cone vector realizing each member of the extracted dual basis. -/
noncomputable def selectedNullVectorAt
    (j : SelectedEvaluationIndex (κ := κ)) :
    SeparatingNullVector (κ := κ) :=
  Classical.choose (selectedEvaluationBasis_mem_range j)

lemma evaluation_selectedNullVectorAt
    (j : SelectedEvaluationIndex (κ := κ)) :
    nullConeEvaluationFamily (selectedNullVectorAt j) =
      selectedEvaluationBasis (κ := κ) j :=
  Classical.choose_spec (selectedEvaluationBasis_mem_range j)

noncomputable local instance selectedEvaluationIndexFintype :
    Fintype (SelectedEvaluationIndex (κ := κ)) :=
  FiniteDimensional.fintypeBasisIndex
    (selectedEvaluationBasis (κ := κ))

/-- The extracted dual-basis index set has the same cardinality as the fixed
basis index set of `V`. -/
noncomputable def sliceToSelectedIndexEquiv :
    SliceBasisIndex (κ := κ) ≃ SelectedEvaluationIndex (κ := κ) :=
  by
  set_option maxHeartbeats 300000 in
   exact Fintype.equivOfCardEq (by
    calc
      Fintype.card (SliceBasisIndex (κ := κ)) =
          Module.finrank ℝ (SliceTangentV (κ := κ)) :=
        (Module.finrank_eq_card_basis
          (sliceTangentRealBasis (κ := κ))).symm
      _ = Module.finrank ℝ
          (Module.Dual ℝ (SliceTangentV (κ := κ))) :=
        (Subspace.dual_finrank_eq
          (K := ℝ) (V := SliceTangentV (κ := κ))).symm
      _ = Fintype.card (SelectedEvaluationIndex (κ := κ)) :=
        Module.finrank_eq_card_basis
          (selectedEvaluationBasis (κ := κ)))

/-- The `N` null-cone vectors selected for Lemma 5.1. -/
noncomputable def lemma51NullTuple
    (i : SliceBasisIndex (κ := κ)) :
    SeparatingNullVector (κ := κ) :=
  selectedNullVectorAt (sliceToSelectedIndexEquiv (κ := κ) i)

lemma evaluation_lemma51NullTuple
    (i : SliceBasisIndex (κ := κ)) :
    nullConeEvaluation (lemma51NullTuple (κ := κ) i).1 =
      selectedEvaluationBasis (κ := κ)
        (sliceToSelectedIndexEquiv (κ := κ) i) := by
  exact evaluation_selectedNullVectorAt
    (sliceToSelectedIndexEquiv (κ := κ) i)

/-- The evaluation matrix `[φᵢᴴ Hⱼ φᵢ]`. -/
noncomputable def lemma51EvaluationMatrix
    (Φ : SliceBasisIndex (κ := κ) →
      SeparatingNullVector (κ := κ)) :
    Matrix (SliceBasisIndex (κ := κ))
      (SliceBasisIndex (κ := κ)) ℝ :=
  fun i j ↦ nullConeEvaluation (Φ i).1
    (sliceTangentRealBasis (κ := κ) j)

/-- The determinant function `Δ` in Lemma 5.1. -/
noncomputable def lemma51Delta
    (Φ : SliceBasisIndex (κ := κ) →
      SeparatingNullVector (κ := κ)) : ℝ :=
  (lemma51EvaluationMatrix Φ).det

lemma linearIndependent_selected_nullCone_evaluations :
    LinearIndependent ℝ
      (fun i : SliceBasisIndex (κ := κ) ↦
        nullConeEvaluation (lemma51NullTuple (κ := κ) i).1) := by
  have h :=
    (selectedEvaluationBasis (κ := κ)).linearIndependent.comp
      (sliceToSelectedIndexEquiv (κ := κ))
      (sliceToSelectedIndexEquiv (κ := κ)).injective
  have hfamily :
      (fun i : SliceBasisIndex (κ := κ) ↦
        nullConeEvaluation (lemma51NullTuple (κ := κ) i).1) =
      (fun i : SliceBasisIndex (κ := κ) ↦
        selectedEvaluationBasis (κ := κ)
          (sliceToSelectedIndexEquiv (κ := κ) i)) := by
    funext i
    exact evaluation_lemma51NullTuple i
  rw [hfamily]
  exact h

lemma linearIndependent_rows_lemma51EvaluationMatrix :
    LinearIndependent ℝ
      (lemma51EvaluationMatrix (lemma51NullTuple (κ := κ))).row := by
  let coord :
      Module.Dual ℝ (SliceTangentV (κ := κ)) →ₗ[ℝ]
        (SliceBasisIndex (κ := κ) → ℝ) :=
    (sliceTangentRealBasis (κ := κ)).dualBasis.equivFun.toLinearMap
  have hcoord : LinearMap.ker coord = ⊥ :=
    LinearMap.ker_eq_bot.mpr
      (sliceTangentRealBasis (κ := κ)).dualBasis.equivFun.injective
  have hLI :=
    (linearIndependent_selected_nullCone_evaluations (κ := κ)).map'
      coord hcoord
  have hfamily :
      (coord ∘ fun i : SliceBasisIndex (κ := κ) ↦
        nullConeEvaluation (lemma51NullTuple (κ := κ) i).1) =
      (lemma51EvaluationMatrix
        (lemma51NullTuple (κ := κ))).row := by
    funext i j
    simp [coord, lemma51EvaluationMatrix,
      Module.Basis.dualBasis_equivFun]
  rw [← hfamily]
  exact hLI

/-- The algebraic conclusion of Lemma 5.1: `Δ` is not identically zero. -/
theorem lemma51_delta_ne_zero :
    lemma51Delta (lemma51NullTuple (κ := κ)) ≠ 0 := by
  have hunit :
      IsUnit
        (lemma51EvaluationMatrix
          (lemma51NullTuple (κ := κ))) :=
    Matrix.linearIndependent_rows_iff_isUnit.mp
      linearIndependent_rows_lemma51EvaluationMatrix
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero

theorem lemma51_delta_not_identically_zero :
    ∃ Φ : SliceBasisIndex (κ := κ) →
        SeparatingNullVector (κ := κ),
      lemma51Delta Φ ≠ 0 :=
  ⟨lemma51NullTuple (κ := κ), lemma51_delta_ne_zero⟩

theorem continuous_lemma51Delta :
    Continuous
      (lemma51Delta (κ := κ) :
        (SliceBasisIndex (κ := κ) →
          SeparatingNullVector (κ := κ)) → ℝ) := by
  classical
  unfold lemma51Delta lemma51EvaluationMatrix
  simp only [nullConeEvaluation_apply]
  unfold matrixQuadratic
  fun_prop

theorem isOpen_lemma51Delta_ne_zero :
    IsOpen {Φ : SliceBasisIndex (κ := κ) →
        SeparatingNullVector (κ := κ) |
      lemma51Delta Φ ≠ 0} := by
  exact (isOpen_ne (x := (0 : ℝ))).preimage continuous_lemma51Delta

/-!
## Density of the nonvanishing locus

Continuity and one nonzero value only prove that the nonvanishing locus is
nonempty and open.  For density we use the real-analytic identity theorem.
The path below joins any two points of `Sᵒ`: its first two coordinates are
interpolated multiplicatively through the complex exponential, while its
remaining coordinates are interpolated linearly.
-/

noncomputable def complexLogPath (a b : ℂ) (t : ℝ) : ℂ :=
  a * Complex.exp ((t : ℂ) * Complex.log (b / a))

lemma complexLogPath_zero (a b : ℂ) :
    complexLogPath a b 0 = a := by
  simp [complexLogPath]

lemma complexLogPath_one (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
    complexLogPath a b 1 = b := by
  rw [complexLogPath, Complex.ofReal_one, one_mul,
    Complex.exp_log (div_ne_zero hb ha)]
  exact mul_div_cancel₀ b ha

lemma complexLogPath_ne_zero (a b : ℂ) (ha : a ≠ 0) (t : ℝ) :
    complexLogPath a b t ≠ 0 := by
  exact mul_ne_zero ha (Complex.exp_ne_zero _)

lemma analyticAt_complexLogPath (a b : ℂ) (t : ℝ) :
    AnalyticAt ℝ (fun s : ℝ ↦ complexLogPath a b s) t := by
  unfold complexLogPath
  apply AnalyticAt.mul analyticAt_const
  apply analyticAt_cexp.restrictScalars.comp
  exact (Complex.ofRealCLM.analyticAt _).mul analyticAt_const

lemma analyticAt_affineComplexPath (a b : ℂ) (t : ℝ) :
    AnalyticAt ℝ
      (fun s : ℝ ↦ (1 - s) * a + s * b) t := by
  have hs :
      AnalyticAt ℝ (fun s : ℝ ↦ (s : ℂ)) t :=
    Complex.ofRealCLM.analyticAt t
  exact ((analyticAt_const.sub hs).mul analyticAt_const).add
    (hs.mul analyticAt_const)

lemma norm_eq_of_star_mul_self_eq
    {a b : ℂ} (h : star a * a = star b * b) :
    ‖a‖ = ‖b‖ := by
  have hs : ‖a‖ * ‖a‖ = ‖b‖ * ‖b‖ := by
    simpa only [norm_mul, norm_star] using congrArg norm h
  nlinarith [norm_nonneg a, norm_nonneg b]

lemma complexLogPath_norm_eq
    {a₀ a₁ b₀ b₁ : ℂ}
    (h₀ : ‖a₀‖ = ‖b₀‖) (h₁ : ‖a₁‖ = ‖b₁‖)
    (ha₀ : a₀ ≠ 0) (hb₀ : b₀ ≠ 0) (t : ℝ) :
    ‖complexLogPath a₀ a₁ t‖ =
      ‖complexLogPath b₀ b₁ t‖ := by
  have hratio : ‖a₁ / a₀‖ = ‖b₁ / b₀‖ := by
    simp only [norm_div]
    rw [h₀, h₁]
  simp only [complexLogPath, norm_mul, Complex.norm_exp,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.log_re]
  rw [h₀, hratio]

omit [DecidableEq κ] in
lemma second_support_ne_zero
    (φ : SeparatingNullVector (κ := κ)) :
    φ.1 (Sum.inl supportOne) ≠ 0 := by
  have hφzero := φ.2.1
  have hφeq :
      star (φ.1 (Sum.inl supportZero)) *
          φ.1 (Sum.inl supportZero) =
        star (φ.1 (Sum.inl supportOne)) *
          φ.1 (Sum.inl supportOne) := by
    rw [mem_zeroCone_iff, nullConeQuadratic_eq, sub_eq_zero] at hφzero
    exact hφzero
  intro h
  have hn := norm_eq_of_star_mul_self_eq hφeq
  rw [h, norm_zero] at hn
  exact φ.2.2 (norm_eq_zero.mp hn)

noncomputable def separatingNullPathRaw
    (φ ψ : SeparatingNullVector (κ := κ)) (t : ℝ) :
    AmbientIndex κ → ℂ :=
  splitVector
    ![complexLogPath
        (φ.1 (Sum.inl supportZero))
        (ψ.1 (Sum.inl supportZero)) t,
      complexLogPath
        (φ.1 (Sum.inl supportOne))
        (ψ.1 (Sum.inl supportOne)) t]
    (fun k ↦
      (1 - t) * φ.1 (Sum.inr k) + t * ψ.1 (Sum.inr k))

noncomputable def separatingNullPath
    (φ ψ : SeparatingNullVector (κ := κ)) (t : ℝ) :
    SeparatingNullVector (κ := κ) := by
  let a₀ := φ.1 (Sum.inl supportZero)
  let b₀ := φ.1 (Sum.inl supportOne)
  let a₁ := ψ.1 (Sum.inl supportZero)
  let b₁ := ψ.1 (Sum.inl supportOne)
  refine ⟨separatingNullPathRaw φ ψ t, ?_⟩
  have hφzero := φ.2.1
  have hψzero := ψ.2.1
  have hφeq : star a₀ * a₀ = star b₀ * b₀ := by
    rw [mem_zeroCone_iff, nullConeQuadratic_eq, sub_eq_zero] at hφzero
    exact hφzero
  have hψeq : star a₁ * a₁ = star b₁ * b₁ := by
    rw [mem_zeroCone_iff, nullConeQuadratic_eq, sub_eq_zero] at hψzero
    exact hψzero
  have ha₀ : a₀ ≠ 0 := φ.2.2
  have hb₀ : b₀ ≠ 0 := by
    intro hb
    have hn := norm_eq_of_star_mul_self_eq hφeq
    rw [hb, norm_zero] at hn
    exact ha₀ (norm_eq_zero.mp hn)
  have hnorm := complexLogPath_norm_eq
    (norm_eq_of_star_mul_self_eq hφeq)
    (norm_eq_of_star_mul_self_eq hψeq) ha₀ hb₀ t
  constructor
  · rw [mem_zeroCone_iff, nullConeQuadratic_eq]
    change
      star (complexLogPath a₀ a₁ t) * complexLogPath a₀ a₁ t -
          star (complexLogPath b₀ b₁ t) *
            complexLogPath b₀ b₁ t = 0
    rw [show
      star (complexLogPath a₀ a₁ t) * complexLogPath a₀ a₁ t =
          (‖complexLogPath a₀ a₁ t‖ ^ 2 : ℝ) by
        rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
          Complex.normSq_eq_norm_sq]]
    rw [show
      star (complexLogPath b₀ b₁ t) * complexLogPath b₀ b₁ t =
          (‖complexLogPath b₀ b₁ t‖ ^ 2 : ℝ) by
        rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
          Complex.normSq_eq_norm_sq]]
    rw [hnorm, sub_self]
  · change complexLogPath a₀ a₁ t ≠ 0
    exact complexLogPath_ne_zero a₀ a₁ ha₀ t

omit [DecidableEq κ] in
@[simp] lemma separatingNullPath_val
    (φ ψ : SeparatingNullVector (κ := κ)) (t : ℝ) :
    (separatingNullPath φ ψ t).1 =
      separatingNullPathRaw φ ψ t := by
  rfl

omit [DecidableEq κ] in
@[simp] lemma separatingNullPath_zero
    (φ ψ : SeparatingNullVector (κ := κ)) :
    separatingNullPath φ ψ 0 = φ := by
  apply Subtype.ext
  funext i
  rcases i with i | i
  · fin_cases i <;>
      simp [separatingNullPath, separatingNullPathRaw, complexLogPath_zero,
        splitVector, supportZero, supportOne]
  · simp [separatingNullPath, separatingNullPathRaw, splitVector]

omit [DecidableEq κ] in
@[simp] lemma separatingNullPath_one
    (φ ψ : SeparatingNullVector (κ := κ)) :
    separatingNullPath φ ψ 1 = ψ := by
  apply Subtype.ext
  funext i
  rcases i with i | i
  · fin_cases i
    · change complexLogPath
        (φ.1 (Sum.inl supportZero))
        (ψ.1 (Sum.inl supportZero)) 1 =
          ψ.1 (Sum.inl supportZero)
      exact complexLogPath_one _ _ φ.2.2 ψ.2.2
    · change complexLogPath
        (φ.1 (Sum.inl supportOne))
        (ψ.1 (Sum.inl supportOne)) 1 =
          ψ.1 (Sum.inl supportOne)
      exact complexLogPath_one _ _
        (second_support_ne_zero φ) (second_support_ne_zero ψ)
  · simp [separatingNullPath, separatingNullPathRaw, splitVector]

noncomputable def separatingNullTuplePath
    (Φ Ψ : SliceBasisIndex (κ := κ) →
      SeparatingNullVector (κ := κ)) (t : ℝ) :
    SliceBasisIndex (κ := κ) → SeparatingNullVector (κ := κ) :=
  fun i ↦ separatingNullPath (Φ i) (Ψ i) t

@[simp] lemma separatingNullTuplePath_zero
    (Φ Ψ : SliceBasisIndex (κ := κ) →
      SeparatingNullVector (κ := κ)) :
    separatingNullTuplePath Φ Ψ 0 = Φ := by
  funext i
  simp [separatingNullTuplePath]

@[simp] lemma separatingNullTuplePath_one
    (Φ Ψ : SliceBasisIndex (κ := κ) →
      SeparatingNullVector (κ := κ)) :
    separatingNullTuplePath Φ Ψ 1 = Ψ := by
  funext i
  simp [separatingNullTuplePath]

theorem continuous_separatingNullTuplePath
    (Φ Ψ : SliceBasisIndex (κ := κ) →
      SeparatingNullVector (κ := κ)) :
    Continuous (separatingNullTuplePath Φ Ψ) := by
  apply continuous_pi
  intro i
  apply Continuous.subtype_mk
  · apply continuous_pi
    intro j
    rcases j with j | j
    · fin_cases j <;>
        simp [separatingNullPathRaw,
          splitVector, supportZero, supportOne] <;>
        exact continuous_iff_continuousAt.mpr
          (fun t ↦ (analyticAt_complexLogPath _ _ t).continuousAt)
    · simp [separatingNullPathRaw, splitVector]
      exact continuous_iff_continuousAt.mpr
        (fun t ↦ (analyticAt_affineComplexPath _ _ t).continuousAt)

lemma analyticAt_lemma51EvaluationEntry_along_path
    (Φ Ψ : SliceBasisIndex (κ := κ) →
      SeparatingNullVector (κ := κ))
    (i j : SliceBasisIndex (κ := κ)) (t : ℝ) :
    AnalyticAt ℝ
      (fun s : ℝ ↦
        nullConeEvaluation
          (separatingNullPathRaw (Φ i) (Ψ i) s)
          (sliceTangentRealBasis (κ := κ) j))
      t := by
  simp only [nullConeEvaluation_apply]
  apply (Complex.reCLM.analyticAt _).comp
  unfold matrixQuadratic dotProduct Matrix.mulVec
  apply Finset.analyticAt_fun_sum
  intro x hx
  apply AnalyticAt.mul
  · apply (Complex.conjCLE.analyticAt _).comp
    rcases x with x | x
    · fin_cases x <;>
        simp [separatingNullPathRaw, splitVector,
          supportZero, supportOne] <;>
        apply analyticAt_complexLogPath
    · simp [separatingNullPathRaw, splitVector]
      exact analyticAt_affineComplexPath _ _ _
  · apply Finset.analyticAt_fun_sum
    intro y hy
    apply AnalyticAt.mul analyticAt_const
    rcases y with y | y
    · fin_cases y <;>
        simp [separatingNullPathRaw, splitVector,
          supportZero, supportOne] <;>
        apply analyticAt_complexLogPath
    · simp [separatingNullPathRaw, splitVector]
      exact analyticAt_affineComplexPath _ _ _

theorem analytic_lemma51Delta_along_path
    (Φ Ψ : SliceBasisIndex (κ := κ) →
      SeparatingNullVector (κ := κ)) :
    AnalyticOnNhd ℝ
      (fun t : ℝ ↦
        lemma51Delta (separatingNullTuplePath Φ Ψ t))
      Set.univ := by
  classical
  letI : Fintype (SliceBasisIndex (κ := κ)) := Fintype.ofFinite _
  letI : Fintype (Equiv.Perm (SliceBasisIndex (κ := κ))) :=
    Equiv.instFintype
  intro t ht
  rw [show
    (fun s : ℝ ↦ lemma51Delta (separatingNullTuplePath Φ Ψ s)) =
      fun s ↦ ∑ σ : Equiv.Perm (SliceBasisIndex (κ := κ)),
        Equiv.Perm.sign σ *
          ∏ i, nullConeEvaluation
            (separatingNullPathRaw (Φ (σ i)) (Ψ (σ i)) s)
            (sliceTangentRealBasis (κ := κ) i) by
      funext s
      unfold lemma51Delta lemma51EvaluationMatrix separatingNullTuplePath
      rw [Matrix.det_apply']
      simp only [separatingNullPath_val]]
  apply Finset.analyticAt_fun_sum
  intro σ hσ
  apply AnalyticAt.mul analyticAt_const
  apply Finset.analyticAt_fun_prod
  intro i hi
  exact analyticAt_lemma51EvaluationEntry_along_path Φ Ψ (σ i) i t

/-- The full conclusion of Lemma 5.1: the tuples on which `Δ` does not
vanish form a dense subset of `(Sᵒ)ᴺ`. -/
theorem dense_lemma51Delta_ne_zero :
    Dense {Φ : SliceBasisIndex (κ := κ) →
        SeparatingNullVector (κ := κ) |
      lemma51Delta Φ ≠ 0} := by
  rw [dense_iff_inter_open]
  intro U hU hUne
  obtain ⟨Φ, hΦU⟩ := hUne
  let Ψ := lemma51NullTuple (κ := κ)
  let γ := separatingNullTuplePath Φ Ψ
  let f : ℝ → ℝ := fun t ↦ lemma51Delta (γ t)
  have hγ : Continuous γ := by
    exact continuous_separatingNullTuplePath Φ Ψ
  have hf : AnalyticOnNhd ℝ f Set.univ := by
    exact analytic_lemma51Delta_along_path Φ Ψ
  have hf1 : f 1 ≠ 0 := by
    simpa [f, γ, Ψ] using (lemma51_delta_ne_zero (κ := κ))
  by_contra hbad
  have hzero_on_U :
      ∀ Θ ∈ U, lemma51Delta Θ = 0 := by
    intro Θ hΘU
    by_contra hne
    exact hbad ⟨Θ, hΘU, hne⟩
  have hγ0 : γ 0 = Φ := by simp [γ]
  have hU_nhds : U ∈ 𝓝 (γ 0) := by
    rw [hγ0]
    exact hU.mem_nhds hΦU
  have hevU : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ U :=
    hγ.continuousAt.eventually hU_nhds
  have hevzero : f =ᶠ[𝓝 (0 : ℝ)] 0 := by
    filter_upwards [hevU] with t ht
    exact hzero_on_U (γ t) ht
  have hall :=
    hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ (0 : ℝ)) hevzero
  exact hf1 (hall (Set.mem_univ (1 : ℝ)))

end EvaluationBasis

end

end PhaseRetrieval
