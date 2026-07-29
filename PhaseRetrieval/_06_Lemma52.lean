import PhaseRetrieval._05_Lemma51
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Instances.Matrix

/-!
# Lemma 5.2: full-column-rank null-cone tuples form an open dense set

For a tuple `Φ = (φᵢ)` in `(Sᵒ)ᴺ`, the sensing matrix has rows `φᵢᴴ`.
This file proves that the tuples for which this matrix has full column rank
form an open dense subset of `(Sᵒ)ᴺ`.
-/

set_option maxHeartbeats 800000

open Matrix
open scoped ComplexOrder Topology

namespace PhaseRetrieval

noncomputable section

section FullRankNullConeTuples

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The sensing matrix whose `i`th row is `φᵢᴴ`. -/
noncomputable def lemma52SensingMatrix
    (Φ : SliceBasisIndex (κ := κ) →
      SeparatingNullVector (κ := κ)) :
    Matrix (SliceBasisIndex (κ := κ)) (AmbientIndex κ) ℂ :=
  fun i a ↦ star ((Φ i).1 a)

/-- Full column rank, expressed as injectivity of the sensing matrix. -/
def Lemma52FullColumnRank
    (Φ : SliceBasisIndex (κ := κ) →
      SeparatingNullVector (κ := κ)) : Prop :=
  Function.Injective (lemma52SensingMatrix Φ).mulVec

/-- There are enough rows to select one for every ambient coordinate. -/
theorem ambientIndex_card_le_sliceBasisIndex_card :
    Fintype.card (AmbientIndex κ) ≤
      Fintype.card (SliceBasisIndex (κ := κ)) := by
  rw [Fintype.card_sum, Fintype.card_fin, sliceBasisIndex_card]
  omega

/-- A fixed choice of one row index for every ambient coordinate. -/
noncomputable def ambientToSliceIndex :
    AmbientIndex κ ↪ SliceBasisIndex (κ := κ) :=
  Classical.choice
    (Function.Embedding.nonempty_of_card_le
      ambientIndex_card_le_sliceBasisIndex_card)

/-- The explicit spanning vectors used in the paper:
`(1,1,0)`, `(1,i,0)`, and `(1,1,eₖ)`. -/
noncomputable def lemma52SpanningNullVector
    (a : AmbientIndex κ) :
    SeparatingNullVector (κ := κ) :=
  if _ : a = Sum.inl supportOne then
    ⟨splitVector nullDirectionI 0,
      splitVector_mem_separatingNullCone_I 0⟩
  else
    match a with
    | Sum.inl _ =>
        ⟨splitVector nullDirectionOne 0,
          splitVector_mem_separatingNullCone_one 0⟩
    | Sum.inr k =>
        ⟨splitVector nullDirectionOne (Pi.single k 1),
          splitVector_mem_separatingNullCone_one (Pi.single k 1)⟩

/-- An `N`-tuple containing all of the explicit spanning vectors. -/
noncomputable def lemma52SpanningTuple :
    SliceBasisIndex (κ := κ) →
      SeparatingNullVector (κ := κ) :=
  Function.extend (ambientToSliceIndex (κ := κ))
    (lemma52SpanningNullVector (κ := κ))
    (fun _ ↦ lemma52SpanningNullVector
      (Sum.inl supportZero))

@[simp] theorem lemma52SpanningTuple_selected
    (a : AmbientIndex κ) :
    lemma52SpanningTuple (κ := κ)
        (ambientToSliceIndex (κ := κ) a) =
      lemma52SpanningNullVector a := by
  exact Function.Injective.extend_apply
    (ambientToSliceIndex (κ := κ)).injective _ _ a

/-- The explicit tuple in Lemma 5.2 has full column rank. -/
theorem lemma52SpanningTuple_fullColumnRank :
    Lemma52FullColumnRank (lemma52SpanningTuple (κ := κ)) := by
  classical
  intro x y hxy
  have hrow (a : AmbientIndex κ) :
      (lemma52SensingMatrix (lemma52SpanningTuple (κ := κ)) *ᵥ x)
          (ambientToSliceIndex (κ := κ) a) =
        (lemma52SensingMatrix (lemma52SpanningTuple (κ := κ)) *ᵥ y)
          (ambientToSliceIndex (κ := κ) a) :=
    congrFun hxy (ambientToSliceIndex (κ := κ) a)
  have hzero := hrow (Sum.inl supportZero)
  have hone := hrow (Sum.inl supportOne)
  simp [lemma52SensingMatrix, lemma52SpanningNullVector,
    Matrix.mulVec, dotProduct, splitVector, nullDirectionOne,
    nullDirectionI, supportZero, supportOne,
    Fintype.sum_sum_type] at hzero hone
  have hIone : Complex.I + 1 ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    norm_num at hre
  have hx0 :
      x (Sum.inl supportZero) = y (Sum.inl supportZero) := by
    change x (Sum.inl (0 : Fin 2)) = y (Sum.inl (0 : Fin 2))
    have hprod :
        (Complex.I + 1) *
            (x (Sum.inl (0 : Fin 2)) -
              y (Sum.inl (0 : Fin 2))) = 0 := by
      linear_combination Complex.I * hzero + hone
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hIone)
  have hx1 :
      x (Sum.inl supportOne) = y (Sum.inl supportOne) := by
    change x (Sum.inl (1 : Fin 2)) = y (Sum.inl (1 : Fin 2))
    have hprod :
        (Complex.I + 1) *
            (x (Sum.inl (1 : Fin 2)) -
              y (Sum.inl (1 : Fin 2))) = 0 := by
      linear_combination hzero - hone
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hIone)
  funext a
  rcases a with a | k
  · fin_cases a
    · exact hx0
    · exact hx1
  · have hk := hrow (Sum.inr k)
    simp [lemma52SensingMatrix, lemma52SpanningNullVector,
      Matrix.mulVec, dotProduct, splitVector, nullDirectionOne,
      supportOne, Fintype.sum_sum_type,
      Pi.single_apply] at hk
    have hx0' :
        x (Sum.inl (0 : Fin 2)) = y (Sum.inl (0 : Fin 2)) := by
      simpa [supportZero] using hx0
    have hx1' :
        x (Sum.inl (1 : Fin 2)) = y (Sum.inl (1 : Fin 2)) := by
      simpa [supportOne] using hx1
    rw [hx0', hx1'] at hk
    linear_combination hk

/-- The fixed square minor selected by `ambientToSliceIndex`. -/
noncomputable def lemma52SelectedMinor
    (Φ : SliceBasisIndex (κ := κ) →
      SeparatingNullVector (κ := κ)) :
    Matrix (AmbientIndex κ) (AmbientIndex κ) ℂ :=
  fun a b ↦ lemma52SensingMatrix Φ
    (ambientToSliceIndex (κ := κ) a) b

/-- The analytic minor determinant used in the density argument. -/
noncomputable def lemma52MinorDet
    (Φ : SliceBasisIndex (κ := κ) →
      SeparatingNullVector (κ := κ)) : ℂ :=
  (lemma52SelectedMinor Φ).det

theorem lemma52_minorDet_spanningTuple_ne_zero :
    lemma52MinorDet (lemma52SpanningTuple (κ := κ)) ≠ 0 := by
  classical
  have hinj :
      Function.Injective
        (lemma52SelectedMinor
          (lemma52SpanningTuple (κ := κ))).mulVec := by
    intro x y hxy
    apply lemma52SpanningTuple_fullColumnRank
    funext i
    by_cases hi :
        ∃ a, ambientToSliceIndex (κ := κ) a = i
    · obtain ⟨a, rfl⟩ := hi
      exact congrFun hxy a
    · have hbase := congrFun hxy (Sum.inl supportZero)
      have hbase' :
          x (Sum.inl (0 : Fin 2)) + x (Sum.inl (1 : Fin 2)) =
            y (Sum.inl (0 : Fin 2)) + y (Sum.inl (1 : Fin 2)) := by
        simpa [lemma52SelectedMinor, lemma52SensingMatrix,
          lemma52SpanningNullVector, Matrix.mulVec, dotProduct,
          splitVector, nullDirectionOne, supportZero, supportOne,
          Fintype.sum_sum_type] using hbase
      simpa [lemma52SensingMatrix, lemma52SpanningTuple,
        Function.extend, hi, lemma52SpanningNullVector,
        Matrix.mulVec, dotProduct, splitVector,
        nullDirectionOne, supportZero, supportOne,
        Fintype.sum_sum_type] using hbase'
  have hunit :
      IsUnit
        (lemma52SelectedMinor
          (lemma52SpanningTuple (κ := κ))) :=
    Matrix.mulVec_injective_iff_isUnit.mp hinj
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero

/-- Nonvanishing of the selected minor implies full column rank. -/
theorem lemma52FullColumnRank_of_minorDet_ne_zero
    {Φ : SliceBasisIndex (κ := κ) →
      SeparatingNullVector (κ := κ)}
    (hdet : lemma52MinorDet Φ ≠ 0) :
    Lemma52FullColumnRank Φ := by
  classical
  have hunitDet : IsUnit (lemma52MinorDet Φ) :=
    isUnit_iff_ne_zero.mpr hdet
  have hunitMinor : IsUnit (lemma52SelectedMinor Φ) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr hunitDet
  have hinjMinor :
      Function.Injective (lemma52SelectedMinor Φ).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr hunitMinor
  intro x y hxy
  apply hinjMinor
  funext a
  exact congrFun hxy (ambientToSliceIndex (κ := κ) a)

/-- The Gram matrix of the sensing matrix. -/
noncomputable def lemma52GramMatrix
    (Φ : SliceBasisIndex (κ := κ) →
      SeparatingNullVector (κ := κ)) :
    Matrix (AmbientIndex κ) (AmbientIndex κ) ℂ :=
  (lemma52SensingMatrix Φ)ᴴ * lemma52SensingMatrix Φ

noncomputable def lemma52GramDet
    (Φ : SliceBasisIndex (κ := κ) →
      SeparatingNullVector (κ := κ)) : ℂ :=
  (lemma52GramMatrix Φ).det

theorem lemma52FullColumnRank_iff_gramDet_ne_zero
    (Φ : SliceBasisIndex (κ := κ) →
      SeparatingNullVector (κ := κ)) :
    Lemma52FullColumnRank Φ ↔ lemma52GramDet Φ ≠ 0 := by
  classical
  let A := lemma52SensingMatrix Φ
  let G := lemma52GramMatrix Φ
  have hker :
      LinearMap.ker G.mulVecLin =
        LinearMap.ker A.mulVecLin := by
    exact Matrix.ker_mulVecLin_conjTranspose_mul_self A
  constructor
  · intro hA
    have hkerA : LinearMap.ker A.mulVecLin = ⊥ :=
      LinearMap.ker_eq_bot.mpr hA
    have hkerG : LinearMap.ker G.mulVecLin = ⊥ := by
      rw [hker, hkerA]
    have hunitG : IsUnit G :=
      Matrix.mulVec_injective_iff_isUnit.mp
        (LinearMap.ker_eq_bot.mp hkerG)
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hunitG).ne_zero
  · intro hdet
    have hunitG : IsUnit G :=
      (Matrix.isUnit_iff_isUnit_det _).mpr
        (isUnit_iff_ne_zero.mpr hdet)
    have hkerG : LinearMap.ker G.mulVecLin = ⊥ :=
      LinearMap.ker_eq_bot.mpr
        (Matrix.mulVec_injective_iff_isUnit.mpr hunitG)
    have hkerA : LinearMap.ker A.mulVecLin = ⊥ := by
      rw [← hker, hkerG]
    exact LinearMap.ker_eq_bot.mp hkerA

theorem continuous_lemma52GramDet :
    Continuous
      (lemma52GramDet (κ := κ) :
        (SliceBasisIndex (κ := κ) →
          SeparatingNullVector (κ := κ)) → ℂ) := by
  classical
  unfold lemma52GramDet lemma52GramMatrix
  have hA :
      Continuous
        (lemma52SensingMatrix (κ := κ) :
          (SliceBasisIndex (κ := κ) →
            SeparatingNullVector (κ := κ)) →
            Matrix (SliceBasisIndex (κ := κ))
              (AmbientIndex κ) ℂ) := by
    apply continuous_matrix
    intro i a
    exact continuous_star.comp
      ((continuous_apply a).comp
        (continuous_subtype_val.comp (continuous_apply i)))
  apply Continuous.matrix_det
  apply Continuous.matrix_mul
  · exact hA.matrix_conjTranspose
  · exact hA

theorem isOpen_lemma52FullColumnRank :
    IsOpen {Φ : SliceBasisIndex (κ := κ) →
        SeparatingNullVector (κ := κ) |
      Lemma52FullColumnRank Φ} := by
  rw [show
    {Φ : SliceBasisIndex (κ := κ) →
        SeparatingNullVector (κ := κ) |
      Lemma52FullColumnRank Φ} =
      lemma52GramDet (κ := κ) ⁻¹' {z : ℂ | z ≠ 0} by
        ext Φ
        exact lemma52FullColumnRank_iff_gramDet_ne_zero Φ]
  exact (isOpen_ne (x := (0 : ℂ))).preimage
    continuous_lemma52GramDet

lemma analyticAt_lemma52SelectedMinorEntry_along_path
    (Φ Ψ : SliceBasisIndex (κ := κ) →
      SeparatingNullVector (κ := κ))
    (a b : AmbientIndex κ) (t : ℝ) :
    AnalyticAt ℝ
      (fun s : ℝ ↦
        lemma52SelectedMinor
          (separatingNullTuplePath Φ Ψ s) a b)
      t := by
  apply (Complex.conjCLE.analyticAt _).comp
  rcases b with b | k
  · fin_cases b <;>
      simp [separatingNullTuplePath, separatingNullPathRaw,
        splitVector, supportZero, supportOne] <;>
      apply analyticAt_complexLogPath
  · simp [separatingNullTuplePath, separatingNullPathRaw, splitVector]
    exact analyticAt_affineComplexPath _ _ _

theorem analytic_lemma52MinorDet_along_path
    (Φ Ψ : SliceBasisIndex (κ := κ) →
      SeparatingNullVector (κ := κ)) :
    AnalyticOnNhd ℝ
      (fun t : ℝ ↦
        lemma52MinorDet (separatingNullTuplePath Φ Ψ t))
      Set.univ := by
  classical
  letI : Fintype (Equiv.Perm (AmbientIndex κ)) :=
    Equiv.instFintype
  intro t ht
  rw [show
    (fun s : ℝ ↦
      lemma52MinorDet (separatingNullTuplePath Φ Ψ s)) =
      fun s ↦ ∑ σ : Equiv.Perm (AmbientIndex κ),
        Equiv.Perm.sign σ *
          ∏ a, lemma52SelectedMinor
            (separatingNullTuplePath Φ Ψ s) (σ a) a by
      funext s
      unfold lemma52MinorDet
      rw [Matrix.det_apply']
      ]
  apply Finset.analyticAt_fun_sum
  intro σ hσ
  apply AnalyticAt.mul analyticAt_const
  apply Finset.analyticAt_fun_prod
  intro a ha
  exact analyticAt_lemma52SelectedMinorEntry_along_path
    Φ Ψ (σ a) a t

/-- The fixed minor is nonzero on a dense subset of `(Sᵒ)ᴺ`. -/
theorem dense_lemma52MinorDet_ne_zero :
    Dense {Φ : SliceBasisIndex (κ := κ) →
        SeparatingNullVector (κ := κ) |
      lemma52MinorDet Φ ≠ 0} := by
  rw [dense_iff_inter_open]
  intro U hU hUne
  obtain ⟨Φ, hΦU⟩ := hUne
  let Ψ := lemma52SpanningTuple (κ := κ)
  let γ := separatingNullTuplePath Φ Ψ
  let f : ℝ → ℂ := fun t ↦ lemma52MinorDet (γ t)
  have hγ : Continuous γ :=
    continuous_separatingNullTuplePath Φ Ψ
  have hf : AnalyticOnNhd ℝ f Set.univ :=
    analytic_lemma52MinorDet_along_path Φ Ψ
  have hf1 : f 1 ≠ 0 := by
    simpa [f, γ, Ψ] using
      (lemma52_minorDet_spanningTuple_ne_zero (κ := κ))
  by_contra hbad
  have hzero_on_U :
      ∀ Θ ∈ U, lemma52MinorDet Θ = 0 := by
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

/-- Lemma 5.2: full-column-rank tuples form a dense subset of `(Sᵒ)ᴺ`. -/
theorem dense_lemma52FullColumnRank :
    Dense {Φ : SliceBasisIndex (κ := κ) →
        SeparatingNullVector (κ := κ) |
      Lemma52FullColumnRank Φ} := by
  apply dense_lemma52MinorDet_ne_zero.mono
  intro Φ hΦ
  exact lemma52FullColumnRank_of_minorDet_ne_zero hΦ

/-- Lemma 5.2: the full-column-rank tuples in `(Sᵒ)ᴺ` form an open dense set. -/
theorem lemma52_fullColumnRank_open_dense :
    IsOpen {Φ : SliceBasisIndex (κ := κ) →
        SeparatingNullVector (κ := κ) |
      Lemma52FullColumnRank Φ} ∧
    Dense {Φ : SliceBasisIndex (κ := κ) →
        SeparatingNullVector (κ := κ) |
      Lemma52FullColumnRank Φ} :=
  ⟨isOpen_lemma52FullColumnRank, dense_lemma52FullColumnRank⟩

end FullRankNullConeTuples

end

end PhaseRetrieval
