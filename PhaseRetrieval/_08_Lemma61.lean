import PhaseRetrieval._07_Proposition53
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Matrix.Normed

/-!
# Lemma 6.1: persistence near the witness frame

This file constructs an explicit local parametrization of the slice near
`Q₀` and applies the smooth implicit-function theorem at the witness frame
from Proposition 5.3.
-/

set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open Matrix
open scoped ComplexOrder Topology ContDiff Matrix.Norms.Frobenius

namespace PhaseRetrieval

noncomputable section

section LocalSlice

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

@[fun_prop]
lemma contDiff_star_complex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ∞} {f : E → ℂ} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun x ↦ star (f x)) := by
  change ContDiff ℝ n (fun x ↦ Complex.conjCLE (f x))
  exact Complex.conjCLE.contDiff.comp hf

@[fun_prop]
lemma contDiff_ofReal_complex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ∞} {f : E → ℝ} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun x ↦ (f x : ℂ)) := by
  change ContDiff ℝ n (fun x ↦ Complex.ofRealCLM (f x))
  exact Complex.ofRealCLM.contDiff.comp hf

@[fun_prop]
lemma hasFDerivAt_re_complex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℂ} {f' : E →L[ℝ] ℂ} {x : E}
    (hf : HasFDerivAt f f' x) :
    HasFDerivAt (fun y ↦ (f y).re)
      (Complex.reCLM.comp f') x :=
  Complex.reCLM.hasFDerivAt.comp x hf

@[fun_prop]
lemma hasFDerivAt_star_complex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℂ} {f' : E →L[ℝ] ℂ} {x : E}
    (hf : HasFDerivAt f f' x) :
    HasFDerivAt (fun y ↦ star (f y))
      (Complex.conjCLE.toContinuousLinearMap.comp f') x := by
  change HasFDerivAt (fun y ↦ Complex.conjCLE (f y))
    (Complex.conjCLE.toContinuousLinearMap.comp f') x
  exact Complex.conjCLE.hasFDerivAt.comp x hf

/-- Euclidean coordinates on `T_{Q₀}Σ`, using `sliceTangentRealBasis`. -/
abbrev Lemma61SliceCoordinates :=
  SliceBasisIndex (κ := κ) → ℝ

/-- The ambient real normed space of ordered sensing-vector tuples. -/
abbrev Lemma61FrameSpace :=
  SliceBasisIndex (κ := κ) → AmbientIndex κ → ℂ

/-- Convert Euclidean slice coordinates to the corresponding tangent
matrix. -/
noncomputable def lemma61CoordinateMatrix
    (c : Lemma61SliceCoordinates (κ := κ)) :
    Matrix (AmbientIndex κ) (AmbientIndex κ) ℂ :=
  ∑ j, c j • (sliceTangentRealBasis (κ := κ) j).1.1

/-- The continuous real-linear inclusion of slice coordinates into the
ambient matrix space. -/
noncomputable def lemma61CoordinateMatrixCLM :
    Lemma61SliceCoordinates (κ := κ) →L[ℝ]
      Matrix (AmbientIndex κ) (AmbientIndex κ) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := lemma61CoordinateMatrix (κ := κ)
      map_add' := by
        intro x y
        simp only [lemma61CoordinateMatrix, Pi.add_apply, add_smul,
          Finset.sum_add_distrib]
      map_smul' := by
        intro r x
        change (∑ j, (r * x j) •
          (sliceTangentRealBasis (κ := κ) j).1.1) =
          r • (∑ j, x j •
            (sliceTangentRealBasis (κ := κ) j).1.1)
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        rw [smul_smul] }

@[simp] theorem lemma61CoordinateMatrixCLM_apply
    (c : Lemma61SliceCoordinates (κ := κ)) :
    lemma61CoordinateMatrixCLM c = lemma61CoordinateMatrix c := rfl

@[fun_prop]
theorem hasFDerivAt_lemma61CoordinateMatrix
    (c : Lemma61SliceCoordinates (κ := κ)) :
    HasFDerivAt (lemma61CoordinateMatrix (κ := κ))
      (lemma61CoordinateMatrixCLM (κ := κ)) c :=
  (lemma61CoordinateMatrixCLM (κ := κ)).hasFDerivAt

/-- The upper-left infinitesimal block of a slice tangent vector. -/
def lemma61SliceP (H : Lemma61SliceCoordinates (κ := κ)) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (lemma61CoordinateMatrix H).submatrix Sum.inl Sum.inl

/-- The lower-left infinitesimal block of a slice tangent vector. -/
def lemma61SliceB (H : Lemma61SliceCoordinates (κ := κ)) :
    Matrix κ (Fin 2) ℂ :=
  (lemma61CoordinateMatrix H).submatrix Sum.inr Sum.inl

/-- An explicit polynomial local parametrization of the rank-two slice.
It is `Q₀` at `0` and has derivative the inclusion of `T_{Q₀}Σ`. -/
def lemma61SliceParam (H : Lemma61SliceCoordinates (κ := κ)) :
    Matrix (AmbientIndex κ) (AmbientIndex κ) ℂ :=
  tangentQ₀ + lemma61CoordinateMatrix H +
    tangentQuadratic (lemma61SliceP H) (lemma61SliceB H) +
    tangentCubic (lemma61SliceP H) (lemma61SliceB H)

@[fun_prop]
theorem contDiff_lemma61CoordinateMatrix_entry
    (i j : AmbientIndex κ) :
    ContDiff ℝ ∞
      (fun c : Lemma61SliceCoordinates (κ := κ) ↦
        lemma61CoordinateMatrix c i j) := by
  unfold lemma61CoordinateMatrix
  simp only [Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul]
  fun_prop

@[simp] theorem lemma61SliceP_zero :
    lemma61SliceP (κ := κ) 0 = 0 := by
  ext i j
  simp [lemma61SliceP, lemma61CoordinateMatrix]

@[simp] theorem lemma61SliceB_zero :
    lemma61SliceB (κ := κ) 0 = 0 := by
  ext i j
  simp [lemma61SliceB, lemma61CoordinateMatrix]

omit [Fintype κ] [DecidableEq κ] in
@[simp] theorem tangentC_zero :
    tangentC (0 : Matrix κ (Fin 2) ℂ) = 0 := by
  ext i j
  simp [tangentC, Matrix.mul_apply]

omit [Fintype κ] [DecidableEq κ] in
@[simp] theorem tangentQuadratic_zero :
    tangentQuadratic (κ := κ) 0 0 = 0 := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [tangentQuadratic, Matrix.mul_apply]

omit [Fintype κ] [DecidableEq κ] in
@[simp] theorem tangentCubic_zero :
    tangentCubic (κ := κ) 0 0 = 0 := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [tangentCubic, Matrix.mul_apply]

@[simp] theorem lemma61SliceParam_zero :
    lemma61SliceParam (κ := κ) 0 = tangentQ₀ := by
  simp [lemma61SliceParam, lemma61CoordinateMatrix]

@[fun_prop]
theorem contDiff_lemma61SliceP_entry (i j : Fin 2) :
    ContDiff ℝ ∞ (fun H : Lemma61SliceCoordinates (κ := κ) ↦
      lemma61SliceP H i j) := by
  exact contDiff_lemma61CoordinateMatrix_entry (Sum.inl i) (Sum.inl j)

@[fun_prop]
theorem contDiff_lemma61SliceB_entry (i : κ) (j : Fin 2) :
    ContDiff ℝ ∞ (fun H : Lemma61SliceCoordinates (κ := κ) ↦
      lemma61SliceB H i j) := by
  exact contDiff_lemma61CoordinateMatrix_entry (Sum.inr i) (Sum.inl j)

@[fun_prop]
theorem hasFDerivAt_lemma61CoordinateMatrix_entry
    (H : Lemma61SliceCoordinates (κ := κ))
    (i j : AmbientIndex κ) :
    HasFDerivAt
      (fun X : Lemma61SliceCoordinates (κ := κ) ↦
        lemma61CoordinateMatrix X i j)
      ((ContinuousLinearMap.proj j :
          (AmbientIndex κ → ℂ) →L[ℝ] ℂ).comp
        ((ContinuousLinearMap.proj i :
            Matrix (AmbientIndex κ) (AmbientIndex κ) ℂ →L[ℝ]
              (AmbientIndex κ → ℂ)).comp
          (lemma61CoordinateMatrixCLM (κ := κ)))) H := by
  exact hasFDerivAt_pi'.mp
    (hasFDerivAt_pi'.mp
      (hasFDerivAt_lemma61CoordinateMatrix (κ := κ) H) i) j

@[fun_prop]
theorem hasFDerivAt_lemma61SliceP_entry
    (H : Lemma61SliceCoordinates (κ := κ)) (i j : Fin 2) :
    HasFDerivAt (fun X : Lemma61SliceCoordinates (κ := κ) ↦
      lemma61SliceP X i j)
      ((ContinuousLinearMap.proj (Sum.inl j) :
          (AmbientIndex κ → ℂ) →L[ℝ] ℂ).comp
        ((ContinuousLinearMap.proj (Sum.inl i) :
            Matrix (AmbientIndex κ) (AmbientIndex κ) ℂ →L[ℝ]
              (AmbientIndex κ → ℂ)).comp
          (lemma61CoordinateMatrixCLM (κ := κ)))) H := by
  exact hasFDerivAt_lemma61CoordinateMatrix_entry H _ _

@[fun_prop]
theorem hasFDerivAt_lemma61SliceB_entry
    (H : Lemma61SliceCoordinates (κ := κ)) (i : κ) (j : Fin 2) :
    HasFDerivAt (fun X : Lemma61SliceCoordinates (κ := κ) ↦
      lemma61SliceB X i j)
      ((ContinuousLinearMap.proj (Sum.inl j) :
          (AmbientIndex κ → ℂ) →L[ℝ] ℂ).comp
        ((ContinuousLinearMap.proj (Sum.inr i) :
            Matrix (AmbientIndex κ) (AmbientIndex κ) ℂ →L[ℝ]
              (AmbientIndex κ → ℂ)).comp
          (lemma61CoordinateMatrixCLM (κ := κ)))) H := by
  exact hasFDerivAt_lemma61CoordinateMatrix_entry H _ _

@[fun_prop]
theorem contDiff_lemma61TangentC_entry (i : κ) (j : Fin 2) :
    ContDiff ℝ ∞ (fun H : Lemma61SliceCoordinates (κ := κ) ↦
      tangentC (lemma61SliceB H) i j) := by
  simp only [tangentC, Matrix.mul_apply]
  fun_prop

@[fun_prop]
theorem hasFDerivAt_lemma61TangentC_entry
    (H : Lemma61SliceCoordinates (κ := κ)) (i : κ) (j : Fin 2) :
    HasFDerivAt
      (fun X : Lemma61SliceCoordinates (κ := κ) ↦
        tangentC (lemma61SliceB X) i j)
      (fderiv ℝ
        (fun X : Lemma61SliceCoordinates (κ := κ) ↦
          tangentC (lemma61SliceB X) i j) H) H :=
  ((contDiff_lemma61TangentC_entry (κ := κ) i j).differentiable
    (by simp)).differentiableAt.hasFDerivAt

@[fun_prop]
theorem contDiff_lemma61TangentFactor_entry
    (i : AmbientIndex κ) (j : Fin 2) :
    ContDiff ℝ ∞ (fun H : Lemma61SliceCoordinates (κ := κ) ↦
      tangentFactor (lemma61SliceB H) 1 i j) := by
  rcases i with i | i
  · simpa [tangentFactor] using
      (contDiff_const :
        ContDiff ℝ ∞
          (fun _ : Lemma61SliceCoordinates (κ := κ) ↦
            (1 : Matrix (Fin 2) (Fin 2) ℂ) i j))
  · simp [tangentFactor, tangentC, lemma61SliceB, Matrix.mul_apply]
    fun_prop

@[fun_prop]
theorem contDiff_lemma61TangentCore_entry
    (i j : Fin 2) :
    ContDiff ℝ ∞ (fun H : Lemma61SliceCoordinates (κ := κ) ↦
      tangentCore (lemma61SliceP H) 1 i j) := by
  simp [tangentCore, lemma61SliceP]
  fun_prop

@[fun_prop]
theorem contDiff_lemma61SliceParam_entry
    (i j : AmbientIndex κ) :
    ContDiff ℝ ∞ (fun H : Lemma61SliceCoordinates (κ := κ) ↦
      lemma61SliceParam H i j) := by
  rcases i with i | i <;> rcases j with j | j
  · simp [lemma61SliceParam, tangentQuadratic, tangentCubic]
    fun_prop
  · simp only [lemma61SliceParam, Matrix.add_apply, tangentQuadratic,
      tangentCubic, Matrix.mul_apply, Matrix.conjTranspose_apply]
    fun_prop
  · simp only [lemma61SliceParam, Matrix.add_apply, tangentQuadratic,
      tangentCubic, Matrix.mul_apply]
    fun_prop
  · simp only [lemma61SliceParam, Matrix.add_apply, tangentQuadratic,
      tangentCubic, Matrix.mul_apply, Matrix.conjTranspose_apply]
    fun_prop

lemma hasFDerivAt_mul_zero_of_values_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℂ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hfx : f x = 0) (hgx : g x = 0) :
    HasFDerivAt (fun y ↦ f y * g y) (0 : E →L[ℝ] ℂ) x := by
  have h := hf.hasFDerivAt.mul hg.hasFDerivAt
  apply h.congr_fderiv
  ext v
  simp [hfx, hgx]

lemma hasFDerivAt_sum_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι]
    {f : ι → E → ℂ} {x : E}
    (hf : ∀ i, HasFDerivAt (f i) (0 : E →L[ℝ] ℂ) x) :
    HasFDerivAt (fun y ↦ ∑ i, f i y) (0 : E →L[ℝ] ℂ) x := by
  have h := HasFDerivAt.sum (u := Finset.univ)
    (A' := fun _ ↦ (0 : E →L[ℝ] ℂ))
    (fun i hi ↦ hf i)
  have heq : (fun y ↦ ∑ i, f i y) = ∑ i, f i := by
    funext y
    exact (Finset.sum_apply y Finset.univ f).symm
  rw [heq]
  simpa only [Finset.sum_const_zero] using h

lemma differentiableAt_lemma61TangentC_entry
    (H : Lemma61SliceCoordinates (κ := κ)) (i : κ) (j : Fin 2) :
    DifferentiableAt ℝ
      (fun X : Lemma61SliceCoordinates (κ := κ) ↦
        tangentC (lemma61SliceB X) i j) H :=
  (hasFDerivAt_lemma61TangentC_entry H i j).differentiableAt

lemma differentiableAt_star_lemma61TangentC_entry
    (H : Lemma61SliceCoordinates (κ := κ)) (i : κ) (j : Fin 2) :
    DifferentiableAt ℝ
      (fun X : Lemma61SliceCoordinates (κ := κ) ↦
        star (tangentC (lemma61SliceB X) i j)) H :=
  (hasFDerivAt_star_complex
    (hasFDerivAt_lemma61TangentC_entry H i j)).differentiableAt

theorem hasFDerivAt_lemma61Quadratic_entry_zero
    (i j : AmbientIndex κ) :
    HasFDerivAt
      (fun H : Lemma61SliceCoordinates (κ := κ) ↦
        tangentQuadratic (lemma61SliceP H) (lemma61SliceB H) i j)
      (0 : Lemma61SliceCoordinates (κ := κ) →L[ℝ] ℂ) 0 := by
  rcases i with i | i <;> rcases j with j | j
  · simpa [tangentQuadratic] using
      (hasFDerivAt_const (x := (0 : Lemma61SliceCoordinates (κ := κ)))
        (c := (0 : ℂ)))
  · simp only [tangentQuadratic, Matrix.mul_apply,
      Matrix.conjTranspose_apply]
    apply hasFDerivAt_sum_zero
    intro k
    apply hasFDerivAt_mul_zero_of_values_zero
    · exact (contDiff_lemma61SliceP_entry (κ := κ) i k).differentiable
        (by simp) |>.differentiableAt
    · exact differentiableAt_star_lemma61TangentC_entry 0 j k
    · simp
    · simp
  · simp only [tangentQuadratic, Matrix.mul_apply]
    apply hasFDerivAt_sum_zero
    intro k
    apply hasFDerivAt_mul_zero_of_values_zero
    · exact (contDiff_lemma61TangentC_entry (κ := κ) i k).differentiable
        (by simp) |>.differentiableAt
    · exact (contDiff_lemma61SliceP_entry (κ := κ) k j).differentiable
        (by simp) |>.differentiableAt
    · simp
    · simp
  · simp only [tangentQuadratic, Matrix.mul_apply,
      Matrix.conjTranspose_apply]
    apply hasFDerivAt_sum_zero
    intro k
    apply hasFDerivAt_mul_zero_of_values_zero
    · apply DifferentiableAt.fun_sum
      intro l hl
      exact (differentiableAt_lemma61TangentC_entry 0 i l).mul_const _
    · exact differentiableAt_star_lemma61TangentC_entry 0 j k
    · simp [tangentC, Matrix.mul_apply]
    · simp

theorem hasFDerivAt_lemma61Cubic_entry_zero
    (i j : AmbientIndex κ) :
    HasFDerivAt
      (fun H : Lemma61SliceCoordinates (κ := κ) ↦
        tangentCubic (lemma61SliceP H) (lemma61SliceB H) i j)
      (0 : Lemma61SliceCoordinates (κ := κ) →L[ℝ] ℂ) 0 := by
  rcases i with i | i <;> rcases j with j | j
  · simpa [tangentCubic] using
      (hasFDerivAt_const (x := (0 : Lemma61SliceCoordinates (κ := κ)))
        (c := (0 : ℂ)))
  · simpa [tangentCubic] using
      (hasFDerivAt_const (x := (0 : Lemma61SliceCoordinates (κ := κ)))
        (c := (0 : ℂ)))
  · simpa [tangentCubic] using
      (hasFDerivAt_const (x := (0 : Lemma61SliceCoordinates (κ := κ)))
        (c := (0 : ℂ)))
  · simp only [tangentCubic, Matrix.mul_apply,
      Matrix.conjTranspose_apply]
    apply hasFDerivAt_sum_zero
    intro k
    apply hasFDerivAt_mul_zero_of_values_zero
    · apply DifferentiableAt.fun_sum
      intro l hl
      exact (differentiableAt_lemma61TangentC_entry 0 i l).mul
        ((contDiff_lemma61SliceP_entry (κ := κ) l k).differentiable
          (by simp)).differentiableAt
    · exact differentiableAt_star_lemma61TangentC_entry 0 j k
    · simp [tangentC, Matrix.mul_apply]
    · simp

theorem hasFDerivAt_lemma61SliceParam :
    HasFDerivAt (lemma61SliceParam (κ := κ))
      (lemma61CoordinateMatrixCLM (κ := κ)) 0 := by
  apply hasFDerivAt_pi''
  intro i
  apply hasFDerivAt_pi''
  intro j
  have hconst :
      HasFDerivAt
        (fun _ : Lemma61SliceCoordinates (κ := κ) ↦ tangentQ₀ i j)
        (0 : Lemma61SliceCoordinates (κ := κ) →L[ℝ] ℂ) 0 :=
    hasFDerivAt_const (x := (0 : Lemma61SliceCoordinates (κ := κ)))
      (c := tangentQ₀ i j)
  have hlin := hasFDerivAt_lemma61CoordinateMatrix_entry
    (κ := κ) (0 : Lemma61SliceCoordinates (κ := κ)) i j
  have hquad := hasFDerivAt_lemma61Quadratic_entry_zero
    (κ := κ) i j
  have hcubic := hasFDerivAt_lemma61Cubic_entry_zero
    (κ := κ) i j
  have hsum := ((hconst.add hlin).add hquad).add hcubic
  convert hsum using 1
  · funext x
    rfl
  · simp

end LocalSlice

section ImplicitEquation

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- A witness tuple fixed once and for all from Proposition 5.3. -/
noncomputable def lemma61BaseTuple :
    SliceBasisIndex (κ := κ) →
      SeparatingNullVector (κ := κ) :=
  Classical.choose (proposition53_witness_frame (κ := κ))

/-- The base sensing vectors, forgetting their null-cone proofs. -/
noncomputable def lemma61BaseFrame :
    Lemma61FrameSpace (κ := κ) :=
  fun i ↦ (lemma61BaseTuple (κ := κ) i).1

theorem lemma61BaseTuple_spec :
    (∃ e :
        SliceTangentV (κ := κ) ≃ₗ[ℝ]
          (SliceBasisIndex (κ := κ) → ℝ),
      ∀ H i, e H i =
        (matrixQuadratic (lemma61BaseFrame (κ := κ) i) H.1.1).re) ∧
    Lemma52FullColumnRank (lemma61BaseTuple (κ := κ)) ∧
    Proposition53Q₀Witness (lemma61BaseTuple (κ := κ)) :=
  Classical.choose_spec (proposition53_witness_frame (κ := κ))

/-- The evaluation isomorphism at the witness frame. -/
noncomputable def lemma61BaseEvaluationEquiv :
    Lemma61SliceCoordinates (κ := κ) ≃ₗ[ℝ]
      (SliceBasisIndex (κ := κ) → ℝ) :=
  (sliceTangentRealBasis (κ := κ)).equivFun.symm.trans
    (Classical.choose (lemma61BaseTuple_spec (κ := κ)).1)

/-- The continuous version of the evaluation isomorphism. -/
noncomputable def lemma61BaseEvaluationCLE :
    Lemma61SliceCoordinates (κ := κ) ≃L[ℝ]
      (SliceBasisIndex (κ := κ) → ℝ) :=
  (lemma61BaseEvaluationEquiv (κ := κ)).toContinuousLinearEquiv

theorem lemma61CoordinateMatrix_eq
    (c : Lemma61SliceCoordinates (κ := κ)) :
    lemma61CoordinateMatrix c =
      ((sliceTangentRealBasis (κ := κ)).equivFun.symm c).1.1 := by
  rw [(sliceTangentRealBasis (κ := κ)).equivFun_symm_apply]
  ext i j
  simp [lemma61CoordinateMatrix, Matrix.sum_apply,
    Matrix.smul_apply, Complex.real_smul]

theorem lemma61CoordinateMatrix_mem_tangentBlock
    (c : Lemma61SliceCoordinates (κ := κ)) :
    lemma61CoordinateMatrix c ∈ tangentBlockSubmodule (κ := κ) := by
  rw [lemma61CoordinateMatrix_eq]
  exact ((sliceTangentRealBasis (κ := κ)).equivFun.symm c).1.2

theorem lemma61CoordinateMatrix_block
    (c : Lemma61SliceCoordinates (κ := κ)) :
    lemma61CoordinateMatrix c =
      Matrix.fromBlocks (lemma61SliceP c) (lemma61SliceB c)ᴴ
        (lemma61SliceB c) 0 := by
  obtain ⟨P, B, hP, hPB⟩ :=
    (mem_tangentBlockSubmodule_iff (lemma61CoordinateMatrix c)).mp
      (lemma61CoordinateMatrix_mem_tangentBlock c)
  have hp : lemma61SliceP c = P := by
    ext i j
    simp [lemma61SliceP, hPB]
  have hb : lemma61SliceB c = B := by
    ext i j
    simp [lemma61SliceB, hPB]
  simpa [hp, hb] using hPB

theorem lemma61SliceP_isHermitian
    (c : Lemma61SliceCoordinates (κ := κ)) :
    (lemma61SliceP c).IsHermitian := by
  obtain ⟨P, B, hP, hPB⟩ :=
    (mem_tangentBlockSubmodule_iff (lemma61CoordinateMatrix c)).mp
      (lemma61CoordinateMatrix_mem_tangentBlock c)
  have hp : lemma61SliceP c = P := by
    ext i j
    simp [lemma61SliceP, hPB]
  simpa [hp] using hP

theorem lemma61CoordinateMatrix_trace_zero
    (c : Lemma61SliceCoordinates (κ := κ)) :
    Matrix.trace (lemma61CoordinateMatrix c * tangentQ₀) = 0 := by
  let H := (sliceTangentRealBasis (κ := κ)).equivFun.symm c
  have ht := (mem_sigmaTangentSpace_iff_trace H.1).mp H.2
  simpa [H, lemma61CoordinateMatrix_eq] using ht

theorem lemma61SliceP_diagonal_eq
    (c : Lemma61SliceCoordinates (κ := κ)) :
    lemma61SliceP c supportZero supportZero =
      lemma61SliceP c supportOne supportOne := by
  apply (trace_tangentBlock_eq_zero_iff_diagonal_eq
    (lemma61SliceP c) (lemma61SliceB c)).mp
  rw [← lemma61CoordinateMatrix_block]
  exact lemma61CoordinateMatrix_trace_zero c

theorem lemma61SliceParam_eq_tangentCurve
    (c : Lemma61SliceCoordinates (κ := κ)) :
    lemma61SliceParam c =
      tangentCurve (lemma61SliceP c) (lemma61SliceB c) 1 := by
  have h := congrFun
    (tangentCurve_polynomial (lemma61SliceP c) (lemma61SliceB c)) 1
  unfold lemma61SliceParam
  rw [lemma61CoordinateMatrix_block]
  simpa using h.symm

theorem continuousAt_lemma61CoreDet :
    ContinuousAt
      (fun c : Lemma61SliceCoordinates (κ := κ) ↦
        (tangentCore (lemma61SliceP c) 1).det) 0 := by
  apply Continuous.continuousAt
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  exact (contDiff_lemma61TangentCore_entry (κ := κ) i j).continuous

theorem lemma61CoreDet_zero_ne :
    (tangentCore
      (lemma61SliceP (κ := κ) 0) 1).det ≠ 0 := by
  norm_num [tangentCore, tangentBase, Matrix.det_fin_two]

theorem eventually_lemma61SliceParam_mem_sigma :
    ∀ᶠ c in 𝓝 (0 : Lemma61SliceCoordinates (κ := κ)),
      Sigma (lemma61SliceParam c) := by
  have hevent :
      ∀ᶠ c in 𝓝 (0 : Lemma61SliceCoordinates (κ := κ)),
        (tangentCore (lemma61SliceP c) 1).det ≠ 0 :=
    continuousAt_lemma61CoreDet.eventually_ne lemma61CoreDet_zero_ne
  filter_upwards [hevent] with c hc
  rw [lemma61SliceParam_eq_tangentCurve]
  exact ⟨⟨tangentCurve_isHermitian
      (lemma61SliceP_isHermitian c) (lemma61SliceB c) 1,
    tangentCurve_rank_eq_two_of_det_ne_zero
      (lemma61SliceP c) (lemma61SliceB c) 1 hc⟩,
    trace_tangentCurve_eq_two (lemma61SliceP_diagonal_eq c) 1⟩

@[simp] theorem lemma61BaseEvaluationEquiv_apply
    (H : Lemma61SliceCoordinates (κ := κ))
    (i : SliceBasisIndex (κ := κ)) :
    lemma61BaseEvaluationEquiv (κ := κ) H i =
      (matrixQuadratic (lemma61BaseFrame (κ := κ) i)
        (lemma61CoordinateMatrix H)).re := by
  unfold lemma61BaseEvaluationEquiv
  rw [LinearEquiv.trans_apply]
  rw [lemma61CoordinateMatrix_eq]
  exact Classical.choose_spec
    (lemma61BaseTuple_spec (κ := κ)).1
    ((sliceTangentRealBasis (κ := κ)).equivFun.symm H) i

@[simp] theorem lemma61BaseEvaluationCLE_apply
    (H : Lemma61SliceCoordinates (κ := κ))
    (i : SliceBasisIndex (κ := κ)) :
    lemma61BaseEvaluationCLE (κ := κ) H i =
      (matrixQuadratic (lemma61BaseFrame (κ := κ) i)
        (lemma61CoordinateMatrix H)).re :=
  lemma61BaseEvaluationEquiv_apply H i

/-- Evaluation against the fixed base frame is a continuous real-linear
map in the matrix variable. -/
noncomputable def lemma61MatrixEvaluationCLM :
    Matrix (AmbientIndex κ) (AmbientIndex κ) ℂ →L[ℝ]
      (SliceBasisIndex (κ := κ) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Q i ↦
        (matrixQuadratic (lemma61BaseFrame (κ := κ) i) Q).re
      map_add' := by
        intro Q R
        funext i
        simp [matrixQuadratic, Matrix.add_mulVec]
      map_smul' := by
        intro r Q
        funext i
        simp [matrixQuadratic, Matrix.smul_mulVec, dotProduct_smul,
          Complex.real_smul] }

@[simp] theorem lemma61MatrixEvaluationCLM_apply
    (Q : Matrix (AmbientIndex κ) (AmbientIndex κ) ℂ)
    (i : SliceBasisIndex (κ := κ)) :
    lemma61MatrixEvaluationCLM (κ := κ) Q i =
      (matrixQuadratic (lemma61BaseFrame (κ := κ) i) Q).re := rfl

theorem lemma61MatrixEvaluation_comp_coordinate :
    (lemma61MatrixEvaluationCLM (κ := κ)).comp
        (lemma61CoordinateMatrixCLM (κ := κ)) =
      (lemma61BaseEvaluationCLE (κ := κ)).toContinuousLinearMap := by
  ext H i
  simp

/-- The equation `F(A,Q)=0`, written in the explicit slice coordinates. -/
def lemma61Equation
    (p : Lemma61FrameSpace (κ := κ) ×
      Lemma61SliceCoordinates (κ := κ)) :
    SliceBasisIndex (κ := κ) → ℝ :=
  fun i ↦
    (matrixQuadratic (p.1 i) (lemma61SliceParam p.2)).re

@[simp] theorem lemma61Equation_base :
    lemma61Equation
      (lemma61BaseFrame (κ := κ), 0) = 0 := by
  funext i
  simp only [lemma61Equation, lemma61SliceParam_zero]
  change
    (matrixQuadratic (lemma61BaseFrame (κ := κ) i)
      (tangentQ₀ (κ := κ))).re = (0 : ℝ)
  have hi :=
    (lemma61BaseTuple_spec (κ := κ)).2.2.2.2.2 i
  simpa [lemma61BaseFrame] using congrArg Complex.re hi

theorem contDiff_lemma61Equation :
    ContDiff ℝ ∞ (lemma61Equation (κ := κ)) := by
  apply contDiff_pi.mpr
  intro i
  unfold lemma61Equation matrixQuadratic dotProduct Matrix.mulVec
  simp only [Pi.star_apply, dotProduct]
  apply Complex.reCLM.contDiff.comp
  fun_prop

theorem hasFDerivAt_lemma61Equation_slice :
    HasFDerivAt
      (fun c : Lemma61SliceCoordinates (κ := κ) ↦
        lemma61Equation (lemma61BaseFrame (κ := κ), c))
      (lemma61BaseEvaluationCLE (κ := κ)).toContinuousLinearMap 0 := by
  apply hasFDerivAt_pi''
  intro i
  let ev :=
    (ContinuousLinearMap.proj i :
      (SliceBasisIndex (κ := κ) → ℝ) →L[ℝ] ℝ)
  have h :=
    (ev.comp (lemma61MatrixEvaluationCLM (κ := κ))).hasFDerivAt.comp 0
      (hasFDerivAt_lemma61SliceParam (κ := κ))
  have heq :
      (ev.comp (lemma61MatrixEvaluationCLM (κ := κ))).comp
          (lemma61CoordinateMatrixCLM (κ := κ)) =
        ev.comp
          (lemma61BaseEvaluationCLE (κ := κ)).toContinuousLinearMap := by
    ext H
    simp [ev]
  exact h.congr_fderiv heq

theorem lemma61_partial_fderiv_eq_evaluation :
    (fderiv ℝ (lemma61Equation (κ := κ))
        (lemma61BaseFrame (κ := κ), 0)).comp
      (ContinuousLinearMap.inr ℝ
        (Lemma61FrameSpace (κ := κ))
        (Lemma61SliceCoordinates (κ := κ))) =
      (lemma61BaseEvaluationCLE (κ := κ)).toContinuousLinearMap := by
  have hfull :
      HasFDerivAt (lemma61Equation (κ := κ))
        (fderiv ℝ (lemma61Equation (κ := κ))
          (lemma61BaseFrame (κ := κ), 0))
        (lemma61BaseFrame (κ := κ), 0) :=
    ((contDiff_lemma61Equation (κ := κ)).differentiable
      (by simp)).differentiableAt.hasFDerivAt
  have hinr :
      HasFDerivAt
        (fun c : Lemma61SliceCoordinates (κ := κ) ↦
          (lemma61BaseFrame (κ := κ), c))
        (ContinuousLinearMap.inr ℝ
          (Lemma61FrameSpace (κ := κ))
          (Lemma61SliceCoordinates (κ := κ))) 0 := by
    fun_prop
  have hcomp := hfull.comp 0 hinr
  exact hcomp.unique
    (hasFDerivAt_lemma61Equation_slice (κ := κ))

theorem lemma61_partial_fderiv_isInvertible :
    ((fderiv ℝ (lemma61Equation (κ := κ))
        (lemma61BaseFrame (κ := κ), 0)).comp
      (ContinuousLinearMap.inr ℝ
        (Lemma61FrameSpace (κ := κ))
        (Lemma61SliceCoordinates (κ := κ)))).IsInvertible := by
  rw [lemma61_partial_fderiv_eq_evaluation]
  exact ContinuousLinearMap.isInvertible_equiv

/-- The abstract implicit-function step, separated from the proof that its
partial derivative is invertible. -/
theorem lemma61_implicitFunction_core
    (hInv :
      ((fderiv ℝ (lemma61Equation (κ := κ))
          (lemma61BaseFrame (κ := κ), 0)).comp
        (ContinuousLinearMap.inr ℝ
          (Lemma61FrameSpace (κ := κ))
          (Lemma61SliceCoordinates (κ := κ)))).IsInvertible) :
    ∃ q : Lemma61FrameSpace (κ := κ) →
        Lemma61SliceCoordinates (κ := κ),
      q (lemma61BaseFrame (κ := κ)) = 0 ∧
      ContDiffAt ℝ ∞ q (lemma61BaseFrame (κ := κ)) ∧
      ∀ᶠ A in 𝓝 (lemma61BaseFrame (κ := κ)),
        lemma61Equation (A, q A) = 0 := by
  let cdf : ContDiffAt ℝ ∞ (lemma61Equation (κ := κ))
      (lemma61BaseFrame (κ := κ), 0) :=
    (contDiff_lemma61Equation (κ := κ)).contDiffAt
  let q := cdf.implicitFunction (by simp) hInv
  refine ⟨q, ?_, ?_, ?_⟩
  · exact cdf.implicitFunction_apply_self (by simp) hInv
  · exact cdf.contDiffAt_implicitFunction (by simp) hInv
  · filter_upwards [cdf.eventually_apply_implicitFunction (by simp) hInv]
      with A hA
    simpa [q, lemma61Equation_base (κ := κ)] using hA

/-- The sensing matrix associated with an arbitrary nearby frame. -/
def lemma61SensingMatrix
    (A : Lemma61FrameSpace (κ := κ)) :
    Matrix (SliceBasisIndex (κ := κ)) (AmbientIndex κ) ℂ :=
  fun i a ↦ star (A i a)

/-- Full column rank for an arbitrary frame in the ambient frame space. -/
def Lemma61FullColumnRank
    (A : Lemma61FrameSpace (κ := κ)) : Prop :=
  Function.Injective (lemma61SensingMatrix A).mulVec

noncomputable def lemma61GramMatrix
    (A : Lemma61FrameSpace (κ := κ)) :
    Matrix (AmbientIndex κ) (AmbientIndex κ) ℂ :=
  (lemma61SensingMatrix A)ᴴ * lemma61SensingMatrix A

noncomputable def lemma61GramDet
    (A : Lemma61FrameSpace (κ := κ)) : ℂ :=
  (lemma61GramMatrix A).det

theorem lemma61FullColumnRank_iff_gramDet_ne_zero
    (A : Lemma61FrameSpace (κ := κ)) :
    Lemma61FullColumnRank A ↔ lemma61GramDet A ≠ 0 := by
  classical
  let S := lemma61SensingMatrix A
  let G := lemma61GramMatrix A
  have hker :
      LinearMap.ker G.mulVecLin = LinearMap.ker S.mulVecLin :=
    Matrix.ker_mulVecLin_conjTranspose_mul_self S
  constructor
  · intro hS
    have hkerS : LinearMap.ker S.mulVecLin = ⊥ :=
      LinearMap.ker_eq_bot.mpr hS
    have hkerG : LinearMap.ker G.mulVecLin = ⊥ := by
      rw [hker, hkerS]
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
    have hkerS : LinearMap.ker S.mulVecLin = ⊥ := by
      rw [← hker, hkerG]
    exact LinearMap.ker_eq_bot.mp hkerS

theorem continuous_lemma61GramDet :
    Continuous (lemma61GramDet (κ := κ)) := by
  classical
  unfold lemma61GramDet lemma61GramMatrix
  have hS : Continuous (lemma61SensingMatrix (κ := κ)) := by
    apply continuous_matrix
    intro i a
    exact continuous_star.comp
      ((continuous_apply a).comp (continuous_apply i))
  apply Continuous.matrix_det
  apply Continuous.matrix_mul
  · exact hS.matrix_conjTranspose
  · exact hS

theorem lemma61BaseFrame_fullColumnRank :
    Lemma61FullColumnRank (lemma61BaseFrame (κ := κ)) := by
  have hmat :
      lemma61SensingMatrix (lemma61BaseFrame (κ := κ)) =
        lemma52SensingMatrix (lemma61BaseTuple (κ := κ)) := by
    ext i a
    rfl
  intro x y hxy
  apply (lemma61BaseTuple_spec (κ := κ)).2.1
  rw [← hmat]
  exact hxy

theorem eventually_lemma61FullColumnRank :
    ∀ᶠ A in 𝓝 (lemma61BaseFrame (κ := κ)),
      Lemma61FullColumnRank A := by
  have hne :
      lemma61GramDet (lemma61BaseFrame (κ := κ)) ≠ 0 :=
    (lemma61FullColumnRank_iff_gramDet_ne_zero _).mp
      lemma61BaseFrame_fullColumnRank
  have hevent :
      ∀ᶠ A in 𝓝 (lemma61BaseFrame (κ := κ)),
        lemma61GramDet A ≠ 0 :=
    continuous_lemma61GramDet.continuousAt.eventually_ne hne
  filter_upwards [hevent] with A hA
  exact (lemma61FullColumnRank_iff_gramDet_ne_zero A).mpr hA

/-- The algebraic non-injectivity certificate from Lemma 2.1. -/
def Lemma61RankTwoKernelWitness
    (A : Lemma61FrameSpace (κ := κ))
    (Q : Matrix (AmbientIndex κ) (AmbientIndex κ) ℂ) : Prop :=
  Q.IsHermitian ∧ Q.rank = 2 ∧ Q ≠ 0 ∧
    ∀ i, matrixQuadratic (A i) Q = 0

theorem lemma61RankTwoKernelWitness_of_sigma_equation
    {A : Lemma61FrameSpace (κ := κ)}
    {c : Lemma61SliceCoordinates (κ := κ)}
    (hSigma : Sigma (lemma61SliceParam c))
    (hEq : lemma61Equation (A, c) = 0) :
    Lemma61RankTwoKernelWitness A (lemma61SliceParam c) := by
  refine ⟨hSigma.1.1, hSigma.1.2, ?_, ?_⟩
  · intro hz
    have hrank := hSigma.1.2
    rw [hz, Matrix.rank_zero] at hrank
    omega
  · intro i
    apply Complex.ext
    · have hi := congrFun hEq i
      simpa [lemma61Equation] using hi
    · simpa [matrixQuadratic] using
        hSigma.1.1.im_star_dotProduct_mulVec_self (A i)

/-- Lemma 6.1: an open neighborhood of full-column-rank frames carrying a
smoothly selected rank-two Hermitian kernel witness in `Σ`.

Smoothness is recorded entrywise, which is equivalent to smoothness of the
matrix-valued map in this finite-dimensional matrix space. -/
theorem lemma61_open_neighborhood_of_noninjective_frames :
    ∃ U : Set (Lemma61FrameSpace (κ := κ)),
      IsOpen U ∧ lemma61BaseFrame (κ := κ) ∈ U ∧
      ∃ Q : Lemma61FrameSpace (κ := κ) →
          Matrix (AmbientIndex κ) (AmbientIndex κ) ℂ,
        Q (lemma61BaseFrame (κ := κ)) = tangentQ₀ ∧
        (∀ i j, ContDiffAt ℝ ∞ (fun A ↦ Q A i j)
          (lemma61BaseFrame (κ := κ))) ∧
        ∀ A ∈ U,
          Sigma (Q A) ∧ Lemma61FullColumnRank A ∧
            Lemma61RankTwoKernelWitness A (Q A) := by
  obtain ⟨q, hq0, hqSmooth, hEq⟩ :=
    lemma61_implicitFunction_core (κ := κ)
      lemma61_partial_fderiv_isInvertible
  let Q : Lemma61FrameSpace (κ := κ) →
      Matrix (AmbientIndex κ) (AmbientIndex κ) ℂ :=
    fun A ↦ lemma61SliceParam (q A)
  have hQ0 : Q (lemma61BaseFrame (κ := κ)) = tangentQ₀ := by
    simp [Q, hq0]
  have hQSmooth :
      ∀ i j, ContDiffAt ℝ ∞ (fun A ↦ Q A i j)
        (lemma61BaseFrame (κ := κ)) := by
    intro i j
    exact (contDiff_lemma61SliceParam_entry (κ := κ) i j).contDiffAt.comp
      (lemma61BaseFrame (κ := κ)) hqSmooth
  have hqContinuous :
      Filter.Tendsto q (𝓝 (lemma61BaseFrame (κ := κ))) (𝓝 0) :=
    by
      rw [show (0 : Lemma61SliceCoordinates (κ := κ)) =
        q (lemma61BaseFrame (κ := κ)) from hq0.symm]
      exact hqSmooth.continuousAt
  have hSigma :
      ∀ᶠ A in 𝓝 (lemma61BaseFrame (κ := κ)),
        Sigma (Q A) := by
    exact hqContinuous.eventually
      (eventually_lemma61SliceParam_mem_sigma (κ := κ))
  have hgood :
      ∀ᶠ A in 𝓝 (lemma61BaseFrame (κ := κ)),
        Sigma (Q A) ∧ Lemma61FullColumnRank A ∧
          Lemma61RankTwoKernelWitness A (Q A) := by
    filter_upwards [hSigma, eventually_lemma61FullColumnRank, hEq]
      with A hs hf he
    exact ⟨hs, hf,
      lemma61RankTwoKernelWitness_of_sigma_equation hs he⟩
  obtain ⟨U, hUsub, hUopen, hbaseU⟩ := mem_nhds_iff.mp hgood
  exact ⟨U, hUopen, hbaseU, Q, hQ0, hQSmooth,
    fun A hA ↦ hUsub hA⟩

end ImplicitEquation

end

end PhaseRetrieval
