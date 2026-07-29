import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Lemma 3.1: tangent space at `Q₀`

We use the splitting `ℂ² ⊕ ℂᵏ`, where `k = M - 2`, and put
`Q₀ = diag(1, -1, 0)`.  The tangent space is defined intrinsically, as the
velocities of differentiable curves in the rank-two Hermitian stratum.
-/

set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false

open scoped ComplexConjugate
open Matrix
open Topology

namespace PhaseRetrieval

section TangentSpace

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

abbrev AmbientIndex (κ : Type*) := Fin 2 ⊕ κ

/-- The nonsingular part of `Q₀`. -/
def tangentBase : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 : ℂ), 0; 0, -1]

/-- The point `Q₀ = diag(1,-1,0)` in the support/kernel splitting. -/
def tangentQ₀ : Matrix (AmbientIndex κ) (AmbientIndex κ) ℂ :=
  Matrix.fromBlocks tangentBase 0 0 0

/-- A velocity, encoded as a continuous real-linear map out of the parameter line. -/
noncomputable def velocityMap
    (H : Matrix (AmbientIndex κ) (AmbientIndex κ) ℂ) :
    ℝ →L[ℝ] Matrix (AmbientIndex κ) (AmbientIndex κ) ℂ :=
  (1 : ℝ →L[ℝ] ℝ).smulRight H

/-- The curve-defined real tangent space to the rank-exactly-two Hermitian stratum at `Q₀`. -/
def RankTwoTangentAtQ₀
    (H : Matrix (AmbientIndex κ) (AmbientIndex κ) ℂ) : Prop :=
  H.IsHermitian ∧
    ∃ γ : ℝ → Matrix (AmbientIndex κ) (AmbientIndex κ) ℂ, ∃ ε : ℝ,
      0 < ε ∧
      γ 0 = tangentQ₀ ∧
      HasFDerivAt γ (velocityMap H) 0 ∧
      ∀ t, |t| < ε → (γ t).IsHermitian ∧ (γ t).rank = 2

/-- The block space appearing in Lemma 3.1. -/
def TangentBlockForm
    (H : Matrix (AmbientIndex κ) (AmbientIndex κ) ℂ) : Prop :=
  ∃ (P : Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix κ (Fin 2) ℂ),
    P.IsHermitian ∧ H = Matrix.fromBlocks P Bᴴ B 0

noncomputable def matrixEntryCLM {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (i : ι) (j : ι') : Matrix ι ι' ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.proj j : (ι' → ℂ) →L[ℝ] ℂ).comp
    (ContinuousLinearMap.proj i : (ι → ι' → ℂ) →L[ℝ] (ι' → ℂ))

lemma hasFDerivAt_entry {γ : ℝ → Matrix (AmbientIndex κ) (AmbientIndex κ) ℂ}
    {H : Matrix (AmbientIndex κ) (AmbientIndex κ) ℂ}
    (hγ : HasFDerivAt γ (velocityMap H) 0) (i j : AmbientIndex κ) :
    HasFDerivAt (fun t ↦ γ t i j)
      ((1 : ℝ →L[ℝ] ℝ).smulRight (H i j)) 0 := by
  have hi := hasFDerivAt_pi'.mp hγ i
  have hij := hasFDerivAt_pi'.mp hi j
  apply hij.congr_fderiv
  ext
  simp only [velocityMap, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.smulRight_apply,
    one_apply_eq_self]
  rfl

def supportZero : Fin 2 := ⟨0, by omega⟩
def supportOne : Fin 2 := ⟨1, by omega⟩

def minorIndex (a : κ) (i : Fin 3) : AmbientIndex κ :=
  ![Sum.inl (β := κ) supportZero, Sum.inl (β := κ) supportOne,
    Sum.inr (α := Fin 2) a] i

@[simp] lemma minorIndex_zero (a : κ) : minorIndex a 0 = Sum.inl supportZero := rfl
@[simp] lemma minorIndex_one (a : κ) : minorIndex a 1 = Sum.inl supportOne := rfl
@[simp] lemma minorIndex_two (a : κ) : minorIndex a 2 = Sum.inr a := rfl

lemma det_eq_zero_of_rank_le_two (A : Matrix (Fin 3) (Fin 3) ℂ)
    (hA : A.rank ≤ 2) : A.det = 0 := by
  by_contra hdet
  have hli : LinearIndependent ℂ A.col :=
    Matrix.linearIndependent_cols_of_det_ne_zero hdet
  have hrank : A.rank = 3 := by
    have hunitDet : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
    have hunitA : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr hunitDet
    simpa using Matrix.rank_of_isUnit A hunitA
  omega

lemma selected_minor_eventually_zero
    {γ : ℝ → Matrix (AmbientIndex κ) (AmbientIndex κ) ℂ} {ε : ℝ}
    (hε : 0 < ε)
    (hstratum : ∀ t, |t| < ε → (γ t).IsHermitian ∧ (γ t).rank = 2)
    (a b : κ) :
    ∀ᶠ t in 𝓝 0,
      ((γ t).submatrix (minorIndex a) (minorIndex b)).det = 0 := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with t ht
  apply det_eq_zero_of_rank_le_two
  exact (Matrix.rank_submatrix_le _ _ _).trans_eq (hstratum t (by simpa [Real.dist_eq] using ht)).2

lemma selected_minor_hasFDerivAt
    {γ : ℝ → Matrix (AmbientIndex κ) (AmbientIndex κ) ℂ}
    {H : Matrix (AmbientIndex κ) (AmbientIndex κ) ℂ}
    (hzero : γ 0 = tangentQ₀)
    (hγ : HasFDerivAt γ (velocityMap H) 0)
    (a b : κ) :
    HasFDerivAt
      (fun t ↦ ((γ t).submatrix (minorIndex a) (minorIndex b)).det)
      ((1 : ℝ →L[ℝ] ℝ).smulRight (-H (Sum.inr a) (Sum.inr b))) 0 := by
  let f : Fin 3 → Fin 3 → ℝ → ℂ :=
    fun i j t ↦ γ t (minorIndex a i) (minorIndex b j)
  have hf (i j : Fin 3) :
      HasFDerivAt (f i j)
        ((1 : ℝ →L[ℝ] ℝ).smulRight
          (H (minorIndex a i) (minorIndex b j))) 0 :=
    hasFDerivAt_entry hγ _ _
  have hcalc :=
    ((((hf 0 0).mul (hf 1 1)).mul (hf 2 2)).sub
      (((hf 0 0).mul (hf 1 2)).mul (hf 2 1))).sub
      (((hf 0 1).mul (hf 1 0)).mul (hf 2 2)) |>.add
      (((hf 0 1).mul (hf 1 2)).mul (hf 2 0)) |>.add
      (((hf 0 2).mul (hf 1 0)).mul (hf 2 1)) |>.sub
      (((hf 0 2).mul (hf 1 1)).mul (hf 2 0))
  simp [f, hzero, tangentQ₀, tangentBase, supportZero, supportOne] at hcalc
  have hcalc' := hcalc.congr_fderiv (g' :=
      ((1 : ℝ →L[ℝ] ℝ).smulRight (-H (Sum.inr a) (Sum.inr b)))) (by
    ext
    simp)
  let g : ℝ → ℂ :=
    (((f 0 0 * f 1 1) * f 2 2 - (f 0 0 * f 1 2) * f 2 1) -
      (f 0 1 * f 1 0) * f 2 2 + (f 0 1 * f 1 2) * f 2 0) +
      (f 0 2 * f 1 0) * f 2 1 - (f 0 2 * f 1 1) * f 2 0
  have hfun :
      (fun t ↦ ((γ t).submatrix (minorIndex a) (minorIndex b)).det) = g := by
    funext t
    simp only [g, f, Matrix.det_fin_three, Matrix.submatrix_apply]
    rfl
  rw [hfun]
  exact hcalc'

lemma tangent_lowerRight_eq_zero
    {H : Matrix (AmbientIndex κ) (AmbientIndex κ) ℂ}
    (hH : RankTwoTangentAtQ₀ H) :
    ∀ a b : κ, H (Sum.inr a) (Sum.inr b) = 0 := by
  obtain ⟨-, γ, ε, hε, hzero, hγ, hstratum⟩ := hH
  intro a b
  have hminor :=
    selected_minor_hasFDerivAt hzero hγ a b
  have heq :
      (fun t ↦ ((γ t).submatrix (minorIndex a) (minorIndex b)).det)
        =ᶠ[𝓝 0] (fun _ ↦ 0) :=
    selected_minor_eventually_zero hε hstratum a b
  have hzeroDeriv :
      HasFDerivAt
        (fun t ↦ ((γ t).submatrix (minorIndex a) (minorIndex b)).det)
        (0 : ℝ →L[ℝ] ℂ) 0 :=
    (hasFDerivAt_const (x := (0 : ℝ)) (c := (0 : ℂ))).congr_of_eventuallyEq heq
  have hmaps :
      ((1 : ℝ →L[ℝ] ℝ).smulRight (-H (Sum.inr a) (Sum.inr b))) = 0 :=
    hminor.unique hzeroDeriv
  have := DFunLike.congr_fun hmaps 1
  simpa using this

lemma tangent_implies_blockForm
    {H : Matrix (AmbientIndex κ) (AmbientIndex κ) ℂ}
    (hH : RankTwoTangentAtQ₀ H) :
    TangentBlockForm H := by
  classical
  refine ⟨H.toBlocks₁₁, H.toBlocks₂₁, ?_, ?_⟩
  · have hHerm := hH.1
    rw [Matrix.IsHermitian] at hHerm ⊢
    ext i j
    have hentry :=
      congr_fun (congr_fun hHerm (Sum.inl i)) (Sum.inl j)
    simpa [Matrix.toBlocks₁₁] using hentry
  · ext i j
    rcases i with i | i <;> rcases j with j | j
    · rfl
    · have hentry := congr_fun (congr_fun hH.1 (Sum.inl i)) (Sum.inr j)
      simpa [Matrix.IsHermitian, Matrix.toBlocks₂₁] using hentry.symm
    · rfl
    · simp [tangent_lowerRight_eq_zero hH i j]

def tangentCore (P : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  tangentBase + (t : ℂ) • P

def tangentC (B : Matrix κ (Fin 2) ℂ) : Matrix κ (Fin 2) ℂ :=
  B * tangentBase

def tangentFactor (B : Matrix κ (Fin 2) ℂ) (t : ℝ) :
    Matrix (AmbientIndex κ) (Fin 2) ℂ
  | Sum.inl i, j => (1 : Matrix (Fin 2) (Fin 2) ℂ) i j
  | Sum.inr a, j => (t : ℂ) * tangentC B a j

def tangentCurve (P : Matrix (Fin 2) (Fin 2) ℂ)
    (B : Matrix κ (Fin 2) ℂ) (t : ℝ) :
    Matrix (AmbientIndex κ) (AmbientIndex κ) ℂ :=
  tangentFactor B t * tangentCore P t * (tangentFactor B t)ᴴ

lemma tangentBase_mul_self : tangentBase * tangentBase = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tangentBase, Matrix.mul_apply]

lemma tangentBase_isHermitian : tangentBase.IsHermitian := by
  rw [Matrix.IsHermitian]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tangentBase]

lemma tangentCore_isHermitian {P : Matrix (Fin 2) (Fin 2) ℂ}
    (hP : P.IsHermitian) (t : ℝ) :
    (tangentCore P t).IsHermitian := by
  exact tangentBase_isHermitian.add
    (hP.smul (by simp : star (t : ℂ) = (t : ℂ)))

lemma tangentCurve_isHermitian {P : Matrix (Fin 2) (Fin 2) ℂ}
    (hP : P.IsHermitian) (B : Matrix κ (Fin 2) ℂ) (t : ℝ) :
    (tangentCurve P B t).IsHermitian :=
  Matrix.isHermitian_mul_mul_conjTranspose (tangentFactor B t)
    (tangentCore_isHermitian hP t)

lemma tangentCurve_zero (P : Matrix (Fin 2) (Fin 2) ℂ)
    (B : Matrix κ (Fin 2) ℂ) :
    tangentCurve P B 0 = tangentQ₀ := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · fin_cases i <;> fin_cases j <;>
      norm_num [tangentCurve, tangentFactor, tangentCore, tangentQ₀,
        tangentBase, Matrix.mul_apply, Matrix.one_apply]
  · simp [tangentCurve, tangentFactor, tangentCore, tangentQ₀,
      Matrix.mul_apply]
  · simp [tangentCurve, tangentFactor, tangentCore, tangentQ₀,
      Matrix.mul_apply]
  · simp [tangentCurve, tangentFactor, tangentCore, tangentQ₀,
      Matrix.mul_apply]

@[fun_prop]
lemma hasFDerivAt_realCast (x : ℝ) :
    HasFDerivAt (fun t : ℝ ↦ (t : ℂ)) Complex.ofRealCLM x := by
  convert (Complex.ofRealCLM.hasFDerivAt (x := x)) using 1
  funext t
  exact (Complex.ofRealCLM_apply t).symm

def tangentQuadratic (P : Matrix (Fin 2) (Fin 2) ℂ)
    (B : Matrix κ (Fin 2) ℂ) :
    Matrix (AmbientIndex κ) (AmbientIndex κ) ℂ :=
  fun i j =>
    match i, j with
    | Sum.inl _, Sum.inl _ => 0
    | Sum.inl i, Sum.inr b => (P * (tangentC B)ᴴ) i b
    | Sum.inr a, Sum.inl j => (tangentC B * P) a j
    | Sum.inr a, Sum.inr b => (tangentC B * tangentBase * (tangentC B)ᴴ) a b

def tangentCubic (P : Matrix (Fin 2) (Fin 2) ℂ)
    (B : Matrix κ (Fin 2) ℂ) :
    Matrix (AmbientIndex κ) (AmbientIndex κ) ℂ :=
  fun i j =>
    match i, j with
    | Sum.inr a, Sum.inr b => (tangentC B * P * (tangentC B)ᴴ) a b
    | _, _ => 0

lemma tangentCurve_polynomial
    (P : Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix κ (Fin 2) ℂ) :
    tangentCurve P B =
      fun t ↦ tangentQ₀ +
        t • Matrix.fromBlocks P Bᴴ B 0 +
        t ^ 2 • tangentQuadratic P B +
        t ^ 3 • tangentCubic P B := by
  funext t
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · fin_cases i <;> fin_cases j <;>
      simp [tangentCurve, tangentFactor, tangentCore, tangentBase,
        tangentQ₀, tangentQuadratic, tangentCubic, Matrix.mul_apply]
  · fin_cases i <;>
      simp [tangentCurve, tangentFactor, tangentCore, tangentC, tangentBase,
        tangentQ₀, tangentQuadratic, tangentCubic, Matrix.mul_apply] <;> ring
  · fin_cases j <;>
      simp [tangentCurve, tangentFactor, tangentCore, tangentC, tangentBase,
        tangentQ₀, tangentQuadratic, tangentCubic, Matrix.mul_apply] <;> ring
  · simp [tangentCurve, tangentFactor, tangentCore, tangentBase,
      tangentQ₀, tangentQuadratic, tangentCubic, Matrix.mul_apply]
    ring

lemma tangentCurve_hasFDerivAt
    (P : Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix κ (Fin 2) ℂ) :
    HasFDerivAt (tangentCurve P B)
      (velocityMap (Matrix.fromBlocks P Bᴴ B 0)) 0 := by
  rw [tangentCurve_polynomial]
  apply hasFDerivAt_pi''
  intro i
  apply hasFDerivAt_pi''
  intro j
  have hconst :
      HasFDerivAt (fun _ : ℝ ↦ tangentQ₀ i j) (0 : ℝ →L[ℝ] ℂ) 0 :=
    hasFDerivAt_const (x := (0 : ℝ)) (c := tangentQ₀ i j)
  have hlin :=
    (hasFDerivAt_realCast (0 : ℝ)).mul_const
      (Matrix.fromBlocks P Bᴴ B 0 i j)
  have hquad :=
    ((hasFDerivAt_realCast (0 : ℝ)).pow 2).mul_const
      (tangentQuadratic P B i j)
  have hcubic :=
    ((hasFDerivAt_realCast (0 : ℝ)).pow 3).mul_const
      (tangentCubic P B i j)
  let scalarCurve : ℝ → ℂ :=
    fun x ↦ tangentQ₀ i j +
      (x : ℂ) * Matrix.fromBlocks P Bᴴ B 0 i j +
      (x : ℂ) ^ 2 * tangentQuadratic P B i j +
      (x : ℂ) ^ 3 * tangentCubic P B i j
  have hsum := ((hconst.add hlin).add hquad).add hcubic
  have hfun :
      (fun x : ℝ ↦
        ((tangentQ₀ + x • Matrix.fromBlocks P Bᴴ B 0 +
          x ^ 2 • tangentQuadratic P B + x ^ 3 • tangentCubic P B :
            Matrix (AmbientIndex κ) (AmbientIndex κ) ℂ) i j)) =
        scalarCurve := by
    funext x
    simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, scalarCurve]
    norm_cast
  rw [hfun]
  change HasFDerivAt scalarCurve
    ((ContinuousLinearMap.proj j : (AmbientIndex κ → ℂ) →L[ℝ] ℂ).comp
      ((ContinuousLinearMap.proj i :
          Matrix (AmbientIndex κ) (AmbientIndex κ) ℂ →L[ℝ]
            (AmbientIndex κ → ℂ)).comp
        (velocityMap (Matrix.fromBlocks P Bᴴ B 0)))) 0
  apply hsum.congr_fderiv
  ext
  simp [velocityMap, Complex.ofRealCLM_apply]
  symm
  change (1 : ℝ) • Matrix.fromBlocks P Bᴴ B 0 i j =
    Matrix.fromBlocks P Bᴴ B 0 i j
  exact one_smul ℝ _

lemma tangentCurve_topLeft
    (P : Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix κ (Fin 2) ℂ) (t : ℝ) :
    (tangentCurve P B t).submatrix Sum.inl Sum.inl = tangentCore P t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tangentCurve, tangentFactor, tangentCore, tangentBase,
      Matrix.mul_apply, Matrix.one_apply]

lemma tangentCurve_rank_le_two
    (P : Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix κ (Fin 2) ℂ) (t : ℝ) :
    (tangentCurve P B t).rank ≤ 2 := by
  calc
    (tangentCurve P B t).rank
        ≤ (tangentFactor B t * tangentCore P t).rank :=
      Matrix.rank_mul_le_left _ _
    _ ≤ (tangentCore P t).rank := Matrix.rank_mul_le_right _ _
    _ ≤ 2 := Matrix.rank_le_width _

lemma tangentCurve_rank_eq_two_of_det_ne_zero
    (P : Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix κ (Fin 2) ℂ) (t : ℝ)
    (hdet : (tangentCore P t).det ≠ 0) :
    (tangentCurve P B t).rank = 2 := by
  have hunitDet : IsUnit (tangentCore P t).det :=
    isUnit_iff_ne_zero.mpr hdet
  have hunitCore : IsUnit (tangentCore P t) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr hunitDet
  have hcoreRank : (tangentCore P t).rank = 2 := by
    simpa using Matrix.rank_of_isUnit (tangentCore P t) hunitCore
  apply le_antisymm (tangentCurve_rank_le_two P B t)
  calc
    2 = (tangentCore P t).rank := hcoreRank.symm
    _ = ((tangentCurve P B t).submatrix Sum.inl Sum.inl).rank :=
      congrArg Matrix.rank (tangentCurve_topLeft P B t).symm
    _ ≤ (tangentCurve P B t).rank := Matrix.rank_submatrix_le _ _ _

lemma tangentCore_det_zero_ne
    (P : Matrix (Fin 2) (Fin 2) ℂ) :
    (tangentCore P 0).det ≠ 0 := by
  norm_num [tangentCore, tangentBase, Matrix.det_fin_two]

lemma tangentCore_det_continuousAt
    (P : Matrix (Fin 2) (Fin 2) ℂ) :
    ContinuousAt (fun t : ℝ ↦ (tangentCore P t).det) 0 := by
  simp only [tangentCore, Matrix.det_fin_two, Matrix.add_apply,
    Matrix.smul_apply]
  fun_prop

lemma blockForm_implies_tangent
    {H : Matrix (AmbientIndex κ) (AmbientIndex κ) ℂ}
    (hH : TangentBlockForm H) :
    RankTwoTangentAtQ₀ H := by
  classical
  obtain ⟨P, B, hP, rfl⟩ := hH
  constructor
  · apply Matrix.IsHermitian.ext
    intro i j
    rcases i with i | i <;> rcases j with j | j
    · exact hP.apply i j
    · simp
    · simp
    · simp
  · have hevent :
        ∀ᶠ t in 𝓝 (0 : ℝ), (tangentCore P t).det ≠ 0 :=
      (tangentCore_det_continuousAt P).eventually_ne
        (tangentCore_det_zero_ne P)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hevent
    refine ⟨tangentCurve P B, ε, hε, tangentCurve_zero P B,
      tangentCurve_hasFDerivAt P B, ?_⟩
    intro t ht
    refine ⟨tangentCurve_isHermitian hP B t,
      tangentCurve_rank_eq_two_of_det_ne_zero P B t ?_⟩
    exact hball (by simpa [Real.dist_eq] using ht)

/-- Lemma 3.1 (tangent space at `Q₀`): the intrinsic curve tangent space is
exactly the block space `[[P, Bᴴ], [B, 0]]` with `P` Hermitian. -/
theorem tangent_space_at_Q₀
    (H : Matrix (AmbientIndex κ) (AmbientIndex κ) ℂ) :
    RankTwoTangentAtQ₀ H ↔ TangentBlockForm H :=
  ⟨tangent_implies_blockForm, blockForm_implies_tangent⟩

/-- The four-real-dimensional space of Hermitian `2 × 2` matrices. -/
noncomputable def hermitianTwoSubmodule :
    Submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ) where
  carrier := {P | P.IsHermitian}
  zero_mem' := Matrix.isHermitian_zero
  add_mem' hP hQ := hP.add hQ
  smul_mem' r P hP := by
    apply Matrix.IsHermitian.ext
    intro i j
    simpa [Matrix.smul_apply, Complex.real_smul] using congrArg (fun z : ℂ ↦ (r : ℂ) * z)
      (hP.apply i j)

noncomputable def hermitianTwoEquiv :
    hermitianTwoSubmodule ≃ₗ[ℝ] (ℝ × ℝ × ℂ) where
  toFun P := ((P.1 0 0).re, (P.1 1 1).re, P.1 0 1)
  invFun c :=
    ⟨!![(c.1 : ℂ), c.2.2; star c.2.2, (c.2.1 : ℂ)], by
      apply Matrix.IsHermitian.ext
      intro i j
      fin_cases i <;> fin_cases j <;> simp⟩
  map_add' P Q := by
    ext <;> simp [Matrix.add_apply]
  map_smul' r P := by
    ext <;> simp [Matrix.smul_apply, Complex.real_smul]
  left_inv P := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j
    · apply Complex.ext
      · simp
      · have h := P.2.apply 0 0
        have hi := congrArg Complex.im h
        have hi' : -(P.1 0 0).im = (P.1 0 0).im := by simpa using hi
        simp
        linarith
    · simp
    · simpa using P.2.apply 1 0
    · apply Complex.ext
      · simp
      · have h := P.2.apply 1 1
        have hi := congrArg Complex.im h
        have hi' : -(P.1 1 1).im = (P.1 1 1).im := by simpa using hi
        simp
        linarith
  right_inv c := by
    ext <;> simp

theorem finrank_hermitianTwoSubmodule :
    Module.finrank ℝ hermitianTwoSubmodule = 4 := by
  rw [LinearEquiv.finrank_eq hermitianTwoEquiv, Module.finrank_prod,
    Module.finrank_prod, Module.finrank_self, Complex.finrank_real_complex]

/-- Parameter space for the block tangent vectors `(P,B)`. -/
abbrev TangentParameters (κ : Type*) [Fintype κ] [DecidableEq κ] :=
  hermitianTwoSubmodule × Matrix κ (Fin 2) ℂ

/-- The real dimension count in Lemma 3.1. -/
theorem finrank_tangentParameters :
    Module.finrank ℝ (TangentParameters κ) = 4 + 4 * Fintype.card κ := by
  rw [Module.finrank_prod, finrank_hermitianTwoSubmodule,
    show Module.finrank ℝ (Matrix κ (Fin 2) ℂ) =
      Module.finrank ℝ (κ → Fin 2 → ℂ) from rfl]
  rw [Module.finrank_pi_fintype, Module.finrank_pi_fintype,
    Complex.finrank_real_complex]
  simp
  ring

noncomputable def tangentParameterMap :
    TangentParameters κ →ₗ[ℝ]
      Matrix (AmbientIndex κ) (AmbientIndex κ) ℂ where
  toFun p := Matrix.fromBlocks p.1.1 p.2ᴴ p.2 0
  map_add' p q := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.add_apply]
  map_smul' r p := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.smul_apply, Complex.real_smul]

lemma tangentParameterMap_injective :
    Function.Injective (tangentParameterMap (κ := κ)) := by
  intro p q hpq
  apply Prod.ext
  · apply Subtype.ext
    ext i j
    have h := congr_fun (congr_fun hpq (Sum.inl i)) (Sum.inl j)
    simpa [tangentParameterMap] using h
  · ext a j
    have h := congr_fun (congr_fun hpq (Sum.inr a)) (Sum.inl j)
    simpa [tangentParameterMap] using h

/-- The real-linear block tangent space.  By `tangent_space_at_Q₀`, its
underlying set is the intrinsic curve-defined tangent space. -/
noncomputable def tangentBlockSubmodule :
    Submodule ℝ (Matrix (AmbientIndex κ) (AmbientIndex κ) ℂ) :=
  LinearMap.range (tangentParameterMap (κ := κ))

lemma mem_tangentBlockSubmodule_iff (H :
    Matrix (AmbientIndex κ) (AmbientIndex κ) ℂ) :
    H ∈ tangentBlockSubmodule (κ := κ) ↔ TangentBlockForm H := by
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p.1.1, p.2, p.1.2, rfl⟩
  · rintro ⟨P, B, hP, rfl⟩
    exact ⟨(⟨P, hP⟩, B), rfl⟩

/-- The dimension assertion of Lemma 3.1. -/
theorem finrank_tangentBlockSubmodule :
    Module.finrank ℝ (tangentBlockSubmodule (κ := κ)) =
      4 + 4 * Fintype.card κ := by
  change Module.finrank ℝ (LinearMap.range (tangentParameterMap (κ := κ))) =
    4 + 4 * Fintype.card κ
  have hrankNullity :=
    (tangentParameterMap (κ := κ)).finrank_range_add_finrank_ker
  rw [LinearMap.ker_eq_bot.mpr tangentParameterMap_injective,
    finrank_bot, add_zero, finrank_tangentParameters] at hrankNullity
  exact hrankNullity

theorem tangent_dimension_eq_four_M_sub_four :
    4 + 4 * Fintype.card κ =
      4 * (Fintype.card κ + 2) - 4 := by
  omega

end TangentSpace

end PhaseRetrieval
