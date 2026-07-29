import PhaseRetrieval._02_Slice

/-!
# The punctured null cone of `Q₀`

This file defines the null cone

`S = {φ | φᴴ Q₀ φ = 0}`

and its punctured version `Sᵒ = S \ {0}`.
-/

open Matrix

namespace PhaseRetrieval

section NullCone

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The Hermitian quadratic form `φᴴ Q₀ φ`. -/
def nullConeQuadratic
    (φ : AmbientIndex κ → ℂ) : ℂ :=
  ∑ i, ∑ j, star (φ i) * tangentQ₀ i j * φ j

/-- The null (or zero) cone `S` of `Q₀`. -/
def zeroCone : Set (AmbientIndex κ → ℂ) :=
  {φ | nullConeQuadratic φ = 0}

/-- The punctured null cone `Sᵒ = S \ {0}`. -/
def puncturedZeroCone : Set (AmbientIndex κ → ℂ) :=
  zeroCone \ {0}

/-- An ASCII-safe Lean name for the paper's notation `Sᵒ`. -/
abbrev S_circ : Set (AmbientIndex κ → ℂ) :=
  puncturedZeroCone

omit [DecidableEq κ] in
@[simp] theorem mem_zeroCone_iff
    (φ : AmbientIndex κ → ℂ) :
    φ ∈ zeroCone ↔ nullConeQuadratic φ = 0 := by
  rfl

omit [DecidableEq κ] in
@[simp] theorem mem_puncturedZeroCone_iff
    (φ : AmbientIndex κ → ℂ) :
    φ ∈ puncturedZeroCone ↔
      nullConeQuadratic φ = 0 ∧ φ ≠ 0 := by
  simp [puncturedZeroCone, zeroCone]

omit [DecidableEq κ] in
@[simp] theorem zero_not_mem_puncturedZeroCone :
    (0 : AmbientIndex κ → ℂ) ∉ puncturedZeroCone := by
  simp

omit [DecidableEq κ] in
/-- In the splitting `ℂ² ⊕ ℂᵏ`, the null equation only involves the first
two coordinates. -/
theorem nullConeQuadratic_eq
    (φ : AmbientIndex κ → ℂ) :
    nullConeQuadratic φ =
      star (φ (Sum.inl supportZero)) * φ (Sum.inl supportZero) -
        star (φ (Sum.inl supportOne)) * φ (Sum.inl supportOne) := by
  classical
  simp [nullConeQuadratic, tangentQ₀, tangentBase,
    Fintype.sum_sum_type, supportZero, supportOne]
  ring

omit [DecidableEq κ] in
theorem mem_puncturedZeroCone_iff_coordinates
    (φ : AmbientIndex κ → ℂ) :
    φ ∈ puncturedZeroCone ↔
      star (φ (Sum.inl supportZero)) * φ (Sum.inl supportZero) =
        star (φ (Sum.inl supportOne)) * φ (Sum.inl supportOne) ∧
      φ ≠ 0 := by
  rw [mem_puncturedZeroCone_iff, nullConeQuadratic_eq]
  simp only [sub_eq_zero]

end NullCone

end PhaseRetrieval
