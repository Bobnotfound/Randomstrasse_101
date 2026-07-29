import PhaseRetrieval._08_Lemma61
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef

/-! Core phase-retrieval algebra and the bridges from the numbered geometric lemmas. -/

/-!
# Lemma 2.1: the rank-two Hermitian criterion

This file formalizes both assertions of Lemma 2.1 from the supplied paper:

* phase-retrieval injectivity is equivalent to the absence of a nonzero
  Hermitian kernel matrix of rank at most two;
* for a full-column-rank sensing frame, a witness may be chosen indefinite
  and of rank exactly two.

The proof treats arbitrary low-rank Hermitian matrices.  It uses the spectral
theorem only for the genuinely indefinite case; positive and negative
semidefinite witnesses are handled through their kernels.
-/

set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

open scoped ComplexConjugate
open scoped ComplexOrder
open scoped ContDiff
open Matrix

namespace PhaseRetrieval

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

lemma neg_posSemidef_iff_eigenvalues_nonpos {Q : Matrix κ κ ℂ}
    (hQ : Q.IsHermitian) :
    (-Q).PosSemidef ↔ ∀ i, hQ.eigenvalues i ≤ 0 := by
  classical
  conv_lhs => rw [hQ.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply]
  let U : Matrix κ κ ℂ := ↑hQ.eigenvectorUnitary
  let D : Matrix κ κ ℂ :=
    Matrix.diagonal (RCLike.ofReal ∘ hQ.eigenvalues)
  change (-(U * D * star U)).PosSemidef ↔ _
  rw [show -(U * D * star U) = U * (-D) * star U by simp]
  dsimp only [U]
  have hc :
      ((↑hQ.eigenvectorUnitary : Matrix κ κ ℂ) * (-D) *
        star (↑hQ.eigenvectorUnitary : Matrix κ κ ℂ)).PosSemidef ↔
        (-D).PosSemidef :=
    Matrix.IsUnit.posSemidef_star_right_conjugate_iff
      (U := (↑hQ.eigenvectorUnitary : Matrix κ κ ℂ))
      (x := -D) Unitary.isUnit_coe
  rw [hc]
  change (-D).PosSemidef ↔ _
  rw [show -D = Matrix.diagonal (-(RCLike.ofReal ∘ hQ.eigenvalues)) by
    simp [D]]
  rw [Matrix.posSemidef_diagonal_iff]
  constructor <;> intro h i
  · have hi : (0 : ℂ) ≤ -(hQ.eigenvalues i : ℂ) := by simpa using h i
    have hi' : (hQ.eigenvalues i : ℂ) ≤ 0 := by simpa using hi
    exact_mod_cast hi'
  · have hi : (hQ.eigenvalues i : ℂ) ≤ 0 := by exact_mod_cast h i
    have hi' : (0 : ℂ) ≤ -(hQ.eigenvalues i : ℂ) := by simpa using hi
    simpa using hi'

lemma support_card_le_two {Q : Matrix κ κ ℂ}
    (hQ : Q.IsHermitian) (hrank : Q.rank ≤ 2) :
    (Finset.univ.filter fun i ↦ hQ.eigenvalues i ≠ 0).card ≤ 2 := by
  classical
  rw [hQ.rank_eq_card_non_zero_eigs] at hrank
  rw [Fintype.card_subtype] at hrank
  simpa using hrank

lemma support_eq_pair {e : κ → ℝ} {p n : κ}
    (hp : 0 < e p) (hn : e n < 0)
    (hcard : (Finset.univ.filter fun i ↦ e i ≠ 0).card ≤ 2) :
    Finset.univ.filter (fun i ↦ e i ≠ 0) = {p, n} := by
  classical
  have hpn : p ≠ n := by
    intro h
    subst n
    exact (not_lt_of_ge hp.le) hn
  have hsub :
      ({p, n} : Finset κ) ⊆ Finset.univ.filter (fun i ↦ e i ≠ 0) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · simp [ne_of_gt hp]
    · simp [ne_of_lt hn]
  have heq := Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_pair hpn]
    exact hcard)
  exact heq.symm

def lift (x : κ → ℂ) : Matrix κ κ ℂ :=
  Matrix.vecMulVec x (star x)

def amplitude (φ x : κ → ℂ) : ℂ :=
  star φ ⬝ᵥ x

def evaluate (φ : κ → ℂ) (Q : Matrix κ κ ℂ) : ℂ :=
  ∑ i, ∑ j, star (φ i) * Q i j * φ j

lemma evaluate_eq_dotProduct_mulVec (φ : κ → ℂ) (Q : Matrix κ κ ℂ) :
    evaluate φ Q = star φ ⬝ᵥ (Q *ᵥ φ) := by
  simp [evaluate, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

lemma evaluate_lift (φ x : κ → ℂ) :
    evaluate φ (lift x) = star (amplitude φ x) * amplitude φ x := by
  rw [evaluate_eq_dotProduct_mulVec]
  simp only [lift, Matrix.vecMulVec_mulVec, dotProduct_smul, amplitude,
    op_smul_eq_smul, smul_eq_mul]
  rw [star_dotProduct]

lemma amplitude_mulVec_eq_zero {Q : Matrix κ κ ℂ} (hQ : Q.IsHermitian)
    {φ v : κ → ℂ} (hzero : Q *ᵥ φ = 0) :
    amplitude φ (Q *ᵥ v) = 0 := by
  rw [amplitude, dotProduct_mulVec, ← hQ, vecMul_conjTranspose]
  simp [hzero]

lemma psd_kernel_yields_null_signal {ι : Type*} {Φ : ι → κ → ℂ}
    {Q : Matrix κ κ ℂ} (hQ : Q.PosSemidef) (hne : Q ≠ 0)
    (hker : ∀ r, evaluate (Φ r) Q = 0) :
    ∃ x : κ → ℂ, x ≠ 0 ∧ ∀ r, amplitude (Φ r) x = 0 := by
  classical
  have hv : ∃ v : κ → ℂ, Q *ᵥ v ≠ 0 := by
    by_contra h
    simp only [not_exists, not_ne_iff] at h
    apply hne
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    simpa using h v
  obtain ⟨v, hv⟩ := hv
  refine ⟨Q *ᵥ v, hv, ?_⟩
  intro r
  apply amplitude_mulVec_eq_zero hQ.isHermitian
  apply (hQ.dotProduct_mulVec_zero_iff (Φ r)).mp
  rw [← evaluate_eq_dotProduct_mulVec]
  exact hker r

lemma lift_sqrt_smul (u : κ → ℂ) {t : ℝ} (ht : 0 ≤ t) :
    lift ((Real.sqrt t : ℂ) • u) = (t : ℂ) • lift u := by
  ext i j
  change ((Real.sqrt t : ℂ) * u i) *
      star ((Real.sqrt t : ℂ) * u j) =
    (t : ℂ) * (u i * star (u j))
  rw [star_mul]
  have ha : star (Real.sqrt t : ℂ) = (Real.sqrt t : ℂ) := by simp
  rw [ha]
  have hs : (Real.sqrt t : ℂ) * (Real.sqrt t : ℂ) = (t : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt ht
  calc
    (Real.sqrt t : ℂ) * u i *
        (star u j * (Real.sqrt t : ℂ)) =
      ((Real.sqrt t : ℂ) * (Real.sqrt t : ℂ)) * (u i * star u j) := by ring
    _ = (t : ℂ) * (u i * star u j) := by rw [hs]

lemma eq_two_eigen_lifts {Q : Matrix κ κ ℂ} (hQ : Q.IsHermitian)
    {p n : κ} (hp : 0 < hQ.eigenvalues p) (hn : hQ.eigenvalues n < 0)
    (hrank : Q.rank ≤ 2) :
    Q = (hQ.eigenvalues p : ℂ) • lift (hQ.eigenvectorBasis p) +
      (hQ.eigenvalues n : ℂ) • lift (hQ.eigenvectorBasis n) := by
  classical
  have hs := support_eq_pair hp hn (support_card_le_two hQ hrank)
  have hdot (a b : κ) :
      star (hQ.eigenvectorBasis a).ofLp ⬝ᵥ
          (hQ.eigenvectorBasis b).ofLp =
        if a = b then (1 : ℂ) else 0 := by
    rw [dotProduct_comm]
    rw [← EuclideanSpace.inner_eq_star_dotProduct]
    exact orthonormal_iff_ite.mp hQ.eigenvectorBasis.orthonormal a b
  have hpn : p ≠ n := by
    intro h
    subst n
    exact (not_lt_of_ge hp.le) hn
  apply (Matrix.toLpLin 2 2).injective
  apply Module.Basis.ext hQ.eigenvectorBasis.toBasis
  intro i
  simp only [Matrix.toLpLin_apply, OrthonormalBasis.coe_toBasis]
  rw [hQ.mulVec_eigenvectorBasis]
  by_cases hip : i = p
  · subst i
    simp [lift, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.vecMulVec_mulVec, hdot, hpn.symm]
  by_cases hin : i = n
  · subst i
    simp [lift, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.vecMulVec_mulVec, hdot, hpn]
  have hi0 : hQ.eigenvalues i = 0 := by
    by_contra hi
    have hiS : i ∈ Finset.univ.filter (fun j ↦ hQ.eigenvalues j ≠ 0) := by
      simp [hi]
    rw [hs] at hiS
    simp [hip, hin] at hiS
  simp [hi0, lift, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.vecMulVec_mulVec, hdot, Ne.symm hip, Ne.symm hin]

lemma indefinite_rank_two_decomposition {Q : Matrix κ κ ℂ}
    (hQ : Q.IsHermitian) (hrank : Q.rank ≤ 2)
    (hpos : ¬Q.PosSemidef) (hneg : ¬(-Q).PosSemidef) :
    ∃ x y : κ → ℂ,
      Q.rank = 2 ∧ Q = lift x - lift y ∧ x ≠ 0 ∧ y ≠ 0 := by
  classical
  rw [hQ.posSemidef_iff_eigenvalues_nonneg, Pi.le_def] at hpos
  simp only [not_forall, not_le] at hpos
  obtain ⟨n, hn⟩ := hpos
  rw [neg_posSemidef_iff_eigenvalues_nonpos hQ] at hneg
  simp only [not_forall, not_le] at hneg
  obtain ⟨p, hp⟩ := hneg
  let x : κ → ℂ := (Real.sqrt (hQ.eigenvalues p) : ℂ) • hQ.eigenvectorBasis p
  let y : κ → ℂ := (Real.sqrt (-hQ.eigenvalues n) : ℂ) • hQ.eigenvectorBasis n
  have hp0 : 0 ≤ hQ.eigenvalues p := hp.le
  have hn0 : 0 ≤ -hQ.eigenvalues n := (neg_pos.mpr hn).le
  have hdecomp : Q = lift x - lift y := by
    rw [eq_two_eigen_lifts hQ hp hn hrank]
    rw [lift_sqrt_smul _ hp0, lift_sqrt_smul _ hn0]
    simp
  have hs := support_eq_pair hp hn (support_card_le_two hQ hrank)
  have hpn : p ≠ n := by
    intro h
    subst n
    exact (not_lt_of_ge hp.le) hn
  have hrank2 : Q.rank = 2 := by
    rw [hQ.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
    rw [hs, Finset.card_pair hpn]
  have hxp : x ≠ 0 := by
    intro hx
    have hsqrt : Real.sqrt (hQ.eigenvalues p) ≠ 0 :=
      (Real.sqrt_pos.2 hp).ne'
    have hu : (hQ.eigenvectorBasis p : EuclideanSpace ℂ κ) ≠ 0 :=
      hQ.eigenvectorBasis.orthonormal.ne_zero p
    apply hu
    simpa [x, hsqrt] using hx
  have hyn : y ≠ 0 := by
    intro hy
    have hsqrt : Real.sqrt (-hQ.eigenvalues n) ≠ 0 :=
      (Real.sqrt_pos.2 (neg_pos.mpr hn)).ne'
    have hu : (hQ.eigenvectorBasis n : EuclideanSpace ℂ κ) ≠ 0 :=
      hQ.eigenvectorBasis.orthonormal.ne_zero n
    apply hu
    simpa [y, hsqrt] using hy
  exact ⟨x, y, hrank2, hdecomp, hxp, hyn⟩

def intensity (φ x : κ → ℂ) : ℂ :=
  star (amplitude φ x) * amplitude φ x

def PhaseEquivalent (x y : κ → ℂ) : Prop :=
  lift x = lift y

def GlobalPhaseEquivalent (x y : κ → ℂ) : Prop :=
  ∃ c : ℂ, ‖c‖ = 1 ∧ y = c • x

theorem phaseEquivalent_iff_globalPhase (x y : κ → ℂ) :
    PhaseEquivalent x y ↔ GlobalPhaseEquivalent x y := by
  classical
  constructor
  · intro h
    by_cases hx : x = 0
    · have hy : y = 0 := by
        have hl : lift y = 0 := by simpa [hx, lift] using h.symm
        simpa [lift] using hl
      exact ⟨1, norm_one, by simp [hx, hy]⟩
    obtain ⟨k, hxk⟩ := Function.ne_iff.mp hx
    have hkk := congrFun (congrFun h k) k
    have hyk : y k ≠ 0 := by
      intro hyk
      apply hxk
      have hz : x k * star (x k) = 0 := by
        simpa [lift, Matrix.vecMulVec_apply, hyk] using hkk
      rcases mul_eq_zero.mp hz with hzero | hzero
      · exact hzero
      · simpa using hzero
    let c : ℂ := y k / x k
    have hcoords : y = c • x := by
      funext i
      have hik := congrFun (congrFun h i) k
      have hrel : y i * x k = y k * x i := by
        apply (mul_left_cancel₀ (show star (x k) ≠ 0 by simpa using hxk))
        calc
          star (x k) * (y i * x k) =
              y i * (x k * star (x k)) := by ring
          _ = y i * (y k * star (y k)) := by
            rw [show x k * star (x k) = y k * star (y k) by
              simpa [lift, Matrix.vecMulVec_apply] using hkk]
          _ = y k * (y i * star (y k)) := by ring
          _ = y k * (x i * star (x k)) := by
            rw [show x i * star (x k) = y i * star (y k) by
              simpa [lift, Matrix.vecMulVec_apply] using hik]
          _ = star (x k) * (y k * x i) := by ring
      change y i = (y k / x k) * x i
      rw [div_mul_eq_mul_div]
      exact (eq_div_iff hxk).2 hrel
    have hnormsq : Complex.normSq (x k) = Complex.normSq (y k) := by
      simpa [lift, Matrix.vecMulVec_apply, Complex.mul_conj] using hkk
    have hnorm : ‖y k‖ = ‖x k‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
      simpa [Complex.normSq_eq_norm_sq] using hnormsq.symm
    have hc : ‖c‖ = 1 := by
      dsimp only [c]
      rw [norm_div, hnorm, div_self]
      exact norm_ne_zero_iff.mpr hxk
    exact ⟨c, hc, hcoords⟩
  · rintro ⟨c, hc, rfl⟩
    have hcstar : c * star c = 1 := by
      rw [show c * star c = (Complex.normSq c : ℂ) by
        simpa using Complex.mul_conj c]
      rw [Complex.normSq_eq_norm_sq, hc]
      norm_num
    ext i j
    change x i * star (x j) = (c * x i) * star (c * x j)
    symm
    rw [star_mul]
    calc
      (c * x i) * (star (x j) * star c) =
          (c * star c) * (x i * star (x j)) := by ring
      _ = x i * star (x j) := by rw [hcstar, one_mul]

def PhaseRetrievalInjective {ι : Type*} (Φ : ι → κ → ℂ) : Prop :=
  ∀ ⦃x y : κ → ℂ⦄, (∀ r, intensity (Φ r) x = intensity (Φ r) y) →
    PhaseEquivalent x y

def LowRankHermitianKernelWitness {ι : Type*} (Φ : ι → κ → ℂ)
    (Q : Matrix κ κ ℂ) : Prop :=
  Q.IsHermitian ∧ Q.rank ≤ 2 ∧ Q ≠ 0 ∧ ∀ r, evaluate (Φ r) Q = 0

def FullColumnRank {ι : Type*} (Φ : ι → κ → ℂ) : Prop :=
  ∀ ⦃x : κ → ℂ⦄, (∀ r, amplitude (Φ r) x = 0) → x = 0

lemma evaluate_sub (φ : κ → ℂ) (Q R : Matrix κ κ ℂ) :
    evaluate φ (Q - R) = evaluate φ Q - evaluate φ R := by
  simp only [evaluate, Matrix.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]

lemma evaluate_neg (φ : κ → ℂ) (Q : Matrix κ κ ℂ) :
    evaluate φ (-Q) = -evaluate φ Q := by
  simp [evaluate, Finset.sum_neg_distrib]

omit [Fintype κ] [DecidableEq κ] in
lemma lift_isHermitian (x : κ → ℂ) : (lift x).IsHermitian := by
  ext i j
  simp [lift, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]

lemma rank_sub_le_add_rank (Q R : Matrix κ κ ℂ) :
    (Q - R).rank ≤ Q.rank + R.rank := by
  rw [Matrix.rank]
  have hrange :
      LinearMap.range (Q - R).mulVecLin ≤
        LinearMap.range Q.mulVecLin ⊔ LinearMap.range R.mulVecLin := by
    rintro z ⟨w, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.sub_mulVec]
    exact Submodule.sub_mem_sup
      (LinearMap.mem_range_self Q.mulVecLin w)
      (LinearMap.mem_range_self R.mulVecLin w)
  exact (Submodule.finrank_mono hrange).trans <| by
    simpa only [Matrix.rank] using
      Submodule.finrank_add_le_finrank_add_finrank
        (LinearMap.range Q.mulVecLin) (LinearMap.range R.mulVecLin)

lemma rank_lift_sub_lift_le_two (x y : κ → ℂ) :
    (lift x - lift y).rank ≤ 2 := by
  calc
    (lift x - lift y).rank ≤ (lift x).rank + (lift y).rank :=
      rank_sub_le_add_rank _ _
    _ ≤ 1 + 1 := Nat.add_le_add
      (Matrix.rank_vecMulVec_le x (star x))
      (Matrix.rank_vecMulVec_le y (star y))
    _ = 2 := rfl

lemma lift_ne_zero_of_ne_zero {x : κ → ℂ} (hx : x ≠ 0) : lift x ≠ 0 := by
  simp [lift, hx]

theorem rank_two_hermitian_criterion {ι : Type*} (Φ : ι → κ → ℂ) :
    PhaseRetrievalInjective Φ ↔
      ¬∃ Q : Matrix κ κ ℂ, LowRankHermitianKernelWitness Φ Q := by
  classical
  constructor
  · intro hInjective ⟨Q, hHerm, hrank, hne, hker⟩
    by_cases hpos : Q.PosSemidef
    · obtain ⟨x, hx, hxker⟩ :=
        psd_kernel_yields_null_signal hpos hne hker
      have hmeasure : ∀ r, intensity (Φ r) x = intensity (Φ r) 0 := by
        intro r
        have hzero : amplitude (Φ r) 0 = 0 := by
          simp [amplitude]
        simp [intensity, hxker r, hzero]
      have hphase := hInjective hmeasure
      apply lift_ne_zero_of_ne_zero hx
      simpa [PhaseEquivalent, lift] using hphase
    by_cases hneg : (-Q).PosSemidef
    · have hne_neg : -Q ≠ 0 := neg_ne_zero.mpr hne
      have hker_neg : ∀ r, evaluate (Φ r) (-Q) = 0 := by
        intro r
        rw [evaluate_neg, hker r, neg_zero]
      obtain ⟨x, hx, hxker⟩ :=
        psd_kernel_yields_null_signal hneg hne_neg hker_neg
      have hmeasure : ∀ r, intensity (Φ r) x = intensity (Φ r) 0 := by
        intro r
        have hzero : amplitude (Φ r) 0 = 0 := by
          simp [amplitude]
        simp [intensity, hxker r, hzero]
      have hphase := hInjective hmeasure
      apply lift_ne_zero_of_ne_zero hx
      simpa [PhaseEquivalent, lift] using hphase
    · obtain ⟨x, y, -, hdecomp, -, -⟩ :=
        indefinite_rank_two_decomposition hHerm hrank hpos hneg
      have hmeasure : ∀ r, intensity (Φ r) x = intensity (Φ r) y := by
        intro r
        have hr := hker r
        rw [hdecomp, evaluate_sub] at hr
        change star (amplitude (Φ r) x) * amplitude (Φ r) x =
          star (amplitude (Φ r) y) * amplitude (Φ r) y
        rw [← evaluate_lift, ← evaluate_lift]
        exact sub_eq_zero.mp hr
      have hphase := hInjective hmeasure
      apply hne
      rw [hdecomp, hphase, sub_self]
  · intro hNoWitness x y hmeasure
    by_contra hphase
    apply hNoWitness
    refine ⟨lift x - lift y, ?_, rank_lift_sub_lift_le_two x y,
      sub_ne_zero.mpr hphase, ?_⟩
    · exact (lift_isHermitian x).sub (lift_isHermitian y)
    · intro r
      rw [evaluate_sub, evaluate_lift, evaluate_lift]
      exact sub_eq_zero.mpr (hmeasure r)

theorem fullColumnRank_indefinite_rank_two_witness {ι : Type*}
    {Φ : ι → κ → ℂ} (hfull : FullColumnRank Φ)
    (hnoninjective : ¬PhaseRetrievalInjective Φ) :
    ∃ Q : Matrix κ κ ℂ,
      Q.IsHermitian ∧ Q.rank = 2 ∧ Q ≠ 0 ∧
        (∀ r, evaluate (Φ r) Q = 0) ∧
        ¬Q.PosSemidef ∧ ¬(-Q).PosSemidef := by
  classical
  have hex : ∃ Q : Matrix κ κ ℂ, LowRankHermitianKernelWitness Φ Q := by
    by_contra h
    exact hnoninjective ((rank_two_hermitian_criterion Φ).mpr h)
  obtain ⟨Q, hHerm, hrank, hne, hker⟩ := hex
  have hpos : ¬Q.PosSemidef := by
    intro hQ
    obtain ⟨x, hx, hxker⟩ := psd_kernel_yields_null_signal hQ hne hker
    exact hx (hfull hxker)
  have hneg : ¬(-Q).PosSemidef := by
    intro hQ
    have hne_neg : -Q ≠ 0 := neg_ne_zero.mpr hne
    have hker_neg : ∀ r, evaluate (Φ r) (-Q) = 0 := by
      intro r
      rw [evaluate_neg, hker r, neg_zero]
    obtain ⟨x, hx, hxker⟩ :=
      psd_kernel_yields_null_signal hQ hne_neg hker_neg
    exact hx (hfull hxker)
  obtain ⟨x, y, hrank2, -, -, -⟩ :=
    indefinite_rank_two_decomposition hHerm hrank hpos hneg
  exact ⟨Q, hHerm, hrank2, hne, hker, hpos, hneg⟩

/-- Proposition 5.3 stated with the phase-retrieval predicates from Lemma 2.1:
the witness frame has full column rank and is nevertheless non-injective,
with `Q₀` as its rank-two Hermitian kernel witness. -/
theorem proposition53_witness_frame_noninjective :
    ∃ Φ : SliceBasisIndex (κ := κ) →
        SeparatingNullVector (κ := κ),
      (∃ e :
          SliceTangentV (κ := κ) ≃ₗ[ℝ]
            (SliceBasisIndex (κ := κ) → ℝ),
        ∀ H i, e H i =
          (matrixQuadratic (Φ i).1 H.1.1).re) ∧
      FullColumnRank (fun i ↦ (Φ i).1) ∧
      LowRankHermitianKernelWitness
        (fun i ↦ (Φ i).1) (tangentQ₀ (κ := κ)) ∧
      ¬PhaseRetrievalInjective (fun i ↦ (Φ i).1) := by
  classical
  obtain ⟨Φ, ⟨e, he⟩, hfull, hQ₀⟩ :=
    proposition53_witness_frame (κ := κ)
  have hfull' : FullColumnRank (fun i ↦ (Φ i).1) := by
    intro x hx
    apply hfull
    funext i
    simpa [lemma52SensingMatrix, Matrix.mulVec, dotProduct,
      amplitude] using hx i
  have hwitness :
      LowRankHermitianKernelWitness
        (fun i ↦ (Φ i).1) (tangentQ₀ (κ := κ)) := by
    refine ⟨hQ₀.1, hQ₀.2.1.le, hQ₀.2.2.1, ?_⟩
    intro i
    rw [evaluate_eq_dotProduct_mulVec]
    exact hQ₀.2.2.2 i
  have hnoninjective :
      ¬PhaseRetrievalInjective (fun i ↦ (Φ i).1) := by
    intro hinjective
    exact ((rank_two_hermitian_criterion
      (fun i ↦ (Φ i).1)).mp hinjective)
      ⟨tangentQ₀ (κ := κ), hwitness⟩
  exact ⟨Φ, ⟨e, he⟩, hfull', hwitness, hnoninjective⟩

/-- Lemma 6.1 stated with the phase-retrieval predicate from Lemma 2.1.
The analytic and local-geometric proof is in `Lemma61_08.lean`; this theorem
is the final algebraic bridge from its rank-two kernel certificate to actual
phase-retrieval non-injectivity. -/
theorem lemma61_open_neighborhood_phaseRetrieval_noninjective :
    ∃ U : Set (Lemma61FrameSpace (κ := κ)),
      IsOpen U ∧ lemma61BaseFrame (κ := κ) ∈ U ∧
      ∃ Q : Lemma61FrameSpace (κ := κ) →
          Matrix (AmbientIndex κ) (AmbientIndex κ) ℂ,
        Q (lemma61BaseFrame (κ := κ)) = tangentQ₀ ∧
        (∀ i j, ContDiffAt ℝ ∞ (fun A ↦ Q A i j)
          (lemma61BaseFrame (κ := κ))) ∧
        ∀ A ∈ U,
          Sigma (Q A) ∧ FullColumnRank A ∧
            ¬PhaseRetrievalInjective A := by
  obtain ⟨U, hUopen, hbase, Q, hQ0, hQsmooth, hU⟩ :=
    lemma61_open_neighborhood_of_noninjective_frames (κ := κ)
  refine ⟨U, hUopen, hbase, Q, hQ0, hQsmooth, ?_⟩
  intro A hA
  obtain ⟨hSigma, hfull, hw⟩ := hU A hA
  have hfull' : FullColumnRank A := by
    intro x hx
    apply hfull
    funext i
    simpa [lemma61SensingMatrix, Matrix.mulVec, dotProduct,
      amplitude] using hx i
  have hw' : LowRankHermitianKernelWitness A (Q A) := by
    refine ⟨hw.1, hw.2.1.le, hw.2.2.1, ?_⟩
    intro i
    rw [evaluate_eq_dotProduct_mulVec]
    exact hw.2.2.2 i
  have hnoninjective : ¬PhaseRetrievalInjective A := by
    intro hinjective
    exact ((rank_two_hermitian_criterion A).mp hinjective)
      ⟨Q A, hw'⟩
  exact ⟨hSigma, hfull', hnoninjective⟩

end PhaseRetrieval
