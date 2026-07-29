import PhaseRetrieval._00_Core
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Section 7: probability transfer

This file formalizes all of Section 7 of the paper.  It contains:

* the positive-probability argument for the i.i.d. complex Gaussian model;
* invariance of phase retrieval under an invertible change of signal coordinates;
* the open-map/full-support transfer to the Grassmannian model;
* the final `p < 1` conclusion.

The Grassmannian part is stated for its canonical projection from full frames.
Only the two properties actually used in the paper are exposed: the projection
is open, and Haar probability has full support.  This keeps the proof independent
of a particular construction of the smooth Grassmannian in Mathlib.
-/

open scoped ENNReal NNReal ComplexConjugate
open Set MeasureTheory

namespace PhaseRetrieval

section Gaussian

/-- The precise measure-theoretic property of an i.i.d. nondegenerate complex
Gaussian used in Section 7.  Mathlib calls this property
`Measure.IsOpenPosMeasure`: every nonempty Euclidean-open set has positive
measure.  The paper obtains it from the everywhere-positive Gaussian density.
-/
structure ComplexGaussianModel {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] (gaussian : Measure E) : Prop where
  probability : IsProbabilityMeasure gaussian
  full_support : gaussian.IsOpenPosMeasure

/-- Lemma 7.1 in the only form used by the paper: the Euclidean-open
neighborhood supplied by Lemma 6.1 has positive Gaussian probability. -/
theorem lemma71_gaussian_probability_positive
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (gaussian : Measure (Lemma61FrameSpace (κ := κ)))
    (model : ComplexGaussianModel gaussian) :
    ∃ U : Set (Lemma61FrameSpace (κ := κ)),
      IsOpen U ∧ lemma61BaseFrame (κ := κ) ∈ U ∧
      0 < gaussian U ∧
      ∀ A ∈ U, FullColumnRank A ∧ ¬ PhaseRetrievalInjective A := by
  letI : IsProbabilityMeasure gaussian := model.probability
  letI : gaussian.IsOpenPosMeasure := model.full_support
  obtain ⟨U, hUopen, hbase, Q, hQ0, hQsmooth, hU⟩ :=
    lemma61_open_neighborhood_phaseRetrieval_noninjective (κ := κ)
  refine ⟨U, hUopen, hbase,
    hUopen.measure_pos gaussian ⟨_, hbase⟩, ?_⟩
  intro A hA
  exact ⟨(hU A hA).2.1, (hU A hA).2.2⟩

end Gaussian

section CoordinateChange

variable {ι κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The frame whose sensing matrix is obtained from the sensing matrix of
`Φ` by right multiplication by `G`. -/
def frameRightMul (Φ : ι → κ → ℂ) (G : Matrix κ κ ℂ) : ι → κ → ℂ :=
  fun i k ↦ star (∑ j, star (Φ i j) * G j k)

omit [DecidableEq κ] in
theorem amplitude_frameRightMul
    (Φ : ι → κ → ℂ) (G : Matrix κ κ ℂ) (i : ι) (x : κ → ℂ) :
    amplitude (frameRightMul Φ G i) x = amplitude (Φ i) (G.mulVec x) := by
  classical
  unfold amplitude frameRightMul
  simp only [Pi.star_apply, star_star, Matrix.mulVec, dotProduct]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  ring

omit [DecidableEq κ] in
theorem intensity_frameRightMul
    (Φ : ι → κ → ℂ) (G : Matrix κ κ ℂ) (i : ι) (x : κ → ℂ) :
    intensity (frameRightMul Φ G i) x = intensity (Φ i) (G.mulVec x) := by
  simp [intensity, amplitude_frameRightMul]

private theorem phaseEquivalent_mulVec_of_injective
    {G : Matrix κ κ ℂ} (hG : Function.Injective G.mulVec)
    {x y : κ → ℂ} (hxy : PhaseEquivalent (G.mulVec x) (G.mulVec y)) :
    PhaseEquivalent x y := by
  rw [phaseEquivalent_iff_globalPhase] at hxy ⊢
  obtain ⟨c, hc, hcy⟩ := hxy
  refine ⟨c, hc, ?_⟩
  apply hG
  rw [Matrix.mulVec_smul]
  exact hcy

private theorem phaseEquivalent_mulVec
    (G : Matrix κ κ ℂ) {x y : κ → ℂ}
    (hxy : PhaseEquivalent x y) :
    PhaseEquivalent (G.mulVec x) (G.mulVec y) := by
  rw [phaseEquivalent_iff_globalPhase] at hxy ⊢
  obtain ⟨c, hc, hcy⟩ := hxy
  refine ⟨c, hc, ?_⟩
  rw [hcy, Matrix.mulVec_smul]

/-- Lemma 7.2: right multiplication by an invertible matrix preserves
phase-retrieval injectivity.  Bijectivity of `G.mulVec` is exactly the
coordinate-free content of `G ∈ GL(M, ℂ)`. -/
theorem lemma72_phaseRetrievalInjective_frameRightMul_iff
    (Φ : ι → κ → ℂ) (G : Matrix κ κ ℂ)
    (hG : Function.Bijective G.mulVec) :
    PhaseRetrievalInjective (frameRightMul Φ G) ↔
      PhaseRetrievalInjective Φ := by
  constructor
  · intro hright x y hxy
    obtain ⟨x', hx'⟩ := hG.2 x
    obtain ⟨y', hy'⟩ := hG.2 y
    have hrightMeasurements :
        ∀ i, intensity (frameRightMul Φ G i) x' =
          intensity (frameRightMul Φ G i) y' := by
      intro i
      rw [intensity_frameRightMul, intensity_frameRightMul, hx', hy']
      exact hxy i
    have hphase := hright hrightMeasurements
    rw [← hx', ← hy']
    exact phaseEquivalent_mulVec G hphase
  · intro hΦ x y hxy
    apply phaseEquivalent_mulVec_of_injective hG.1
    apply hΦ
    intro i
    simpa only [← intensity_frameRightMul] using hxy i

end CoordinateChange

section GrassmannianTransfer

variable {Frame Grass : Type*}
  [TopologicalSpace Frame] [MeasurableSpace Frame]
  [OpensMeasurableSpace Frame]
  [TopologicalSpace Grass] [MeasurableSpace Grass]
  [OpensMeasurableSpace Grass]

/-- The exact topological and measure-theoretic interface of the canonical
projection from full frames to the Grassmannian used in Section 7. -/
structure GrassmannianProbabilityModel (π : Frame → Grass)
    (haar : Measure Grass) : Prop where
  projection_open : IsOpenMap π
  haar_probability : IsProbabilityMeasure haar
  haar_full_support : haar.IsOpenPosMeasure

omit [MeasurableSpace Frame] [OpensMeasurableSpace Frame]
    [OpensMeasurableSpace Grass] in
/-- Lemma 7.3: an open projection and full support of Haar measure transfer a
nonempty open family of bad frames to a positive-measure open family of planes.
-/
theorem lemma73_grassmannian_probability_positive
    {π : Frame → Grass} {haar : Measure Grass}
    (model : GrassmannianProbabilityModel π haar)
    {U : Set Frame} (hUopen : IsOpen U) (hUne : U.Nonempty) :
    IsOpen (π '' U) ∧ (π '' U).Nonempty ∧ 0 < haar (π '' U) := by
  letI : IsProbabilityMeasure haar := model.haar_probability
  letI : haar.IsOpenPosMeasure := model.haar_full_support
  have hopen : IsOpen (π '' U) := model.projection_open U hUopen
  have hne : (π '' U).Nonempty := hUne.image π
  exact ⟨hopen, hne, hopen.measure_pos _ hne⟩

omit [TopologicalSpace Frame] [MeasurableSpace Frame]
    [OpensMeasurableSpace Frame] [TopologicalSpace Grass]
    [MeasurableSpace Grass] [OpensMeasurableSpace Grass] in
/-- If a bad-frame property is constant on the fibers of the Grassmannian
projection, every plane in the projected open set has only bad full-rank
representatives. -/
theorem lemma73_every_representative_bad
    {π : Frame → Grass} {U : Set Frame} {Bad : Frame → Prop}
    (hUbad : ∀ A ∈ U, Bad A)
    (hfiber : ∀ A A', π A = π A' → (Bad A ↔ Bad A')) :
    ∀ W ∈ π '' U, ∀ A', π A' = W → Bad A' := by
  rintro W ⟨A, hAU, rfl⟩ A' hA'
  exact (hfiber A A' hA'.symm).mp (hUbad A hAU)

omit [TopologicalSpace Frame] [OpensMeasurableSpace Frame] in
/-- Section 7.3: positive probability of non-injectivity implies that the
injectivity probability is strictly less than one. -/
theorem injectivity_probability_lt_one
    {μ : Measure Frame} [IsProbabilityMeasure μ]
    {Injective : Frame → Prop} {U : Set Frame}
    (hUmeas : MeasurableSet U) (hpositive : 0 < μ U)
    (hbad : ∀ A ∈ U, ¬ Injective A) :
    μ {A | Injective A} < 1 := by
  calc
    μ {A | Injective A} ≤ μ Uᶜ := measure_mono (by
      intro A hAI hAU
      exact hbad A hAU hAI)
    _ = 1 - μ U := by
      rw [measure_compl hUmeas (measure_ne_top μ U), measure_univ]
    _ < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hpositive.ne'

/-- The complete probability-transfer conclusion of Theorem 1.2, abstracted
over either the Gaussian frame model or the Haar-Grassmannian model. -/
theorem probability_transfer_main
    {μ : Measure Frame} [IsProbabilityMeasure μ]
    {Injective : Frame → Prop} {U : Set Frame}
    (hUopen : IsOpen U)
    (hbad : ∀ A ∈ U, ¬ Injective A) :
    0 < μ U → μ {A | Injective A} < 1 := by
  intro hpos
  exact injectivity_probability_lt_one hUopen.measurableSet hpos hbad

end GrassmannianTransfer

section Completion

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Section 7.3 for the Gaussian model: the probability of phase-retrieval
injectivity is strictly less than one. -/
theorem theorem12_gaussian_injectivity_probability_lt_one
    (gaussian : Measure (Lemma61FrameSpace (κ := κ)))
    (model : ComplexGaussianModel gaussian) :
    gaussian {A | PhaseRetrievalInjective A} < 1 := by
  letI : IsProbabilityMeasure gaussian := model.probability
  obtain ⟨U, hUopen, hbase, hUpositive, hUbad⟩ :=
    lemma71_gaussian_probability_positive gaussian model
  exact injectivity_probability_lt_one hUopen.measurableSet hUpositive
    (fun A hA ↦ (hUbad A hA).2)

variable {Grass : Type*} [TopologicalSpace Grass] [MeasurableSpace Grass]
  [OpensMeasurableSpace Grass]

/-- Section 7.3 for the Haar-Grassmannian model.  `π` is the canonical
projection from full frames, `Bad` is non-injectivity, and `hfiber` is Lemma
7.2 expressed as constancy on fibers.  The resulting probability of a good
plane is strictly less than one. -/
theorem theorem12_grassmannian_injectivity_probability_lt_one
    (π : Lemma61FrameSpace (κ := κ) → Grass) (haar : Measure Grass)
    (model : GrassmannianProbabilityModel π haar)
    (hfiber : ∀ A A', π A = π A' →
      ((¬ PhaseRetrievalInjective A) ↔ (¬ PhaseRetrievalInjective A'))) :
    haar {W | ∃ A, π A = W ∧ PhaseRetrievalInjective A} < 1 := by
  letI : IsProbabilityMeasure haar := model.haar_probability
  letI : haar.IsOpenPosMeasure := model.haar_full_support
  obtain ⟨U, hUopen, hbase, Q, hQ0, hQsmooth, hU⟩ :=
    lemma61_open_neighborhood_phaseRetrieval_noninjective (κ := κ)
  have hprojected :=
    lemma73_grassmannian_probability_positive model hUopen
      ⟨lemma61BaseFrame (κ := κ), hbase⟩
  refine injectivity_probability_lt_one hprojected.1.measurableSet
    hprojected.2.2 ?_
  intro W hW hgood
  obtain ⟨A, hAU, hπA⟩ := hW
  obtain ⟨A', hπA', hA'injective⟩ := hgood
  have hAbad : ¬ PhaseRetrievalInjective A := (hU A hAU).2.2
  have hA'bad : ¬ PhaseRetrievalInjective A' :=
    (hfiber A A' (hπA.trans hπA'.symm)).mp hAbad
  exact hA'bad hA'injective

/-- The final two-model conclusion of Theorem 1.2. -/
theorem theorem12_probability_transfer_complete
    (gaussian : Measure (Lemma61FrameSpace (κ := κ)))
    (gaussianModel : ComplexGaussianModel gaussian)
    (π : Lemma61FrameSpace (κ := κ) → Grass) (haar : Measure Grass)
    (grassmannianModel : GrassmannianProbabilityModel π haar)
    (hfiber : ∀ A A', π A = π A' →
      ((¬ PhaseRetrievalInjective A) ↔ (¬ PhaseRetrievalInjective A'))) :
    gaussian {A | PhaseRetrievalInjective A} < 1 ∧
      haar {W | ∃ A, π A = W ∧ PhaseRetrievalInjective A} < 1 :=
  ⟨theorem12_gaussian_injectivity_probability_lt_one gaussian gaussianModel,
    theorem12_grassmannian_injectivity_probability_lt_one
      π haar grassmannianModel hfiber⟩

end Completion

end PhaseRetrieval
