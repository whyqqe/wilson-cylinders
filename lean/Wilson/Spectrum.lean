import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

/-!
# Spectral counting from compressed transfer data

The coordinates below are indexed by an orthonormal spectral list, with one index per
spectral direction. The finite-coordinate results apply over both real and complex scalars.
Chapter 9 supplies the model-specific estimates for the Wilson vacuum.
-/

namespace Wilson.Spectrum

open scoped BigOperators

variable {ι κ : Type*} [Fintype ι]

/-- One index per eigenvector, with multiplicity. -/
noncomputable def band (energy : ι → ℝ) (a b : ℝ) : Finset ι := by
  classical
  exact Finset.univ.filter fun i => a < energy i ∧ energy i ≤ b

/-- The mass seen by the unit spectral vector through the projector onto `[0,h]`, assuming
all eigenvalues are nonnegative. -/
noncomputable def cdf (energy : ι → ℝ) (weight : ι → ℝ) (h : ℝ) : ℝ := by
  classical
  exact ∑ i ∈ Finset.univ.filter (fun i => energy i ≤ h), weight i

lemma sum_band_eq_cdf_sub (energy : ι → ℝ) (weight : ι → ℝ) {a b : ℝ} (hab : a ≤ b) :
    (∑ i ∈ band energy a b, weight i) = cdf energy weight b - cdf energy weight a := by
  classical
  unfold band cdf
  have hs := Finset.sum_filter_add_sum_filter_not
    (s := Finset.univ.filter fun i => energy i ≤ b) (p := fun i => energy i ≤ a) weight
  rw [Finset.filter_filter, Finset.filter_filter] at hs
  have hleft : (Finset.univ.filter fun i => energy i ≤ b ∧ energy i ≤ a) =
      Finset.univ.filter fun i => energy i ≤ a := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨And.right, fun hi => ⟨hi.trans hab, hi⟩⟩
  have hright : (Finset.univ.filter fun i => energy i ≤ b ∧ ¬ energy i ≤ a) =
      Finset.univ.filter fun i => a < energy i ∧ energy i ≤ b := by
    ext i
    simp [and_comm]
  rw [hleft, hright] at hs
  linarith

variable {𝕜 V : Type*} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V]

/-- The linear coordinate map for a spectral projection, with codomain the selected modes. -/
noncomputable def restrictModes (A : V →ₗ[𝕜] (ι → 𝕜)) (S : Finset ι) :
    V →ₗ[𝕜] (S → 𝕜) where
  toFun x i := A x i
  map_add' x y := by ext i; simp
  map_smul' r x := by ext i; simp

/-- Positive spectral weight in a band for each nonzero vector forces the band to contain at
least the dimension of the whole probe subspace. -/
theorem finrank_le_card_of_pos_mass (A : V →ₗ[𝕜] (ι → 𝕜)) (S : Finset ι)
    (hmass : ∀ x : V, x ≠ 0 → 0 < ∑ i ∈ S, ‖A x i‖ ^ 2) :
    Module.finrank 𝕜 V ≤ S.card := by
  classical
  have hker : LinearMap.ker (restrictModes A S) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    by_contra hne
    have hpos := hmass x hne
    have hzero : ∀ i ∈ S, A x i = 0 := fun i hi =>
      congrFun (LinearMap.mem_ker.mp hx) ⟨i, hi⟩
    have hz : (∑ i ∈ S, ‖A x i‖ ^ 2) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      simp [hzero i hi]
    simp [hz] at hpos
  have hd := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hker)
  simpa [Module.finrank_pi] using hd

/-- The conclusion of spectral compression implies the spectral count on `(a,b]`. Each
coefficient vector may be normalized by its own spectral mass. -/
theorem finrank_le_band_of_cdf_estimate (A : V →ₗ[𝕜] (ι → 𝕜)) (energy : ι → ℝ)
    {a b ξ : ℝ} (hab : a ≤ b) (F : ℝ → ℝ) (hinterval : 2 * ξ < F b - F a)
    (hnorm : ∀ x : V, x ≠ 0 → 0 < ∑ i, ‖A x i‖ ^ 2)
    (hclose : ∀ x : V, x ≠ 0 → ∀ h,
      |cdf energy (fun i => ‖A x i‖ ^ 2 / (∑ j, ‖A x j‖ ^ 2)) h - F h| ≤ ξ) :
    Module.finrank 𝕜 V ≤ (band energy a b).card := by
  refine finrank_le_card_of_pos_mass A _ fun x hx => ?_
  have ha := (abs_le.mp (hclose x hx a)).2
  have hb := (abs_le.mp (hclose x hx b)).1
  have h := sum_band_eq_cdf_sub energy (fun i => ‖A x i‖ ^ 2 / (∑ j, ‖A x j‖ ^ 2)) hab
  rw [← Finset.sum_div] at h
  apply (div_pos_iff_of_pos_right (hnorm x hx)).mp
  exact (show 0 < (∑ i ∈ band energy a b, ‖A x i‖ ^ 2) /
    (∑ j, ‖A x j‖ ^ 2) by linarith)

/-- A unit vector with at most half its spectral mass below a positive cutoff obeys the
one-step squared-norm bound of the paper. -/
theorem squared_contraction_of_cdf_bound (energy weight : ι → ℝ) {h : ℝ}
    (hh : 0 < h) (henergy : ∀ i, 0 ≤ energy i) (hweight : ∀ i, 0 ≤ weight i)
    (hprob : ∑ i, weight i = 1) (hmass : cdf energy weight h ≤ 1 / 2) :
    (∑ i, Real.exp (-2 * energy i) * weight i) ≤ (1 + Real.exp (-2 * h)) / 2 ∧
      (1 + Real.exp (-2 * h)) / 2 < 1 := by
  classical
  let low := Finset.univ.filter fun i => energy i ≤ h
  let high := Finset.univ.filter fun i => ¬ energy i ≤ h
  have hsplit (w : ι → ℝ) : ∑ i ∈ low, w i + ∑ i ∈ high, w i = ∑ i, w i :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have hlow : (∑ i ∈ low, Real.exp (-2 * energy i) * weight i) ≤ ∑ i ∈ low, weight i := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hle : Real.exp (-2 * energy i) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [henergy i])
    simpa using mul_le_mul_of_nonneg_right hle (hweight i)
  have hhigh : (∑ i ∈ high, Real.exp (-2 * energy i) * weight i) ≤
      Real.exp (-2 * h) * ∑ i ∈ high, weight i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ (hweight i)
    have hi' := (Finset.mem_filter.mp hi).2
    exact Real.exp_le_exp.mpr (by linarith [lt_of_not_ge hi'])
  have hexp : Real.exp (-2 * h) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hhalflow : (∑ i ∈ low, weight i) ≤ 1 / 2 := hmass
  have hmult := mul_le_mul_of_nonneg_left hhalflow (sub_nonneg.mpr hexp.le)
  have hsplitW := hsplit weight
  rw [hprob] at hsplitW
  have hhighW : (∑ i ∈ high, weight i) = 1 - ∑ i ∈ low, weight i := by linarith
  rw [hhighW] at hhigh
  constructor
  · rw [← hsplit]
    nlinarith
  · linarith

end Wilson.Spectrum

namespace Wilson.Spectrum

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- The spectral multiplier obtained by subtracting the two slab covariances. -/
noncomputable def slabMultiplier (s z : ℝ) : ℝ :=
  Real.exp (-2 * z) - Real.exp (-(s - 2) * z)

lemma slabMultiplier_nonneg {s z : ℝ} (hs : 4 ≤ s) (hz : 0 ≤ z) :
    0 ≤ slabMultiplier s z := by
  exact sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))

lemma slabMultiplier_le_one {s z : ℝ} (hz : 0 ≤ z) : slabMultiplier s z ≤ 1 := by
  have h := Real.exp_le_one_iff.mpr (show -2 * z ≤ 0 by linarith)
  unfold slabMultiplier
  linarith [Real.exp_pos (-(s - 2) * z)]

/-- The multiplier is uniformly small below a positive threshold and above a finite one. -/
lemma exists_slabMultiplier_band (s : ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧
      ∀ z : ℝ, (0 ≤ z) → (¬ (a < z ∧ z ≤ b)) → slabMultiplier s z ≤ ζ := by
  have hc : Continuous (slabMultiplier s) := by unfold slabMultiplier; fun_prop
  have hzero : slabMultiplier s 0 = 0 := by simp [slabMultiplier]
  have hzset : IsOpen {z : ℝ | slabMultiplier s z < ζ} := isOpen_lt hc continuous_const
  obtain ⟨δ, hδ, hδball⟩ := Metric.isOpen_iff.mp hzset 0 (by simpa [hzero] using hζ)
  let a := δ / 2
  let b := max (a + 1) (-Real.log ζ / 2)
  have ha : 0 < a := by dsimp [a]; linarith
  have hb : a < b := by dsimp [b]; linarith [le_max_left (a + 1) (-Real.log ζ / 2)]
  refine ⟨a, b, ha, hb, fun z hz houtside => ?_⟩
  by_cases hza : z ≤ a
  · have hzball : z ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hz]
      dsimp [a] at hza
      linarith
    exact (show slabMultiplier s z < ζ from hδball hzball).le
  · have hzb : b < z := lt_of_not_ge fun h => houtside ⟨lt_of_not_ge hza, h⟩
    have hlog : -Real.log ζ / 2 ≤ b := le_max_right _ _
    have he : Real.exp (-2 * z) ≤ ζ := by
      rw [← Real.exp_log hζ, Real.exp_le_exp]
      linarith
    unfold slabMultiplier
    linarith [Real.exp_nonneg (-(s - 2) * z)]

/-- Finite spectral form of the moving band argument. The retained weights sum to at most
`M * J` after compression, and the weight of each direction is bounded by `M`. The scalar
trace lower bound here is the one after subtracting the contribution of discarded probes. -/
theorem count_moving_band_of_retained_trace (energy weight : ι → ℝ) (s : ℝ)
    {d M J : ℝ} (hs : 4 ≤ s) (hd : 0 < d) (hM : 0 < M)
    (he : ∀ i, 0 ≤ energy i) (hw : ∀ i, 0 ≤ weight i)
    (hmax : ∀ i, weight i ≤ M) (htotal : ∑ i, weight i ≤ M * J)
    (htrace : 3 * d * J / 8 ≤ ∑ i, slabMultiplier s (energy i) * weight i) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ d * J / (4 * M) ≤ ((band energy a b).card : ℝ) := by
  classical
  let ζ := d / (8 * M)
  have hζ : 0 < ζ := by dsimp [ζ]; positivity
  obtain ⟨a, b, ha, hab, ht⟩ := exists_slabMultiplier_band s hζ
  refine ⟨a, b, ha, hab, ?_⟩
  let outside := Finset.univ.filter fun i => ¬ (a < energy i ∧ energy i ≤ b)
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i => a < energy i ∧ energy i ≤ b) (fun i => slabMultiplier s (energy i) * weight i)
  change (∑ i ∈ band energy a b, slabMultiplier s (energy i) * weight i) +
    (∑ i ∈ outside, slabMultiplier s (energy i) * weight i) = _ at hsplit
  have hin : (∑ i ∈ band energy a b, slabMultiplier s (energy i) * weight i) ≤
      ((band energy a b).card : ℝ) * M := by
    calc
      _ ≤ ∑ _i ∈ band energy a b, M := Finset.sum_le_sum fun i _ =>
        (mul_le_of_le_one_left (hw i) (slabMultiplier_le_one (he i))).trans (hmax i)
      _ = _ := by simp [nsmul_eq_mul]
  have hwe : ∑ i ∈ outside, weight i ≤ ∑ i, weight i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hw i
  have hout : (∑ i ∈ outside, slabMultiplier s (energy i) * weight i) ≤ d * J / 8 := by
    calc
      _ ≤ ζ * ∑ i ∈ outside, weight i := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_right (ht _ (he _) (Finset.mem_filter.mp hi).2) (hw i)
      _ ≤ ζ * (M * J) := mul_le_mul_of_nonneg_left (hwe.trans htotal) hζ.le
      _ = _ := by dsimp [ζ]; field_simp
  apply (div_le_iff₀ (show 0 < 4 * M by positivity)).2
  nlinarith

/-- Exceptional covariance directions consume the trace budget in proportion to their count. -/
theorem exceptional_count_le {C α J : ℝ} (card : ℕ) (eigenvalue : Fin card → ℝ)
    (hlarge : ∀ i, 2 * C + 1 < eigenvalue i)
    (htrace : ∑ i, eigenvalue i ≤ 2 * C * card + 2 * α * J) : (card : ℝ) ≤ 2 * α * J := by
  have hsum : (∑ _ : Fin card, (2 * C + 1)) ≤ ∑ i, eigenvalue i :=
    Finset.sum_le_sum fun i _ => (hlarge i).le
  simp [nsmul_eq_mul] at hsum
  nlinarith

end Wilson.Spectrum


