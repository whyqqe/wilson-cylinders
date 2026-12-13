import Wilson.Spectrum
import Wilson.SpectralMeasures

/-! # From finite Laplace data to a band count

This combines the scalar spectral-measure argument and the finite spectral projection dimension
argument in Chapter 9. It takes as input the uniform quadratic-form estimates on the retained
coefficient subspace. -/

namespace Wilson.Spectrum

open scoped BigOperators
open MeasureTheory

/-- Given any positive interval mass of the reference transfer law, finitely many accurate
unnormalized Laplace estimates force that interval to contain at least the probe dimension. The
hypothesis is for the coefficient space already retained by simultaneous compression. -/
theorem band_count_of_unnormalized_moments
    (μ : ProbabilityMeasure TransferInterval) [NullSingletonClass (μ : Measure TransferInterval)]
    {a b L : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) (hL : 0 < L)
    (hmass : 0 < upperMass μ (transferCoordinate b (ha.trans hb)) -
      upperMass μ (transferCoordinate a ha)) :
    ∃ n : ℕ, ∃ δ > (0 : ℝ), ∀ {ι 𝕜 V : Type*} [Fintype ι] [RCLike 𝕜]
      [AddCommGroup V] [Module 𝕜 V] (A : V →ₗ[𝕜] (ι → 𝕜)) (energy : ι → ℝ)
      (he : ∀ i, 0 ≤ energy i) (scale : V → ℝ),
      (∀ x : V, x ≠ 0 → 0 < scale x) →
      (∀ (x : V), x ≠ 0 → ∀ j ≤ n,
        |(∑ i, (‖A x i‖ ^ 2 / scale x) * Real.exp (-energy i) ^ j) -
          L * transferMoment μ j| ≤ δ) →
      Module.finrank 𝕜 V ≤ (band energy a b).card := by
  let ξ := (upperMass μ (transferCoordinate b (ha.trans hb)) -
    upperMass μ (transferCoordinate a ha)) / 3
  have hξ : 0 < ξ := by dsimp [ξ]; positivity
  obtain ⟨n, δ, hδ, hcontrol⟩ := energy_cdf_of_unnormalized_moments μ hξ hL
  refine ⟨n, δ, hδ, ?_⟩
  intro ι 𝕜 V _ _ _ _ A energy he scale hscale hmeas
  refine finrank_le_card_of_pos_mass A _ fun x hx => ?_
  let w : ι → ℝ := fun i => ‖A x i‖ ^ 2 / scale x
  have hw i : 0 ≤ w i := div_nonneg (sq_nonneg _) (hscale x hx).le
  obtain ⟨htotal, hcdf⟩ := hcontrol energy w he hw (hmeas x hx)
  have hsub := sum_band_eq_cdf_sub energy (fun i => w i / (∑ k, w k)) hb
  have hca : |cdf energy (fun i => w i / (∑ k, w k)) a -
      upperMass μ (transferCoordinate a ha)| < ξ := hcdf a ha
  have hcb : |cdf energy (fun i => w i / (∑ k, w k)) b -
      upperMass μ (transferCoordinate b (ha.trans hb))| < ξ := hcdf b (ha.trans hb)
  have hpositive : 0 < ∑ i ∈ band energy a b, w i / (∑ k, w k) := by
    rw [hsub]
    have hup := (abs_lt.mp hca).2
    have hlo := (abs_lt.mp hcb).1
    dsimp [ξ] at hup hlo
    linarith
  rw [← Finset.sum_div] at hpositive
  have hpositive' := (div_pos_iff_of_pos_right htotal).mp hpositive
  dsimp [w] at hpositive'
  rw [← Finset.sum_div] at hpositive'
  exact (div_pos_iff_of_pos_right (hscale x hx)).mp hpositive'

end Wilson.Spectrum
