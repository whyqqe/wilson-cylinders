import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Tactic

/-! # The measure-theoretic step in spectral compression

Finite moments on the compact interval of transfer eigenvalues control every spectral-cutoff
probability uniformly at an atomless reference law. -/

namespace Wilson.Spectrum

open MeasureTheory Set Filter Topology
open scoped Polynomial

abbrev TransferInterval := Set.Icc (0 : ℝ) 1

/-- The law of a transfer eigenvalue evaluated above a threshold. This is the energy CDF
when the transfer coordinate is `exp (-E)`. -/
noncomputable def upperMass (μ : ProbabilityMeasure TransferInterval) (a : ℝ) : ℝ :=
  (μ : Measure TransferInterval).real ((Subtype.val : TransferInterval → ℝ) ⁻¹' Set.Ici a)

/-- The ordinary power moment of the transfer eigenvalue. -/
noncomputable def transferMoment (μ : ProbabilityMeasure TransferInterval) (j : ℕ) : ℝ :=
  ∫ x : TransferInterval, (x : ℝ) ^ j ∂(μ : Measure TransferInterval)

private lemma integrable_continuous {f : TransferInterval → ℝ} (hf : Continuous f)
    (μ : ProbabilityMeasure TransferInterval) : Integrable f (μ : Measure TransferInterval) :=
  (ContinuousMap.equivBoundedOfCompact _ _ ⟨f, hf⟩).integrable _

private lemma integral_polynomial (μ : ProbabilityMeasure TransferInterval) (p : ℝ[X]) :
    (∫ x : TransferInterval, p.eval (x : ℝ) ∂(μ : Measure TransferInterval)) =
      ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j * transferMoment μ j := by
  simp_rw [Polynomial.eval_eq_sum_range]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, transferMoment]
  · intro j _
    exact integrable_continuous (by fun_prop) μ

private lemma integral_approx (μ : ProbabilityMeasure TransferInterval)
    (f g : TransferInterval → ℝ) (hf : Continuous f) (hg : Continuous g)
    {ε : ℝ} (hclose : ∀ x, |f x - g x| ≤ ε) :
    |(∫ x, f x ∂(μ : Measure TransferInterval)) - ∫ x, g x ∂(μ : Measure TransferInterval)| ≤ ε := by
  rw [← integral_sub (integrable_continuous hf μ) (integrable_continuous hg μ)]
  refine (abs_integral_le_integral_abs).trans ?_
  calc
    _ ≤ ∫ _x : TransferInterval, ε ∂(μ : Measure TransferInterval) :=
      integral_mono (integrable_continuous (by fun_prop) μ) (integrable_const _) hclose
    _ = ε := by simp

/-- All ordinary moments determine weak convergence on `[0,1]`. -/
theorem tendsto_of_transferMoments {α : Type*} {l : Filter α}
    {μs : α → ProbabilityMeasure TransferInterval} {μ : ProbabilityMeasure TransferInterval}
    (hm : ∀ j, Tendsto (fun i => transferMoment (μs i) j) l (𝓝 (transferMoment μ j))) :
    Tendsto μs l (𝓝 μ) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let g : ℝ → ℝ := fun x => if hx : x ∈ Set.Icc (0 : ℝ) 1 then f ⟨x, hx⟩ else 0
  have hg : ContinuousOn g (Set.Icc (0 : ℝ) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h : (Set.Icc (0 : ℝ) 1).domRestrict g = f := by funext x; exact dif_pos x.property
    rw [h]
    exact f.continuous
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 g hg (ε / 3) (by positivity)
  have hpoly : Tendsto (fun i => ∫ x : TransferInterval, p.eval (x : ℝ) ∂↑(μs i)) l
      (𝓝 (∫ x : TransferInterval, p.eval (x : ℝ) ∂↑μ)) := by
    simp_rw [integral_polynomial]
    exact tendsto_finsetSum _ fun j _ => (hm j).const_mul _
  have happrox (ν : ProbabilityMeasure TransferInterval) :
      |(∫ x, p.eval (x : ℝ) ∂(ν : Measure TransferInterval)) - ∫ x, f x ∂↑ν| ≤ ε / 3 := by
    refine integral_approx ν _ _ (p.continuous.comp continuous_subtype_val) f.continuous fun x => ?_
    have hx : g x = f x := dif_pos x.property
    simpa only [Function.comp_apply, hx] using (hp x x.property).le
  filter_upwards [(Metric.tendsto_nhds.mp hpoly) (ε / 3) (by positivity)] with i hi
  rw [Real.dist_eq] at hi ⊢
  have h_i := happrox (μs i)
  have h_μ := happrox μ
  rcases abs_le.mp h_i with ⟨h_i₁, h_i₂⟩
  rcases abs_le.mp h_μ with ⟨h_μ₁, h_μ₂⟩
  rcases abs_lt.mp hi with ⟨h₁, h₂⟩
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private lemma upperMass_antitone (μ : ProbabilityMeasure TransferInterval) :
    Antitone (upperMass μ) := by
  intro a b hab
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (preimage_mono (Ici_subset_Ici.mpr hab)))

private lemma tendsto_upperMass {α : Type*} {l : Filter α}
    {μs : α → ProbabilityMeasure TransferInterval} {μ : ProbabilityMeasure TransferInterval}
    [NullSingletonClass (μ : Measure TransferInterval)] (hμ : Tendsto μs l (𝓝 μ)) (a : ℝ) :
    Tendsto (fun i => upperMass (μs i) a) l (𝓝 (upperMass μ a)) := by
  have hbd : (μ : Measure TransferInterval) (frontier ((Subtype.val : TransferInterval → ℝ) ⁻¹' Ici a)) = 0 := by
    apply measure_mono_null (continuous_subtype_val.frontier_preimage_subset _)
    rw [frontier_Ici]
    by_cases ha : a ∈ Icc (0 : ℝ) 1
    · have he : (Subtype.val : TransferInterval → ℝ) ⁻¹' {a} = {⟨a, ha⟩} := by
        ext x
        exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
      simp [he]
    · have he : (Subtype.val : TransferInterval → ℝ) ⁻¹' {a} = ∅ := by
        ext x
        have hx : (x : ℝ) ≠ a := fun he => ha (he ▸ x.property)
        simp [hx]
      simp [he]
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hμ hbd
  exact (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp h

private lemma upperMass_bracket (μ : ProbabilityMeasure TransferInterval)
    [NullSingletonClass (μ : Measure TransferInterval)] (a : TransferInterval) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, upperMass μ ((a : ℝ) - δ) - upperMass μ ((a : ℝ) + δ) < ε := by
  have hc : IsClosed ({a} : Set TransferInterval) := isClosed_singleton
  have hrad : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hball := tendsto_measure_cthickening_of_isClosed (μ := (μ : Measure TransferInterval))
    ⟨1, zero_lt_one, measure_ne_top _ _⟩ hc |>.comp hrad
  have hballR := (ENNReal.continuousAt_toReal (measure_ne_top (μ : Measure TransferInterval) {a})).tendsto.comp hball
  have hzero : ((μ : Measure TransferInterval) {a}).toReal = 0 := by simp
  rw [hzero] at hballR
  obtain ⟨n, hn⟩ := (hballR.eventually_lt_const hε).exists
  let δ : ℝ := 1 / (n + 1)
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, ?_⟩
  let lo := (Subtype.val : TransferInterval → ℝ) ⁻¹' Ici ((a : ℝ) - δ)
  let hi := (Subtype.val : TransferInterval → ℝ) ⁻¹' Ici ((a : ℝ) + δ)
  have hsub : hi ⊆ lo := preimage_mono (Ici_subset_Ici.mpr (by linarith))
  have hhi : MeasurableSet hi := measurableSet_Ici.preimage measurable_subtype_coe
  have hdiff : lo \ hi ⊆ Metric.cthickening δ ({a} : Set TransferInterval) := by
    intro x hx
    have hx₁ : (a : ℝ) - δ ≤ (x : ℝ) := hx.1
    have hx₂ : (x : ℝ) < (a : ℝ) + δ := lt_of_not_ge hx.2
    rw [Metric.cthickening_singleton a hδ.le, Metric.mem_closedBall, Subtype.dist_eq, Real.dist_eq]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  change (μ : Measure TransferInterval).real lo - (μ : Measure TransferInterval).real hi < ε
  rw [← measureReal_sdiff hsub hhi]
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hdiff)).trans_lt hn

/-- Weak convergence towards an atomless probability on `[0,1]` is uniform on all upper
intervals. The uniform statement follows by a finite cover of the cutoff interval. -/
theorem eventually_uniform_upperMass {α : Type*} {l : Filter α}
    {μs : α → ProbabilityMeasure TransferInterval} {μ : ProbabilityMeasure TransferInterval}
    [NullSingletonClass (μ : Measure TransferInterval)] (hμ : Tendsto μs l (𝓝 μ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ a : TransferInterval, |upperMass (μs i) a - upperMass μ a| < ε := by
  classical
  choose δ hδ hbracket using fun a => upperMass_bracket μ a (show 0 < ε / 2 by positivity)
  obtain ⟨S, hS⟩ := (isCompact_univ : IsCompact (univ : Set TransferInterval)).elim_finite_subcover
    (fun a => Metric.ball a (δ a)) (fun _ => Metric.isOpen_ball)
    (fun a _ => mem_iUnion.mpr ⟨a, Metric.mem_ball_self (hδ a)⟩)
  have hev : ∀ᶠ i in l, ∀ a ∈ S,
      |upperMass (μs i) ((a : ℝ) - δ a) - upperMass μ ((a : ℝ) - δ a)| < ε / 2 ∧
      |upperMass (μs i) ((a : ℝ) + δ a) - upperMass μ ((a : ℝ) + δ a)| < ε / 2 := by
    rw [Filter.eventually_all_finset S]
    intro a _
    have h₁ := Metric.tendsto_nhds.mp (tendsto_upperMass hμ ((a : ℝ) - δ a)) _ (half_pos hε)
    have h₂ := Metric.tendsto_nhds.mp (tendsto_upperMass hμ ((a : ℝ) + δ a)) _ (half_pos hε)
    simpa only [Real.dist_eq] using h₁.and h₂
  filter_upwards [hev] with i hi a
  obtain ⟨b, hb⟩ := mem_iUnion.mp (hS (mem_univ a))
  obtain ⟨hbS, hbball⟩ := mem_iUnion.mp hb
  have hball := hbball
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt] at hball
  have hlo : (b : ℝ) - δ b ≤ (a : ℝ) := by linarith [hball.1]
  have hup : (a : ℝ) ≤ (b : ℝ) + δ b := by linarith [hball.2]
  have hμlo := upperMass_antitone μ hlo
  have hμup := upperMass_antitone μ hup
  have hilo := upperMass_antitone (μs i) hlo
  have hiup := upperMass_antitone (μs i) hup
  have h₁ := abs_lt.mp (hi b hbS).1
  have h₂ := abs_lt.mp (hi b hbS).2
  exact abs_lt.mpr ⟨by linarith [h₂.1, hbracket b], by linarith [h₁.2, hbracket b]⟩

/-- A finite moment tolerance suffices uniformly over every comparison probability measure. -/
theorem finite_moments_control_upperMass (μ : ProbabilityMeasure TransferInterval)
    [NullSingletonClass (μ : Measure TransferInterval)] {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∃ γ > (0 : ℝ), ∀ ν : ProbabilityMeasure TransferInterval,
      (∀ j ≤ n, |transferMoment ν j - transferMoment μ j| ≤ γ) →
      ∀ a : TransferInterval, |upperMass ν a - upperMass μ a| < ε := by
  classical
  by_contra! h
  have hw (n : ℕ) := h n (1 / (n + 1)) (by positivity)
  choose ν hν using hw
  have hm (j : ℕ) : Tendsto (fun n => transferMoment (ν n) j) atTop (𝓝 (transferMoment μ j)) := by
    refine Metric.tendsto_nhds.mpr fun e he => ?_
    have hseq : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [eventually_ge_atTop j, hseq.eventually_lt_const he] with n hnj hn
    rw [Real.dist_eq]
    exact ((hν n).1 j hnj).trans_lt hn
  have hev := eventually_uniform_upperMass (tendsto_of_transferMoments hm) hε
  obtain ⟨n, hn⟩ := hev.exists
  obtain ⟨a, ha⟩ := (hν n).2
  exact (not_lt_of_ge ha) (hn a)

end Wilson.Spectrum



namespace Wilson.Spectrum

open MeasureTheory Set
open scoped BigOperators

/-- The transfer coordinate corresponding to a nonnegative energy. -/
noncomputable def transferCoordinate (e : ℝ) (he : 0 ≤ e) : TransferInterval :=
  ⟨Real.exp (-e), (Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr he)⟩

variable {ι : Type*} [Fintype ι]

/-- Spectral probability determined by a nonnegative list of squared coordinates that sums to one. -/
noncomputable def coordinateLaw (q : ι → TransferInterval) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) : ProbabilityMeasure TransferInterval :=
  ⟨∑ i, ENNReal.ofReal (w i) • Measure.dirac (q i), ⟨by
    rw [Measure.finsetSum_apply]
    simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i), ht, ENNReal.ofReal_one]⟩⟩

/-- A power moment is the finite spectral average of the corresponding power of the transfer. -/
lemma transferMoment_coordinateLaw (q : ι → TransferInterval) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) (j : ℕ) :
    transferMoment (coordinateLaw q w hw ht) j = ∑ i, w i * (q i : ℝ) ^ j := by
  change (∫ x : TransferInterval, (x : ℝ) ^ j ∂(∑ i, ENNReal.ofReal (w i) • Measure.dirac (q i))) = _
  rw [integral_finsetSum_measure]
  · simp [integral_dirac, ENNReal.toReal_ofReal, hw]
  · intro i _
    exact (integrable_dirac (by simp)).smul_measure (by simp)

/-- The mass of a transfer cutoff is the sum of the squared coordinates at energies at most `h`. -/
lemma upperMass_coordinateLaw_energy (energy : ι → ℝ) (he : ∀ i, 0 ≤ energy i)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) {h : ℝ} (hh : 0 ≤ h) :
    upperMass (coordinateLaw (fun i => transferCoordinate (energy i) (he i)) w hw ht)
      (transferCoordinate h hh) = ∑ i ∈ Finset.univ.filter (fun i => energy i ≤ h), w i := by
  classical
  let S := (Subtype.val : TransferInterval → ℝ) ⁻¹' Ici ((transferCoordinate h hh : TransferInterval) : ℝ)
  change (∑ i, ENNReal.ofReal (w i) • Measure.dirac (transferCoordinate (energy i) (he i))).real S = _
  rw [Measure.real, Measure.finsetSum_apply, ENNReal.toReal_sum]
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hmem : transferCoordinate (energy i) (he i) ∈ S ↔ energy i ≤ h := by
      change Real.exp (-h) ≤ Real.exp (-energy i) ↔ energy i ≤ h
      rw [Real.exp_le_exp, neg_le_neg_iff]
    by_cases hi : energy i ≤ h <;>
      simp [Measure.smul_apply, Measure.dirac_apply, hmem, hi, hw]
  · intro i _
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

/-- An error bound for unnormalized matrix elements gives the moment error after normalizing by
the mass of the spectral vector. -/
lemma normalized_moment_error {mass reference moment referenceMoment γ : ℝ}
    (hreference : 0 < reference) (hγ : γ < reference / 2)
    (hmass : |mass - reference| ≤ γ)
    (hunit : |referenceMoment| ≤ 1) (herror : |moment - reference * referenceMoment| ≤ γ) :
    0 < mass ∧ |moment / mass - referenceMoment| ≤ 4 * γ / reference := by
  have hm : reference / 2 < mass := by linarith [(abs_le.mp hmass).1]
  have hmpos : 0 < mass := by linarith
  have hγnonneg := (abs_nonneg _).trans hmass
  have hnum : |moment - mass * referenceMoment| ≤ 2 * γ := by
    rw [show moment - mass * referenceMoment =
      (moment - reference * referenceMoment) + (reference - mass) * referenceMoment by ring]
    calc
      _ ≤ |moment - reference * referenceMoment| + |(reference - mass) * referenceMoment| :=
        abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul, abs_sub_comm reference mass]
        have hprod := (mul_le_of_le_one_right (abs_nonneg (mass - reference)) hunit).trans hmass
        linarith
  refine ⟨hmpos, ?_⟩
  rw [div_sub' hmpos.ne', abs_div, abs_of_pos hmpos]
  apply (div_le_div_iff₀ hmpos hreference).2
  nlinarith [mul_le_mul_of_nonneg_right hm.le hγnonneg,
    mul_le_mul_of_nonneg_right hnum hreference.le]

/-- Uniform spectral cutoff control from finitely many unnormalized Laplace measurements.
The comparison matrix element at time zero calibrates the positive spectral mass. -/
theorem energy_cdf_of_unnormalized_moments (μ : ProbabilityMeasure TransferInterval)
    [NullSingletonClass (μ : Measure TransferInterval)] {ξ L : ℝ} (hξ : 0 < ξ) (hL : 0 < L) :
    ∃ n : ℕ, ∃ δ > (0 : ℝ), ∀ {ι : Type*} [Fintype ι] (energy w : ι → ℝ)
      (he : ∀ i, 0 ≤ energy i) (hw : ∀ i, 0 ≤ w i),
      (∀ j ≤ n, |(∑ i, w i * Real.exp (-energy i) ^ j) - L * transferMoment μ j| ≤ δ) →
      0 < (∑ i, w i) ∧ ∀ (h : ℝ) (hh : 0 ≤ h),
        |(∑ i ∈ Finset.univ.filter fun i => energy i ≤ h, w i / (∑ k, w k)) -
          upperMass μ (transferCoordinate h hh)| < ξ := by
  obtain ⟨n, γ, hγ, hcontrol⟩ := finite_moments_control_upperMass μ hξ
  let δ := min (L / 4) (γ * L / 4)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδL : δ < L / 2 := (min_le_left _ _).trans_lt (by linarith)
  have hδγ : 4 * δ / L ≤ γ := by
    apply (div_le_iff₀ hL).2
    linarith [min_le_right (L / 4) (γ * L / 4)]
  refine ⟨n, δ, hδ, ?_⟩
  intro ι _ energy w he hw hmeasure
  let total := ∑ i, w i
  have htotal : |total - L| ≤ δ := by
    simpa [total, transferMoment] using hmeasure 0 (Nat.zero_le n)
  have htotalPos : 0 < total := by linarith [(abs_le.mp htotal).1]
  let w' := fun i => w i / total
  have hw' i : 0 ≤ w' i := div_nonneg (hw i) htotalPos.le
  have hsum : ∑ i, w' i = 1 := by dsimp [w']; rw [← Finset.sum_div, div_self htotalPos.ne']
  let ν := coordinateLaw (fun i => transferCoordinate (energy i) (he i)) w' hw' hsum
  have hmom (j : ℕ) (hj : j ≤ n) : |transferMoment ν j - transferMoment μ j| ≤ γ := by
    have hbound : |transferMoment μ j| ≤ 1 := by
      have hnonneg : (0 : ℝ) ≤ transferMoment μ j := integral_nonneg fun x => pow_nonneg x.2.1 _
      rw [abs_of_nonneg hnonneg]
      calc
        _ ≤ ∫ _x : TransferInterval, (1 : ℝ) ∂(μ : Measure TransferInterval) :=
          integral_mono (integrable_continuous (continuous_subtype_val.pow j) μ)
            (integrable_const _) fun x =>
            pow_le_one₀ x.2.1 x.2.2
        _ = _ := by simp
    have herr := (normalized_moment_error hL hδL htotal hbound (hmeasure j hj)).2
    have hν : transferMoment ν j = (∑ i, w i * Real.exp (-energy i) ^ j) / total := by
      change transferMoment (coordinateLaw _ _ _ _) j = _
      rw [transferMoment_coordinateLaw, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => div_mul_eq_mul_div _ _ _
    rw [hν]
    exact herr.trans hδγ
  refine ⟨htotalPos, fun h hh => ?_⟩
  have hclose := hcontrol ν hmom (transferCoordinate h hh)
  rw [show ν = coordinateLaw (fun i => transferCoordinate (energy i) (he i)) w' hw' hsum from rfl,
    upperMass_coordinateLaw_energy energy he w' hw' hsum hh] at hclose
  exact hclose

end Wilson.Spectrum
