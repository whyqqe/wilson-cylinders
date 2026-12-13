import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Scalar parts of Sections 3, 5 and 6 of `WilsonCylinders.tex`.

The twisted determinant already uses the three adjoint eigenphases. The finite
momentum result below handles the resulting real factors and their endpoint
maximizers. The pressure-location theorem takes the two pressure error bounds
and a supporting line as inputs. It makes no assertion about their existence
for the Wilson integral.
-/

namespace Wilson.Thermal

open Set

/-- The product of the charged factors with adjoint trace parameter `x = u²`. -/
def chargedFactor (z x : ℝ) : ℝ := (1 - z) ^ 2 + 4 * z * (1 - x)

/-- The determinant contribution from the neutral phase and the two charged
phases. Here `x` is the square of the normalized trace. -/
theorem twisted_determinant_factor (z x : ℝ) :
    (1 - z) * (1 - 2 * z * (2 * x - 1) + z ^ 2) =
      (1 - z) * chargedFactor z x := by
  unfold chargedFactor
  ring

theorem chargedFactor_pos {z x : ℝ} (hz : 0 < z) (hz' : z < 1) (hx : x ≤ 1) :
    0 < chargedFactor z x := by
  unfold chargedFactor
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (sub_pos.mpr hz'))
    (mul_nonneg (by positivity) (sub_nonneg.mpr hx))

/-- At fixed momentum, the holonomy-dependent pressure is a negative logarithm
of the affine charged factor. The neutral logarithm is independent of `x`. -/
noncomputable def modePressure (z x : ℝ) : ℝ := -Real.log (chargedFactor z x)

theorem modePressure_strictMono {z : ℝ} (hz : 0 < z) (hz' : z < 1) :
    StrictMonoOn (modePressure z) (Icc 0 1) := by
  intro x hx y hy hxy
  unfold modePressure
  apply neg_lt_neg
  apply Real.log_lt_log (chargedFactor_pos hz hz' hy.2)
  unfold chargedFactor
  nlinarith [mul_pos hz (sub_pos.mpr hxy)]

theorem modePressure_strictConvex {z : ℝ} (hz : 0 < z) (hz' : z < 1) :
    StrictConvexOn ℝ (Icc 0 1) (modePressure z) := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have hdiff : chargedFactor z x ≠ chargedFactor z y := by
    intro h
    apply hxy
    unfold chargedFactor at h
    have hprod : z * (x - y) = 0 := by nlinarith only [h]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (ne_of_gt hz))
  have hlog := strictConcaveOn_log_Ioi.2
    (chargedFactor_pos hz hz' hx.2) (chargedFactor_pos hz hz' hy.2) hdiff ha hb hab
  simp only [smul_eq_mul] at hlog ⊢
  have hmix : chargedFactor z (a * x + b * y) =
      a * chargedFactor z x + b * chargedFactor z y := by
    rw [show b = 1 - a by linarith]
    unfold chargedFactor
    ring
  unfold modePressure
  rw [hmix]
  linarith

/-- Every positive weighted finite sum of mode pressures, tilted by `-λx`, has
strictly smaller values in the interior than the larger endpoint value. -/
theorem finite_tilted_pressure_lt_endpoints {ι : Type*} (s : Finset ι)
    (hs : s.Nonempty) (weight z : ι → ℝ)
    (hw : ∀ i ∈ s, 0 < weight i) (hz : ∀ i ∈ s, 0 < z i)
    (hz' : ∀ i ∈ s, z i < 1) (coupling x : ℝ) (hx : 0 < x) (hx' : x < 1) :
    (∑ i ∈ s, weight i * modePressure (z i) x) - coupling * x <
      max (∑ i ∈ s, weight i * modePressure (z i) 0)
        ((∑ i ∈ s, weight i * modePressure (z i) 1) - coupling) := by
  let low := ∑ i ∈ s, weight i * modePressure (z i) 0
  let high := (∑ i ∈ s, weight i * modePressure (z i) 1) - coupling
  change _ < max low high
  have hchord (i : ι) (hi : i ∈ s) :
      weight i * modePressure (z i) x <
        (1 - x) * (weight i * modePressure (z i) 0) +
          x * (weight i * modePressure (z i) 1) := by
    have h := (modePressure_strictConvex (hz i hi) (hz' i hi)).2
      (show (0 : ℝ) ∈ Icc 0 1 by simp) (show (1 : ℝ) ∈ Icc 0 1 by simp)
      zero_ne_one (sub_pos.mpr hx') hx (show (1 - x) + x = 1 by ring)
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at h
    calc
      _ < weight i * ((1 - x) * modePressure (z i) 0 + x * modePressure (z i) 1) :=
        mul_lt_mul_of_pos_left h (hw i hi)
      _ = _ := by ring
  have hsum := Finset.sum_lt_sum_of_nonempty hs hchord
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hinterior : (∑ i ∈ s, weight i * modePressure (z i) x) - coupling * x <
      (1 - x) * low + x * high := by
    calc
      _ < (1 - x) * (∑ i ∈ s, weight i * modePressure (z i) 0) +
          x * (∑ i ∈ s, weight i * modePressure (z i) 1) - coupling * x :=
        sub_lt_sub_right hsum _
      _ = _ := by dsimp [low, high]; ring
  refine hinterior.trans_le ?_
  calc
    _ ≤ (1 - x) * max low high + x * max low high := add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hx'.le))
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hx.le)
    _ = _ := by ring

noncomputable def weiss (u : ℝ) : ℝ :=
  let q := Real.arccos u / Real.pi
  (4 * Real.pi ^ 2 / 3) * q ^ 2 * (1 - q) ^ 2

/-- The difference between the two endpoint pressures in the limiting
Weiss potential is exactly `π²/12`. -/
theorem weiss_endpoint_difference : weiss 0 - weiss 1 = Real.pi ^ 2 / 12 := by
  have hp := Real.pi_ne_zero
  have h : Real.pi / 2 / Real.pi = 1 / 2 := by field_simp
  simp only [weiss, Real.arccos_zero, Real.arccos_one, h, zero_div]
  ring

noncomputable def corner (a b coupling : ℝ) : ℝ := max a (b - coupling)

/-- From the two uniform pressure comparisons and the midpoint supporting
slope one gets the explicit coexistence-location bound `4d`. -/
theorem coexistence_location {a b coupling d : ℝ} {pressure : ℝ → ℝ}
    (hcoupling : |pressure coupling - corner a b coupling| ≤ d)
    (hc : |pressure (b - a) - corner a b (b - a)| ≤ d)
    (hsupport : pressure coupling - (b - a - coupling) / 2 ≤ pressure (b - a)) :
    |coupling - (b - a)| ≤ 4 * d := by
  have hcorner : corner a b (b - a) = a := by
    unfold corner
    rw [show b - (b - a) = a by ring, max_self]
  have hleft : a ≤ corner a b coupling := le_max_left _ _
  have hright : b - coupling ≤ corner a b coupling := le_max_right _ _
  rw [hcorner] at hc
  have hlow := (abs_le.mp hcoupling).1
  have hhigh := (abs_le.mp hc).2
  rw [abs_le]
  constructor <;> linarith

/-- The asymptotic heat-trace variational problem has an explicit minimizer.
The relation `x t⁴ = 3a` is its critical point equation. -/
theorem thermal_legendre_minimizer {a x t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (htx : x * t ^ 4 = 3 * a) : ∀ s > 0,
    4 * a / t ^ 3 ≤ s * x + a / s ^ 3 := by
  intro s hs
  have hx : x = 3 * a / t ^ 4 := (eq_div_iff (by positivity)).2 htx
  have hidentity : s * x + a / s ^ 3 - 4 * a / t ^ 3 =
      a * (s - t) ^ 2 * (3 * s ^ 2 + 2 * s * t + t ^ 2) / (s ^ 3 * t ^ 4) := by
    rw [hx]
    field_simp
    ring
  exact sub_nonneg.mp (hidentity ▸ (by positivity :
    0 ≤ a * (s - t) ^ 2 * (3 * s ^ 2 + 2 * s * t + t ^ 2) / (s ^ 3 * t ^ 4)))

theorem thermal_legendre_minimum {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    let t := Real.sqrt (Real.sqrt (3 * a / x))
    IsLeast ((fun s : ℝ => s * x + a / s ^ 3) '' Ioi 0) (4 * a / t ^ 3) := by
  dsimp only
  let t := Real.sqrt (Real.sqrt (3 * a / x))
  have ht : 0 < t := by dsimp [t]; positivity
  have hpow : t ^ 4 = 3 * a / x := by
    calc
      t ^ 4 = (t ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (3 * a / x)) ^ 2 := by
        rw [show t ^ 2 = Real.sqrt (3 * a / x) from Real.sq_sqrt (by positivity)]
      _ = 3 * a / x := Real.sq_sqrt (by positivity)
  have htx : x * t ^ 4 = 3 * a := by rw [hpow]; field_simp
  change IsLeast _ (4 * a / t ^ 3)
  constructor
  · refine ⟨t, ht, ?_⟩
    rw [show x = 3 * a / t ^ 4 from (eq_div_iff (by positivity)).2 htx]
    field_simp
    ring
  · rintro y ⟨s, hs, rfl⟩
    exact thermal_legendre_minimizer ha ht htx s hs

end Wilson.Thermal
