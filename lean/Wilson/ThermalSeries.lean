import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Real

namespace Wilson.Thermal

private theorem sum_inverse_six :
    HasSum (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 6) (π ^ 6 / 945) := by
  convert hasSum_zeta_nat (k := 3) (by decide) using 1
  norm_num [show bernoulli 6 = 1 / 42 by decide +kernel]
  ring

-- Including n = 0 contributes zero, by the field convention for division.
theorem thermal_blackbody_coefficient :
    HasSum (fun n : ℕ => 6 / (π ^ 2 * (n : ℝ) ^ 4)) (π ^ 2 / 15) := by
  have hf : (fun n : ℕ => 6 / (π ^ 2 * (n : ℝ) ^ 4)) =
      (fun n : ℕ => (6 / π ^ 2) * (1 / (n : ℝ) ^ 4)) := by
    funext n
    simp [div_eq_mul_inv, mul_inv_rev, mul_comm]
    ring
  have hc : π ^ 2 / 15 = 6 / π ^ 2 * (π ^ 4 / 90) := by
    field_simp [Real.pi_ne_zero]
    norm_num
  rw [hf, hc]
  exact hasSum_zeta_four.mul_left (6 / π ^ 2)

private theorem bernoulli_four_eval (q : ℝ) :
    ((Polynomial.bernoulli 4).map (algebraMap ℚ ℝ)).eval q =
      q ^ 2 * (1 - q) ^ 2 - 1 / 30 := by
  simp only [Polynomial.bernoulli, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [show bernoulli 0 = 1 by decide +kernel,
    show bernoulli 1 = -1 / 2 by decide +kernel,
    show bernoulli 2 = 1 / 6 by decide +kernel,
    show bernoulli 3 = 0 by decide +kernel,
    show bernoulli 4 = -1 / 30 by decide +kernel,
    show Nat.choose 4 2 = 6 by decide +kernel]
  ring

/-- The limiting adjoint trace series evaluates to the Stefan--Boltzmann
constant minus the Weiss polynomial in the normalized angle. -/
theorem weiss_cosine_series {q : ℝ} (hq : q ∈ Set.Icc 0 1) :
    HasSum (fun n : ℕ => (2 / π ^ 2) *
        ((1 : ℝ) / (n : ℝ) ^ 4 + 2 * (1 / (n : ℝ) ^ 4 * cos (2 * π * n * q))))
      (π ^ 2 / 15 - (4 * π ^ 2 / 3) * q ^ 2 * (1 - q) ^ 2) := by
  have hcos := hasSum_one_div_nat_pow_mul_cos (k := 2) (by decide) hq
  have hexact := (hasSum_zeta_four.add (hcos.mul_left 2)).mul_left (2 / π ^ 2)
  have hvalue : (2 / π ^ 2) * (π ^ 4 / 90 + 2 *
      ((-1 : ℝ) ^ 3 * (2 * π) ^ 4 / 2 / (4 : ℕ).factorial *
        ((Polynomial.bernoulli 4).map (algebraMap ℚ ℝ)).eval q)) =
      π ^ 2 / 15 - (4 * π ^ 2 / 3) * q ^ 2 * (1 - q) ^ 2 := by
    rw [bernoulli_four_eval]
    norm_num [Nat.factorial]
    field_simp [Real.pi_ne_zero]
    ring
  rw [← hvalue]
  exact hexact

/-- The signed endpoint difference gives an odd-mode filter. The closed
form uses `32 (1 - 2⁻⁶) ζ(6) / π²`. -/
theorem thermal_first_lattice_coefficient :
    HasSum (fun n : ℕ => 32 / (π ^ 2 * (n : ℝ) ^ 6) -
        32 / (π ^ 2 * (2 * (n : ℝ)) ^ 6)) (π ^ 4 / 30) := by
  have hf : (fun n : ℕ => 32 / (π ^ 2 * (n : ℝ) ^ 6) -
        32 / (π ^ 2 * (2 * (n : ℝ)) ^ 6)) =
      (fun n : ℕ => (32 * (1 - (2 : ℝ)⁻¹ ^ 6) / π ^ 2) * (1 / (n : ℝ) ^ 6)) := by
    funext n
    simp only [mul_pow, div_eq_mul_inv, mul_inv_rev, inv_pow]
    norm_num
    ring
  have hc : π ^ 4 / 30 = 32 * (1 - (2 : ℝ)⁻¹ ^ 6) / π ^ 2 * (π ^ 6 / 945) := by
    norm_num
    field_simp [Real.pi_ne_zero]
    ring
  rw [hf, hc]
  exact sum_inverse_six.mul_left (32 * (1 - (2 : ℝ)⁻¹ ^ 6) / π ^ 2)

end Wilson.Thermal
