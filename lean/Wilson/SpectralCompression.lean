import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-! # Simultaneous compression of finite-dimensional operators -/

namespace Wilson.Spectrum

open scoped BigOperators InnerProductSpace

section FiniteDimensional

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]

/-- The trace norm is the sum of the singular values, with their multiplicities. -/
noncomputable def traceNorm (T : E →ₗ[𝕜] E) : ℝ :=
  ∑ i : Fin (Module.finrank 𝕜 E), T.singularValues i

/-- Keep the right singular directions at most `γ`. The discarded dimension is bounded by
`traceNorm T / γ`. The estimate holds for every vector in the resulting subspace. -/
theorem exists_restriction_le_of_traceNorm (T : E →ₗ[𝕜] E) {γ : ℝ} (hγ : 0 < γ) :
    ∃ U : Submodule 𝕜 E,
      γ * ((Module.finrank 𝕜 E : ℝ) - Module.finrank 𝕜 U) ≤ traceNorm T ∧
      ∀ x ∈ U, ‖T x‖ ≤ γ * ‖x‖ := by
  classical
  let n := Module.finrank 𝕜 E
  let S : Finset (Fin n) := Finset.univ.filter fun i => γ < T.singularValues i
  let B := T.isSymmetric_adjoint_comp_self.eigenvectorBasis (rfl : Module.finrank 𝕜 E = n)
  let restrict : E →ₗ[𝕜] (S → 𝕜) :=
    { toFun := fun x i => B.repr x i
      map_add' := by intro x y; ext i; simp
      map_smul' := by intro c x; ext i; simp }
  refine ⟨restrict.ker, ?_, ?_⟩
  · have hr := restrict.finrank_range_add_finrank_ker
    have hl : Module.finrank 𝕜 restrict.range ≤ S.card := by
      simpa [Module.finrank_pi] using restrict.range.finrank_le
    have hk : n - Module.finrank 𝕜 restrict.ker ≤ S.card := by omega
    have hcast : (n : ℝ) - Module.finrank 𝕜 restrict.ker ≤ S.card := by
      rw [← Nat.cast_sub restrict.ker.finrank_le]
      exact_mod_cast hk
    calc
      γ * ((n : ℝ) - Module.finrank 𝕜 restrict.ker) ≤ γ * S.card :=
        mul_le_mul_of_nonneg_left hcast hγ.le
      _ = ∑ _i ∈ S, γ := by simp [nsmul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ S, T.singularValues i :=
        Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2.le
      _ ≤ traceNorm T := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun i _ _ => T.singularValues_nonneg i
  · intro x hx
    have hsq : ‖T x‖ ^ 2 ≤ (γ * ‖x‖) ^ 2 := by
      have hrx : ‖x‖ ^ 2 = ∑ i : Fin n, ‖B.repr x i‖ ^ 2 := by
        rw [← EuclideanSpace.norm_sq_eq, LinearIsometryEquiv.norm_map]
      have hTx : ‖T x‖ ^ 2 = ∑ i : Fin n, T.singularValues i ^ 2 * ‖B.repr x i‖ ^ 2 := by
        have hinner : ⟪x, (T.adjoint ∘ₗ T) x⟫_𝕜 = ⟪T x, T x⟫_𝕜 :=
          LinearMap.adjoint_inner_right T x (T x)
        rw [norm_sq_eq_re_inner (𝕜 := 𝕜), ← hinner, ← B.sum_inner_mul_inner, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← B.repr_apply_apply, ← inner_conj_symm x (B i), ← B.repr_apply_apply]
        change RCLike.re (starRingEnd 𝕜 (B.repr x i) * B.repr ((T.adjoint ∘ₗ T) x) i) = _
        have hdiag := T.isSymmetric_adjoint_comp_self.eigenvectorBasis_apply_self_apply
          (rfl : Module.finrank 𝕜 E = n) x i
        change B.repr ((T.adjoint ∘ₗ T) x) i =
          (T.isSymmetric_adjoint_comp_self.eigenvalues rfl i : 𝕜) * B.repr x i at hdiag
        rw [hdiag, ← T.sq_singularValues_fin (rfl : Module.finrank 𝕜 E = n) i]
        rw [mul_left_comm, RCLike.re_ofReal_mul, RCLike.conj_mul, ← RCLike.ofReal_pow,
          RCLike.ofReal_re]
      rw [hTx, mul_pow, hrx, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : i ∈ S
      · have hz := congrFun (LinearMap.mem_ker.mp hx) ⟨i, hi⟩
        change B.repr x i = 0 at hz
        simp [hz]
      · have hval : T.singularValues i ≤ γ := le_of_not_gt fun h => hi (by simp [S, h])
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (T.singularValues_nonneg i) hval _) (sq_nonneg _)
    exact le_of_sq_le_sq hsq (mul_nonneg hγ.le (norm_nonneg _))

private theorem finrank_intersection_bound {ι : Type*} (s : Finset ι)
    (U : ι → Submodule 𝕜 E) :
    ((Module.finrank 𝕜 E : ℝ) - Module.finrank 𝕜 ↥(s.inf U)) ≤
      ∑ i ∈ s, ((Module.finrank 𝕜 E : ℝ) - Module.finrank 𝕜 (U i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.inf_empty, finrank_top, sub_self, Finset.sum_empty]
  | @insert i s hi ih =>
    rw [Finset.inf_insert, Finset.sum_insert hi]
    have h₁ := Submodule.finrank_sup_add_finrank_inf_eq (U i) (s.inf U)
    have h₂ := (U i ⊔ s.inf U).finrank_le
    have h₁' : (Module.finrank 𝕜 ↥(U i ⊔ s.inf U) : ℝ) +
        Module.finrank 𝕜 ↥(U i ⊓ s.inf U) =
        Module.finrank 𝕜 (U i) + Module.finrank 𝕜 ↥(s.inf U) := by exact_mod_cast h₁
    have h₂' : (Module.finrank 𝕜 ↥(U i ⊔ s.inf U) : ℝ) ≤ Module.finrank 𝕜 E := by exact_mod_cast h₂
    linarith

/-- All sampled time-layer errors can be made small on a single coefficient subspace.
The dimension lost is bounded by the sum of the trace norms divided by the common tolerance. -/
theorem exists_simultaneous_restriction {ι : Type*} [Fintype ι] (T : ι → E →ₗ[𝕜] E)
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ U : Submodule 𝕜 E,
      γ * ((Module.finrank 𝕜 E : ℝ) - Module.finrank 𝕜 U) ≤ ∑ i, traceNorm (T i) ∧
      ∀ i x, x ∈ U → ‖T i x‖ ≤ γ * ‖x‖ := by
  classical
  choose U hdim hnorm using fun i => exists_restriction_le_of_traceNorm (T i) hγ
  refine ⟨Finset.univ.inf U, ?_, ?_⟩
  · calc
      _ ≤ γ * ∑ i, ((Module.finrank 𝕜 E : ℝ) - Module.finrank 𝕜 (U i)) :=
        mul_le_mul_of_nonneg_left (finrank_intersection_bound _ U) hγ.le
      _ = ∑ i, γ * ((Module.finrank 𝕜 E : ℝ) - Module.finrank 𝕜 (U i)) := Finset.mul_sum _ _ _
      _ ≤ ∑ i, traceNorm (T i) := Finset.sum_le_sum fun i _ => hdim i
  · intro i x hx
    exact hnorm i x (Finset.inf_le (f := U) (Finset.mem_univ i) hx)

end FiniteDimensional

end Wilson.Spectrum

