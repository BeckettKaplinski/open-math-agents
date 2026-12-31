import OMAStatements.S_mo_86546_c2

open PowerSeries PowerSeries.WithPiTopology Filter
open scoped PowerSeries.WithPiTopology
namespace OMA.S_mo_86546_c2
local instance : TopologicalSpace R := ⊥
local instance : DiscreteTopology R := ⟨rfl⟩

private theorem converges (a : ℕ → S) :
    Multipliable (fun n => 1 + a n * X ^ (n+1)) := by
  apply multipliable_one_add_of_tendsto_order_atTop_nhds_top
  refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun d => eventually_atTop.mpr ⟨d, ?_⟩
  intro n hn
  refine lt_of_lt_of_le ?_ (nat_le_order _ (n+1) ?_)
  · exact_mod_cast Nat.lt_add_one_of_le hn
  · intro i hi
    rw [coeff_mul_X_pow', if_neg (by omega)]

private theorem geo : Multipliable geom := by
  let a : ℕ → S := fun n => geom n * C (Polynomial.X ^ (n+1))
  have h : geom = fun n => 1 + a n * X ^ (n+1) := by
    funext n
    have e : geom n * (1 - (X * C Polynomial.X : S) ^ (n+1)) = 1 :=
      invOfUnit_mul _ 1 (by simp)
    rw [mul_sub, mul_one, mul_pow, mul_comm (X ^ (n+1) : S), ← map_pow, ← mul_assoc] at e
    exact sub_eq_iff_eq_add.mp e
  rw [h]
  exact converges a

private theorem partialProd (n : ℕ) :
    ∏ i ∈ Finset.range n, factor i = stage n := by
  induction n with
  | zero => simp [stage]
  | succ n ih => rw [Finset.prod_range_succ, ih]; rfl

private theorem unitStage (n : ℕ) : constantCoeff (stage n) = 1 := by
  induction n with
  | zero => simp [stage]
  | succ n ih => simp [stage, ih]

private theorem stable (n d : ℕ) (hd : d ≤ n) : coeff d (stage n) = weight d := by
  induction n with
  | zero =>
    obtain rfl : d = 0 := by omega
    simp [stage, weight]
  | succ n ih =>
    rw [stage, mul_add, mul_one, ← mul_assoc, map_add, coeff_mul_X_pow']
    split
    · obtain rfl : d = n+1 := by omega
      rw [Nat.sub_self, coeff_mul_C, coeff_zero_eq_constantCoeff_apply, unitStage]
      ring
    · rw [add_zero, ih (by omega)]

private theorem theta : HasProd factor (PowerSeries.mk weight) := by
  have h : Multipliable factor := converges (fun n => C (weight (n+1) - coeff (n+1) (stage n)))
  have e : ∏' i, factor i = PowerSeries.mk weight := by
    apply PowerSeries.ext
    intro d
    apply tendsto_nhds_unique ((continuous_coeff R d).continuousAt.tendsto.comp h.hasProd.tendsto_prod_nat)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop d] with n hn
    simp only [Function.comp_apply, partialProd, coeff_mk, stable n d hn]
  rw [← e]
  exact h.hasProd

end OMA.S_mo_86546_c2

open OMA.S_mo_86546_c2
local instance : TopologicalSpace R := ⊥
local instance : DiscreteTopology R := ⟨rfl⟩
theorem OMA.solution : type_of% @OMA.S_mo_86546_c2.main := by
  have h := (geo.hasProd.mul geo.hasProd).mul theta
  simp only [← sq] at h
  refine ⟨h, ?_⟩
  rw [h.tprod_eq]
  unfold partitionXY
  ring
