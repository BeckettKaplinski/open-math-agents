import OMAStatements.S_mo_441596_c2
open MeasureTheory Filter OMA.S_mo_441596_c2
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_441596_c2.main := by
  intro N hN Q hQ hc hb hs inst D J L A smooth hJ hL weak m hm C₀ hC est
    ψ lam b mono lzero pzero eig basis a ha ha' f holder
  have pairing (u v : D) :
      inner ℝ (L u) (L v) = ∫ x in Q, v.val x * u.val x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hL u, hL v] with x hx hy
    rw [hx, hy, Real.inner_apply, mul_comm]
  have symm (u v : D) : inner ℝ (L u) (L (A v)) = inner ℝ (L (A u)) (L v) := by
    rw [pairing, real_inner_comm (L v), pairing, weak v u.val (smooth u),
      weak u v.val (smooth v)]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by dsimp only; rw [mul_comm, real_inner_comm]
  let c := fun k => ∫ x in Q, f.val x * (ψ k).val x
  have coeff (k r : ℕ) :
      inner ℝ (L (ψ k)) (L ((A ^ r) f)) = (1 + lam k) ^ r * c k := by
    induction r with
    | zero => simpa [c] using pairing (ψ k) f
    | succ r ih =>
      rw [pow_succ', Module.End.mul_apply, symm, eig, map_smul,
        real_inner_smul_left, ih, pow_succ', mul_assoc]
  have eigen (k r : ℕ) : (A ^ r) (ψ k) = (1 + lam k) ^ r • ψ k := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, eig, smul_smul, pow_succ]
  let S := fun n : ℕ => ∑ k ∈ Finset.range (n + 1), c k • ψ k
  let T := L.comp (A ^ m)
  have term (k : ℕ) : T (c k • ψ k) = b.repr (T f) k • b k := by
    rw [HilbertBasis.repr_apply_apply, ← basis k]
    simp only [T, LinearMap.comp_apply, map_smul, eigen, coeff, smul_smul]
    rw [mul_comm]
  have conv : Tendsto (fun n => T (S n)) atTop (𝓝 (T f)) := by
    simp only [S, map_sum, term]
    exact (b.hasSum_repr (T f)).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have err : Tendsto (fun n => ‖T (f - S n)‖) atTop (𝓝 0) := by
    simp only [map_sub, norm_sub_rev (T f)]
    exact tendsto_iff_norm_sub_tendsto_zero.mp conv
  have uniform : Tendsto (fun n => ‖J (f - S n)‖) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => norm_nonneg _) (fun n => est (f - S n))
    simpa only [T, LinearMap.comp_apply, mul_zero] using err.const_mul C₀
  simpa only [S, c, map_sub, map_sum, map_smul] using uniform
