import OMAStatements.S_arxiv_2605_04214_c2

open OMA.S_arxiv_2605_04214_c2

/-!
取 Wiman 循环作用，签名为 (0; 2, 2g+1, 4g+2)。
沿用父版的三个指数，以同一生成元 z 的幂写出所有分支像。
指数之和恰为 z 的阶，且最后一个分支像就是 z，故全群有公共不动点。
-/

private theorem wimanAction (g : ℕ) (hg : 2 ≤ g) :
    admitsPurelyNonFreeAction g (4 * g + 2) := by
  let G := Multiplicative (ZMod (4 * g + 2))
  let z : G := Multiplicative.ofAdd 1
  have hz : orderOf z = 4 * g + 2 := by
    rw [show z = Multiplicative.ofAdd (1 : ZMod (4 * g + 2)) from rfl,
      orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  have hgen (t : G) : ∃ k : ℕ, z ^ k = t := by
    refine ⟨(Multiplicative.toAdd t).val, ?_⟩
    dsimp only [z]
    rw [← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val]
    rfl
  let x : Fin 3 → G := ![z ^ (2 * g + 1), z ^ (2 * g), z]
  have h₀ : orderOf (x 0) = 2 := by
    change orderOf (z ^ (2 * g + 1)) = 2
    have hd : 2 * g + 1 ∣ orderOf z := ⟨2, by omega⟩
    rw [orderOf_pow_of_dvd (by omega) hd, hz,
      show 4 * g + 2 = (2 * g + 1) * 2 by omega, Nat.mul_div_cancel_left _ (by omega)]
  have h₁ : orderOf (x 1) = 2 * g + 1 := by
    change orderOf (z ^ (2 * g)) = 2 * g + 1
    have hd : Nat.gcd (4 * g + 2) (2 * g) = 2 := by
      rw [Nat.gcd_comm, show 4 * g + 2 = 2 * g * 2 + 2 by omega,
        Nat.gcd_mul_left_add_right, Nat.gcd_comm]
      simp
    rw [orderOf_pow, hz, hd]
    omega
  have h₂ : orderOf (x 2) = 4 * g + 2 := hz
  refine ⟨hg, G, inferInstance, inferInstance, ?_, 0, 3, Fin.elim0, Fin.elim0, x,
    ?_, ?_, ?_, ?_, ?_⟩
  · simp only [G, Fintype.card_multiplicative, ZMod.card]
  · intro i
    fin_cases i
    · change 1 < orderOf (x 0)
      omega
    · change 1 < orderOf (x 1)
      omega
    · change 1 < orderOf (x 2)
      omega
  · rw [eq_top_iff]
    intro t _
    obtain ⟨k, rfl⟩ := hgen t
    refine Subgroup.pow_mem _ ?_ k
    apply Subgroup.subset_closure
    exact Or.inl (Or.inl ⟨2, rfl⟩)
  · simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
    change z ^ (2 * g + 1) * (z ^ (2 * g) * z) = 1
    rw [← pow_succ, ← pow_add, show 2 * g + 1 + (2 * g + 1) = orderOf z by omega]
    exact pow_orderOf_eq_one z
  · intro t _
    obtain ⟨k, hk⟩ := hgen t
    refine ⟨2, 1, k, ?_⟩
    rw [one_mul, inv_one, mul_one]
    exact hk.symm
  · rw [Fin.sum_univ_three, h₀, h₁, h₂]
    push_cast
    field_simp
    ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2605_04214_c2.main) := by
  intro hinf
  obtain ⟨g, hg, _, hmax⟩ := hinf.nonempty
  have hle : 4 * g + 2 ≤ 4 * g := hmax.2 (wimanAction g (by omega))
  omega
