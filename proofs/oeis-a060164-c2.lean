import OMAStatements.S_oeis_a060164_c2

/-!
正割数的可实现性见 J. Arias de Reyna, *Dynamical zeta functions and Kummer
congruences*, Acta Arith. 119 (2005), 39–52, https://arxiv.org/abs/math/0309190 。

这里从正割幂的微分递推出发。递推给出增长下界，也使指数可以按素数幂取模。
对于奇素数，用负指数把同余归结为有限个整数幂的同余。
最后证明最小周期为 d 的点数 W d 是 d 的倍数，再逐个构造循环。
-/

open Filter Topology Finset

namespace SecantOrbits

/-- (sec^k) 的偶阶导数在零点的值。负指数也用同一递推。 -/
private def E : ℕ → ℤ → ℤ
  | 0, _ => 1
  | n + 1, k => k * (k + 1) * E n (k + 2) - k ^ 2 * E n k

private noncomputable def S (k : ℕ) (x : ℝ) : ℝ := (Real.cos x)⁻¹ ^ k

private lemma dS (k : ℕ) {x : ℝ} (hx : Real.cos x ≠ 0) :
    HasDerivAt (S k) (k * S (k+1) x * Real.sin x) x := by
  unfold S
  cases k with
  | zero => simp only [pow_zero, Nat.cast_zero, zero_mul]; exact hasDerivAt_const x 1
  | succ k =>
    convert (((Real.hasDerivAt_cos x).inv hx).pow (k+1)) using 1 <;>
      first | rfl | (simp [pow_succ, div_eq_mul_inv]; ring)

private lemma ddS (k : ℕ) :
    deriv (deriv (S k)) =ᶠ[𝓝 (0 : ℝ)]
      (fun x => ((k : ℝ) * (k + 1)) * S (k+2) x) -
      (fun x => (k : ℝ)^2 * S k x) := by
  have h : ∀ᶠ x in 𝓝 (0 : ℝ), Real.cos x ≠ 0 :=
    Real.continuous_cos.continuousAt.eventually_ne (by simp)
  have hd : deriv (S k) =ᶠ[𝓝 (0 : ℝ)] fun x => k * S (k+1) x * Real.sin x :=
    h.mono fun _ hx => (dS k hx).deriv
  filter_upwards [hd.deriv, h] with x hdx hx
  rw [hdx]
  refine Eq.trans (((dS (k+1) hx).const_mul (k : ℝ)).mul (Real.hasDerivAt_sin x)).deriv ?_
  simp only [Pi.sub_apply, S, Nat.cast_add, Nat.cast_one, pow_succ]
  have hsq := Real.sin_sq_add_cos_sq x
  field_simp
  linear_combination (k : ℝ) * (k + 1) * hsq

private lemma deriv_eq (n k : ℕ) :
    iteratedDeriv (2*n) (S k) 0 = (E n k : ℝ) := by
  induction n generalizing k with
  | zero => simp [E, S]
  | succ n ih =>
    have hs (c : ℝ) (j : ℕ) : ContDiffAt ℝ (↑(2*n : ℕ)) (fun x => c * S j x) 0 :=
      contDiffAt_const.mul ((Real.contDiff_cos.contDiffAt.inv (by simp)).pow j)
    rw [Nat.mul_succ, iteratedDeriv_succ', iteratedDeriv_succ',
      (ddS k).iteratedDeriv_eq, iteratedDeriv_sub (hs _ _) (hs _ _),
      iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field, ih, ih, E]
    push_cast
    rfl

/- 非负系数的多项式对步长为 2 的向前差分封闭。 -/
private inductive PosPoly : (ℤ → ℤ) → Prop
  | const (a : ℤ) (ha : 0 ≤ a) : PosPoly (fun _ => a)
  | var : PosPoly (fun x => x)
  | add {f g} : PosPoly f → PosPoly g → PosPoly (fun x => f x + g x)
  | mul {f g} : PosPoly f → PosPoly g → PosPoly (fun x => f x * g x)

private lemma PosPoly.mono {f} (hf : PosPoly f) {x y : ℤ} (hx : 0 ≤ x) (h : x ≤ y) :
    0 ≤ f x ∧ f x ≤ f y := by
  induction hf with
  | const a ha => exact ⟨ha, le_rfl⟩
  | var => exact ⟨hx, h⟩
  | add _ _ i j => exact ⟨add_nonneg i.1 j.1, add_le_add i.2 j.2⟩
  | mul _ _ i j => exact ⟨mul_nonneg i.1 j.1, mul_le_mul i.2 j.2 j.1 (i.1.trans i.2)⟩

private lemma PosPoly.shift {f} (hf : PosPoly f) : PosPoly (fun x => f (x+2)) := by
  induction hf with
  | const a ha => exact .const a ha
  | var => exact .add .var (.const 2 (by decide))
  | add _ _ i j => exact .add i j
  | mul _ _ i j => exact .mul i j

private lemma PosPoly.diff {f} (hf : PosPoly f) : PosPoly (fun x => f (x+2) - f x) := by
  induction hf with
  | const a ha => simpa using PosPoly.const 0 (by decide)
  | var => simpa using PosPoly.const 2 (by decide)
  | add _ _ i j => convert i.add j using 1; funext x; ring
  | mul hf hg i j =>
    convert (i.mul hg.shift).add (hf.mul j) using 1
    funext x
    ring

private lemma E_poly (n : ℕ) : PosPoly (E n) ∧
    ∃ g, PosPoly g ∧ ∀ k, E (n+1) k = k * g k := by
  induction n with
  | zero =>
    refine ⟨.const 1 (by decide), fun _ => 1, .const 1 (by decide), ?_⟩
    intro k
    simp [E]
    ring
  | succ n ih =>
    obtain ⟨g, hg, he⟩ := ih.2
    have h : PosPoly (E (n+1)) := by
      rw [show E (n+1) = fun k => k * g k from funext he]
      exact .mul .var hg
    refine ⟨h, _, h.shift.add (PosPoly.var.mul h.diff), ?_⟩
    intro k
    rw [E]
    ring

private lemma growth (n : ℕ) : 2 * E (n+1) 1 ≤ E (n+2) 1 := by
  obtain ⟨g, hg, he⟩ := (E_poly n).2
  have h := hg.mono (x := 1) (y := 3) (by decide) (by decide)
  conv_rhs => rw [E]
  rw [he, he]
  norm_num
  omega

/- 对二进模数，在奇数 k 处递推算子模 2 等于恒等算子。 -/
private lemma even_coeff {k : ℤ} (hk : Odd k) :
    2 ∣ k * (k+1) ∧ 2 ∣ k^2 + 1 := by
  obtain ⟨l, rfl⟩ := hk
  exact ⟨⟨(2*l+1)*(l+1), by ring⟩, ⟨2*l^2+2*l+1, by ring⟩⟩

private lemma two_step (r n : ℕ) (k : ℤ) (hk : Odd k) :
    (2 : ℤ)^(r+1) ∣ E (n+2^r) k - E n k := by
  obtain ⟨ha, hb⟩ := even_coeff hk
  induction r generalizing n k with
  | zero =>
    change (2 : ℤ) ∣ E (n+1) k - E n k
    rw [E]
    rw [show k*(k+1)*E n (k+2) - k^2*E n k - E n k =
        k*(k+1)*E n (k+2) - (k^2+1)*E n k by ring]
    exact dvd_sub (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_left hb _)
  | succ r ih =>
    -- 归纳假设给出 2^(r+1) 整除 D。递推使相邻两项之差再多出一个因子 2。
    let D (t : ℕ) (j : ℤ) := E (t+2^r) j - E t j
    have hnext (t : ℕ) : 2 * (2 : ℤ)^(r+1) ∣ D (t+1) k - D t k := by
      rw [show D (t+1) k - D t k =
          k*(k+1)*D t (k+2) - (k^2+1)*D t k by
            unfold D
            rw [Nat.add_right_comm t 1, E, E]
            ring]
      have hk' : Odd (k+2) := hk.add_even (by decide)
      exact dvd_sub (mul_dvd_mul ha (ih t _ hk' (even_coeff hk').1 (even_coeff hk').2))
        (mul_dvd_mul hb (ih t _ hk ha hb))
    have hdiff (m : ℕ) : 2 * (2 : ℤ)^(r+1) ∣ D (n+m) k - D n k := by
      induction m with
      | zero => simp
      | succ m hm =>
        rw [← Nat.add_assoc, ← sub_add_sub_cancel _ (D (n+m) k) (D n k)]
        exact dvd_add (hnext _) hm
    rw [pow_succ' (2 : ℤ), pow_succ (2 : ℕ) r, Nat.mul_two, ← Nat.add_assoc]
    have h := dvd_add (hdiff (2^r)) (mul_dvd_mul (dvd_refl (2 : ℤ)) (ih n _ hk ha hb))
    unfold D at h
    have cancel (x y z : ℤ) : x-y-(y-z)+2*(y-z) = x-z := by ring
    rw [cancel] at h
    exact h

/- 对任意素数，整数的幂满足所需的逐级同余。 -/
private lemma lift_pow {p : ℕ} (hp : p.Prime) (x : ℤ) (r : ℕ) :
    x^(p^(r+1)) ≡ x^(p^r) [ZMOD (p : ℤ)^(r+1)] := by
  induction r with
  | zero => simpa using Int.ModEq.pow_prime_eq_self hp x
  | succ r ih =>
    let a := x^(p^(r+1))
    let b := x^(p^r)
    have hab : a ≡ b [ZMOD (p : ℤ)] :=
      Int.ModEq.of_dvd (dvd_pow_self _ (Nat.succ_ne_zero _)) ih
    have hs : (∑ i ∈ range p, a^i * b^(p-1-i)) ≡
        ∑ _i ∈ range p, b^(p-1) [ZMOD (p : ℤ)] := by
      apply Int.ModEq.sum
      intro i hi
      have hil := mem_range.mp hi
      convert (hab.pow i).mul_right (b^(p-1-i)) using 1
      rw [← pow_add, Nat.add_sub_of_le (show i ≤ p-1 by omega)]
    have hd : (p : ℤ) ∣ ∑ i ∈ range p, a^i * b^(p-1-i) := by
      have h := Int.modEq_iff_dvd.mp hs.symm
      simp only [sum_const, card_range, nsmul_eq_mul] at h
      exact (dvd_sub_left (dvd_mul_right (p : ℤ) _)).mp h
    have hd' := mul_dvd_mul hd (Int.modEq_iff_dvd.mp ih.symm)
    change _ ∣ _ * (a-b) at hd'
    rw [geom_sum₂_mul, pow_succ' (p : ℤ) (r+1) |>.symm] at hd'
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd, pow_succ p (r+1), pow_mul, pow_succ p r, pow_mul]
    unfold a b at hd'
    rw [pow_succ p r, pow_mul] at hd'
    exact hd'

/-- m 个独立正负号之和加上 x 后的 n 次幂，对所有选择求和。 -/
private def M : ℕ → ℕ → ℤ → ℤ
  | 0, n, x => x ^ n
  | m+1, n, x => M m n (x+1) + M m n (x-1)

private lemma M_zero (m : ℕ) (x : ℤ) : M m 0 x = 2^m := by
  induction m generalizing x with
  | zero => simp [M]
  | succ m ih => rw [M, ih, ih, pow_succ, mul_two]

private lemma M_step (m n : ℕ) (x : ℤ) :
    M (m+1) (n+1) x = x * M (m+1) n x +
      (m+1 : ℤ) * (M m n (x+1) - M m n (x-1)) := by
  induction m generalizing x with
  | zero => simp [M, pow_succ]; ring
  | succ m ih =>
    rw [M, ih, ih]
    simp only [M, Nat.cast_succ, add_sub_cancel_right, sub_add_cancel]
    ring

private lemma M_two (m n : ℕ) :
    M (m+2) (n+2) 0 = (m+2 : ℤ)^2 * M (m+2) n 0 -
      4 * (m+2 : ℤ) * (m+1) * M m n 0 := by
  rw [M_step, zero_mul, zero_add, M_step m n (0+1), M_step m n (0-1)]
  simp only [M, Nat.cast_succ, add_sub_cancel_right, sub_add_cancel]
  ring

private lemma moment (m n : ℕ) : M m (2*n) 0 = (-1)^n * 2^m * E n (-(m : ℤ)) := by
  induction n generalizing m with
  | zero => simp [M_zero, E]
  | succ n ih =>
    rw [Nat.mul_succ]
    match m with
    | 0 => simp [M, E]
    | 1 =>
      have h : M 1 (2*n+2) 0 = M 1 (2*n) 0 := by simp [M, pow_add]
      rw [h, ih, E, pow_succ]
      norm_num
      ring
    | m+2 =>
      rw [M_two, ih, ih, E]
      push_cast
      rw [show -((m : ℤ)+2)+2 = -m by ring, pow_succ (-1 : ℤ), pow_add (2 : ℤ)]
      ring

private lemma E_congr {k l q : ℤ} (h : k ≡ l [ZMOD q]) (n : ℕ) :
    E n k ≡ E n l [ZMOD q] := by
  induction n generalizing k l with
  | zero => simp [E]
  | succ n ih =>
    rw [E, E]
    exact ((h.mul (h.add_right 1)).mul (ih (h.add_right 2))).sub ((h.pow 2).mul (ih h))

/- 取 m = p^(r+1) - 1，则 -m 与 1 同余。用 moment 展开后，
   奇素数模数下可约去公因子 2^m，两个符号也相同。 -/
private lemma odd_step {p : ℕ} (hp : p.Prime) (ho : Odd p) (r t : ℕ) :
    E (p^(r+1)*t) 1 ≡ E (p^r*t) 1 [ZMOD (p : ℤ)^(r+1)] := by
  let m := p^(r+1) - 1
  let q := (p : ℤ)^(r+1)
  have hk : (1 : ℤ) ≡ -(m : ℤ) [ZMOD q] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-1, ?_⟩
    unfold m q
    rw [Nat.cast_sub (Nat.one_le_pow _ _ hp.pos), Nat.cast_one, Nat.cast_pow]
    ring
  have hm (j : ℕ) (x : ℤ) :
      M j (2*(p^(r+1)*t)) x ≡ M j (2*(p^r*t)) x [ZMOD q] := by
    induction j generalizing x with
    | zero =>
      rw [M, M, pow_mul, pow_mul, pow_mul, pow_mul]
      exact (lift_pow hp (x^2) r).pow t
    | succ j ih => exact (ih _).add (ih _)
  have sign : (-1 : ℤ)^(p^(r+1)*t) = (-1 : ℤ)^(p^r*t) := by
    rw [pow_mul, pow_mul, (show Odd (p^(r+1)) from ho.pow).neg_one_pow,
      (show Odd (p^r) from ho.pow).neg_one_pow]
  have h := hm m 0
  rw [moment, moment, sign] at h
  have hc : IsCoprime q ((2 : ℤ)^m) := by
    apply IsCoprime.pow
    rw [Int.isCoprime_iff_nat_coprime]
    simpa using (Nat.coprime_two_left.mpr ho).symm
  refine (E_congr hk _).trans (Int.ModEq.trans ?_ (E_congr hk.symm _))
  apply Int.modEq_iff_dvd.mpr
  apply hc.dvd_of_dvd_mul_left
  have hd := Int.modEq_iff_dvd.mp h
  rw [← mul_sub, mul_assoc] at hd
  have hu : IsCoprime q (1 : ℤ) := ⟨0, 1, by ring⟩
  exact hu.neg_right.pow_right.dvd_of_dvd_mul_left hd

private lemma tower {p : ℕ} (hp : p.Prime) (r t : ℕ) :
    E (p^(r+1)*t) 1 ≡ E (p^r*t) 1 [ZMOD (p : ℤ)^(r+1)] := by
  by_cases h : p = 2
  · subst p
    have step (m : ℕ) : E (2^r*t + 2^r*m) 1 ≡ E (2^r*t) 1 [ZMOD (2 : ℤ)^(r+1)] := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.mul_succ, ← Nat.add_assoc]
        exact (Int.modEq_iff_dvd.mpr (two_step r _ 1 (by decide))).symm.trans ih
    rw [pow_succ (2 : ℕ) r, Nat.mul_two, Nat.add_mul, Nat.cast_ofNat]
    exact step t
  · exact odd_step hp (hp.odd_of_ne_two h) r t

private def A (n : ℕ) : ℕ := (E n 1).toNat

private lemma A_cast (n : ℕ) : (A n : ℤ) = E n 1 :=
  Int.toNat_of_nonneg (((E_poly n).1.mono (x := 1) (y := 1) (by decide) le_rfl).1)

private lemma A_sum (n : ℕ) : ∑ d ∈ range n, A d ≤ A n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    cases n with
    | zero => decide
    | succ n =>
      have h := growth n
      rw [← A_cast, ← A_cast, show n+2 = n+1+1 by rfl] at h
      omega

/-- 从总数减去所有较小的可能最小周期所贡献的点数。 -/
private def W (n : ℕ) : ℕ :=
  A n - ∑ d ∈ n.properDivisors.attach, W d.val
termination_by n
decreasing_by exact (Nat.mem_properDivisors.mp d.property).2

private lemma W_sum {n : ℕ} (hn : 0 < n) : ∑ d ∈ n.divisors, W d = A n := by
  have hle (d : ℕ) : W d ≤ A d := by
    rw [W]
    exact Nat.sub_le _ _
  have hs : ∑ d ∈ n.properDivisors, W d ≤ A n := by
    refine (sum_le_sum (fun d _ => hle d)).trans (le_trans ?_ (A_sum n))
    apply sum_le_sum_of_subset
    intro d hd
    exact mem_range.mpr (Nat.mem_properDivisors.mp hd).2
  rw [← Nat.insert_self_properDivisors hn.ne', sum_insert Nat.self_notMem_properDivisors]
  conv_lhs => lhs; rw [W]
  rw [sum_attach, Nat.sub_add_cancel hs]

private lemma A_tower {n p r : ℕ} (hp : p.Prime) (h : p^(r+1) ∣ n) :
    (A n : ℤ) ≡ (A (n/p) : ℤ) [ZMOD (p : ℤ)^(r+1)] := by
  obtain ⟨t, rfl⟩ := h
  rw [A_cast, A_cast, show p^(r+1)*t / p = p^r*t by
    rw [pow_succ', Nat.mul_assoc, Nat.mul_div_cancel_left _ hp.pos]]
  exact tower hp r t

/- n 的因子中未出现在 n/p 的因子表中的那些，均含有 n 的全部 p 因子。
   先证明它们的总贡献可被相应素数幂整除，再用强归纳去掉真因子。 -/
private lemma W_dvd (n : ℕ) (hn : 0 < n) : n ∣ W n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p k hp hpn
    cases k with
    | zero => simp
    | succ r =>
      have hpn' : p ∣ n := (dvd_pow_self _ (Nat.succ_ne_zero _)).trans hpn
      have hq : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hpn') hp.pos
      let D := n.divisors \ (n/p).divisors
      have hnD : n ∈ D := by
        refine mem_sdiff.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_refl _, hn.ne'⟩, ?_⟩
        intro h
        exact (Nat.div_lt_self hn hp.one_lt).not_ge
          (Nat.le_of_dvd hq (Nat.mem_divisors.mp h).1)
      have htotal : p^(r+1) ∣ ∑ d ∈ D, W d := by
        have hs : (∑ d ∈ D, W d) + A (n/p) = A n := by
          rw [← W_sum hq, ← W_sum hn]
          exact sum_sdiff (Nat.divisors_subset_of_dvd hn.ne' (Nat.div_dvd_of_dvd hpn'))
        have h := Int.modEq_iff_dvd.mp (A_tower hp hpn).symm
        rw [← hs, Nat.cast_add, add_sub_cancel_right, ← Nat.cast_pow,
          Int.natCast_dvd_natCast] at h
        exact h
      have hrest : p^(r+1) ∣ ∑ d ∈ D.erase n, W d := by
        apply dvd_sum
        intro d hd
        obtain ⟨hne, hd⟩ := mem_erase.mp hd
        obtain ⟨hd, hnot⟩ := mem_sdiff.mp hd
        have hdpos := Nat.pos_of_mem_divisors hd
        have hdn := (Nat.mem_divisors.mp hd).1
        have hcop : p.Coprime (n/d) := by
          rw [hp.coprime_iff_not_dvd]
          intro h
          apply hnot
          refine Nat.mem_divisors.mpr ⟨(Nat.dvd_div_iff_mul_dvd hpn').mpr ?_, hq.ne'⟩
          rw [Nat.mul_comm]
          exact (Nat.dvd_div_iff_mul_dvd hdn).mp h
        have hpd : p^(r+1) ∣ d := by
          apply (hcop.pow_left (r+1)).dvd_of_dvd_mul_right
          rwa [Nat.mul_div_cancel' hdn]
        exact hpd.trans (ih d (lt_of_le_of_ne (Nat.le_of_dvd hn hdn) hne) hdpos)
      rw [← sum_erase_add _ W hnD] at htotal
      exact (Nat.dvd_add_right hrest).mp htotal

/-- 长度为 d 的循环各有 W d / d 份，末坐标记录循环上的位置。 -/
private abbrev Block (d : ℕ) := Fin (W d / d) × ZMod d
private abbrev X := Σ d : ℕ, Block d

private def rotate : X → X
  | ⟨d, i, j⟩ => ⟨d, i, j + 1⟩

private lemma iterate_rotate (n d : ℕ) (i : Fin (W d / d)) (j : ZMod d) :
    rotate^[n] ⟨d, i, j⟩ = ⟨d, i, j + n⟩ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [rotate, add_assoc]

private lemma periodic_iff (n : ℕ) (hn : 0 < n) (x : X) :
    x ∈ Function.ptsOfPeriod rotate n ↔ x.1 ∈ n.divisors := by
  obtain ⟨d, i, j⟩ := x
  change rotate^[n] ⟨d, i, j⟩ = ⟨d, i, j⟩ ↔ d ∈ n.divisors
  rw [iterate_rotate]
  simp [Nat.mem_divisors, hn.ne', ZMod.natCast_eq_zero_iff]

private lemma count (n : ℕ) (hn : 0 < n) :
    (Function.ptsOfPeriod rotate n).Finite ∧ (Function.ptsOfPeriod rotate n).ncard = A n := by
  let e : Function.ptsOfPeriod rotate n ≃ Σ d : ↥n.divisors, Block d.val :=
    (Equiv.subtypeEquivRight (periodic_iff n hn)).trans
      (Equiv.subtypeSigmaEquiv Block (fun d => d ∈ n.divisors))
  have inst (d : ↥n.divisors) : NeZero d.val :=
    ⟨(Nat.pos_of_mem_divisors d.property).ne'⟩
  refine ⟨Set.finite_coe_iff.mp (Finite.of_equiv _ e.symm), ?_⟩
  rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_sigma, ← W_sum hn,
    ← sum_coe_sort n.divisors W]
  apply sum_congr rfl
  intro d _
  rw [Nat.card_prod, Nat.card_fin, Nat.card_zmod]
  exact Nat.div_mul_cancel (W_dvd _ (Nat.pos_of_mem_divisors d.property))

end SecantOrbits

open SecantOrbits in
theorem OMA.solution : type_of% @OMA.S_oeis_a060164_c2.main := by
  refine ⟨X, rotate, fun n hn => ⟨(count n hn).1, ?_⟩⟩
  rw [(count n hn).2]
  have hc : (A n : ℝ) = (E n 1 : ℝ) := by exact_mod_cast A_cast n
  rw [hc]
  rw [show (fun x : ℝ => (Real.cos x)⁻¹) = S 1 by funext x; simp [S]]
  exact (deriv_eq n 1).symm
