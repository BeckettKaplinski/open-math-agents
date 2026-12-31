import OMAStatements.S_mo_168474_c2

open Polynomial Finset OMA.S_mo_168474_c2

namespace SignedCirculant

variable {n : ℕ} [NeZero n] {d : ℕ}

private lemma fac (d : ℕ) : (factors d).toFinset = d.primeFactors := by
  rw [← Nat.toFinset_factors]
  ext p
  simp [factors]

private lemma bound (l : List ℕ) (h : l.toFinset ⊆ d.primeFactors)
    (nd : l.Nodup) : leaves l ≤ ∏ p ∈ l.toFinset, p := by
  induction l with
  | nil => simp [leaves]
  | cons p l ih =>
    obtain ⟨hp, hl⟩ := List.nodup_cons.mp nd
    rw [List.toFinset_cons, prod_insert (by simpa using hp), leaves, ← two_mul]
    exact Nat.mul_le_mul (Nat.mem_primeFactors.mp (h (by simp : p ∈ (p :: l).toFinset))).1.two_le
      (ih (fun i hi => h (by simp [List.mem_toFinset.mp hi])) hl)

private lemma cost (n : ℕ) :
    (∑ d ∈ n.divisors, n * n * leaves (factors d)) ≤ n ^ 4 := by
  calc
    _ ≤ ∑ _d ∈ n.divisors, n * n * n := by
      refine sum_le_sum fun d hd => Nat.mul_le_mul_left _ ?_
      have h := bound (d := d) (factors d) (fac d).subset (List.nodup_dedup _)
      rw [fac] at h
      exact h.trans ((Nat.le_of_dvd (Nat.pos_of_mem_divisors hd)
        (Nat.prod_primeFactors_dvd d)).trans (Nat.le_of_dvd
          (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) (Nat.mem_divisors.mp hd).1))
    _ = n.divisors.card * (n * n * n) := by simp
    _ ≤ n * (n * n * n) := Nat.mul_le_mul_right _ (Nat.card_divisors_le_self n)
    _ = _ := by ring

/- 支撑集中的每个位置都被 (n/d) 乘已用素数之积消去。新步长 d/p 不被它消去，故两份支撑不交。 -/
private lemma signed (hd : d ∣ n) (l : List ℕ) (h : l.toFinset ⊆ d.primeFactors)
    (nd : l.Nodup) :
    candidate (n := n) d l 0 ≠ 0 ∧
    ∀ i : ZMod n, candidate d l i ≠ 0 →
      ((↑(n / d) * ↑(∏ q ∈ l.toFinset, q) : ZMod n) * i = 0 ∧
      (candidate d l i = -1 ∨ candidate d l i = 1)) := by
  induction l with
  | nil =>
    simp [candidate]
    exact fun _ hi => ⟨hi, Or.inr hi⟩
  | cons p l ih =>
    obtain ⟨hp, hl⟩ := List.nodup_cons.mp nd
    have sub : l.toFinset ⊆ d.primeFactors :=
      fun i hi => h (by simp [List.mem_toFinset.mp hi])
    obtain ⟨hz, hs⟩ := ih sub hl
    obtain ⟨pr, pd, _⟩ := Nat.mem_primeFactors.mp (h (by simp : p ∈ (p :: l).toFinset))
    let b := ∏ q ∈ l.toFinset, q
    let c : ZMod n := ↑(n / d) * ↑b
    let t : ZMod n := ↑(d / p)
    have eq : n / d * (d / p) * p = n := by
      rw [mul_assoc, Nat.div_mul_cancel pd, Nat.div_mul_cancel hd]
    have nz : c * t ≠ 0 := by
      intro he
      have dv : n ∣ n / d * (d / p) * b := by
        rw [← ZMod.natCast_eq_zero_iff]
        push_cast
        dsimp [c, t] at he
        rwa [mul_right_comm]
      have pos : 0 < n / d * (d / p) := Nat.pos_of_ne_zero fun e => by
        rw [e, zero_mul] at eq
        exact NeZero.ne n eq.symm
      have pb := Nat.dvd_of_mul_dvd_mul_left pos (dvd_trans (dvd_of_eq eq) dv)
      obtain ⟨q, hq, pq⟩ := (pr.prime.dvd_finsetProd_iff (fun x : ℕ => x)).mp pb
      have qp := (Nat.mem_primeFactors.mp (sub hq)).1
      exact hp ((Nat.prime_dvd_prime_iff_eq pr qp).mp pq ▸ List.mem_toFinset.mp hq)
    have zero : (p : ZMod n) * (c * t) = 0 := by
      have e : (↑(n / d) : ZMod n) * ↑(d / p) * ↑p = 0 := by
        rw [← Nat.cast_mul, ← Nat.cast_mul, eq, ZMod.natCast_self]
      dsimp [c, t]
      linear_combination (↑b : ZMod n) * e
    have off : ∀ i : ZMod n, candidate d l i ≠ 0 → candidate d l (i + t) = 0 := by
      intro i hi
      by_contra hn
      have e : c * (i + t) = 0 := (hs _ hn).1
      exact nz (by rwa [mul_add, show c * i = 0 from (hs i hi).1, zero_add] at e)
    rw [List.toFinset_cons, prod_insert (by simpa using hp), Nat.cast_mul]
    constructor
    · simpa [candidate, show candidate d l t = 0 by simpa using off 0 hz, t] using hz
    intro i hi
    rw [candidate] at hi ⊢
    change candidate d l (i + t) - candidate d l i ≠ 0 at hi
    rw [show (↑(n / d) : ZMod n) * (↑p * ↑(∏ q ∈ l.toFinset, q)) = ↑p * c by
      dsimp [c,b]; ring, mul_assoc]
    by_cases e : candidate d l i = 0
    · rw [e, sub_zero] at hi ⊢
      obtain ⟨he, hv⟩ := hs _ hi
      change c * (i + t) = 0 at he
      rw [mul_add] at he
      exact ⟨by linear_combination (↑p : ZMod n) * he - zero, hv⟩
    · obtain ⟨he, hv⟩ := hs _ e
      change c * i = 0 at he
      rw [he, mul_zero, show candidate d l (i + ↑(d / p)) = 0 from off i e]
      rcases hv with hv | hv <;> simp [hv]

private noncomputable def diff (d : ℕ) (l : List ℕ) : ℚ[X] :=
  ∏ p ∈ l.toFinset, (X ^ (d / p) - 1)

/- 每个真因子 e 都整除某个 d/p，因此其分圆因子出现在差分多项式中。剩下的第 d 个分圆因子由 f 提供。 -/
private lemma covers (hd : 0 < d) (f : ℚ[X]) (hf : cyclotomic d ℚ ∣ f) :
    X ^ d - 1 ∣ f * diff d (factors d) := by
  rw [← prod_cyclotomic_eq_X_pow_sub_one hd ℚ]
  apply prod_dvd_of_coprime (fun _ _ _ _ h => cyclotomic.isCoprime_rat h)
  intro e he
  by_cases h : e = d
  · subst e
    exact dvd_mul_of_dvd_left hf _
  have ed := (Nat.mem_divisors.mp he).1
  have ne : d / e ≠ 1 := fun eq => h (by
    have a := Nat.div_mul_cancel ed
    rwa [eq, one_mul] at a)
  obtain ⟨p, hp, pd⟩ := Nat.exists_prime_and_dvd ne
  have ep := (Nat.dvd_div_iff_mul_dvd ed).mp pd
  have pd' := dvd_trans (dvd_mul_left p e) ep
  have ep' := (Nat.dvd_div_iff_mul_dvd pd').mpr (by rwa [mul_comm])
  apply dvd_mul_of_dvd_right
  unfold diff
  rw [fac]
  refine dvd_trans ?_ (dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, pd', hd.ne'⟩))
  have pos := Nat.div_pos (Nat.le_of_dvd hd pd') hp.pos
  rw [← prod_cyclotomic_eq_X_pow_sub_one pos ℚ]
  exact dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨ep', pos.ne'⟩)

private def shift (n : ℕ) [NeZero n] : Module.End ℚ (ZMod n → ℚ) where
  toFun v i := v (i + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma shift_pow (k : ℕ) (v : ZMod n → ℚ) (i : ZMod n) :
    (shift n ^ k) v i = v (i + ↑k) := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply, ih]
    change v (i + ↑k + 1) = _
    simp [add_assoc]

private def liftVec (v : ZMod n → ℤ) : ZMod n → ℚ := fun i => v i

private noncomputable def symbol (a : ZMod n → Bool) : ℚ[X] :=
  ∑ j : ZMod n, if a j then X ^ j.val else 0

private lemma kernel (a : ZMod n → Bool) (v : ZMod n → ℤ) :
    aeval (shift n) (symbol a) (liftVec v) = 0 ↔
      ∀ i, ∑ j : ZMod n, (if a j then v (i + j) else 0) = 0 := by
  rw [funext_iff]
  apply forall_congr'
  intro i
  simp only [symbol, map_sum, LinearMap.sum_apply, Finset.sum_apply, Pi.zero_apply]
  have e : ∀ j : ZMod n,
      aeval (shift n) (if a j then X ^ j.val else 0 : ℚ[X]) (liftVec v) i =
        ((if a j then v (i + j) else 0 : ℤ) : ℚ) := by
    intro j
    cases a j <;> simp [ shift_pow, liftVec]
  simp only [e, ← Int.cast_sum, Int.cast_eq_zero]

private lemma apply_diff (l : List ℕ) (nd : l.Nodup) :
    aeval (shift n) (diff d l) (liftVec (candidate d [])) =
      liftVec (candidate d l) := by
  induction l with
  | nil => simp [diff]
  | cons p l ih =>
    obtain ⟨hp, hl⟩ := List.nodup_cons.mp nd
    have e : diff d (p :: l) = (X ^ (d / p) - 1) * diff d l := by
      unfold diff
      rw [List.toFinset_cons, prod_insert (by simpa using hp)]
    rw [e, map_mul, Module.End.mul_apply, ih hl, map_sub, map_pow, aeval_X, map_one]
    ext i
    simp [shift_pow, liftVec, candidate]

/- 循环移位的 n 次幂是恒等映射。若首行多项式与 X^n − 1 互素，Bézout 等式会迫使核向量为零。 -/
private lemma find_factor (a : ZMod n → Bool) (v : ZMod n → ℤ) (hv : v ≠ 0)
    (hk : aeval (shift n) (symbol a) (liftVec v) = 0) :
    ∃ d ∈ n.divisors, cyclotomic d ℚ ∣ symbol a := by
  by_contra! h
  have cp : IsCoprime (symbol a) (X ^ n - 1) := by
    rw [← prod_cyclotomic_eq_X_pow_sub_one (NeZero.pos n) ℚ]
    exact IsCoprime.prod_right fun d hd =>
      ((cyclotomic.irreducible_rat (Nat.pos_of_mem_divisors hd)).coprime_iff_not_dvd.mpr
        (h d hd)).symm
  obtain ⟨u, w, hw⟩ := cp
  have cyc : aeval (shift n) (X ^ n - 1 : ℚ[X]) (liftVec v) = 0 := by
    ext i
    simp [shift_pow]
  have e := congrArg (fun f : ℚ[X] => aeval (shift n) f (liftVec v)) hw
  simp only [map_add, map_mul, LinearMap.add_apply, Module.End.mul_apply,
    hk, cyc, map_zero, add_zero, map_one, Module.End.one_apply] at e
  apply hv
  ext i
  simpa [liftVec] using (congrFun e.symm i)

private lemma works (a : ZMod n → Bool) (hd : d ∈ n.divisors)
    (hf : cyclotomic d ℚ ∣ symbol a) :
    aeval (shift n) (symbol a) (liftVec (candidate d (factors d))) = 0 := by
  have cyc : aeval (shift n) (X ^ d - 1 : ℚ[X]) (liftVec (candidate d [])) = 0 := by
    have e : (↑(n / d) : ZMod n) * ↑d = 0 := by
      rw [← Nat.cast_mul, Nat.div_mul_cancel (Nat.mem_divisors.mp hd).1, ZMod.natCast_self]
    ext i
    simp [shift_pow, liftVec, candidate, mul_add, e]
  obtain ⟨w, hw⟩ := covers (Nat.pos_of_mem_divisors hd) _ hf
  rw [← apply_diff (factors d) (List.nodup_dedup _), ← Module.End.mul_apply, ← map_mul, hw,
    mul_comm, map_mul, Module.End.mul_apply, cyc, map_zero]

private lemma correct (a : ZMod n → Bool) :
    test a = true ↔ ∃ v : ZMod n → ℤ, v ≠ 0 ∧
      (∀ i, v i = -1 ∨ v i = 0 ∨ v i = 1) ∧
      ∀ i, ∑ j : ZMod n, (if a j then v (i + j) else 0) = 0 := by
  simp only [test, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨d, _, hd, hk⟩
    obtain ⟨hz, hs⟩ := signed (Nat.mem_divisors.mp hd).1 (factors d)
      (fac d).subset (List.nodup_dedup _)
    refine ⟨candidate d (factors d), fun e => hz (congrFun e 0), ?_, hk⟩
    intro i
    by_cases e : candidate d (factors d) i = 0
    · exact Or.inr (Or.inl e)
    exact (hs i e).2.imp_right Or.inr
  · rintro ⟨v, hv, _, hk⟩
    obtain ⟨d, hd, hf⟩ := find_factor a v hv ((kernel a v).mpr hk)
    exact ⟨d, Nat.lt_succ_of_le (Nat.le_of_dvd (NeZero.pos n) (Nat.mem_divisors.mp hd).1),
      hd, (kernel a _).mp (works a hd hf)⟩

end SignedCirculant

theorem OMA.solution : type_of% @OMA.S_mo_168474_c2.main := by
  intro n inst a
  exact ⟨SignedCirculant.correct a, SignedCirculant.cost n⟩
