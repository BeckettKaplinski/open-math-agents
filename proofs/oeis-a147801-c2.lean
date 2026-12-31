import OMAStatements.S_oeis_a147801_c2

open OMA.S_oeis_a147801_c2

namespace OMA.A147801C2Aux

noncomputable section

/-- Fuel-bounded search for the least divisor `≥ d` of `x` (trial division up to `√x`). -/
noncomputable def sfAux (x : ℕ) (f : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => x)
    (fun _ r d => if x < d * d then x else if x % d = 0 then d else r (d + 1)) f

lemma sfAux_succ (x f d : ℕ) :
    sfAux x (f + 1) d = if x < d * d then x else if x % d = 0 then d else sfAux x f (d + 1) :=
  rfl

lemma sfAux_eq (x : ℕ) (hx : 2 ≤ x) :
    ∀ f d, 2 ≤ d → x < f + d → (∀ e, 2 ≤ e → e < d → ¬ e ∣ x) →
      sfAux x f d = Nat.minFac x := by
  intro f
  induction f with
  | zero =>
    intro d hd hfd hinv
    exact absurd (dvd_refl x) (hinv x hx (by omega))
  | succ f ih =>
    intro d hd hfd hinv
    by_cases h1 : x < d * d
    · rw [sfAux_succ, if_pos h1]
      have hp : Nat.Prime x := by
        by_contra hnp
        have h3 := Nat.minFac_sq_le_self (by omega) hnp
        have h5 : 2 ≤ x.minFac := (Nat.minFac_prime (by omega)).two_le
        have h4 : x.minFac < d := by
          by_contra h6
          have h6' : d ≤ x.minFac := not_lt.1 h6
          have : d * d ≤ x.minFac ^ 2 := by nlinarith
          omega
        exact hinv _ h5 h4 (Nat.minFac_dvd x)
      exact hp.minFac_eq.symm
    · by_cases h2 : x % d = 0
      · rw [sfAux_succ, if_neg h1, if_pos h2]
        have hdvd : d ∣ x := Nat.dvd_of_mod_eq_zero h2
        have h5 : 2 ≤ x.minFac := (Nat.minFac_prime (by omega)).two_le
        apply le_antisymm
        · exact not_lt.1 fun h => hinv _ h5 h (Nat.minFac_dvd x)
        · exact Nat.minFac_le_of_dvd hd hdvd
      · rw [sfAux_succ, if_neg h1, if_neg h2]
        apply ih (d + 1) (by omega) (by omega)
        intro e he1 he2
        rcases Nat.lt_succ_iff_lt_or_eq.1 he2 with h | h
        · exact hinv e he1 h
        · subst h
          intro hd'
          exact h2 (Nat.mod_eq_zero_of_dvd hd')

/-- One step of the radical recursion, given the least prime factor `d` of `x`. -/
def rcStep (r : ℕ → ℕ) (x d : ℕ) : ℕ :=
  if (x / d) % d = 0 then r (x / d) else d * r (x / d)

/-- Fuel-bounded computation of the squarefree kernel. -/
def rcAux : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f + 1, x => if x ≤ 1 then 1 else rcStep (rcAux f) x (sfAux x x 2)

/-- Computable squarefree kernel. -/
def rc (x : ℕ) : ℕ := rcAux x x

lemma relPrime_of_coprime {a b : ℕ} (h : Nat.Coprime a b) : IsRelPrime a b := by
  intro d hda hdb
  have : d ∣ Nat.gcd a b := Nat.dvd_gcd hda hdb
  rw [Nat.Coprime.gcd_eq_one h] at this
  exact Nat.isUnit_iff.2 (Nat.dvd_one.1 this)

lemma radical_step (d y : ℕ) (hp : d.Prime) (hy : 0 < y) :
    UniqueFactorizationMonoid.radical (d * y) =
      if y % d = 0 then UniqueFactorizationMonoid.radical y
      else d * UniqueFactorizationMonoid.radical y := by
  by_cases h : y % d = 0
  · rw [if_pos h]
    have hdy : d ∣ y := Nat.dvd_of_mod_eq_zero h
    apply Nat.dvd_antisymm
    · have hxy : d * y ∣ y ^ 2 := by
        rw [pow_two]
        exact Nat.mul_dvd_mul hdy (dvd_refl y)
      have := UniqueFactorizationMonoid.radical_dvd_radical hxy (pow_ne_zero 2 hy.ne')
      rwa [UniqueFactorizationMonoid.radical_pow y (by norm_num)] at this
    · exact UniqueFactorizationMonoid.radical_dvd_radical (Dvd.intro_left d rfl)
        (Nat.mul_pos hp.pos hy).ne'
  · rw [if_neg h]
    have hcop : Nat.Coprime d y :=
      (Nat.Prime.coprime_iff_not_dvd hp).2 (fun h' => h (Nat.mod_eq_zero_of_dvd h'))
    rw [UniqueFactorizationMonoid.radical_mul (relPrime_of_coprime hcop),
      UniqueFactorizationMonoid.radical_of_prime hp.prime, normalize_eq]

lemma rcAux_eq : ∀ f x, 0 < x → x ≤ f → rcAux f x = UniqueFactorizationMonoid.radical x := by
  intro f
  induction f with
  | zero => intro x hx hxf; omega
  | succ f ih =>
    intro x hx hxf
    by_cases h1 : x ≤ 1
    · have : x = 1 := by omega
      subst this
      simp [rcAux]
    · have hx2 : 2 ≤ x := by omega
      have hsf : sfAux x x 2 = Nat.minFac x :=
        sfAux_eq x hx2 x 2 le_rfl (by omega) (by intro e he1 he2; omega)
      have hp : (Nat.minFac x).Prime := Nat.minFac_prime (by omega)
      obtain ⟨y, hy⟩ := Nat.minFac_dvd x
      have hy0 : 0 < y := by
        rcases Nat.eq_zero_or_pos y with h | h
        · subst h
          simp at hy
          omega
        · exact h
      have hxdiv : x / Nat.minFac x = y := Nat.div_eq_of_eq_mul_right hp.pos hy
      have hyf : y ≤ f := by
        have h2 := hp.two_le
        have : y < x := by
          conv_rhs => rw [hy]
          nlinarith
        omega
      have ihy := ih y hy0 hyf
      have hstep := radical_step (Nat.minFac x) y hp hy0
      rw [← hy] at hstep
      rw [rcAux, if_neg h1, rcStep, hsf, hxdiv, ihy, hstep]

lemma rc_eq (x : ℕ) (hx : 0 < x) : rc x = UniqueFactorizationMonoid.radical x :=
  rcAux_eq x x hx le_rfl

lemma kv_eq (n m : ℕ) (hm : m ∈ splits n) :
    kernelValue n m = rc m * rc (3 ^ n - m) := by
  obtain ⟨h0, h1, h2⟩ := hm
  have hle : m ≤ 3 ^ n := h1.le
  have hc3 : Nat.Coprime m (3 ^ n) := Nat.Coprime.pow_right n h2
  have hd : Nat.gcd m (3 ^ n - m) ∣ 3 ^ n := by
    have := Nat.dvd_add (Nat.gcd_dvd_left m (3 ^ n - m)) (Nat.gcd_dvd_right m (3 ^ n - m))
    rwa [Nat.add_sub_of_le hle] at this
  have hd2 : Nat.gcd m (3 ^ n - m) ∣ Nat.gcd m (3 ^ n) :=
    Nat.dvd_gcd (Nat.gcd_dvd_left _ _) hd
  rw [Nat.Coprime.gcd_eq_one hc3] at hd2
  have hcop : Nat.Coprime m (3 ^ n - m) := Nat.dvd_one.1 hd2
  have hpos : 0 < 3 ^ n - m := Nat.sub_pos_of_lt h1
  unfold kernelValue
  rw [UniqueFactorizationMonoid.radical_mul (relPrime_of_coprime hcop), rc_eq m h0,
    rc_eq _ hpos]

/-- One step of the early-exit radical recursion, given the least prime factor `d` of `x`. -/
def rcStepT (r : ℕ → ℕ → ℕ) (acc x d : ℕ) : ℕ :=
  if (x / d) % d = 0 then r acc (x / d) else r (acc * d) (x / d)

/-- Early-exit lower bound for `acc * radical x`: stops as soon as the partial product reaches `T`. -/
noncomputable def rcT (T : ℕ) (f : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun acc _ => acc)
    (fun _ r acc x =>
      if T ≤ acc then acc else if x ≤ 1 then acc else rcStepT r acc x (sfAux x x 2)) f

lemma rcT_zero (T acc x : ℕ) : rcT T 0 acc x = acc := rfl

lemma rcT_succ (T f acc x : ℕ) :
    rcT T (f + 1) acc x =
      if T ≤ acc then acc else if x ≤ 1 then acc else rcStepT (rcT T f) acc x (sfAux x x 2) :=
  rfl

lemma split_x (x : ℕ) (hx : 2 ≤ x) :
    ∃ y, Nat.Prime (sfAux x x 2) ∧ x = sfAux x x 2 * y ∧ x / sfAux x x 2 = y ∧ 0 < y := by
  have hsf : sfAux x x 2 = Nat.minFac x :=
    sfAux_eq x hx x 2 le_rfl (by omega) (by intro e he1 he2; omega)
  have hp : (Nat.minFac x).Prime := Nat.minFac_prime (by omega)
  obtain ⟨y, hy⟩ := Nat.minFac_dvd x
  have hy0 : 0 < y := by
    rcases Nat.eq_zero_or_pos y with h | h
    · subst h
      simp at hy
      omega
    · exact h
  refine ⟨y, ?_, ?_, ?_, hy0⟩
  · rw [hsf]; exact hp
  · rw [hsf]; exact hy
  · rw [hsf]; exact Nat.div_eq_of_eq_mul_right hp.pos hy

lemma rcT_le (T : ℕ) :
    ∀ f acc x, 0 < x → rcT T f acc x ≤ acc * UniqueFactorizationMonoid.radical x := by
  intro f
  induction f with
  | zero =>
    intro acc x hx
    have hpos : 0 < UniqueFactorizationMonoid.radical x :=
      Nat.pos_of_ne_zero UniqueFactorizationMonoid.radical_ne_zero
    rw [rcT_zero]
    exact Nat.le_mul_of_pos_right acc hpos
  | succ f ih =>
    intro acc x hx
    have hpos : 0 < UniqueFactorizationMonoid.radical x :=
      Nat.pos_of_ne_zero UniqueFactorizationMonoid.radical_ne_zero
    have hle : acc ≤ acc * UniqueFactorizationMonoid.radical x :=
      Nat.le_mul_of_pos_right acc hpos
    by_cases h0 : T ≤ acc
    · rw [rcT_succ, if_pos h0]; exact hle
    · by_cases h1 : x ≤ 1
      · rw [rcT_succ, if_neg h0, if_pos h1]; exact hle
      · rw [rcT_succ, if_neg h0, if_neg h1, rcStepT]
        obtain ⟨y, hp, hy, hdiv, hy0⟩ := split_x x (by omega)
        generalize sfAux x x 2 = d at hp hy hdiv ⊢
        have hstep := radical_step d y hp hy0
        rw [← hy] at hstep
        rw [hdiv]
        by_cases hdy : y % d = 0
        · rw [if_pos hdy]
          rw [if_pos hdy] at hstep
          rw [hstep]
          exact ih acc y hy0
        · rw [if_neg hdy]
          rw [if_neg hdy] at hstep
          calc _ ≤ acc * d * UniqueFactorizationMonoid.radical y := ih (acc * d) y hy0
            _ = acc * UniqueFactorizationMonoid.radical x := by rw [hstep]; ring

/-- Lower bound for the squarefree kernel of `m * (N - m)` with threshold `T`. -/
def lb (T N m : ℕ) : ℕ := rcT T 64 (rcT T 64 1 m) (N - m)

lemma lb_le (n m T : ℕ) (hm : m ∈ splits n) : lb T (3 ^ n) m ≤ kernelValue n m := by
  obtain ⟨h0, h1, h2⟩ := hm
  have hle : m ≤ 3 ^ n := h1.le
  have hc3 : Nat.Coprime m (3 ^ n) := Nat.Coprime.pow_right n h2
  have hd : Nat.gcd m (3 ^ n - m) ∣ 3 ^ n := by
    have := Nat.dvd_add (Nat.gcd_dvd_left m (3 ^ n - m)) (Nat.gcd_dvd_right m (3 ^ n - m))
    rwa [Nat.add_sub_of_le hle] at this
  have hd2 : Nat.gcd m (3 ^ n - m) ∣ Nat.gcd m (3 ^ n) :=
    Nat.dvd_gcd (Nat.gcd_dvd_left _ _) hd
  rw [Nat.Coprime.gcd_eq_one hc3] at hd2
  have hcop : Nat.Coprime m (3 ^ n - m) := Nat.dvd_one.1 hd2
  have hpos : 0 < 3 ^ n - m := Nat.sub_pos_of_lt h1
  have hA := rcT_le T 64 1 m h0
  have hB := rcT_le T 64 (rcT T 64 1 m) (3 ^ n - m) hpos
  unfold kernelValue lb
  rw [UniqueFactorizationMonoid.radical_mul (relPrime_of_coprime hcop)]
  rw [one_mul] at hA
  exact hB.trans (Nat.mul_le_mul_right _ hA)

/-- The per-`m` check. -/
def good (N a m0 m : ℕ) : Bool :=
  decide (m % 3 = 0) ||
    (if m < m0 then decide (a + 1 ≤ lb (a + 1) N m) else decide (a ≤ lb a N m))

noncomputable def allOk (P : ℕ → Bool) (k : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun k r => P (k + 1) && r) k

lemma allOk_succ (P : ℕ → Bool) (k : ℕ) : allOk P (k + 1) = (P (k + 1) && allOk P k) := rfl

lemma allOk_sound (P : ℕ → Bool) :
    ∀ k, allOk P k = true → ∀ m, 1 ≤ m → m ≤ k → P m = true := by
  intro k
  induction k with
  | zero => intro _ m h1 h2; omega
  | succ k ih =>
    intro h m h1 h2
    rw [allOk_succ, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge m (k + 1) with hlt | hge
    · exact ih h.2 m h1 (by omega)
    · have : m = k + 1 := by omega
      subst this
      exact h.1

lemma splits_symm (n m : ℕ) (hn : 1 ≤ n) (hm : m ∈ splits n) : 3 ^ n - m ∈ splits n := by
  obtain ⟨h0, h1, h2⟩ := hm
  refine ⟨Nat.sub_pos_of_lt h1, Nat.sub_lt (by omega) h0, ?_⟩
  have h3n : 3 ∣ 3 ^ n := dvd_pow_self 3 (by omega)
  have hnd : ¬ 3 ∣ 3 ^ n - m := by
    intro h
    have h4 : 3 ∣ 3 ^ n - (3 ^ n - m) := Nat.dvd_sub h3n h
    rw [Nat.sub_sub_self h1.le] at h4
    have hcop : Nat.Coprime 3 m := h2.symm
    exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).1 hcop h4
  exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 hnd).symm

lemma kv_symm (n m : ℕ) (h1 : m < 3 ^ n) : kernelValue n (3 ^ n - m) = kernelValue n m := by
  unfold kernelValue
  rw [Nat.sub_sub_self h1.le, mul_comm]

lemma key (n a m0 : ℕ) (hn : 1 ≤ n) (h0 : m0 ∈ splits n) (hm0 : 2 * m0 ≤ 3 ^ n)
    (h1 : rc m0 * rc (3 ^ n - m0) = a)
    (h2 : allOk (good (3 ^ n) a m0) (3 ^ n / 2) = true) :
    a147801 n = a ∧ a147802 n = m0 := by
  have hhalf : ∀ m ∈ splits n, 2 * m ≤ 3 ^ n →
      a ≤ kernelValue n m ∧ (m < m0 → a < kernelValue n m) := by
    intro m hm hm2
    have hg := allOk_sound _ _ h2 m hm.1 (by omega)
    have hm3 : ¬ (m % 3 = 0) := by
      intro h
      have hcop : Nat.Coprime 3 m := hm.2.2.symm
      exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).1 hcop (Nat.dvd_of_mod_eq_zero h)
    by_cases hlt : m < m0
    · simp only [good, hlt, if_true, Bool.or_eq_true, decide_eq_true_eq] at hg
      rcases hg with h | h
      · exact absurd h hm3
      · have := h.trans (lb_le n m (a + 1) hm)
        exact ⟨by omega, fun _ => by omega⟩
    · simp only [good, hlt, if_false, Bool.or_eq_true, decide_eq_true_eq] at hg
      rcases hg with h | h
      · exact absurd h hm3
      · have := h.trans (lb_le n m a hm)
        exact ⟨this, fun h' => absurd h' hlt⟩
  have hall : ∀ m ∈ splits n, a ≤ kernelValue n m ∧ (m < m0 → a < kernelValue n m) := by
    intro m hm
    by_cases hm2 : 2 * m ≤ 3 ^ n
    · exact hhalf m hm hm2
    · have hm' := splits_symm n m hn hm
      have hsym := kv_symm n m hm.2.1
      have hm2' : 2 * (3 ^ n - m) ≤ 3 ^ n := by omega
      have := hhalf _ hm' hm2'
      rw [hsym] at this
      exact ⟨this.1, fun h' => absurd (by omega) hm2⟩
  have hker0 : kernelValue n m0 = a := by rw [kv_eq n m0 h0]; exact h1
  constructor
  · unfold a147801
    apply IsLeast.csInf_eq
    refine ⟨⟨m0, h0, hker0⟩, ?_⟩
    rintro v ⟨m, hm, rfl⟩
    exact (hall m hm).1
  · unfold a147802
    apply IsLeast.csInf_eq
    refine ⟨⟨h0, fun j hj => ?_⟩, ?_⟩
    · rw [hker0]
      exact (hall j hj).1
    · rintro m ⟨hm, hmin⟩
      by_contra hlt
      have h5 := (hall m hm).2 (not_le.1 hlt)
      have h6 := hmin m0 h0
      omega

lemma even_a (n : ℕ) (hn : 1 ≤ n) : 2 ∣ a147801 n := by
  have h3 : 3 ≤ 3 ^ n :=
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hne : (kernelValue n '' splits n).Nonempty :=
    ⟨kernelValue n 1, 1, ⟨by norm_num, by omega, by norm_num⟩, rfl⟩
  obtain ⟨m, hm, hmv⟩ := Nat.sInf_mem hne
  have hval : a147801 n = kernelValue n m := hmv.symm
  rw [hval]
  have hpos : 0 < 3 ^ n - m := Nat.sub_pos_of_lt hm.2.1
  have hx0 : m * (3 ^ n - m) ≠ 0 := (Nat.mul_pos hm.1 hpos).ne'
  have hdvd : 2 ∣ m * (3 ^ n - m) := by
    rcases Nat.even_or_odd m with he | ho
    · exact (even_iff_two_dvd.1 he).mul_right _
    · have h3odd : Odd (3 ^ n) := Odd.pow (by decide)
      exact (even_iff_two_dvd.1 (Nat.Odd.sub_odd h3odd ho)).mul_left m
  have h2 : UniqueFactorizationMonoid.radical (2 : ℕ) = 2 := by
    rw [UniqueFactorizationMonoid.radical_of_prime Nat.prime_two.prime, normalize_eq]
  have := UniqueFactorizationMonoid.radical_dvd_radical hdvd hx0
  rw [h2] at this
  exact this


lemma k1 : a147801 1 = 2 ∧ a147802 1 = 1 :=
  key 1 2 1 (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num)
    (by decide +kernel) (by decide +kernel)

lemma k2 : a147801 2 = 2 ∧ a147802 2 = 1 :=
  key 2 2 1 (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num)
    (by decide +kernel) (by decide +kernel)

lemma k3 : a147801 3 = 10 ∧ a147802 3 = 2 :=
  key 3 10 2 (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num)
    (by decide +kernel) (by decide +kernel)

lemma k4 : a147801 4 = 10 ∧ a147802 4 = 1 :=
  key 4 10 1 (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num)
    (by decide +kernel) (by decide +kernel)

lemma k5 : a147801 5 = 22 ∧ a147802 5 = 1 :=
  key 5 22 1 (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num)
    (by decide +kernel) (by decide +kernel)

lemma k6 : a147801 6 = 110 ∧ a147802 6 = 25 :=
  key 6 110 25 (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num)
    (by decide +kernel) (by decide +kernel)

lemma k7 : a147801 7 = 278 ∧ a147802 7 = 139 :=
  key 7 278 139 (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num)
    (by decide +kernel) (by decide +kernel)

lemma k8 : a147801 8 = 238 ∧ a147802 8 = 289 :=
  key 8 238 289 (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num)
    (by decide +kernel) (by decide +kernel)

lemma k9 : a147801 9 = 1054 ∧ a147802 9 = 31 :=
  key 9 1054 31 (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩ (by norm_num)
    (by decide +kernel) (by decide +kernel)

end

end OMA.A147801C2Aux

open OMA.A147801C2Aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a147801_c2.main := by
  refine ⟨fun n hn => even_a n hn, ?_, ?_⟩
  · rw [k1.1, k2.1, k3.1, k4.1, k5.1, k6.1, k7.1, k8.1, k9.1]
  · rw [k1.2, k2.2, k3.2, k4.2, k5.2, k6.2, k7.2, k8.2, k9.2]
