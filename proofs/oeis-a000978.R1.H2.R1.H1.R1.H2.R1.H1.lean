import OMAReductions.R_oeis_a000978_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-
Certifies `OMA.R_oeis_a000978_R1_H2_R1_H1_R1_H2_R1.H1`:
For every prime `79 ≤ p ≤ 300` with `p % 4 = 1`:
- If `p = 101`, `W 101 = (2^101 + 1) / 3` is prime, certified via Pocklington's theorem
  (`a = 6`, prime factors `{2, 5^3, 11, 31, 41, 101, 251, 601, 1801}` dividing `W 101 - 1`),
  contradicting `¬ (W p).Prime`.
- For all 19 other primes `79 ≤ p ≤ 300` with `p % 4 = 1`, the Vrba-Reix test fails:
  `S (W p) (p - 1) ≠ S (W p) 0`, certified via `vrbaFast` and `decide +kernel`.
-/

open OMA.S_oeis_a000978

private def powModGo (M base exp acc : ℕ) : ℕ :=
  if _h : exp = 0 then acc
  else
    let acc' := if exp % 2 = 1 then (acc * base) % M else acc
    powModGo M ((base * base) % M) (exp / 2) acc'

private def powMod (a k M : ℕ) : ℕ :=
  if M ≤ 1 then 0 else powModGo M (a % M) k 1

private lemma powModGo_cast (M : ℕ) :
    ∀ exp base acc : ℕ,
      ((powModGo M base exp acc : ℕ) : ZMod M) = (acc : ZMod M) * (base : ZMod M) ^ exp := by
  intro exp
  induction exp using Nat.strong_induction_on with
  | h exp ih =>
    intro base acc
    rw [powModGo]
    split_ifs with h0 hodd
    · subst h0; simp
    · have hlt : exp / 2 < exp := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)
      rw [ih (exp / 2) hlt, ZMod.natCast_mod, ZMod.natCast_mod]
      have hexp : exp = 2 * (exp / 2) + 1 := by omega
      push_cast; conv_rhs => rw [hexp, pow_add, pow_mul, pow_one]
      ring
    · have hlt : exp / 2 < exp := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)
      rw [ih (exp / 2) hlt, ZMod.natCast_mod]
      have hexp : exp = 2 * (exp / 2) := by omega
      push_cast; conv_rhs => rw [hexp, pow_mul]
      ring

private lemma powMod_eq (a k M : ℕ) (hM : 1 < M) : powMod a k M = a ^ k % M := by
  unfold powMod
  have hnot : ¬ M ≤ 1 := by omega
  rw [if_neg hnot]
  have hlt : powModGo M (a % M) k 1 < M := by
    have hgo : ∀ exp base acc : ℕ, acc < M → powModGo M base exp acc < M := by
      intro exp
      induction exp using Nat.strong_induction_on with
      | h exp ih =>
        intro base acc hacc
        rw [powModGo]
        split_ifs with h0 hodd
        · exact hacc
        · exact ih (exp / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)) _ _
            (Nat.mod_lt _ (by omega))
        · exact ih (exp / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)) _ _ hacc
    exact hgo k (a % M) 1 hM
  have hZ : ((powModGo M (a % M) k 1 : ℕ) : ZMod M) = ((a ^ k : ℕ) : ZMod M) := by
    rw [powModGo_cast, Nat.cast_one, one_mul, ZMod.natCast_mod, Nat.cast_pow]
  have hmod := (ZMod.natCast_eq_natCast_iff' _ _ M).mp hZ
  rwa [Nat.mod_eq_of_lt hlt] at hmod

private lemma prod_dvd_of_prime_pows {m : ℕ} :
    ∀ (l : List (ℕ × ℕ)),
      (l.map Prod.fst).Nodup →
      (∀ re ∈ l, re.1.Prime) →
      (∀ re ∈ l, re.1 ^ re.2 ∣ m) →
      (l.map (fun re => re.1 ^ re.2)).prod ∣ m := by
  intro l
  induction l with
  | nil => intro _ _ _; simp
  | cons hd tl ih =>
    intro hnd hpr hdvd
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.map_cons, List.prod_cons]
    have h1 : hd.1 ^ hd.2 ∣ m := hdvd hd (List.mem_cons_self ..)
    have h2 : (tl.map (fun re => re.1 ^ re.2)).prod ∣ m :=
      ih hnd.2 (fun re h => hpr re (List.mem_cons_of_mem _ h))
        (fun re h => hdvd re (List.mem_cons_of_mem _ h))
    have hcop : Nat.Coprime (hd.1 ^ hd.2) (tl.map (fun re => re.1 ^ re.2)).prod := by
      apply Nat.Coprime.pow_left
      have hhd_p : hd.1.Prime := hpr hd (List.mem_cons_self ..)
      have hcop_all : ∀ re ∈ tl, Nat.Coprime hd.1 (re.1 ^ re.2) := by
        intro re hre
        apply Nat.Coprime.pow_right
        have hre_p : re.1.Prime := hpr re (List.mem_cons_of_mem _ hre)
        have hne : hd.1 ≠ re.1 := fun heq => hnd.1 (List.mem_map.mpr ⟨re, hre, heq.symm⟩)
        exact (Nat.coprime_primes hhd_p hre_p).mpr hne
      clear h1 h2 ih hdvd hnd hpr
      induction tl with
      | nil => simp
      | cons x xs ih2 =>
        rw [List.map_cons, List.prod_cons]
        exact (hcop_all x (List.mem_cons_self ..)).mul_right
          (ih2 (fun re h => hcop_all re (List.mem_cons_of_mem _ h)))
    exact hcop.mul_dvd_of_dvd_of_dvd h1 h2

private lemma prime_of_pocklington {N a : ℕ} (hfacs : List (ℕ × ℕ))
    (hN : 1 < N)
    (hnd : (hfacs.map Prod.fst).Nodup)
    (hpr : ∀ re ∈ hfacs, re.1.Prime)
    (hF_dvd : (hfacs.map (fun re => re.1 ^ re.2)).prod ∣ N - 1)
    (hF_sq : N < (hfacs.map (fun re => re.1 ^ re.2)).prod ^ 2)
    (hpow1 : powMod a (N - 1) N = 1)
    (hcop : ∀ re ∈ hfacs, Nat.Coprime (powMod a ((N - 1) / re.1) N + N - 1) N) :
    N.Prime := by
  by_contra hnp
  set q := N.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hq_dvd : q ∣ N := Nat.minFac_dvd N
  have hq_sq : q ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hnp
  have : Fact q.Prime := ⟨hq⟩
  have ha_pow : (a : ZMod q) ^ (N - 1) = 1 := by
    have hmod : a ^ (N - 1) % N = 1 := by rw [← powMod_eq a (N - 1) N hN, hpow1]
    have hpos : 1 ≤ a ^ (N - 1) := by
      by_contra h0; have : a ^ (N - 1) = 0 := by omega
      rw [this, Nat.zero_mod] at hmod; omega
    have hq_dvd_sub : q ∣ a ^ (N - 1) - 1 := by
      have hN_dvd : N ∣ a ^ (N - 1) - 1 := by
        have hdiv := Nat.div_add_mod (a ^ (N - 1)) N
        rw [hmod] at hdiv
        exact ⟨a ^ (N - 1) / N, by omega⟩
      exact dvd_trans hq_dvd hN_dvd
    have h0 : ((a ^ (N - 1) - 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hq_dvd_sub
    rw [Nat.cast_sub hpos, Nat.cast_pow, Nat.cast_one, sub_eq_zero] at h0
    exact h0
  have ha_ne : (a : ZMod q) ≠ 0 := by
    intro h0
    have hNm1 : N - 1 ≠ 0 := by omega
    rw [h0, zero_pow hNm1] at ha_pow
    exact zero_ne_one ha_pow
  set d := orderOf (a : ZMod q)
  have hd_dvd_N : d ∣ N - 1 := orderOf_dvd_of_pow_eq_one ha_pow
  have hd_dvd_q : d ∣ q - 1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha_ne)
  have hall_dvd : ∀ re ∈ hfacs, re.1 ^ re.2 ∣ q - 1 := by
    intro re hre
    have hr_prime : re.1.Prime := hpr re hre
    have hre_dvd_F : re.1 ^ re.2 ∣ (hfacs.map (fun x => x.1 ^ x.2)).prod :=
      List.dvd_prod (List.mem_map.mpr ⟨re, hre, rfl⟩)
    have hre_dvd_N : re.1 ^ re.2 ∣ N - 1 := dvd_trans hre_dvd_F hF_dvd
    obtain ⟨t, ht⟩ := hd_dvd_N
    have hcop_rt : Nat.Coprime re.1 t := by
      refine hr_prime.coprime_iff_not_dvd.mpr fun hr_dvd_t => ?_
      have hd_dvd_div : d ∣ (N - 1) / re.1 := by
        obtain ⟨u, rfl⟩ := hr_dvd_t
        refine ⟨u, ?_⟩
        rw [ht, mul_comm re.1 u, ← mul_assoc, Nat.mul_div_cancel _ hr_prime.pos]
      have hpow_div : (a : ZMod q) ^ ((N - 1) / re.1) = 1 :=
        orderOf_dvd_iff_pow_eq_one.mp hd_dvd_div
      set v := powMod a ((N - 1) / re.1) N
      have hv_eq : (v : ZMod q) = 1 := by
        have hv_mod : v = a ^ ((N - 1) / re.1) % N := powMod_eq a ((N - 1) / re.1) N hN
        have hv_cast : ((a ^ ((N - 1) / re.1) % N : ℕ) : ZMod q) = (a : ZMod q) ^ ((N - 1) / re.1) := by
          have hdiv := Nat.div_add_mod (a ^ ((N - 1) / re.1)) N
          have hZ := congrArg (Nat.cast : ℕ → ZMod q) hdiv
          push_cast at hZ
          have hN0 : (N : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff N q).mpr hq_dvd
          rw [hN0, zero_mul, zero_add] at hZ
          exact hZ
        rw [hv_mod, hv_cast, hpow_div]
      have hq_dvd_sub : q ∣ v + N - 1 := by
        have h0 : ((v + N - 1 : ℕ) : ZMod q) = 0 := by
          have hN0 : (N : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff N q).mpr hq_dvd
          rw [Nat.cast_sub (by omega), Nat.cast_add, hv_eq, hN0, add_zero, Nat.cast_one, sub_self]
        exact (ZMod.natCast_eq_zero_iff _ q).mp h0
      have hg := Nat.dvd_gcd hq_dvd_sub hq_dvd
      rw [(hcop re hre).gcd_eq_one] at hg
      exact hr_prime.ne_one (by have := hq.two_le; have := Nat.le_of_dvd (by decide) hg; omega)
    have hre_dvd_d : re.1 ^ re.2 ∣ d := by
      have : re.1 ^ re.2 ∣ d * t := ht ▸ hre_dvd_N
      exact (hcop_rt.pow_left re.2).dvd_of_dvd_mul_right this
    exact dvd_trans hre_dvd_d hd_dvd_q
  have hF_dvd_q : (hfacs.map (fun re => re.1 ^ re.2)).prod ∣ q - 1 :=
    prod_dvd_of_prime_pows hfacs hnd hpr hall_dvd
  have hF_le : (hfacs.map (fun re => re.1 ^ re.2)).prod ≤ q - 1 :=
    Nat.le_of_dvd (by have := hq.two_le; omega) hF_dvd_q
  have hF_lt : (hfacs.map (fun re => re.1 ^ re.2)).prod < q := by have := hq.two_le; omega
  have hsq : (hfacs.map (fun re => re.1 ^ re.2)).prod ^ 2 < q ^ 2 :=
    Nat.pow_lt_pow_left hF_lt (by decide)
  omega

private def vrbaFast (m : ℕ) : ℕ → ℕ
  | 0 => (3 * ((m + 1) / 2)) % m
  | i + 1 =>
    let x := vrbaFast m i
    (x * x + m - 2) % m

private lemma vrbaFast_lt (m : ℕ) (hm : 0 < m) : ∀ i, vrbaFast m i < m
  | 0 => Nat.mod_lt _ hm
  | _ + 1 => Nat.mod_lt _ hm

private lemma vrbaFast_cast (m : ℕ) (hm3 : 3 ≤ m) (hodd : m % 2 = 1) :
    ∀ i, ((vrbaFast m i : ℕ) : ZMod m) = S m i := by
  intro i
  induction i with
  | zero =>
    unfold vrbaFast S
    rw [ZMod.natCast_mod, Nat.cast_mul]
    congr 1
    have hcop2 : Nat.Coprime 2 m := by
      rw [Nat.coprime_two_left, Nat.odd_iff]; exact hodd
    have hu2 : IsUnit (2 : ZMod m) := (ZMod.isUnit_iff_coprime 2 m).mpr hcop2
    have h2inv : (2 : ZMod m) * (2 : ZMod m)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one 2 hcop2
    have h2mul : (2 : ZMod m) * (((m + 1) / 2 : ℕ) : ZMod m) = 1 := by
      have hnat : 2 * ((m + 1) / 2) = m + 1 := by omega
      have hZ := congrArg (Nat.cast : ℕ → ZMod m) hnat
      push_cast at hZ
      have hm0 : (m : ZMod m) = 0 := ZMod.natCast_self m
      rw [hm0, zero_add] at hZ
      exact hZ
    exact hu2.mul_left_cancel (h2mul.trans h2inv.symm)
  | succ i ih =>
    unfold vrbaFast S
    dsimp only
    have hm0 : (m : ZMod m) = 0 := ZMod.natCast_self m
    rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul, hm0, add_zero, ih]
    push_cast
    ring

private def p101Facs : List (ℕ × ℕ) :=
  [(2, 1), (5, 3), (11, 1), (31, 1), (41, 1), (101, 1), (251, 1), (601, 1), (1801, 1)]

private lemma W101_prime : (W 101).Prime := by
  apply prime_of_pocklington (a := 6) p101Facs
  · decide +kernel
  · decide +kernel
  · intro re hre
    have h : p101Facs.all (fun x => decide x.1.Prime) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp h re hre)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro re hre
    have h : p101Facs.all (fun x =>
        decide (Nat.Coprime (powMod 6 ((W 101 - 1) / x.1) (W 101) + W 101 - 1) (W 101))) = true := by
      decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp h re hre)

private def primesMod1 : List ℕ :=
  [89, 97, 109, 113, 137, 149, 157, 173, 181, 193, 197, 229, 233, 241, 257, 269, 277, 281, 293]

private lemma mem_primesMod1 :
    (List.range 301).all (fun p =>
      decide (79 ≤ p → p.Prime → p % 4 = 1 → p ≠ 101 → p ∈ primesMod1)) = true := by
  decide +kernel

private lemma primesMod1_fail :
    primesMod1.all (fun p =>
      decide (3 ≤ W p ∧ W p % 2 = 1 ∧ vrbaFast (W p) (p - 1) ≠ vrbaFast (W p) 0)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a000978_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro p hp300 hp hp79 hmod hvrba hnp _ _ _ _
  by_cases h101 : p = 101
  · subst h101
    exact hnp W101_prime
  · have hmem := of_decide_eq_true
      (List.all_eq_true.mp mem_primesMod1 p (List.mem_range.mpr (by omega))) hp79 hp hmod h101
    have hchk := of_decide_eq_true (List.all_eq_true.mp primesMod1_fail p hmem)
    rw [← vrbaFast_cast (W p) hchk.1 hchk.2.1 (p - 1),
      ← vrbaFast_cast (W p) hchk.1 hchk.2.1 0] at hvrba
    have heq := (ZMod.natCast_eq_natCast_iff' _ _ (W p)).mp hvrba
    rw [Nat.mod_eq_of_lt (vrbaFast_lt (W p) (by omega) (p - 1)),
      Nat.mod_eq_of_lt (vrbaFast_lt (W p) (by omega) 0)] at heq
    exact hchk.2.2 heq
