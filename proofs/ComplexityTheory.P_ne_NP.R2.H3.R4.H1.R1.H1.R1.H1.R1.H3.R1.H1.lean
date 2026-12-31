import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R1_H1_R1_H1_R1_H3_R1
import Mathlib

/-!
# Constant-size (`d = 0`) discrete-log hard-core bit lower bound (`R2.H3...R1.H3.R1.H1`)

Proves `OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R1_H1_R1_H1_R1_H3_R1.H1`:
for every `A ≥ 1`, there exist a prime `p = n + 1` (with `n = qs.prod`) and a primitive root `g`
modulo `p` such that no NAND circuit `c` of at most `A` gates computes the least significant bit
`i.testBit 0` of the discrete logarithm `g ^ i ≡ val y + 1 (mod p)`.

Proof sketch:
1. Choose an odd prime `p > 2 ^ (2 * A + 4)` with `p % 8 = 3 ∨ p % 8 = 5`, so `¬ IsSquare (2 : ZMod p)`.
   Such a prime exists as a prime factor of `2 * P ^ 2 + 1`, where `P` is the product of all odd
   primes `≤ 2 ^ (2 * A + 4)`.
2. Let `g` be a primitive root modulo `p`, `n = p - 1 = n.primeFactorsList.prod`, and `j = 0`.
3. Any circuit `c = (gates, out)` with `gates.length ≤ A` references at most `2 * A + 1` wire
   indices `S_all`. Hence there exists `r ∈ [1, 2 * A + 2]` with `r + 2 ∉ S_all`.
4. The two `m`-bit strings `y₁ = replicate r true ++ replicate (m - r) false` and
   `y₂ = replicate (r + 1) true ++ replicate (m - (r + 1)) false` satisfy `val y₁ + 1 = 2 ^ r`,
   `val y₂ + 1 = 2 ^ (r + 1)`, and agree on every bit except index `r`, so `run c y₁ = run c y₂`.
5. Since `2 ^ (r + 1) = 2 * 2 ^ r` and `¬ IsSquare (2 : ZMod p)`, their discrete logarithms `i₁, i₂`
   modulo `p - 1` have opposite parity (`i₁.testBit 0 ≠ i₂.testBit 0`), so `c` fails on at least
   one of `(i₁, y₁)` or `(i₂, y₂)`.
-/

namespace R2ConstCircuitDlog

private def valBits (l : List Bool) : ℕ :=
  l.foldr (fun b (v : ℕ) => b.toNat + 2 * v) 0

private def runCirc (c : List (ℕ × ℕ) × ℕ) (x : List Bool) : Bool :=
  let z := c.1.foldl (fun z p => z ++ [!(z[p.1]?.getD false && z[p.2]?.getD false)])
    (false :: true :: x)
  z[c.2]?.getD false

private theorem prod_mod8_one_or_seven (l : List ℕ)
    (hl : ∀ q ∈ l, q % 8 = 1 ∨ q % 8 = 7) :
    l.prod % 8 = 1 ∨ l.prod % 8 = 7 := by
  induction l with
  | nil => left; rfl
  | cons q qs ih =>
    have hq := hl q (by simp)
    have hqs := ih (fun x hx => hl x (by simp [hx]))
    rw [List.prod_cons, Nat.mul_mod]
    rcases hq with h1 | h1 <;> rcases hqs with h2 | h2 <;> simp [h1, h2]

private theorem exists_prime_gt_not_sq_two (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ (p % 8 = 3 ∨ p % 8 = 5) := by
  let S : Finset ℕ := (N + 1).primesBelow.erase 2
  let P : ℕ := ∏ q ∈ S, q
  have hPodd : P % 2 = 1 := by
    have hnot2 : ¬ (2 ∣ P) := by
      intro hdvd
      rw [Prime.dvd_finsetProd_iff Nat.prime_two.prime] at hdvd
      rcases hdvd with ⟨q, hqS, h2q⟩
      have hqprime : q.Prime := Nat.prime_of_mem_primesBelow (Finset.mem_of_mem_erase hqS)
      have hqne2 : q ≠ 2 := Finset.ne_of_mem_erase hqS
      exact hqne2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hqprime).mp h2q).symm
    omega
  have hPsq8 : P ^ 2 % 8 = 1 := by
    have hmod : P % 8 = 1 ∨ P % 8 = 3 ∨ P % 8 = 5 ∨ P % 8 = 7 := by omega
    rw [sq, Nat.mul_mod]
    rcases hmod with h | h | h | h <;> simp [h]
  let M : ℕ := 2 * P ^ 2 + 1
  have hM8 : M % 8 = 3 := by
    change (2 * P ^ 2 + 1) % 8 = 3
    omega
  have hMne0 : M ≠ 0 := by omega
  have hex : ∃ p ∈ M.primeFactorsList, ¬ (p % 8 = 1 ∨ p % 8 = 7) := by
    by_contra hall
    push Not at hall
    have hprod := prod_mod8_one_or_seven M.primeFactorsList hall
    rw [Nat.prod_primeFactorsList hMne0] at hprod
    omega
  rcases hex with ⟨p, hp_mem, hp_not⟩
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactorsList hp_mem
  have hp_dvd : p ∣ M := Nat.dvd_of_mem_primeFactorsList hp_mem
  have hp_odd : p ≠ 2 := by
    intro h2
    rw [h2] at hp_dvd
    omega
  have hp_gt : N < p := by
    by_contra hle
    push Not at hle
    have hpS : p ∈ S := by
      rw [Finset.mem_erase, Nat.mem_primesBelow]
      exact ⟨hp_odd, by omega, hp_prime⟩
    have hpP : p ∣ P := Finset.dvd_prod_of_mem _ hpS
    have hp2P2 : p ∣ 2 * P ^ 2 := dvd_mul_of_dvd_right (dvd_pow hpP (by norm_num)) 2
    have hp1 : p ∣ 1 := (Nat.dvd_add_right hp2P2).mp hp_dvd
    exact hp_prime.not_dvd_one hp1
  have hp_mod2 : p % 2 = 1 := by
    rcases hp_prime.eq_two_or_odd with h2 | hodd
    · exact absurd h2 hp_odd
    · exact hodd
  have hp_mod8 : p % 8 = 3 ∨ p % 8 = 5 := by omega
  exact ⟨p, hp_prime, hp_gt, hp_mod8⟩

private theorem valBits_replicate_false (s : ℕ) : valBits (List.replicate s false) = 0 := by
  induction s with
  | zero => rfl
  | succ s ih =>
    simp [valBits, List.replicate_succ] at ih ⊢
    exact ih

private theorem valBits_replicate_true_append (r : ℕ) (t : List Bool) :
    valBits (List.replicate r true ++ t) = (2 ^ r - 1) + 2 ^ r * valBits t := by
  induction r with
  | zero => simp [valBits]
  | succ r ih =>
    rw [List.replicate_succ, List.cons_append]
    change (true).toNat + 2 * valBits (List.replicate r true ++ t) = _
    rw [ih]
    have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    rw [pow_succ']
    simp only [Bool.toNat_true]
    have hmul : 2 * (2 ^ r * valBits t) = 2 * 2 ^ r * valBits t := by ring
    omega

private theorem valBits_prefix_ones (r m : ℕ) :
    valBits (List.replicate r true ++ List.replicate (m - r) false) + 1 = 2 ^ r := by
  rw [valBits_replicate_true_append, valBits_replicate_false, mul_zero, add_zero]
  have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  omega

private theorem usedWires_card_le (gates : List (ℕ × ℕ)) (s : Finset ℕ) :
    (gates.foldl (fun acc p => insert p.1 (insert p.2 acc)) s).card ≤
      s.card + 2 * gates.length := by
  induction gates generalizing s with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h1 := ih (insert g.1 (insert g.2 s))
    have h2 : (insert g.1 (insert g.2 s)).card ≤ s.card + 2 := by
      have a := Finset.card_insert_le g.1 (insert g.2 s)
      have b := Finset.card_insert_le g.2 s
      omega
    omega

private theorem mem_usedWires_of_mem_init (gates : List (ℕ × ℕ)) (s : Finset ℕ) {w : ℕ}
    (hw : w ∈ s) : w ∈ gates.foldl (fun acc p => insert p.1 (insert p.2 acc)) s := by
  induction gates generalizing s with
  | nil => exact hw
  | cons g gs ih =>
    simp only [List.foldl_cons]
    exact ih _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw))

private theorem foldl_gates_agree (gates : List (ℕ × ℕ)) (S : Finset ℕ) (L : ℕ)
    (hS : ∀ g ∈ gates, g.1 ∈ S ∧ g.2 ∈ S)
    (z₁ z₂ : List Bool) (hlen1 : z₁.length = L) (hlen2 : z₂.length = L)
    (hS_eq : ∀ w ∈ S, z₁[w]? = z₂[w]?)
    (hhi_eq : ∀ w ≥ L, z₁[w]? = z₂[w]?) :
    let step := fun (z : List Bool) (p : ℕ × ℕ) =>
      z ++ [!(z[p.1]?.getD false && z[p.2]?.getD false)]
    let f₁ := gates.foldl step z₁
    let f₂ := gates.foldl step z₂
    f₁.length = f₂.length ∧ (∀ w ∈ S, f₁[w]? = f₂[w]?) ∧ (∀ w ≥ L, f₁[w]? = f₂[w]?) := by
  induction gates generalizing z₁ z₂ L with
  | nil =>
    exact ⟨hlen1.trans hlen2.symm, hS_eq, hhi_eq⟩
  | cons g gs ih =>
    intro step
    have hg := hS g (by simp)
    have hgs : ∀ g' ∈ gs, g'.1 ∈ S ∧ g'.2 ∈ S := fun g' hg' => hS g' (by simp [hg'])
    have hbit : (!(z₁[g.1]?.getD false && z₁[g.2]?.getD false)) =
        (!(z₂[g.1]?.getD false && z₂[g.2]?.getD false)) := by
      rw [hS_eq g.1 hg.1, hS_eq g.2 hg.2]
    set b := !(z₁[g.1]?.getD false && z₁[g.2]?.getD false)
    have hstep1 : step z₁ g = z₁ ++ [b] := rfl
    have hstep2 : step z₂ g = z₂ ++ [b] := by
      simp only [step, b, hbit]
    have hlen1' : (step z₁ g).length = L + 1 := by simp [hstep1, hlen1]
    have hlen2' : (step z₂ g).length = L + 1 := by simp [hstep2, hlen2]
    have heq_at : ∀ w, (w ∈ S ∨ w ≥ L) → (step z₁ g)[w]? = (step z₂ g)[w]? := by
      intro w hw
      rw [hstep1, hstep2]
      by_cases hlt : w < L
      · rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
        rcases hw with hws | hge
        · exact hS_eq w hws
        · omega
      · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
        rw [hlen1, hlen2]
    have hrec := ih (L + 1) hgs (step z₁ g) (step z₂ g) hlen1' hlen2'
      (fun w hw => heq_at w (Or.inl hw))
      (fun w hw => heq_at w (Or.inr (by omega)))
    refine ⟨hrec.1, hrec.2.1, ?_⟩
    intro w hw
    by_cases hgt : L + 1 ≤ w
    · exact hrec.2.2 w hgt
    · have hwL : w = L := by omega
      subst w
      -- Wait: wire L is preserved across all subsequent appends!
      -- Instead, we check if we even need hrec.2.2 at L: only out ∈ S is needed at top level!
      have hpres : ∀ (l : List (ℕ × ℕ)) (a : List Bool), L < a.length →
          (l.foldl step a)[L]? = a[L]? := by
        intro l
        induction l with
        | nil => intro a _; rfl
        | cons x xs ihx =>
          intro a ha
          simp only [List.foldl_cons]
          rw [ihx (step a x) (by simp [step]; omega)]
          simp only [step]
          rw [List.getElem?_append_left ha]
      simp only [List.foldl_cons]
      rw [hpres gs (step z₁ g) (by omega), hpres gs (step z₂ g) (by omega)]
      exact heq_at L (Or.inr le_rfl)

private theorem runCirc_eq_of_not_mem (c : List (ℕ × ℕ) × ℕ) (x₁ x₂ : List Bool)
    (hlen : x₁.length = x₂.length) (r : ℕ)
    (hdiff : ∀ i, i ≠ r → x₁[i]? = x₂[i]?)
    (hnot : r + 2 ∉ c.1.foldl (fun acc p => insert p.1 (insert p.2 acc)) ({c.2} : Finset ℕ)) :
    runCirc c x₁ = runCirc c x₂ := by
  rcases c with ⟨gates, out⟩
  let S := gates.foldl (fun acc p => insert p.1 (insert p.2 acc)) ({out} : Finset ℕ)
  have houtS : out ∈ S := mem_usedWires_of_mem_init gates {out} (by simp)
  have hS : ∀ g ∈ gates, g.1 ∈ S ∧ g.2 ∈ S := by
    have haux : ∀ (l : List (ℕ × ℕ)) (acc : Finset ℕ) (g : ℕ × ℕ),
        g ∈ l → g.1 ∈ l.foldl (fun a p => insert p.1 (insert p.2 a)) acc ∧
                 g.2 ∈ l.foldl (fun a p => insert p.1 (insert p.2 a)) acc := by
      intro l
      induction l with
      | nil => intro _ _ hg; simp at hg
      | cons hd tl ih =>
        intro acc g hg
        simp only [List.foldl_cons]
        rcases List.mem_cons.mp hg with rfl | htl
        · exact ⟨mem_usedWires_of_mem_init tl _ (by simp),
                 mem_usedWires_of_mem_init tl _ (by simp)⟩
        · exact ih _ g htl
    exact fun g hg => haux gates {out} g hg
  have hbase : ∀ w ∈ S, (false :: true :: x₁)[w]? = (false :: true :: x₂)[w]? := by
    intro w hw
    match w with
    | 0 => rfl
    | 1 => rfl
    | i + 2 =>
      have hne : i ≠ r := by
        intro heq
        subst heq
        exact hnot hw
      simp only [List.getElem?_cons_succ]
      exact hdiff i hne
  have hhi : ∀ w ≥ x₁.length + 2, (false :: true :: x₁)[w]? = (false :: true :: x₂)[w]? := by
    intro w hw
    rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  have hres := foldl_gates_agree gates S (x₁.length + 2) hS
    (false :: true :: x₁) (false :: true :: x₂)
    (by simp) (by simp [hlen]) hbase hhi
  change (gates.foldl _ (false :: true :: x₁))[out]?.getD false =
         (gates.foldl _ (false :: true :: x₂))[out]?.getD false
  rw [hres.2.1 out houtS]

private theorem prefix_ones_agree_ne (r m : ℕ) (hr : r + 1 ≤ m) (i : ℕ) (hi : i ≠ r) :
    (List.replicate r true ++ List.replicate (m - r) false)[i]? =
    (List.replicate (r + 1) true ++ List.replicate (m - (r + 1)) false)[i]? := by
  by_cases hlt : i < r
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega)]
    rw [List.getElem?_replicate, List.getElem?_replicate]
    simp [hlt, show i < r + 1 by omega]
  · have hgt : r + 1 ≤ i := by omega
    by_cases him : i < m
    · rw [List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp; omega)]
      simp only [List.length_replicate]
      rw [List.getElem?_replicate, List.getElem?_replicate]
      simp [show i - r < m - r by omega, show i - (r + 1) < m - (r + 1) by omega]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

theorem h1_main :
    OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro A hA
  let d := 2 * A + 1
  obtain ⟨p, hp_prime, hp_gt, hp_mod8⟩ := exists_prime_gt_not_sq_two (2 ^ (d + 3))
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp_pos : 0 < p := hp_prime.pos
  have hp_ge5 : 5 ≤ p := by
    have : 16 ≤ 2 ^ (d + 3) := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ (d + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hnot_sq2 : ¬ IsSquare (2 : ZMod p) := by
    have hp_ne2 : p ≠ 2 := by omega
    rw [ZMod.exists_sq_eq_two_iff hp_ne2]
    omega
  let n := p - 1
  have hn_pos : 0 < n := by omega
  have hn_gt1 : 1 < n := by omega
  have hn_eq : n + 1 = p := by omega
  let qs := n.primeFactorsList
  have hqs_prod : qs.prod = n := Nat.prod_primeFactorsList (by omega)
  let k := Nat.log 2 p + 1
  have hk_pos : 0 < k := Nat.succ_pos _
  have hp_lt_pow : p < 2 ^ k := Nat.lt_pow_succ_log_self (by norm_num) p
  have hn_lt_pow : n < 2 ^ k := by omega
  have hd3_lt_k : d + 3 < k := by
    have hpow : 2 ^ (d + 3) < 2 ^ k := lt_trans hp_gt hp_lt_pow
    exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hpow
  let t := max 16 (288 * k)
  have ht16 : 16 ≤ t := le_max_left _ _
  have ht_bound : 288 * k ≤ t ^ 4 := by
    have h1 : 288 * k ≤ t := le_max_right _ _
    have h2 : t ≤ t ^ 4 := le_self_pow₀ (by omega) (by norm_num)
    exact h1.trans h2
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hcard : Fintype.card (ZMod p)ˣ = n := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp_prime]
  have hord : orderOf u = n := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_eq_fintype_card, hcard]
  let g := (u : ZMod p).val
  have hg_lt_p : g < p := ZMod.val_lt _
  have hg_lt_pow : g < 2 ^ k := lt_trans hg_lt_p hp_lt_pow
  have hg_cast : (g : ZMod p) = (u : ZMod p) := ZMod.natCast_zmod_val _
  have hg_pow_n : g ^ n % (n + 1) = 1 := by
    rw [hn_eq]
    have h1 : ((g ^ n : ℕ) : ZMod p) = (1 : ZMod p) := by
      rw [Nat.cast_pow, hg_cast, ← Units.val_pow_eq_pow_val, ← hord, pow_orderOf_eq_one,
          Units.val_one]
    have h2 := congrArg ZMod.val h1
    rw [ZMod.val_natCast, ZMod.val_one] at h2
    exact h2
  have hg_prim : ∀ q ∈ qs, Nat.Prime q ∧ g ^ (n / q) % (n + 1) ≠ 1 := by
    intro q hq
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactorsList hq
    have hq_dvd : q ∣ n := Nat.dvd_of_mem_primeFactorsList hq
    refine ⟨hq_prime, ?_⟩
    rw [hn_eq]
    intro heq
    have h1 : ((g ^ (n / q) : ℕ) : ZMod p) = (1 : ZMod p) := by
      have := ZMod.natCast_eq_natCast_iff' (g ^ (n / q)) 1 p
      rw [Nat.cast_one] at this
      rw [this, heq, Nat.mod_eq_of_lt (by omega)]
    have hu1 : u ^ (n / q) = 1 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, Units.val_one, ← hg_cast, ← Nat.cast_pow, h1]
    have hdvd_ord : orderOf u ∣ n / q := orderOf_dvd_of_pow_eq_one hu1
    rw [hord] at hdvd_ord
    have hpos : 0 < n / q := Nat.div_pos (Nat.le_of_dvd hn_pos hq_dvd) hq_prime.pos
    have hlt : n / q < n := Nat.div_lt_self hn_pos hq_prime.one_lt
    exact absurd (Nat.le_of_dvd hpos hdvd_ord) (by omega)
  refine ⟨k, t, g, 0, qs, hk_pos, ht16, ht_bound, hg_lt_pow, ?_, hk_pos, ?_, ?_, ?_, ?_⟩
  · simpa only [hqs_prod] using hn_lt_pow
  · simpa only [hqs_prod] using hn_gt1
  · simpa only [hqs_prod] using hg_pow_n
  · simpa only [hqs_prod] using hg_prim
  · intro m hkm _ c hc_len
    rw [pow_zero, mul_one] at hc_len
    let S := c.1.foldl (fun acc p => insert p.1 (insert p.2 acc)) ({c.2} : Finset ℕ)
    have hS_card : S.card ≤ d := by
      have h1 := usedWires_card_le c.1 {c.2}
      simp only [Finset.card_singleton] at h1
      change S.card ≤ 1 + 2 * c.1.length at h1
      omega
    let cand : Finset ℕ := Finset.Icc 3 (d + 3)
    have hcand_card : cand.card = d + 1 := by
      simp [cand]
    have hex_w : ∃ w ∈ cand, w ∉ S :=
      Finset.exists_mem_notMem_of_card_lt_card (by omega)
    rcases hex_w with ⟨w, hw_cand, hw_notS⟩
    have hw_bounds : 3 ≤ w ∧ w ≤ d + 3 := Finset.mem_Icc.mp hw_cand
    let r := w - 2
    have hr1 : 1 ≤ r := by omega
    have hr_le : r + 1 ≤ d + 2 := by omega
    have hr_lt_m : r + 1 ≤ m := by omega
    have hr_notS : r + 2 ∉ S := by
      have : r + 2 = w := by omega
      rwa [this]
    let y₁ := List.replicate r true ++ List.replicate (m - r) false
    let y₂ := List.replicate (r + 1) true ++ List.replicate (m - (r + 1)) false
    have hy₁_len : y₁.length = m := by simp [y₁]; omega
    have hy₂_len : y₂.length = m := by simp [y₂]; omega
    have hrun_eq : runCirc c y₁ = runCirc c y₂ :=
      runCirc_eq_of_not_mem c y₁ y₂ (hy₁_len.trans hy₂_len.symm) r
        (prefix_ones_agree_ne r m hr_lt_m) hr_notS
    have h2r_lt : 2 ^ r < p := by
      have : 2 ^ r ≤ 2 ^ (d + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have h2r1_lt : 2 ^ (r + 1) < p := by
      have : 2 ^ (r + 1) ≤ 2 ^ (d + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hex_dlog : ∀ a : ℕ, 0 < a → a < p → ∃ i < n, g ^ i % p = a ∧
        (u : ZMod p) ^ i = (a : ZMod p) := by
      intro a ha0 hap
      have hane : (a : ZMod p) ≠ 0 := by
        intro hz
        have hdvd := (ZMod.natCast_eq_zero_iff a p).mp hz
        exact absurd (Nat.le_of_dvd ha0 hdvd) (by omega)
      let ua : (ZMod p)ˣ := Units.mk0 (a : ZMod p) hane
      obtain ⟨z, hz⟩ := hu ua
      let i : ℕ := (z % (n : ℤ)).toNat
      have hi_lt : i < n := by
        have h1 : 0 ≤ z % (n : ℤ) := Int.emod_nonneg z (by omega)
        have h2 : z % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos z (by omega)
        omega
      have hui : u ^ i = ua := by
        have hcast : (i : ℤ) = z % (n : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg z (by omega))
        have hpow : u ^ (z % (n : ℤ)) = u ^ z := by
          have hdiv := Int.mul_ediv_add_emod z (n : ℤ)
          calc u ^ (z % (n : ℤ)) = u ^ (z % (n : ℤ)) * (u ^ (n : ℤ)) ^ (z / (n : ℤ)) := by
                rw [zpow_natCast, ← hord, pow_orderOf_eq_one, one_zpow, mul_one]
            _ = u ^ (z % (n : ℤ) + (n : ℤ) * (z / (n : ℤ))) := by
                rw [← zpow_mul, ← zpow_add]
            _ = u ^ z := by congr 1; linarith
        dsimp only at hz
        rw [← zpow_natCast, hcast, hpow, hz]
      have hval : (u : ZMod p) ^ i = (a : ZMod p) := by
        rw [← Units.val_pow_eq_pow_val, hui]; rfl
      have hmod : g ^ i % p = a := by
        have h1 : ((g ^ i : ℕ) : ZMod p) = (a : ZMod p) := by
          rw [Nat.cast_pow, hg_cast, hval]
        have h2 := congrArg ZMod.val h1
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hap] at h2
        exact h2
      exact ⟨i, hi_lt, hmod, hval⟩
    obtain ⟨i₁, hi₁_lt, hi₁_mod, hi₁_z⟩ := hex_dlog (2 ^ r) (by positivity) h2r_lt
    obtain ⟨i₂, hi₂_lt, hi₂_mod, hi₂_z⟩ := hex_dlog (2 ^ (r + 1)) (by positivity) h2r1_lt
    have hbit_ne : i₁.testBit 0 ≠ i₂.testBit 0 := by
      intro hsame
      have hmod2 : i₁ % 2 = i₂ % 2 := by
        simp only [Nat.testBit_zero] at hsame
        by_cases h1 : i₁ % 2 = 1 <;> by_cases h2 : i₂ % 2 = 1 <;> simp_all
      have h2eq : (2 : ZMod p) = ((u ^ ((i₂ : ℤ) - (i₁ : ℤ)) : (ZMod p)ˣ) : ZMod p) := by
        have hmul : (u : ZMod p) ^ i₂ = (2 : ZMod p) * (u : ZMod p) ^ i₁ := by
          rw [hi₂_z, hi₁_z, pow_succ', Nat.cast_mul, Nat.cast_ofNat]
        have hinv : ((u : ZMod p) ^ i₁) ≠ 0 := by
          rw [← Units.val_pow_eq_pow_val]
          exact Units.ne_zero _
        have heq_u : (u ^ ((i₂ : ℤ) - (i₁ : ℤ)) : (ZMod p)ˣ) * u ^ i₁ = u ^ i₂ := by
          rw [← zpow_natCast u i₁, ← zpow_natCast u i₂, ← zpow_add, sub_add_cancel]
        have heq_z : ((u ^ ((i₂ : ℤ) - (i₁ : ℤ)) : (ZMod p)ˣ) : ZMod p) * (u : ZMod p) ^ i₁ =
            (2 : ZMod p) * (u : ZMod p) ^ i₁ := by
          calc ((u ^ ((i₂ : ℤ) - (i₁ : ℤ)) : (ZMod p)ˣ) : ZMod p) * (u : ZMod p) ^ i₁
              = ((u ^ ((i₂ : ℤ) - (i₁ : ℤ)) * u ^ i₁ : (ZMod p)ˣ) : ZMod p) := by
                  rw [Units.val_mul, Units.val_pow_eq_pow_val]
            _ = ((u ^ i₂ : (ZMod p)ˣ) : ZMod p) := by rw [heq_u]
            _ = (u : ZMod p) ^ i₂ := Units.val_pow_eq_pow_val _ _
            _ = (2 : ZMod p) * (u : ZMod p) ^ i₁ := hmul
        exact (mul_right_cancel₀ hinv heq_z).symm
      have heven : ∃ q : ℤ, (i₂ : ℤ) - (i₁ : ℤ) = 2 * q := by
        refine ⟨((i₂ : ℤ) - (i₁ : ℤ)) / 2, ?_⟩
        omega
      rcases heven with ⟨q, hq⟩
      apply hnot_sq2
      refine ⟨((u ^ q : (ZMod p)ˣ) : ZMod p), ?_⟩
      rw [h2eq, hq, two_mul, zpow_add, Units.val_mul]
    by_cases hfail1 : runCirc c y₁ ≠ i₁.testBit 0
    · refine ⟨i₁, by simpa only [hqs_prod] using hi₁_lt, y₁, hy₁_len, ?_, hfail1⟩
      change valBits y₁ + 1 = g ^ i₁ % (qs.prod + 1)
      rw [hqs_prod, hn_eq, hi₁_mod]
      exact valBits_prefix_ones r m
    · push Not at hfail1
      have hfail2 : runCirc c y₂ ≠ i₂.testBit 0 := by
        rw [← hrun_eq, hfail1]
        exact hbit_ne
      refine ⟨i₂, by simpa only [hqs_prod] using hi₂_lt, y₂, hy₂_len, ?_, hfail2⟩
      change valBits y₂ + 1 = g ^ i₂ % (qs.prod + 1)
      rw [hqs_prod, hn_eq, hi₂_mod]
      exact valBits_prefix_ones (r + 1) m

end R2ConstCircuitDlog

theorem OMA.solution :
    OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R1_H1_R1_H1_R1_H3_R1.H1 :=
  R2ConstCircuitDlog.h1_main
