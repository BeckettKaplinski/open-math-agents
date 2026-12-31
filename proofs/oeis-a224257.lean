import OMAStatements.S_oeis_a224257

-- Sum over pairs of initial rows. Prepending a row only needs the first two.
namespace OMAA224257Helpers

open OMA.S_oeis_a224257 Finset

/-- The lines of the array (the states of the transfer matrix are pairs of consecutive lines). -/
abbrev R := Fin 3 → Fin 3

instance (u v w : R) : Decidable (TriOK u v w) := by unfold TriOK; infer_instance

abbrev tri (r s t : R) : Prop := TriOK r s t

instance (u v : R) : Decidable (BlockOK u v) := by unfold BlockOK; infer_instance

abbrev compat (r s : R) : Prop := BlockOK r s

instance (u : R) : Decidable (LineOK u) := by unfold LineOK; infer_instance

abbrev ok (r : R) : Prop := LineOK r

abbrev ini (_r : R) : Prop := True

abbrev Walk2 {n : ℕ} (x : Fin (n + 2) → R) : Prop :=
  (∀ i, ok (x i)) ∧ (∀ i : Fin (n + 1), compat (x i.castSucc) (x i.succ)) ∧
    ∀ i : Fin n, tri (x i.castSucc.castSucc) (x i.succ.castSucc) (x i.succ.succ)

theorem walk2_cons (n : ℕ) (r : R) (y : Fin (n + 2) → R) :
    Walk2 (Fin.cons r y : Fin (n + 3) → R) ↔ ok r ∧ compat r (y 0) ∧ tri r (y 0) (y 1) ∧ Walk2 y := by

  simp only [Walk2, Fin.forall_fin_succ, Fin.cons_zero, Fin.castSucc_zero,
    ← Fin.succ_castSucc, Fin.cons_succ, Fin.succ_zero_eq_one]
  tauto

theorem good2_iff (n : ℕ) (x : Fin (n + 2) → R) : Good x ↔ Walk2 x ∧ ini (x 0) := by
  unfold Good
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, fun i => h2 i.castSucc i.succ (by simp),
      fun i => h3 i.castSucc.castSucc i.succ.castSucc i.succ.succ (by simp) (by simp)⟩, trivial⟩
  · rintro ⟨⟨h1, h2, h3⟩, -⟩
    refine ⟨?_, ?_, ?_⟩
    · exact h1
    · intro i j hij
      have hi : (i : ℕ) < n + 1 := by have := j.isLt; omega
      have e1 : (⟨i, hi⟩ : Fin (n + 1)).castSucc = i := Fin.ext rfl
      have e2 : (⟨i, hi⟩ : Fin (n + 1)).succ = j := Fin.ext (by simp [hij])
      have := h2 ⟨i, hi⟩
      rw [e1, e2] at this
      exact this
    · intro i j l hij hjl
      have hi : (i : ℕ) < n := by have := l.isLt; omega
      have e1 : (⟨i, hi⟩ : Fin n).castSucc.castSucc = i := Fin.ext rfl
      have e2 : (⟨i, hi⟩ : Fin n).succ.castSucc = j := Fin.ext (by simp [hij])
      have e3 : (⟨i, hi⟩ : Fin n).succ.succ = l := Fin.ext (by simp [hjl, hij])
      have := h3 ⟨i, hi⟩
      rw [e1, e2, e3] at this
      exact this


def count (n : ℕ) (f : R → R → ℕ) :=
  ∑ x : Fin (n+2) → R, if Walk2 x then f (x 0) (x 1) else 0

def push (f : R → R → ℕ) (u v : R) :=
  ∑ r, if ok r ∧ compat r u ∧ tri r u v then f r u else 0

lemma count_succ (n : ℕ) (f : R → R → ℕ) : count (n+1) f = count n (push f) := by
  unfold count
  rw [← (Fin.consEquiv (fun _ : Fin (n+3) => R)).sum_comp, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl (fun x _ => ?_)
  unfold push
  change (∑ r : R, if Walk2 (Fin.cons r x : Fin (n+3) → R) then f r (x 0) else 0) = _
  by_cases h : Walk2 x
  · simp only [walk2_cons, iff_true_intro h, and_true, if_true]
  · simp only [walk2_cons, h, and_false, if_false, sum_const_zero]

lemma start (n : ℕ) : a (n+2) = count n (fun _ _ => 1) := by
  have e : {x : Fin (n+2) → R // Good x} ≃ {x : Fin (n+2) → R // Walk2 x} :=
    (Equiv.refl _).subtypeEquiv (fun x => by simp [good2_iff, ini])
  unfold a count
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp

lemma sumCons {m : ℕ} (f : (Fin (m+1) → Fin 3) → ℕ) :
    ∑ v, f v = ∑ x : Fin 3, ∑ w : Fin m → Fin 3, f (Fin.cons x w) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => Fin 3) _ _ (fun p => rfl)).symm

lemma allRows (f : R → ℕ) : ∑ r, f r = ∑ x0 : Fin 3, ∑ x1 : Fin 3, ∑ x2 : Fin 3, f ![x0, x1, x2] := by
  have last (g : (Fin 0 → Fin 3) → ℕ) : ∑ x, g x = g ![] := by
    rw [Fintype.sum_unique]
    exact congrArg g (Subsingleton.elim _ _)
  simp only [sumCons, last]
  rfl

lemma eta (r : R) : r = ![r 0, r 1, r 2] := by
  funext i
  fin_cases i <;> rfl

-- Equal vectors of prefix counts share a field. Values on invalid pairs are immaterial.
def code (r : R) := ((r 0).val*3 + (r 1).val)*3 + (r 2).val

def field (p b : ℕ) (u v : R) :=
  let j := (0xb00000000000000000000000000aa0000000000000000000000000777000000000000000000000000000000000000000000000000000680080000000000000000000000455055000000000000000000000000000000000000000000000000000000000000000000000000000113013003000000000000000000a00000000a00000000000000000990000000990000000000000000555000000555000000000000000600000000800800000000000000660060000660660000000000000444044000444444000000000000000000000000000000000000000000000000000000000000000000112012002112112002000000000700000000700000000700000000550000000550000000550000000333000000333000000333000000400000000500500000500500000440040000440440000440440000222022000222222000222222000100000000100100000300300300110010000110110000220220220111011001111111001111111111 >>> (4 * (code u*27 + code v))) % 16
  (p >>> (b*j)) % 2^b

def tab (i : ℕ) : R → R → ℕ :=
  [(fun _ _ => 1), field 0xb416a49cc418820 5, field 0x8e582e252414120906030100 8, field 0x91938210641902c0a0100280400400 10, field 0xe52d68988e01c214c2581901e01400800 11, field 0x96e1f284c61b90dc82340fc02400a8018002000 13, field 0xae6100d11483160c400de031003100700070004000 14, field 0xb66478e03a005250a2005280900040004800200008000 15].getD i (fun _ _ => 0)

abbrev valid (u v : R) := ok u ∧ ok v ∧ compat u v

lemma first {n : ℕ} {x : Fin (n+2) → R} (h : Walk2 x) : valid (x 0) (x 1) :=
  ⟨h.1 0, h.1 1, h.2.1 0⟩

set_option maxHeartbeats 2400000 in
lemma steps : ∀ i < 7, ∀ a b c d e g : Fin 3,
    let u : R := ![a,b,c]
    let v : R := ![d,e,g]
    valid u v →
      (∑ x : Fin 3, ∑ y : Fin 3, ∑ z : Fin 3, let r : R := ![x,y,z]
       if ok r ∧ compat r u ∧ tri r u v then tab i r u else 0) = tab (i+1) u v := by decide +kernel

lemma step (i : ℕ) (hi : i < 7) (u v : R) (h : valid u v) : push (tab i) u v = tab (i+1) u v := by
  unfold push
  rw [allRows, eta u, eta v]
  rw [eta u, eta v] at h
  exact steps i hi (u 0) (u 1) (u 2) (v 0) (v 1) (v 2) h

lemma tally (i : ℕ) (hi : i ≤ 7) (n : ℕ) : a (n+2+i) = count n (tab i) := by
  induction i generalizing n with
  | zero => exact start n
  | succ i ih =>
    rw [show n+2+i.succ = n+1+2+i by omega, ih (by omega), count_succ]
    unfold count
    refine sum_congr rfl (fun x _ => ?_)
    split_ifs with h
    · exact step i hi _ _ (first h)
    · rfl

lemma rel (u v : R) (hv : valid u v) : tab 7 u v + 21 * tab 5 u v + 35 * tab 3 u v + 7 * tab 1 u v = 7 * tab 6 u v + 35 * tab 4 u v + 21 * tab 2 u v + tab 0 u v := by
  have h : ∀ a b c d e g : Fin 3,
      let u : R := ![a,b,c]
      let v : R := ![d,e,g]
      valid u v → tab 7 u v + 21 * tab 5 u v + 35 * tab 3 u v + 7 * tab 1 u v = 7 * tab 6 u v + 35 * tab 4 u v + 21 * tab 2 u v + tab 0 u v := by decide +kernel
  rw [eta u, eta v] at hv ⊢
  exact h (u 0) (u 1) (u 2) (v 0) (v 1) (v 2) hv

lemma recN (n : ℕ) : a (n + 2 + 7) + 21 * a (n + 2 + 5) + 35 * a (n + 2 + 3) + 7 * a (n + 2 + 1) = 7 * a (n + 2 + 6) + 35 * a (n + 2 + 4) + 21 * a (n + 2 + 2) + a (n + 2 + 0) := by
  rw [tally 7 (by decide), tally 6 (by decide), tally 5 (by decide), tally 4 (by decide), tally 3 (by decide), tally 2 (by decide), tally 1 (by decide), tally 0 (by decide)]
  simp only [count, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl (fun x _ => ?_)
  split_ifs with h
  · exact rel _ _ (first h)
  · simp

lemma v1 : a 1 = 22 := by
  have e : {x : Fin 1 → R // Good x} ≃ {r : R // ok r} :=
    (Equiv.funUnique (Fin 1) R).subtypeEquiv (fun x => by
      simp [Good, Equiv.funUnique, ok])
  rw [a, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, allRows]
  decide +kernel

lemma small (i : ℕ) (hi : i ≤ 7) : a (2+i) =
    ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3, ∑ e : Fin 3, ∑ g : Fin 3,
      if Walk2 ![![a,b,c], ![d,e,g]] then tab i ![a,b,c] ![d,e,g] else 0 := by
  rw [tally i hi 0, count, ← (finTwoArrowEquiv R).symm.sum_comp, Fintype.sum_prod_type]
  simp only [allRows]
  rfl

lemma v2 : a 2 = 158 := (small 0 (by decide)).trans (by decide +kernel)
lemma v3 : a 3 = 648 := (small 1 (by decide)).trans (by decide +kernel)
lemma v4 : a 4 = 2017 := (small 2 (by decide)).trans (by decide +kernel)
lemma v5 : a 5 = 5246 := (small 3 (by decide)).trans (by decide +kernel)
lemma v6 : a 6 = 11990 := (small 4 (by decide)).trans (by decide +kernel)
lemma v7 : a 7 = 24842 := (small 5 (by decide)).trans (by decide +kernel)
lemma v8 : a 8 = 47643 := (small 6 (by decide)).trans (by decide +kernel)

theorem a_rec : ∀ m : ℕ, 8 ≤ m → (a m : ℤ) = 7 * (a (m - 1) : ℤ) - 21 * (a (m - 2) : ℤ) + 35 * (a (m - 3) : ℤ) - 35 * (a (m - 4) : ℤ) + 21 * (a (m - 5) : ℤ) - 7 * (a (m - 6) : ℤ) + (a (m - 7) : ℤ) := by
  rintro (_|_|_|_|_|_|_|_|_|n) h <;> try omega
  · norm_num [v1, v2, v3, v4, v5, v6, v7, v8]
  have h := recN n
  simp [Nat.add_assoc] at h ⊢
  omega

set_option maxHeartbeats 2400000 in
theorem closed0 : ∀ n : ℕ, 1 ≤ n → (a n : ℚ) = (23 / 360) * (n : ℚ) ^ 6 + (19 / 40) * (n : ℚ) ^ 5 + (211 / 72) * (n : ℚ) ^ 4 + (119 / 24) * (n : ℚ) ^ 3 + (2161 / 180) * (n : ℚ) ^ 2 + (77 / 30) * (n : ℚ) - 1 := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hs : n < 8
    · interval_cases n <;> norm_num [v1, v2, v3, v4, v5, v6, v7]
    · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.mp hs)
      have h := a_rec (n+8) (by omega)
      simp at h
      qify at h
      rw [h, ih (n+7) (by omega) (by omega), ih (n+6) (by omega) (by omega), ih (n+5) (by omega) (by omega), ih (n+4) (by omega) (by omega), ih (n+3) (by omega) (by omega), ih (n+2) (by omega) (by omega), ih (n+1) (by omega) (by omega)]
      push_cast
      ring

set_option maxHeartbeats 3200000 in
open PowerSeries in
theorem gf_eq : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) = G := by
  have den : (1-X : PowerSeries ℚ) ^ 7 = 1 - 7 * X + 21 * X ^ 2 - 35 * X ^ 3 + 35 * X ^ 4 - 21 * X ^ 5 + 7 * X ^ 6 - X ^ 7 := by ring
  rw [G, eq_mul_inv_iff_mul_eq (by simp), den]
  ext (_|_|_|_|_|_|_|_|n) <;>
    simp [v1, v2, v3, v4, v5, v6, v7, pow_succ,mul_add,mul_sub,
        ← mul_assoc,coeff_succ_mul_X,coeff_X,coeff_mul_C,← map_ofNat (C : ℚ →+* _)] <;> try norm_num
  have h := a_rec (n+8) (by omega)
  simp at h
  qify at h
  linear_combination h

end OMAA224257Helpers

open OMA.S_oeis_a224257 OMAA224257Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a224257.main :=
  ⟨a_rec, gf_eq, closed0⟩
