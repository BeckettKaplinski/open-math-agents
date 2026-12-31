import OMAStatements.S_oeis_a083184

-- Reduction oeis-a083184.R1 of A083184
-- Credit: @para1lel
-- Source: https://oeis.org/A083184

/-!
For digit sum q = 2r+5 prime, start with a leading 1 and r independent
01 or 10 pairs. Mirror the result around 00300, 01110, or 10101.
This gives exactly 3 * 2^r distinct palindromes, all of digit sum q.
For each fixed choice of pairs no prime divides the whole triple:
the center differences are 810 and 9801 with gcd 81, the last digit
excludes 2 and 5, and the digit sum excludes 3.

H1 and H2 are open quantitative sieve estimates for this finite family
when q ≥ 11. The first counts survivors of division up to the cube root.
The second bounds how many of those have a prime cofactor. Together they
would give at least 3 * 2^r / (160r) prime palindromes. The one-digit
values cover 2, 3, 5 and 7 directly.
-/

namespace OMA.R_oeis_a083184_R1
open Finset OMA.S_oeis_a083184

/-- Each extra pair independently encodes a bit, with digit sum one. -/
theorem wings (r : ℕ) :
    let W := Nat.rec (motive := fun _ => Finset (List ℕ)) {[]}
      (fun _ s => s.image (fun w => 0::1::w) ∪ s.image (fun w => 1::0::w)) r
    W.card = 2^r ∧ ∀ w ∈ W, w.length = 2*r ∧ w.sum = r ∧ ∀ i ∈ w, i < 10 := by
  induction r with
  | zero => simp
  | succ r ih =>
    let W := Nat.rec (motive := fun _ => Finset (List ℕ)) {[]}
      (fun _ s => s.image (fun w => 0::1::w) ∪ s.image (fun w => 1::0::w)) r
    change W.card = _ ∧ ∀ w ∈ W, _ at ih
    let f : List ℕ → List ℕ := fun w => 0::1::w
    let g : List ℕ → List ℕ := fun w => 1::0::w
    have hf : Function.Injective f := by intro a b h; simpa [f] using h
    have hg : Function.Injective g := by intro a b h; simpa [g] using h
    have hd : Disjoint (W.image f) (W.image g) := by
      rw [disjoint_left]
      intro w hw hw'
      obtain ⟨u,_,rfl⟩ := mem_image.mp hw
      obtain ⟨v,_,h⟩ := mem_image.mp hw'
      simp [g,f] at h
    constructor
    · change (W.image f ∪ W.image g).card = _
      rw [card_union_of_disjoint hd, card_image_of_injective _ hf,
        card_image_of_injective _ hg, ih.1, pow_succ]
      omega
    · intro w hw
      change w ∈ W.image f ∪ W.image g at hw
      rcases mem_union.mp hw with hw|hw
      · obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
        obtain ⟨hl,hs,hb⟩ := ih.2 z hz
        simp [f,hl,hs,Nat.mul_add,Nat.add_comm]
        exact ⟨by omega,hb⟩
      · obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
        obtain ⟨hl,hs,hb⟩ := ih.2 z hz
        simp [g,hl,hs,Nat.mul_add,Nat.add_comm]
        exact ⟨by omega,hb⟩

theorem digits {w c : List ℕ} (hw : ∀ i ∈ w, i < 10) (hc : c ∈ ({[0,0,3,0,0],[0,1,1,1,0],[1,0,1,0,1]} : Finset (List ℕ))) :
    Nat.digits 10 (Nat.ofDigits 10 ((1::w) ++ c ++ (1::w).reverse)) =
        (1::w) ++ c ++ (1::w).reverse := by
  apply Nat.digits_ofDigits _ (by decide)
  · have hc' : ∀ i ∈ c, i < 10 := by
      simp only [mem_insert,mem_singleton] at hc
      rcases hc with rfl|rfl|rfl <;> simp
    simp
    rintro i (hi|hi|hi|rfl)
    · exact hw i hi
    · exact hc' i hi
    · exact hw i hi
    · decide
  · intro h
    simp

theorem shell {w c : List ℕ} {r : ℕ} (hs : w.sum = r) (hw : ∀ i ∈ w, i < 10)
    (hc : c ∈ ({[0,0,3,0,0],[0,1,1,1,0],[1,0,1,0,1]} : Finset (List ℕ))) :
    let x := Nat.ofDigits 10 ((1::w) ++ c ++ (1::w).reverse)
    1 < x ∧ IsPal x ∧ (Nat.digits 10 x).sum = 2*r+5 := by
  dsimp only [IsPal]
  rw [digits hw hc]
  have h1 : c.reverse = c ∧ c.sum = 3 := by
    simp only [mem_insert,mem_singleton] at hc
    rcases hc with rfl|rfl|rfl <;> decide
  refine ⟨?_,List.Palindrome.of_reverse_eq ?_,?_⟩
  · by_contra! h
    have hd := digits hw hc
    interval_cases x : Nat.ofDigits 10 ((1::w) ++ c ++ (1::w).reverse) <;>
      have hl := congrArg List.length hd <;> norm_num [Nat.digits_of_lt] at hl
  · simp [List.reverse_append,h1.1,List.append_assoc]
  · simp [List.sum_append,h1.2,hs]
    omega

theorem triple_gcd {u D R p : ℕ} (hp : p.Prime) (hD : ¬ p ∣ D)
    (h0 : p ∣ u+D*(300+10^5*R)) (h1 : p ∣ u+D*(1110+10^5*R))
    (h2 : p ∣ u+D*(10101+10^5*R)) : p = 3 := by
  have h₁ : p ∣ 810 := by
    apply (hp.dvd_mul.mp (show p ∣ D*810 from ?_)).resolve_left hD
    have he : u+D*(1110+10^5*R) = u+D*(300+10^5*R) + D*810 := by ring
    rw [he] at h1
    exact (Nat.dvd_add_right h0).mp h1
  have h₂ : p ∣ 9801 := by
    apply (hp.dvd_mul.mp (show p ∣ D*9801 from ?_)).resolve_left hD
    have he : u+D*(10101+10^5*R) = u+D*(300+10^5*R) + D*9801 := by ring
    rw [he] at h2
    exact (Nat.dvd_add_right h0).mp h2
  have h₃ : p ∣ 3^4 := Nat.dvd_gcd h₁ h₂
  exact ((show Nat.Prime 3 by decide).eq_one_or_self_of_dvd p
    (hp.dvd_of_dvd_pow h₃)).resolve_left hp.ne_one

theorem local_test {w : List ℕ} {r : ℕ} (hs : w.sum = r) (hw : ∀ i ∈ w, i < 10)
    (hq : Nat.Prime (2*r+5)) (p : ℕ) (hp : p.Prime) :
    ∃ c ∈ ({[0,0,3,0,0],[0,1,1,1,0],[1,0,1,0,1]} : Finset (List ℕ)),
      ¬ p ∣ Nat.ofDigits 10 ((1::w) ++ c ++ (1::w).reverse) := by
  by_contra! h
  have h0 := h [0,0,3,0,0] (by simp)
  have h1 := h [0,1,1,1,0] (by simp)
  have h2 := h [1,0,1,0,1] (by simp)
  have h10 : ¬ p ∣ 10 := by
    intro hd
    rw [List.cons_append, List.cons_append, Nat.ofDigits_cons] at h0
    exact hp.not_dvd_one ((Nat.dvd_add_left (dvd_mul_of_dvd_left hd _)).mp h0)
  have hd : ¬ p ∣ 10^(1::w).length := fun he => h10 (hp.dvd_of_dvd_pow he)
  have h3 : p = 3 := by
    simp only [List.append_assoc,Nat.ofDigits_append] at h0 h1 h2
    exact triple_gcd (u := Nat.ofDigits 10 (1::w))
      (R := Nat.ofDigits 10 (1::w).reverse) hp hd h0 h1 h2
  subst p
  have hm := Nat.modEq_three_digits_sum
    (Nat.ofDigits 10 ((1::w) ++ [0,0,3,0,0] ++ (1::w).reverse))
  rw [(shell (c := [0,0,3,0,0]) hs hw (by simp)).2.2] at hm
  have he : 3 ∣ 2*r+5 := Nat.modEq_zero_iff_dvd.mp (hm.symm.trans (Nat.modEq_zero_iff_dvd.mpr h0))
  rcases hq.eq_one_or_self_of_dvd 3 he with h|h <;> omega

theorem family (r : ℕ) (hq : (2*r+5).Prime) :
    let W := Nat.rec (motive := fun _ => Finset (List ℕ)) {[]}
      (fun _ s => s.image (fun w => 0::1::w) ∪ s.image (fun w => 1::0::w)) r
    let C := ({[0,0,3,0,0],[0,1,1,1,0],[1,0,1,0,1]} : Finset (List ℕ))
    let F := (W ×ˢ C).image (fun z : List ℕ × List ℕ =>
      Nat.ofDigits 10 ((1::z.1) ++ z.2 ++ (1::z.1).reverse))
    F.card = 3 * 2^r ∧
    (∀ x ∈ F, 1 < x ∧ IsPal x ∧ (Nat.digits 10 x).sum = 2*r+5) ∧
    ∀ p : ℕ, p.Prime → ∃ x ∈ F, ¬ p ∣ x := by
  intro W C F
  obtain ⟨hn,hW⟩ := wings r
  change W.card = 2^r at hn
  have hl (c) (hc : c ∈ C) : c.length = 5 := by
    simp only [C,mem_insert,mem_singleton] at hc
    rcases hc with rfl|rfl|rfl <;> rfl
  have hi : Set.InjOn (fun z : List ℕ × List ℕ =>
      Nat.ofDigits 10 ((1::z.1) ++ z.2 ++ (1::z.1).reverse)) (↑(W ×ˢ C) : Set (List ℕ × List ℕ)) := by
    rintro ⟨w,c⟩ hw ⟨w',c'⟩ hw' he
    obtain ⟨hw,hc⟩ := mem_product.mp hw
    obtain ⟨hw',hc'⟩ := mem_product.mp hw'
    have h := congrArg (Nat.digits 10) he
    dsimp only at h
    rw [digits (hW w hw).2.2 hc,digits (hW w' hw').2.2 hc'] at h
    have heq : (1::w).length = (1::w').length := by
      simp only [List.length_cons,(hW w hw).1,(hW w' hw').1]
    have ha := List.append_inj_left h (by
      rw [List.length_append,List.length_append,heq,hl c hc,hl c' hc'])
    obtain ⟨hu,hc⟩ := List.append_inj ha heq
    exact Prod.ext (List.cons.inj hu).2 hc
  refine ⟨?_,?_,?_⟩
  · change ((W ×ˢ C).image _).card = _
    rw [card_image_of_injOn hi,card_product, hn, show C.card = 3 by decide, Nat.mul_comm]
  · intro x hx
    obtain ⟨⟨w,c⟩,hw,rfl⟩ := mem_image.mp hx
    obtain ⟨hw,hc⟩ := mem_product.mp hw
    exact shell (hW w hw).2.1 (hW w hw).2.2 hc
  · intro p hp
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < W.card by rw [hn]; positivity)
    obtain ⟨c,hc,hnd⟩ := local_test (hW w hw).2.1 (hW w hw).2.2 hq p hp
    exact ⟨_,mem_image.mpr ⟨(w,c),mem_product.mpr ⟨hw,hc⟩,rfl⟩,hnd⟩

/-- A composite with every prime divisor above the cube root is the
product of its least prime divisor and a prime cofactor. -/
theorem cofactor {x : ℕ} (hx : 1 < x) (hr : x < x.minFac^3) (hn : ¬ x.Prime) :
    (x / x.minFac).Prime := by
  have hp := Nat.minFac_prime hx.ne'
  have he := Nat.mul_div_cancel' (Nat.minFac_dvd x)
  have hc : 1 < x / x.minFac := lt_of_lt_of_le hp.one_lt (Nat.minFac_le_div (by omega) hn)
  by_contra hb
  have hl : x.minFac ≤ (x/x.minFac).minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime hc.ne').two_le
      (dvd_trans (Nat.minFac_dvd _) (Nat.div_dvd_of_dvd (Nat.minFac_dvd x)))
  have hs := Nat.minFac_sq_le_self (by omega : 0 < x/x.minFac) hb
  have hh := Nat.mul_le_mul_left x.minFac ((Nat.pow_le_pow_left hl 2).trans hs)
  rw [he,← pow_succ'] at hh
  exact hr.not_ge hh

/-- The cube-root sieve leaves at least this fraction. The local
obstruction check in the premise is proved unconditionally above. -/
def H1 : Prop :=
  ∀ r : ℕ, 3 ≤ r → (2*r+5).Prime →
    let W := Nat.rec (motive := fun _ => Finset (List ℕ)) {[]}
      (fun _ s => s.image (fun w => 0::1::w) ∪ s.image (fun w => 1::0::w)) r
    let C := ({[0,0,3,0,0],[0,1,1,1,0],[1,0,1,0,1]} : Finset (List ℕ))
    let F := (W ×ˢ C).image (fun z : List ℕ × List ℕ =>
      Nat.ofDigits 10 ((1::z.1) ++ z.2 ++ (1::z.1).reverse))
    (∀ p : ℕ, p.Prime → ∃ x ∈ F, ¬ p ∣ x) →
    F.card ≤ 16*r*(F.filter fun x => x < x.minFac^3).card

/-- At most nine tenths of the survivors have a prime cofactor. -/
def H2 : Prop :=
  ∀ r : ℕ, 3 ≤ r → (2*r+5).Prime →
    let W := Nat.rec (motive := fun _ => Finset (List ℕ)) {[]}
      (fun _ s => s.image (fun w => 0::1::w) ∪ s.image (fun w => 1::0::w)) r
    let C := ({[0,0,3,0,0],[0,1,1,1,0],[1,0,1,0,1]} : Finset (List ℕ))
    let F := (W ×ˢ C).image (fun z : List ℕ × List ℕ =>
      Nat.ofDigits 10 ((1::z.1) ++ z.2 ++ (1::z.1).reverse))
    let R := F.filter fun x => x < x.minFac^3
    10*(R.filter fun x => (x / x.minFac).Prime).card ≤ 9*R.card

theorem abundance (h₁ : H1) (h₂ : H2) (r : ℕ) (hr : 3 ≤ r) (hq : (2*r+5).Prime) :
    ∃ S : Finset ℕ, 3*2^r ≤ 160*r*S.card ∧
      ∀ x ∈ S, Nat.Prime x ∧ IsPal x ∧ (Nat.digits 10 x).sum = 2*r+5 := by
  let W := Nat.rec (motive := fun _ => Finset (List ℕ)) {[]}
      (fun _ s => s.image (fun w => 0::1::w) ∪ s.image (fun w => 1::0::w)) r
  let C := ({[0,0,3,0,0],[0,1,1,1,0],[1,0,1,0,1]} : Finset (List ℕ))
  let F := (W ×ˢ C).image (fun z : List ℕ × List ℕ =>
      Nat.ofDigits 10 ((1::z.1) ++ z.2 ++ (1::z.1).reverse))
  let R := F.filter fun x => x < x.minFac^3
  let B := R.filter fun x => (x / x.minFac).Prime
  obtain ⟨hf,hgood,hp⟩ := family r hq
  change F.card = _ at hf
  have hb : 10 * B.card ≤ 9 * R.card := h₂ r hr hq
  have hl : F.card ≤ 16*r*R.card := h₁ r hr hq hp
  refine ⟨R \ B,?_,?_⟩
  · have hs : R.card ≤ 10*(R \ B).card := by
      have hh : R.card ≤ (R \ B).card + B.card := card_le_card_sdiff_add_card
      omega
    rw [← hf]
    exact hl.trans ((Nat.mul_le_mul_left _ hs).trans (le_of_eq (by ring)))
  · intro x hx
    obtain ⟨hR,hB⟩ := mem_sdiff.mp hx
    obtain ⟨hx,hs⟩ := mem_filter.mp hR
    have hh := hgood x hx
    exact ⟨by_contra fun hn => hB (mem_filter.mpr ⟨hR,cofactor hh.1 hs hn⟩),hh.2⟩

theorem witness (h₁ : H1) (h₂ : H2) (q : ℕ) (hq : q.Prime) :
    ∃ p : ℕ, p.Prime ∧ IsPal p ∧ (Nat.digits 10 p).sum = q := by
  by_cases h : q < 10
  · refine ⟨q,hq,?_⟩
    rw [IsPal, Nat.digits_of_lt 10 q hq.ne_zero h]
    exact ⟨List.Palindrome.singleton _,by simp⟩
  let r := (q-5)/2
  have ho := hq.eq_two_or_odd
  have he : 2*r+5 = q := by unfold r; omega
  obtain ⟨S,hc,hs⟩ := abundance h₁ h₂ r (by omega) (he.symm ▸ hq)
  have hp : 0 < S.card := by
    by_contra! hz
    rw [show S.card = 0 by omega, mul_zero] at hc
    exact (by positivity : 0 < 3*2^r).not_ge hc
  obtain ⟨p,hp⟩ := card_pos.mp hp
  exact ⟨p,by rw [← he]; exact hs p hp⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a083184.main := by
  intro h₁ h₂ n _
  obtain ⟨p,hp⟩ := witness h₁ h₂ (nthPrime n) (Nat.prime_nth_prime (n-1))
  have hw : {p : ℕ | p.Prime ∧ IsPal p ∧ (Nat.digits 10 p).sum = nthPrime n}.Nonempty :=
    ⟨p,hp⟩
  exact (Nat.sInf_mem hw).1.pos

end OMA.R_oeis_a083184_R1
