import FormalConjectures.ErdosProblems.«52»

-- Credit: @granaria
namespace OMA.R_Erdos52_erdos_52_R6

open Finset
open scoped Pointwise

def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (B : Finset ℤ),
    (∀ b ∈ B, (2 ^ k : ℤ) ≤ b ∧ b < (2 ^ (k + 1) : ℤ)) →
    (max (B + B).card (B * B).card : ℝ) ≥ C * (B.card : ℝ) ^ (2 - ε)

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ C : ℝ, 0 < C ∧
    ∀ (r s : ℕ) (J : Finset ℕ) (B : ℕ → Finset ℤ),
      r < 3 → 1 ≤ s →
      (∀ j ∈ J, ∀ b ∈ B j, (2 ^ (3 * j + r) : ℤ) ≤ b ∧ b < (2 ^ (3 * j + r + 1) : ℤ)) →
      (∀ j ∈ J, s ≤ (B j).card ∧ (B j).card < 2 * s) →
      ((J.biUnion B).card : ℝ) ^ (ε / 4) < (J.card : ℝ) →
      (J.card : ℝ) < ((J.biUnion B).card : ℝ) ^ (1 - ε / 4) →
      (max ((J.biUnion B) + (J.biUnion B)).card ((J.biUnion B) * (J.biUnion B)).card : ℝ) ≥
        C * ((J.biUnion B).card : ℝ) ^ (2 - ε)

lemma monoSP {A B : Finset ℤ} (h : A ⊆ B) :
    (max (A + A).card (A * A).card : ℝ) ≤ (max (B + B).card (B * B).card : ℝ) :=
  max_le_max (Nat.cast_le.mpr (card_le_card (add_subset_add h h)))
    (Nat.cast_le.mpr (card_le_card (mul_subset_mul h h)))

lemma positivePart (A : Finset ℤ) (ha : 2 ≤ A.card) :
    ∃ Q : Finset ℤ, (∀ x ∈ Q, 0 < x) ∧ A.card ≤ 3 * Q.card ∧ Q.card ≤ A.card ∧
      (max (Q + Q).card (Q * Q).card : ℝ) ≤ (max (A + A).card (A * A).card : ℝ) := by
  let P := A.filter (0 < ·)
  let N := A.filter (· < 0)
  have hc : A.card ≤ P.card + N.card + 1 := by
    have h : A ⊆ insert 0 (P ∪ N) := by
      intro x hx
      simp only [mem_insert, mem_union, P, N, mem_filter, hx, true_and]
      omega
    exact (card_le_card h).trans ((card_insert_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  by_cases h : N.card ≤ P.card
  · exact ⟨P, fun _ hx => (mem_filter.mp hx).2, by omega,
      card_filter_le _ _, monoSP (filter_subset _ _)⟩
  have hn : N ⊆ A := filter_subset _ _
  refine ⟨-N, ?_, by rw [card_neg]; omega, by rw [card_neg]; exact card_le_card hn, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_neg.mp hx
    exact neg_pos.mpr (mem_filter.mp hy).2
  have hs : -N + -N ⊆ -(A + A) := by
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_add.mp hx
    obtain ⟨a, ha', rfl⟩ := mem_neg.mp hy
    obtain ⟨b, hb, rfl⟩ := mem_neg.mp hz
    exact mem_neg.mpr ⟨a+b, mem_add.mpr ⟨a, hn ha', b, hn hb, rfl⟩, by ring⟩
  have hp : -N * -N ⊆ A * A := by
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_mul.mp hx
    obtain ⟨a, ha', rfl⟩ := mem_neg.mp hy
    obtain ⟨b, hb, rfl⟩ := mem_neg.mp hz
    exact mem_mul.mpr ⟨a, hn ha', b, hn hb, by ring⟩
  exact max_le_max (Nat.cast_le.mpr (by simpa only [card_neg] using card_le_card hs))
    (Nat.cast_le.mpr (card_le_card hp))

lemma largest (S : Finset ℤ) (I : Finset ℕ) (F : ℕ → Finset ℤ)
    (hi : I.Nonempty) (h : S ⊆ I.biUnion F) :
    ∃ i ∈ I, S.card ≤ I.card * (F i).card := by
  obtain ⟨i, hi', hm⟩ := exists_max_image I (fun i => (F i).card) hi
  refine ⟨i, hi', (card_le_card h).trans (card_biUnion_le.trans ?_)⟩
  simpa using sum_le_card_nsmul I (fun i => (F i).card) (F i).card hm

lemma shells (Q : Finset ℤ) (hq : ∀ x ∈ Q, 0 < x) :
    ∃ (r s : ℕ) (J : Finset ℕ) (B : ℕ → Finset ℤ),
      r < 3 ∧ 1 ≤ s ∧
      (∀ j ∈ J, ∀ b ∈ B j, (2 ^ (3*j+r) : ℤ) ≤ b ∧ b < 2 ^ (3*j+r+1)) ∧
      (∀ j ∈ J, s ≤ (B j).card ∧ (B j).card < 2*s) ∧
      J.biUnion B ⊆ Q ∧ Q.card ≤ 3 * ((Nat.log 2 Q.card + 1) * (J.biUnion B).card) := by
  let L := fun x : ℤ => Nat.log 2 x.natAbs
  let F := fun r => Q.filter (fun x => L x % 3 = r)
  have hc : Q ⊆ (range 3).biUnion F := fun x hx =>
    mem_biUnion.mpr ⟨_, mem_range.mpr (Nat.mod_lt (L x) (by decide : 0 < 3)),
      mem_filter.mpr ⟨hx, rfl⟩⟩
  obtain ⟨r, hr, hR⟩ := largest Q _ F (by simp) hc
  rw [card_range] at hR
  let S := F r
  let f := fun x => L x / 3
  let B := fun j => S.filter (fun x => f x = j)
  let J := fun t => (S.image f).filter (fun j => Nat.log 2 (B j).card = t)
  let I := range (Nat.log 2 Q.card + 1)
  have sub (j : ℕ) : B j ⊆ Q := (filter_subset _ S).trans (filter_subset _ Q)
  have cover : S ⊆ I.biUnion (fun t => (J t).biUnion B) := by
    intro x hx
    refine mem_biUnion.mpr ⟨Nat.log 2 (B (f x)).card,
      mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (card_le_card (sub _)))), ?_⟩
    exact mem_biUnion.mpr ⟨f x, mem_filter.mpr ⟨mem_image_of_mem f hx, rfl⟩,
      mem_filter.mpr ⟨hx, rfl⟩⟩
  obtain ⟨t, _, ht⟩ := largest S I _ (by simp [I]) cover
  rw [show I.card = Nat.log 2 Q.card + 1 from card_range _] at ht
  refine ⟨r, 2^t, J t, B, mem_range.mp hr, by exact Nat.one_le_pow _ _ (by decide),
    ?_, ?_, ?_, hR.trans (Nat.mul_le_mul_left 3 ht)⟩
  · intro j _ b hb
    obtain ⟨hs, hj⟩ := mem_filter.mp hb
    obtain ⟨hbq, hm⟩ := mem_filter.mp hs
    have h := hq b hbq
    have he : 3*j+r = Nat.log 2 b.natAbs := by
      change L b / 3 = j at hj
      change L b % 3 = r at hm
      rw [← hj, ← hm, Nat.div_add_mod]
    rw [he]
    have hn : b.natAbs ≠ 0 := by omega
    have hl := Nat.pow_log_le_self 2 hn
    have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 2) b.natAbs
    have e := Int.natAbs_of_nonneg h.le
    constructor
    · exact le_trans (by exact_mod_cast hl : (2:ℤ)^Nat.log 2 b.natAbs ≤ b.natAbs) e.le
    · exact lt_of_eq_of_lt e.symm (by exact_mod_cast hu)
  · intro j hj
    obtain ⟨hj', he⟩ := mem_filter.mp hj
    obtain ⟨x, hx, hx'⟩ := mem_image.mp hj'
    have h : 0 < (B j).card := card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hx'⟩⟩
    rw [← he]
    exact ⟨Nat.pow_log_le_self 2 h.ne', by
      rw [mul_comm, ← pow_succ]
      exact Nat.lt_pow_succ_log_self (by decide) _⟩
  · intro x hx
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp hx
    exact sub j hj

lemma separated (J : Finset ℕ) (U : Finset ℤ) (b : ℕ → ℤ)
    (hb : ∀ i ∈ J, b i ∈ U) (hp : ∀ i ∈ J, 0 < b i)
    (hg : ∀ i ∈ J, ∀ j ∈ J, i < j → 2 * b i < b j) :
    J.card ^ 2 ≤ 2 * (U + U).card := by
  have hm (i : ℕ) (hi : i ∈ J) (j : ℕ) (hj : j ∈ J) (h : i ≤ j) : b i ≤ b j := by
    rcases h.eq_or_lt with rfl | h'
    · exact le_rfl
    · have := hg i hi j hj h'
      have := hp i hi
      omega
  let P := (J ×ˢ J).filter (fun p => p.1 ≤ p.2)
  have hc : J ×ˢ J ⊆ P ∪ P.image Prod.swap := by
    rintro ⟨i,j⟩ hij
    obtain ⟨hi,hj⟩ := mem_product.mp hij
    rcases le_total i j with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨hij,h⟩)
    · exact mem_union_right _ (mem_image.mpr
        ⟨(j,i), mem_filter.mpr ⟨mem_product.mpr ⟨hj,hi⟩,h⟩, rfl⟩)
  have hd : P.card ≤ (U + U).card := by
    apply card_le_card_of_injOn (fun p => b p.1 + b p.2)
    · intro p h
      obtain ⟨hi,hj⟩ := mem_product.mp (mem_filter.mp h).1
      exact mem_add.mpr ⟨_, hb _ hi, _, hb _ hj, rfl⟩
    · rintro ⟨i,j⟩ h ⟨u,v⟩ k e
      simp only [mem_coe, P, mem_filter, mem_product] at h k
      obtain ⟨⟨hi,hj⟩,hij⟩ := h
      obtain ⟨⟨hu,hv⟩,huv⟩ := k
      change b i + b j = b u + b v at e
      have h₁ := hm i hi j hj hij
      have h₂ := hm u hu v hv huv
      have h₃ := hp i hi
      have h₄ := hp u hu
      have ej : j = v := by
        rcases lt_trichotomy j v with h | h | h
        · have := hg j hj v hv h
          omega
        · exact h
        · have := hg v hv j hj h
          omega
      subst v
      have ei : i = u := by
        rcases lt_trichotomy i u with h | h | h
        · have := hg i hi u hu h
          omega
        · exact h
        · have := hg u hu i hi h
          omega
      rw [ei]
  have h := (card_le_card hc).trans (card_union_le _ _)
  rw [card_product] at h
  have he : (P.image Prod.swap).card ≤ P.card := card_image_le
  rw [sq]
  omega

lemma many (r : ℕ) (J : Finset ℕ) (B : ℕ → Finset ℤ)
    (hb : ∀ j ∈ J, ∀ b ∈ B j, (2 ^ (3*j+r) : ℤ) ≤ b ∧ b < 2 ^ (3*j+r+1))
    (hne : ∀ j ∈ J, (B j).Nonempty) :
    J.card ^ 2 ≤ 2 * (J.biUnion B + J.biUnion B).card := by
  choose! b hb' using hne
  apply separated J _ b (fun i hi => mem_biUnion.mpr ⟨i, hi, hb' i hi⟩)
  · exact fun i hi => lt_of_lt_of_le (by positivity) (hb i hi _ (hb' i hi)).1
  intro i hi j hj hij
  calc
    2 * b i < 2 * 2 ^ (3*i+r+1) := by gcongr; exact (hb i hi _ (hb' i hi)).2
    _ = (2:ℤ) ^ (3*i+r+1+1) := by rw [pow_succ _ (3*i+r+1), mul_comm]
    _ ≤ 2 ^ (3*j+r) := pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ b j := (hb j hj _ (hb' j hj)).1

lemma absorb {x y d a p q : ℝ} (hx : 1 ≤ x) (hy : 0 ≤ y) (hd : 0 ≤ d)
    (hp : 0 ≤ p) (he : q ≤ (1-a)*p) (h : x ≤ x^a * (d*y)) :
    x^q ≤ d^p * y^p := by
  have hx' : 0 < x := by linarith
  have h' : x^(1-a) ≤ d*y := by
    rw [Real.rpow_sub hx', Real.rpow_one, div_le_iff₀ (by positivity), mul_comm]
    exact h
  refine (Real.rpow_le_rpow_of_exponent_le hx he).trans ?_
  rw [Real.rpow_mul hx'.le, ← Real.mul_rpow hd hy]
  exact Real.rpow_le_rpow (by positivity) h' hp

lemma logBound (n : ℕ) (hn : 0 < n) (a : ℝ) (ha : 0 < a) :
    ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ (1 + 1 / (a * Real.log 2)) * (n:ℝ)^a := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h : (2:ℝ) ^ Nat.log 2 n ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
  have hl := (Real.log_le_log (by positivity) h).trans (Real.log_le_rpow_div (by positivity) ha)
  rw [Real.log_pow] at hl
  have hh := (le_div_iff₀ ha).mp hl
  have h' : (Nat.log 2 n : ℝ) ≤ 1 / (a * Real.log 2) * (n:ℝ)^a := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    convert hh using 1; ring
  push_cast
  rw [add_mul, one_mul, add_comm (Nat.log 2 n : ℝ)]
  exact add_le_add (Real.one_le_rpow (by exact_mod_cast hn) ha.le) h'

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → type_of% @Erdos52.erdos_52 := by
  intro h₁ h₂ ε he he'
  let a := ε / 8
  let p := 2 - ε / 2
  have ha : 0 < a := by unfold a; linarith
  have ha' : a < 1 := by unfold a; linarith
  have hp : 0 < p := by unfold p; linarith
  obtain ⟨c, hc, hsmall⟩ := h₁ a ha ha'
  obtain ⟨d, hd, hmid⟩ := h₂ (ε / 2) (by linarith) (by linarith)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let D := 9 * (1 + 1 / (a * Real.log 2))
  let C := min (min (1/2) c) d
  have hD : 0 < D := by unfold D; positivity
  have hC : 0 < C := by unfold C; positivity
  refine ⟨min 1 (C / D^p), by positivity, ?_⟩
  intro A
  by_cases hA : A.card = 0
  · rw [hA, Nat.cast_zero, Real.zero_rpow (by linarith : 2 - ε ≠ 0), mul_zero]
    exact le_max_of_le_left (by positivity)
  have hn : 0 < A.card := Nat.pos_of_ne_zero hA
  by_cases hA' : A.card = 1
  · have h : A.card ≤ (A + A).card := card_le_card_add_right (card_pos.mp hn)
    rw [hA'] at h ⊢
    rw [Nat.cast_one, Real.one_rpow, mul_one]
    exact (min_le_left _ _).trans (le_max_of_le_left (by exact_mod_cast h))
  obtain ⟨Q, hq, hAQ, hQA, hm⟩ := positivePart A (by omega)
  obtain ⟨r,s,J,B,hr,hs,hb,hsz,hsub,hcard⟩ := shells Q hq
  let U := J.biUnion B
  have hu : 0 < U.card := by
    by_contra! h
    have hz : (J.biUnion B).card = 0 := Nat.eq_zero_of_le_zero h
    rw [hz, mul_zero, mul_zero] at hcard
    omega
  have hu' : 1 ≤ (U.card : ℝ) := by exact_mod_cast hu
  have bound : C * (U.card : ℝ)^p ≤ (max (U+U).card (U*U).card : ℝ) := by
    by_cases hj : (J.card : ℝ) ≤ (U.card : ℝ)^a
    · have hne : J.Nonempty := by
        obtain ⟨x,hx⟩ := card_pos.mp hu
        obtain ⟨j,hj',_⟩ := mem_biUnion.mp hx
        exact ⟨j,hj'⟩
      obtain ⟨j,hj',hmax⟩ := largest U J B hne (by exact Subset.rfl)
      have h : (U.card : ℝ) ≤ (U.card : ℝ)^a * (1 * ((B j).card : ℝ)) := by
        rw [one_mul]
        exact le_trans (by exact_mod_cast hmax : (U.card : ℝ) ≤ (J.card : ℝ) * (B j).card)
          (mul_le_mul_of_nonneg_right hj (by positivity))
      have ht := absorb hu' (by positivity) (by norm_num) (by linarith : 0 ≤ 2-a)
        (by unfold p a; nlinarith [sq_nonneg ε] : p ≤ (1-a)*(2-a)) h
      rw [Real.one_rpow, one_mul] at ht
      have hbj : B j ⊆ U := fun _ hx => mem_biUnion.mpr ⟨j,hj',hx⟩
      exact (mul_le_mul ((min_le_left _ d).trans (min_le_right _ c)) ht
        (by positivity) hc.le).trans ((hsmall _ _ (hb j hj')).trans (monoSP hbj))
    push Not at hj
    by_cases hk : (J.card : ℝ) < (U.card : ℝ)^(1-a)
    · have ea : ε / 2 / 4 = a := by unfold a; ring
      rw [ea] at hmid
      exact (mul_le_mul_of_nonneg_right (min_le_right _ d) (by positivity)).trans
        (hmid r s J B hr hs hb hsz hj hk)
    push Not at hk
    have hmany := many r J B hb (fun j hj' => card_pos.mp (hs.trans (hsz j hj').1))
    have hj2 : (J.card : ℝ)^2 ≤ 2 * ((U+U).card : ℝ) := by exact_mod_cast hmany
    have ht : (U.card : ℝ)^p ≤ (J.card : ℝ)^2 := by
      refine (Real.rpow_le_rpow_of_exponent_le hu'
        (show p ≤ (1-a)*2 by unfold a p; linarith)).trans ?_
      rw [Real.rpow_mul (by positivity), Real.rpow_two]
      exact pow_le_pow_left₀ (by positivity) hk 2
    have hhalf : C ≤ 1/2 := (min_le_left _ d).trans (min_le_left _ _)
    apply le_max_of_le_left
    exact (mul_le_mul hhalf ht (by positivity) (by norm_num)).trans (by linarith)
  have hn' : 1 ≤ (A.card : ℝ) := by exact_mod_cast hn
  have hsize : (A.card : ℝ) ≤ (A.card : ℝ)^a * (D * U.card) := by
    have hlog := Nat.log_mono_right (b := 2) hQA
    have hnat : A.card ≤ 9 * ((Nat.log 2 A.card + 1) * U.card) := by
      have h := Nat.mul_le_mul_right U.card (Nat.add_le_add_right hlog 1)
      change Q.card ≤ 3 * ((Nat.log 2 Q.card + 1) * U.card) at hcard
      omega
    calc
      _ ≤ 9 * (((Nat.log 2 A.card + 1 : ℕ) : ℝ) * (U.card : ℝ)) := by exact_mod_cast hnat
      _ ≤ 9 * (((1 + 1 / (a * Real.log 2)) * (A.card:ℝ)^a) * U.card) := by
        gcongr
        exact logBound _ hn a ha
      _ = _ := by unfold D; ring
  have ht := absorb hn' (by positivity) hD.le hp.le
    (by unfold a p; nlinarith [sq_nonneg ε] : 2-ε ≤ (1-a)*p) hsize
  calc
    _ ≤ (C / D^p) * (D^p * (U.card : ℝ)^p) :=
      mul_le_mul (min_le_right _ _) ht (by positivity) (by positivity)
    _ = C * (U.card : ℝ)^p := by
      rw [← mul_assoc, div_mul_cancel₀ _ (by positivity)]
    _ ≤ _ := bound.trans ((monoSP hsub).trans hm)

end OMA.R_Erdos52_erdos_52_R6
