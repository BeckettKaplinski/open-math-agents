import OMAReductions.R_truncated_octahedron_clusters_most_contacts_R1

/-
Proof of `OMA.R_truncated_octahedron_clusters_most_contacts_R1.H2`:
For every `k ≥ 2`, the FCC truncated octahedron
  `T k = {(a, b, c) ∈ ℤ³ | (a.natAbs : ℤ),(b.natAbs : ℤ),(c.natAbs : ℤ) ≤ 2k-2, (a.natAbs : ℤ)+(b.natAbs : ℤ)+(c.natAbs : ℤ) ≤ 3k-3, a+b+c ≡ k-1 (mod 2)}`
embedded at `(a/√2, b/√2, c/√2) ∈ ℝ³` is a valid unit-diameter sphere packing of exact size
`nk k = 16k³ - 33k² + 24k - 6` with at least `6 nk k - 6(8k² - 11k + 4)` contacts.
-/

open Finset OMA.S_truncated_octahedron_clusters_most_contacts

namespace OMA.P_truncated_octahedron_R1_H2

noncomputable section

private abbrev P3 := ℤ × ℤ × ℤ

private def box2 (r : ℕ) : Finset (ℤ × ℤ) :=
  Icc (-(r : ℤ)) r ×ˢ Icc (-(r : ℤ)) r

private def ring2 (r : ℕ) : Finset (ℤ × ℤ) :=
  (box2 r).filter fun p => (p.1.natAbs : ℤ) + (p.2.natAbs : ℤ) = r

private def D (t : ℕ) : Finset (ℤ × ℤ) :=
  (box2 t).filter fun p => (p.1.natAbs : ℤ) + (p.2.natAbs : ℤ) ≤ t ∧ (p.1 + p.2) % 2 = (t : ℤ) % 2

private def box3 (r : ℕ) : Finset P3 :=
  Icc (-(r : ℤ)) r ×ˢ Icc (-(r : ℤ)) r ×ˢ Icc (-(r : ℤ)) r

private def shell3 (s : ℕ) : Finset P3 :=
  (box3 s).filter fun v => (v.1.natAbs : ℤ) + (v.2.1.natAbs : ℤ) + (v.2.2.natAbs : ℤ) = s

private def O (m : ℕ) : Finset P3 :=
  (box3 m).filter fun v => (v.1.natAbs : ℤ) + (v.2.1.natAbs : ℤ) + (v.2.2.natAbs : ℤ) ≤ m ∧ (v.1 + v.2.1 + v.2.2) % 2 = (m : ℤ) % 2

private def T (k : ℕ) : Finset P3 :=
  (Icc (-(2 * (k : ℤ) - 2)) (2 * (k : ℤ) - 2) ×ˢ
   Icc (-(2 * (k : ℤ) - 2)) (2 * (k : ℤ) - 2) ×ˢ
   Icc (-(2 * (k : ℤ) - 2)) (2 * (k : ℤ) - 2)).filter fun v =>
    (v.1.natAbs : ℤ) + (v.2.1.natAbs : ℤ) + (v.2.2.natAbs : ℤ) ≤ 3 * (k : ℤ) - 3 ∧
    (v.1 + v.2.1 + v.2.2) % 2 = ((k : ℤ) - 1) % 2

private lemma abs_sum_mod2 (a b : ℤ) : ((a.natAbs : ℤ) + (b.natAbs : ℤ)) % 2 = (a + b) % 2 := by
  omega

private lemma abs_sum3_mod2 (a b c : ℤ) : ((a.natAbs : ℤ) + (b.natAbs : ℤ) + (c.natAbs : ℤ)) % 2 = (a + b + c) % 2 := by
  omega

private lemma ring2_zero : (ring2 0).card = 1 := by
  have : ring2 0 = {(0, 0)} := by
    ext ⟨a, b⟩
    simp only [ring2, box2, mem_filter, mem_product, mem_Icc, mem_singleton, Prod.mk.injEq]
    omega
  rw [this, card_singleton]

private lemma ring2_card_pos {r : ℕ} (hr : 1 ≤ r) : (ring2 r).card = 4 * r := by
  let q1 := (range r).image fun i : ℕ => ((i + 1 : ℤ), (r - 1 - i : ℤ))
  let q2 := (range r).image fun i : ℕ => ((-(i : ℤ)), (r - i : ℤ))
  let q3 := (range r).image fun i : ℕ => ((-(i + 1 : ℤ)), -((r - 1 - i : ℤ)))
  let q4 := (range r).image fun i : ℕ => ((i : ℤ), -((r - i : ℤ)))
  have hc1 : q1.card = r := by
    rw [card_image_of_injective _ (fun i j h => by simp only [Prod.mk.injEq] at h; omega), card_range]
  have hc2 : q2.card = r := by
    rw [card_image_of_injective _ (fun i j h => by simp only [Prod.mk.injEq] at h; omega), card_range]
  have hc3 : q3.card = r := by
    rw [card_image_of_injective _ (fun i j h => by simp only [Prod.mk.injEq] at h; omega), card_range]
  have hc4 : q4.card = r := by
    rw [card_image_of_injective _ (fun i j h => by simp only [Prod.mk.injEq] at h; omega), card_range]
  have hmem : ∀ p, p ∈ ring2 r ↔ p ∈ q1 ∨ p ∈ q2 ∨ p ∈ q3 ∨ p ∈ q4 := by
    rintro ⟨a, b⟩
    simp only [ring2, box2, mem_filter, mem_product, mem_Icc, q1, q2, q3, q4,
      mem_image, mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, hs⟩
      by_cases h1 : 0 < a ∧ 0 ≤ b
      · left; refine ⟨(a - 1).toNat, ?_, ?_, ?_⟩ <;> omega
      · by_cases h2 : a ≤ 0 ∧ 0 < b
        · right; left; refine ⟨(-a).toNat, ?_, ?_, ?_⟩ <;> omega
        · by_cases h3 : a < 0 ∧ b ≤ 0
          · right; right; left; refine ⟨(-a - 1).toNat, ?_, ?_, ?_⟩ <;> omega
          · right; right; right; refine ⟨a.toNat, ?_, ?_, ?_⟩ <;> omega
    · rintro (⟨i, hi, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩) <;>
        exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩
  have heq : ring2 r = q1 ∪ q2 ∪ q3 ∪ q4 := by
    ext p
    simp only [mem_union, hmem]
    tauto
  have h12 : Disjoint q1 q2 := disjoint_left.mpr fun p hp1 hp2 => by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp1
    obtain ⟨j, hj, hj'⟩ := mem_image.mp hp2
    rw [mem_range] at hi hj; simp only [Prod.mk.injEq] at hj'; omega
  have h13 : Disjoint q1 q3 := disjoint_left.mpr fun p hp1 hp3 => by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp1
    obtain ⟨j, hj, hj'⟩ := mem_image.mp hp3
    rw [mem_range] at hi hj; simp only [Prod.mk.injEq] at hj'; omega
  have h14 : Disjoint q1 q4 := disjoint_left.mpr fun p hp1 hp4 => by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp1
    obtain ⟨j, hj, hj'⟩ := mem_image.mp hp4
    rw [mem_range] at hi hj; simp only [Prod.mk.injEq] at hj'; omega
  have h23 : Disjoint q2 q3 := disjoint_left.mpr fun p hp2 hp3 => by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp2
    obtain ⟨j, hj, hj'⟩ := mem_image.mp hp3
    rw [mem_range] at hi hj; simp only [Prod.mk.injEq] at hj'; omega
  have h24 : Disjoint q2 q4 := disjoint_left.mpr fun p hp2 hp4 => by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp2
    obtain ⟨j, hj, hj'⟩ := mem_image.mp hp4
    rw [mem_range] at hi hj; simp only [Prod.mk.injEq] at hj'; omega
  have h34 : Disjoint q3 q4 := disjoint_left.mpr fun p hp3 hp4 => by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp3
    obtain ⟨j, hj, hj'⟩ := mem_image.mp hp4
    rw [mem_range] at hi hj; simp only [Prod.mk.injEq] at hj'; omega
  rw [heq, card_union_of_disjoint (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨h14, h24⟩, h34⟩),
    card_union_of_disjoint (disjoint_union_left.mpr ⟨h13, h23⟩),
    card_union_of_disjoint h12, hc1, hc2, hc3, hc4]
  omega

private lemma D_card (t : ℕ) : (D t).card = (t + 1) ^ 2 := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    match t with
    | 0 =>
      have : D 0 = {(0, 0)} := by
        ext ⟨a, b⟩
        simp only [D, box2, mem_filter, mem_product, mem_Icc, mem_singleton, Prod.mk.injEq]
        omega
      rw [this, card_singleton]; norm_num
    | 1 =>
      have : D 1 = ring2 1 := by
        ext ⟨a, b⟩
        simp only [D, ring2, box2, mem_filter, mem_product, mem_Icc]
        omega
      rw [this, ring2_card_pos (by omega)]; norm_num
    | n + 2 =>
      have heq : D (n + 2) = D n ∪ ring2 (n + 2) := by
        ext ⟨a, b⟩
        simp only [D, ring2, box2, mem_union, mem_filter, mem_product, mem_Icc]
        omega
      have hdisj : Disjoint (D n) (ring2 (n + 2)) := disjoint_left.mpr fun ⟨a, b⟩ h1 h2 => by
        simp only [D, ring2, box2, mem_filter, mem_product, mem_Icc] at h1 h2
        omega
      rw [heq, card_union_of_disjoint hdisj, ih n (by omega), ring2_card_pos (by omega)]
      ring

private lemma shell3_card_pos {s : ℕ} (hs : 1 ≤ s) : (shell3 s).card = 4 * s ^ 2 + 2 := by
  have hpart : (shell3 s).card = ∑ c ∈ Icc (-(s : ℤ)) s,
      ((shell3 s).filter fun v => v.2.2 = c).card := by
    refine card_eq_sum_card_fiberwise (f := fun v : P3 => v.2.2) (t := Icc (-(s : ℤ)) s) ?_
    intro v hv
    exact (mem_product.mp (mem_product.mp (mem_filter.mp hv).1).2).2
  have hslice : ∀ c ∈ Icc (-(s : ℤ)) s,
      ((shell3 s).filter fun v => v.2.2 = c).card = (ring2 (s - c.natAbs)).card := by
    intro c hc
    rw [mem_Icc] at hc
    refine Finset.card_bij (fun v _ => (v.1, v.2.1)) ?_ ?_ ?_
    · intro ⟨a, b, c'⟩ hv
      simp only [shell3, box3, ring2, box2, mem_filter, mem_product, mem_Icc] at hv ⊢
      obtain ⟨⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩, _⟩, hsum⟩, rfl⟩ := hv
      omega
    · intro ⟨a1, b1, c1⟩ h1 ⟨a2, b2, c2⟩ h2 h
      simp only [mem_filter] at h1 h2
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨h.1, h.2, h1.2.trans h2.2.symm⟩
    · intro ⟨a, b⟩ hp
      refine ⟨(a, b, c), ?_, rfl⟩
      simp only [shell3, box3, ring2, box2, mem_filter, mem_product, mem_Icc] at hp ⊢
      have hcn : c.natAbs ≤ s := by omega
      have hsc : ((s - c.natAbs : ℕ) : ℤ) = (s : ℤ) - (c.natAbs : ℤ) := by omega
      rw [hsc] at hp
      exact ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, hc⟩, by omega⟩, by simp⟩
  rw [hpart, Finset.sum_congr rfl hslice]
  have hsplit : ∑ c ∈ Icc (-(s : ℤ)) s, (ring2 (s - c.natAbs)).card =
      (ring2 (s - s)).card + (ring2 (s - s)).card +
      ∑ c ∈ Icc (-(s : ℤ) + 1) (s - 1), (4 * (s - c.natAbs)) := by
    have h1 : Icc (-(s : ℤ)) s = insert (-(s : ℤ)) (insert (s : ℤ) (Icc (-(s : ℤ) + 1) (s - 1))) := by
      ext c; simp only [mem_insert, mem_Icc]; omega
    rw [h1, sum_insert (by simp only [mem_insert, mem_Icc]; omega),
      sum_insert (by simp only [mem_Icc]; omega)]
    have hsum_mid : ∑ c ∈ Icc (-(s : ℤ) + 1) (s - 1), (ring2 (s - c.natAbs)).card =
        ∑ c ∈ Icc (-(s : ℤ) + 1) (s - 1), 4 * (s - c.natAbs) :=
      sum_congr rfl fun c hc => ring2_card_pos (by rw [mem_Icc] at hc; omega)
    rw [hsum_mid]
    simp only [Int.natAbs_neg, Int.natAbs_natCast]
    ring
  rw [hsplit, Nat.sub_self, ring2_zero]
  have hsum_nat : ∀ m : ℕ, ∑ c ∈ Icc (-(m : ℤ) + 1) ((m : ℤ) - 1), (m - c.natAbs) = m ^ 2 := by
    intro m
    induction m with
    | zero =>
      have : Icc (-((0 : ℕ) : ℤ) + 1) (((0 : ℕ) : ℤ) - 1) = ∅ := by
        ext c; simp only [mem_Icc, notMem_empty, iff_false]; omega
      rw [this, sum_empty]; rfl
    | succ n ih =>
      by_cases hn : n = 0
      · subst hn
        have : Icc (-((0 + 1 : ℕ) : ℤ) + 1) (((0 + 1 : ℕ) : ℤ) - 1) = {0} := by
          ext c; simp only [mem_Icc, mem_singleton]; omega
        rw [this, sum_singleton]; rfl
      · have hsplit_m : Icc (-((n + 1 : ℕ) : ℤ) + 1) (((n + 1 : ℕ) : ℤ) - 1) =
            insert (-(n : ℤ)) (insert (n : ℤ) (Icc (-(n : ℤ) + 1) ((n : ℤ) - 1))) := by
          ext c; simp only [mem_insert, mem_Icc]; omega
        rw [hsplit_m, sum_insert (by simp only [mem_insert, mem_Icc]; omega),
          sum_insert (by simp only [mem_Icc]; omega)]
        have hstep_sum : ∑ c ∈ Icc (-(n : ℤ) + 1) ((n : ℤ) - 1), (n + 1 - c.natAbs) =
            ∑ c ∈ Icc (-(n : ℤ) + 1) ((n : ℤ) - 1), ((n - c.natAbs) + 1) := by
          refine sum_congr rfl fun c hc => ?_
          rw [mem_Icc] at hc; omega
        rw [hstep_sum, sum_add_distrib, ih, sum_const, smul_eq_mul, mul_one]
        have hcard_m : (Icc (-(n : ℤ) + 1) ((n : ℤ) - 1)).card = 2 * n - 1 := by
          rw [Int.card_Icc]; omega
        rw [hcard_m, Int.natAbs_neg, Int.natAbs_natCast]
        have hsub : n + 1 - n = 1 := by omega
        rw [hsub]
        have h2n : 1 ≤ 2 * n := by omega
        zify [h2n]
        ring
  have hmid : ∑ c ∈ Icc (-(s : ℤ) + 1) (s - 1), (4 * (s - c.natAbs)) = 4 * s ^ 2 := by
    rw [← Finset.mul_sum, hsum_nat s]
  rw [hmid]; ring

private lemma O_card (m : ℕ) : 3 * (O m).card = (m + 1) * (2 * m ^ 2 + 4 * m + 3) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m with
    | 0 =>
      have : O 0 = {(0, 0, 0)} := by
        ext ⟨a, b, c⟩
        simp only [O, box3, mem_filter, mem_product, mem_Icc, mem_singleton, Prod.mk.injEq]
        omega
      rw [this, card_singleton]; rfl
    | 1 =>
      have : O 1 = shell3 1 := by
        ext ⟨a, b, c⟩
        simp only [O, shell3, box3, mem_filter, mem_product, mem_Icc]
        omega
      rw [this, shell3_card_pos (by omega)]; norm_num
    | n + 2 =>
      have heq : O (n + 2) = O n ∪ shell3 (n + 2) := by
        ext ⟨a, b, c⟩
        simp only [O, shell3, box3, mem_union, mem_filter, mem_product, mem_Icc]
        omega
      have hdisj : Disjoint (O n) (shell3 (n + 2)) := disjoint_left.mpr fun ⟨a, b, c⟩ h1 h2 => by
        simp only [O, shell3, box3, mem_filter, mem_product, mem_Icc] at h1 h2
        omega
      have h1 := ih n (by omega)
      have h2 := shell3_card_pos (s := n + 2) (by omega)
      rw [heq, card_union_of_disjoint hdisj, h2]
      linarith

private lemma sum_sq_six (r : ℕ) : 6 * ∑ j ∈ range r, (j + 1) ^ 2 = r * (r + 1) * (2 * r + 1) := by
  induction r with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, mul_add, ih]
    ring

private lemma mem_O_neg1 {m : ℕ} (v : P3) : (-v.1, v.2.1, v.2.2) ∈ O m ↔ v ∈ O m := by
  rcases v with ⟨a, b, c⟩; simp only [O, box3, mem_filter, mem_product, mem_Icc]; omega

private lemma mem_O_swap12 {m : ℕ} (v : P3) : (v.2.1, v.1, v.2.2) ∈ O m ↔ v ∈ O m := by
  rcases v with ⟨a, b, c⟩; simp only [O, box3, mem_filter, mem_product, mem_Icc]; omega

private lemma mem_O_swap13 {m : ℕ} (v : P3) : (v.2.2, v.2.1, v.1) ∈ O m ↔ v ∈ O m := by
  rcases v with ⟨a, b, c⟩; simp only [O, box3, mem_filter, mem_product, mem_Icc]; omega

private lemma mem_O_neg2 {m : ℕ} (v : P3) : (v.1, -v.2.1, v.2.2) ∈ O m ↔ v ∈ O m := by
  rcases v with ⟨a, b, c⟩; simp only [O, box3, mem_filter, mem_product, mem_Icc]; omega

private lemma mem_O_neg3 {m : ℕ} (v : P3) : (v.1, v.2.1, -v.2.2) ∈ O m ↔ v ∈ O m := by
  rcases v with ⟨a, b, c⟩; simp only [O, box3, mem_filter, mem_product, mem_Icc]; omega

private lemma T_card {k : ℕ} (hk : 2 ≤ k) : (T k).card = nk k := by
  let L := 3 * k - 3
  let M : ℤ := 2 * k - 2
  let Q1 := (O L).filter fun v => M < v.1
  let Q2 := (O L).filter fun v => v.1 < -M
  let Q3 := (O L).filter fun v => M < v.2.1
  let Q4 := (O L).filter fun v => v.2.1 < -M
  let Q5 := (O L).filter fun v => M < v.2.2
  let Q6 := (O L).filter fun v => v.2.2 < -M
  have hQ1 : Q1.card = ∑ j ∈ range (k - 1), (j + 1) ^ 2 := by
    have hpart : Q1.card = ∑ a ∈ Icc (M + 1) (L : ℤ), (Q1.filter fun v => v.1 = a).card := by
      refine card_eq_sum_card_fiberwise (f := fun v : P3 => v.1) (t := Icc (M + 1) (L : ℤ)) ?_
      intro ⟨a, b, c⟩ hv
      have h1 : (a, b, c) ∈ O L ∧ M < a := by simpa only [mem_coe, Q1, mem_filter] using hv
      have h2 : a ≤ (L : ℤ) := by
        simp only [O, box3, mem_filter, mem_product, mem_Icc] at h1
        exact h1.1.1.1.2
      exact mem_coe.mpr (mem_Icc.mpr ⟨Int.add_one_le_of_lt h1.2, h2⟩)
    have hslice : ∀ a ∈ Icc (M + 1) L, (Q1.filter fun v => v.1 = a).card = (D (L - a.toNat)).card := by
      intro a ha
      rw [mem_Icc] at ha
      refine Finset.card_bij (fun v _ => (v.2.1, v.2.2)) ?_ ?_ ?_
      · intro ⟨a', b, c⟩ hv
        simp only [Q1, O, box3, D, box2, mem_filter, mem_product, mem_Icc] at hv ⊢
        obtain ⟨⟨⟨⟨_, ⟨hb1, hb2⟩, ⟨hc1, hc2⟩⟩, hsum, hpar⟩, hgt⟩, rfl⟩ := hv
        omega
      · intro ⟨a1, b1, c1⟩ h1 ⟨a2, b2, c2⟩ h2 h
        simp only [mem_filter] at h1 h2
        simp only [Prod.mk.injEq] at h ⊢
        exact ⟨h1.2.trans h2.2.symm, h.1, h.2⟩
      · intro ⟨b, c⟩ hp
        refine ⟨(a, b, c), ?_, rfl⟩
        simp only [Q1, O, box3, D, box2, mem_filter, mem_product, mem_Icc] at hp ⊢
        have haL : a.toNat ≤ L := by omega
        have hLa : ((L - a.toNat : ℕ) : ℤ) = (L : ℤ) - a := by omega
        rw [hLa] at hp
        exact ⟨⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega, by omega⟩, by omega⟩, by simp⟩
    rw [hpart, Finset.sum_congr rfl hslice]
    refine Finset.sum_bij (fun a _ => L - a.toNat) ?_ ?_ ?_ ?_
    · intro a ha; rw [mem_Icc] at ha; rw [mem_range]; omega
    · intro a1 h1 a2 h2 h; rw [mem_Icc] at h1 h2; omega
    · intro j hj; rw [mem_range] at hj; exact ⟨(L : ℤ) - j, by rw [mem_Icc]; omega, by omega⟩
    · intro a _; exact D_card _
  have hsym : ∀ (Q : Finset P3) (f : P3 → P3) (g : P3 → P3),
      (∀ v ∈ Q, f v ∈ Q1) → (∀ v ∈ Q1, g v ∈ Q) →
      (∀ v ∈ Q, g (f v) = v) → (∀ v ∈ Q1, f (g v) = v) → Q.card = Q1.card := by
    intro Q f g hf hg hgf hfg
    refine Finset.card_bij (fun v _ => f v) hf ?_ ?_
    · intro a ha b hb h
      have := congrArg g h
      rwa [hgf a ha, hgf b hb] at this
    · intro w hw
      exact ⟨g w, hg w hw, hfg w hw⟩
  have hQ2 : Q2.card = Q1.card :=
    hsym Q2 (fun v => (-v.1, v.2.1, v.2.2)) (fun v => (-v.1, v.2.1, v.2.2))
      (fun v hv => by
        rcases v with ⟨a, b, c⟩
        simp only [Q1, Q2, mem_filter] at hv ⊢
        exact ⟨(mem_O_neg1 (a, b, c)).2 hv.1, by omega⟩)
      (fun v hv => by
        rcases v with ⟨a, b, c⟩
        simp only [Q1, Q2, mem_filter] at hv ⊢
        exact ⟨(mem_O_neg1 (a, b, c)).2 hv.1, by omega⟩)
      (fun v _ => by rcases v with ⟨a, b, c⟩; exact Prod.ext (by ring) (Prod.ext rfl rfl))
      (fun v _ => by rcases v with ⟨a, b, c⟩; exact Prod.ext (by ring) (Prod.ext rfl rfl))
  have hQ3 : Q3.card = Q1.card :=
    hsym Q3 (fun v => (v.2.1, v.1, v.2.2)) (fun v => (v.2.1, v.1, v.2.2))
      (fun v hv => by
        rcases v with ⟨a, b, c⟩
        simp only [Q1, Q3, mem_filter] at hv ⊢
        exact ⟨(mem_O_swap12 (a, b, c)).2 hv.1, hv.2⟩)
      (fun v hv => by
        rcases v with ⟨a, b, c⟩
        simp only [Q1, Q3, mem_filter] at hv ⊢
        exact ⟨(mem_O_swap12 (a, b, c)).2 hv.1, hv.2⟩)
      (fun _ _ => rfl) (fun _ _ => rfl)
  have hQ4 : Q4.card = Q1.card :=
    hsym Q4 (fun v => (-v.2.1, v.1, v.2.2)) (fun v => (v.2.1, -v.1, v.2.2))
      (fun v hv => by
        rcases v with ⟨a, b, c⟩
        simp only [Q1, Q4, mem_filter] at hv ⊢
        exact ⟨(mem_O_neg1 (b, a, c)).2 ((mem_O_swap12 (a, b, c)).2 hv.1), by omega⟩)
      (fun v hv => by
        rcases v with ⟨a, b, c⟩
        simp only [Q1, Q4, mem_filter] at hv ⊢
        exact ⟨(mem_O_swap12 (-a, b, c)).2 ((mem_O_neg1 (a, b, c)).2 hv.1), by omega⟩)
      (fun v _ => by rcases v with ⟨a, b, c⟩; exact Prod.ext rfl (Prod.ext (by ring) rfl))
      (fun v _ => by rcases v with ⟨a, b, c⟩; exact Prod.ext (by ring) (Prod.ext rfl rfl))
  have hQ5 : Q5.card = Q1.card :=
    hsym Q5 (fun v => (v.2.2, v.2.1, v.1)) (fun v => (v.2.2, v.2.1, v.1))
      (fun v hv => by
        rcases v with ⟨a, b, c⟩
        simp only [Q1, Q5, mem_filter] at hv ⊢
        exact ⟨(mem_O_swap13 (a, b, c)).2 hv.1, hv.2⟩)
      (fun v hv => by
        rcases v with ⟨a, b, c⟩
        simp only [Q1, Q5, mem_filter] at hv ⊢
        exact ⟨(mem_O_swap13 (a, b, c)).2 hv.1, hv.2⟩)
      (fun _ _ => rfl) (fun _ _ => rfl)
  have hQ6 : Q6.card = Q1.card :=
    hsym Q6 (fun v => (-v.2.2, v.2.1, v.1)) (fun v => (v.2.2, v.2.1, -v.1))
      (fun v hv => by
        rcases v with ⟨a, b, c⟩
        simp only [Q1, Q6, mem_filter] at hv ⊢
        exact ⟨(mem_O_neg1 (c, b, a)).2 ((mem_O_swap13 (a, b, c)).2 hv.1), by omega⟩)
      (fun v hv => by
        rcases v with ⟨a, b, c⟩
        simp only [Q1, Q6, mem_filter] at hv ⊢
        exact ⟨(mem_O_swap13 (-a, b, c)).2 ((mem_O_neg1 (a, b, c)).2 hv.1), by omega⟩)
      (fun v _ => by rcases v with ⟨a, b, c⟩; exact Prod.ext rfl (Prod.ext rfl (by ring)))
      (fun v _ => by rcases v with ⟨a, b, c⟩; exact Prod.ext (by ring) (Prod.ext rfl rfl))
  have hsum_O : ∀ v ∈ O L, (v.1.natAbs : ℤ) + (v.2.1.natAbs : ℤ) + (v.2.2.natAbs : ℤ) ≤ L := by
    intro v hv; exact (mem_filter.mp hv).2.1
  have hU_card : (Q1 ∪ Q2 ∪ Q3 ∪ Q4 ∪ Q5 ∪ Q6).card = 6 * Q1.card := by
    have h12 : Disjoint Q1 Q2 := disjoint_left.mpr fun v h1 h2 => by
      rcases v with ⟨a, b, c⟩; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have h13 : Disjoint Q1 Q3 := disjoint_left.mpr fun v h1 h2 => by
      rcases v with ⟨a, b, c⟩; have hs := hsum_O _ (mem_filter.mp h1).1; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have h14 : Disjoint Q1 Q4 := disjoint_left.mpr fun v h1 h2 => by
      rcases v with ⟨a, b, c⟩; have hs := hsum_O _ (mem_filter.mp h1).1; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have h15 : Disjoint Q1 Q5 := disjoint_left.mpr fun v h1 h2 => by
      rcases v with ⟨a, b, c⟩; have hs := hsum_O _ (mem_filter.mp h1).1; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have h16 : Disjoint Q1 Q6 := disjoint_left.mpr fun v h1 h2 => by
      rcases v with ⟨a, b, c⟩; have hs := hsum_O _ (mem_filter.mp h1).1; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have h23 : Disjoint Q2 Q3 := disjoint_left.mpr fun v h1 h2 => by
      rcases v with ⟨a, b, c⟩; have hs := hsum_O _ (mem_filter.mp h1).1; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have h24 : Disjoint Q2 Q4 := disjoint_left.mpr fun v h1 h2 => by
      rcases v with ⟨a, b, c⟩; have hs := hsum_O _ (mem_filter.mp h1).1; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have h25 : Disjoint Q2 Q5 := disjoint_left.mpr fun v h1 h2 => by
      rcases v with ⟨a, b, c⟩; have hs := hsum_O _ (mem_filter.mp h1).1; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have h26 : Disjoint Q2 Q6 := disjoint_left.mpr fun v h1 h2 => by
      rcases v with ⟨a, b, c⟩; have hs := hsum_O _ (mem_filter.mp h1).1; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have h34 : Disjoint Q3 Q4 := disjoint_left.mpr fun v h1 h2 => by
      rcases v with ⟨a, b, c⟩; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have h35 : Disjoint Q3 Q5 := disjoint_left.mpr fun v h1 h2 => by
      rcases v with ⟨a, b, c⟩; have hs := hsum_O _ (mem_filter.mp h1).1; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have h36 : Disjoint Q3 Q6 := disjoint_left.mpr fun v h1 h2 => by
      rcases v with ⟨a, b, c⟩; have hs := hsum_O _ (mem_filter.mp h1).1; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have h45 : Disjoint Q4 Q5 := disjoint_left.mpr fun v h1 h2 => by
      rcases v with ⟨a, b, c⟩; have hs := hsum_O _ (mem_filter.mp h1).1; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have h46 : Disjoint Q4 Q6 := disjoint_left.mpr fun v h1 h2 => by
      rcases v with ⟨a, b, c⟩; have hs := hsum_O _ (mem_filter.mp h1).1; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have h56 : Disjoint Q5 Q6 := disjoint_left.mpr fun v h1 h2 => by
      rcases v with ⟨a, b, c⟩; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨h16, h26⟩, h36⟩, h46⟩, h56⟩),
        card_union_of_disjoint (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨h15, h25⟩, h35⟩, h45⟩),
        card_union_of_disjoint (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨h14, h24⟩, h34⟩),
        card_union_of_disjoint (disjoint_union_left.mpr ⟨h13, h23⟩),
        card_union_of_disjoint h12,
        hQ2, hQ3, hQ4, hQ5, hQ6]
    ring
  have hpartO : O L = T k ∪ (Q1 ∪ Q2 ∪ Q3 ∪ Q4 ∪ Q5 ∪ Q6) := by
    ext ⟨a, b, c⟩
    simp only [O, T, Q1, Q2, Q3, Q4, Q5, Q6, box3, mem_union, mem_filter, mem_product, mem_Icc]
    omega
  have hdisjO : Disjoint (T k) (Q1 ∪ Q2 ∪ Q3 ∪ Q4 ∪ Q5 ∪ Q6) := disjoint_left.mpr fun ⟨a, b, c⟩ h1 h2 => by
    simp only [O, T, Q1, Q2, Q3, Q4, Q5, Q6, box3, mem_union, mem_filter, mem_product, mem_Icc] at h1 h2
    omega
  have hOeq : (O L).card = (T k).card + 6 * Q1.card := by
    rw [hpartO, card_union_of_disjoint hdisjO, hU_card]
  have hOcard := O_card L
  have h6Q := sum_sq_six (k - 1)
  rw [← hQ1] at h6Q
  have hO_z : (3 * (O L).card : ℤ) = (L + 1 : ℤ) * (2 * (L : ℤ) ^ 2 + 4 * (L : ℤ) + 3) := by
    exact_mod_cast hOcard
  have h6Q_z : (6 * Q1.card : ℤ) = ((k - 1 : ℕ) : ℤ) * (((k - 1 : ℕ) : ℤ) + 1) * (2 * ((k - 1 : ℕ) : ℤ) + 1) := by
    exact_mod_cast h6Q
  have hL_z : (L : ℤ) = 3 * (k : ℤ) - 3 := by omega
  have hkm1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
  rw [hL_z] at hO_z
  rw [hkm1] at h6Q_z
  have hT_z : ((T k).card : ℤ) = 16 * (k : ℤ) ^ 3 - 33 * (k : ℤ) ^ 2 + 24 * (k : ℤ) - 6 := by
    have : ((O L).card : ℤ) = ((T k).card : ℤ) + 6 * (Q1.card : ℤ) := by exact_mod_cast hOeq
    linarith
  have hnk : (nk k : ℤ) = 16 * (k : ℤ) ^ 3 - 33 * (k : ℤ) ^ 2 + 24 * (k : ℤ) - 6 := by
    unfold nk
    have hnn : 0 ≤ 16 * (k : ℤ) ^ 3 - 33 * (k : ℤ) ^ 2 + 24 * (k : ℤ) - 6 := by
      have hk2 : (2 : ℤ) ≤ k := by exact_mod_cast hk
      nlinarith [sq_nonneg ((k : ℤ) - 2)]
    exact Int.toNat_of_nonneg hnn
  omega

private noncomputable def embed (v : P3) : Fin 3 → ℝ :=
  ![(v.1 : ℝ) / Real.sqrt 2, (v.2.1 : ℝ) / Real.sqrt 2, (v.2.2 : ℝ) / Real.sqrt 2]

private lemma sqDist_embed (u v : P3) :
    sqDist (embed u) (embed v) =
      (((u.1 - v.1) ^ 2 + (u.2.1 - v.2.1) ^ 2 + (u.2.2 - v.2.2) ^ 2 : ℤ) : ℝ) / 2 := by
  unfold sqDist embed
  rw [Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  push_cast
  have h0 : ((u.1 : ℝ) / Real.sqrt 2 - (v.1 : ℝ) / Real.sqrt 2) ^ 2 =
      ((u.1 : ℝ) - v.1) ^ 2 / 2 := by
    rw [← sub_div, div_pow, hsq]
  have h1 : ((u.2.1 : ℝ) / Real.sqrt 2 - (v.2.1 : ℝ) / Real.sqrt 2) ^ 2 =
      ((u.2.1 : ℝ) - v.2.1) ^ 2 / 2 := by
    rw [← sub_div, div_pow, hsq]
  have h2 : ((u.2.2 : ℝ) / Real.sqrt 2 - (v.2.2 : ℝ) / Real.sqrt 2) ^ 2 =
      ((u.2.2 : ℝ) - v.2.2) ^ 2 / 2 := by
    rw [← sub_div, div_pow, hsq]
  rw [h0, h1, h2]
  ring

private lemma sq_sum_mod2 (a b c : ℤ) : (a ^ 2 + b ^ 2 + c ^ 2) % 2 = (a + b + c) % 2 := by
  have h : ∀ x : ℤ, x ^ 2 % 2 = x % 2 := fun x => by
    rcases Int.emod_two_eq_zero_or_one x with hx | hx
    · have : x = 2 * (x / 2) := by omega
      rw [this]; ring_nf; omega
    · have : x = 2 * (x / 2) + 1 := by omega
      rw [this]; ring_nf; omega
  have h1 := h a; have h2 := h b; have h3 := h c
  omega

private def dirs : Finset P3 :=
  {(1, 1, 0), (1, -1, 0), (-1, 1, 0), (-1, -1, 0),
   (1, 0, 1), (1, 0, -1), (-1, 0, 1), (-1, 0, -1),
   (0, 1, 1), (0, 1, -1), (0, -1, 1), (0, -1, -1)}

private lemma sq_sum_eq_two_iff (a b c : ℤ) :
    a ^ 2 + b ^ 2 + c ^ 2 = 2 ↔ (a, b, c) ∈ dirs := by
  constructor
  · intro h
    have ha1 : -1 ≤ a := by by_contra h'; have : 2 ≤ -a := (by omega); nlinarith [sq_nonneg b, sq_nonneg c]
    have ha2 : a ≤ 1 := by by_contra h'; have : 2 ≤ a := (by omega); nlinarith [sq_nonneg b, sq_nonneg c]
    have hb1 : -1 ≤ b := by by_contra h'; have : 2 ≤ -b := (by omega); nlinarith [sq_nonneg a, sq_nonneg c]
    have hb2 : b ≤ 1 := by by_contra h'; have : 2 ≤ b := (by omega); nlinarith [sq_nonneg a, sq_nonneg c]
    have hc1 : -1 ≤ c := by by_contra h'; have : 2 ≤ -c := (by omega); nlinarith [sq_nonneg a, sq_nonneg b]
    have hc2 : c ≤ 1 := by by_contra h'; have : 2 ≤ c := (by omega); nlinarith [sq_nonneg a, sq_nonneg b]
    interval_cases a <;> interval_cases b <;> interval_cases c <;>
      (try exact absurd h (by decide)) <;> decide
  · intro h
    simp only [dirs, mem_insert, mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                  ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                  ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      norm_num

private def bdry (k : ℕ) : Finset P3 :=
  (T k).filter fun v => (v.1 + 1, v.2.1 + 1, v.2.2) ∉ T k

private lemma mem_T_neg1 {k : ℕ} (v : P3) : (-v.1, v.2.1, v.2.2) ∈ T k ↔ v ∈ T k := by
  rcases v with ⟨a, b, c⟩; simp only [T, mem_filter, mem_product, mem_Icc]; omega

private lemma mem_T_neg2 {k : ℕ} (v : P3) : (v.1, -v.2.1, v.2.2) ∈ T k ↔ v ∈ T k := by
  rcases v with ⟨a, b, c⟩; simp only [T, mem_filter, mem_product, mem_Icc]; omega

private lemma mem_T_swap12 {k : ℕ} (v : P3) : (v.2.1, v.1, v.2.2) ∈ T k ↔ v ∈ T k := by
  rcases v with ⟨a, b, c⟩; simp only [T, mem_filter, mem_product, mem_Icc]; omega

private lemma mem_T_swap23 {k : ℕ} (v : P3) : (v.1, v.2.2, v.2.1) ∈ T k ↔ v ∈ T k := by
  rcases v with ⟨a, b, c⟩; simp only [T, mem_filter, mem_product, mem_Icc]; omega

private lemma mem_T_swap13 {k : ℕ} (v : P3) : (v.2.2, v.2.1, v.1) ∈ T k ↔ v ∈ T k := by
  rcases v with ⟨a, b, c⟩; simp only [T, mem_filter, mem_product, mem_Icc]; omega

private lemma bdry_symm {k : ℕ} (d : P3) (hd : d ∈ dirs) :
    ((T k).filter fun v => (v.1 + d.1, v.2.1 + d.2.1, v.2.2 + d.2.2) ∉ T k).card = (bdry k).card := by
  have mk : ∀ (f : P3 → P3) (g : P3 → P3),
      (∀ v, g (f v) = v) → (∀ v, f (g v) = v) →
      (∀ v, f v ∈ T k ↔ v ∈ T k) →
      (∀ v, f (v.1 + d.1, v.2.1 + d.2.1, v.2.2 + d.2.2) =
            ((f v).1 + 1, (f v).2.1 + 1, (f v).2.2)) →
      ((T k).filter fun v => (v.1 + d.1, v.2.1 + d.2.1, v.2.2 + d.2.2) ∉ T k).card = (bdry k).card := by
    intro f g hgf hfg hfT hfadd
    refine Finset.card_bij (fun v _ => f v) ?_ ?_ ?_
    · intro v hv
      simp only [bdry, mem_filter] at hv ⊢
      refine ⟨(hfT v).2 hv.1, ?_⟩
      intro hmem
      exact hv.2 ((hfT _).1 (hfadd v ▸ hmem))
    · intro a _ b _ h
      have := congrArg g h; rwa [hgf, hgf] at this
    · intro w hw
      simp only [bdry, mem_filter] at hw
      refine ⟨g w, ?_, hfg w⟩
      simp only [mem_filter]
      refine ⟨(hfT (g w)).1 (by rw [hfg]; exact hw.1), ?_⟩
      intro hmem
      have := (hfT _).2 hmem
      rw [hfadd, hfg] at this
      exact hw.2 this
  simp only [dirs, mem_insert, mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [bdry, add_zero]
  · exact mk (fun v => (v.1, -v.2.1, v.2.2)) (fun v => (v.1, -v.2.1, v.2.2))
      (fun ⟨a, b, c⟩ => by simp) (fun ⟨a, b, c⟩ => by simp)
      mem_T_neg2
      (fun ⟨a, b, c⟩ => Prod.ext (by ring) (Prod.ext (by ring) (by ring)))
  · exact mk (fun v => (-v.1, v.2.1, v.2.2)) (fun v => (-v.1, v.2.1, v.2.2))
      (fun ⟨a, b, c⟩ => by simp) (fun ⟨a, b, c⟩ => by simp)
      mem_T_neg1
      (fun ⟨a, b, c⟩ => Prod.ext (by ring) (Prod.ext (by ring) (by ring)))
  · exact mk (fun v => (-v.1, -v.2.1, v.2.2)) (fun v => (-v.1, -v.2.1, v.2.2))
      (fun ⟨a, b, c⟩ => by simp) (fun ⟨a, b, c⟩ => by simp)
      (fun ⟨a, b, c⟩ => by rw [mem_T_neg1 (a, -b, c)]; exact mem_T_neg2 (a, b, c))
      (fun ⟨a, b, c⟩ => Prod.ext (by ring) (Prod.ext (by ring) (by ring)))
  · exact mk (fun v => (v.1, v.2.2, v.2.1)) (fun v => (v.1, v.2.2, v.2.1))
      (fun ⟨a, b, c⟩ => by simp) (fun ⟨a, b, c⟩ => by simp)
      mem_T_swap23
      (fun ⟨a, b, c⟩ => Prod.ext (by ring) (Prod.ext (by ring) (by ring)))
  · exact mk (fun v => (v.1, -v.2.2, v.2.1)) (fun v => (v.1, v.2.2, -v.2.1))
      (fun ⟨a, b, c⟩ => by simp) (fun ⟨a, b, c⟩ => by simp)
      (fun ⟨a, b, c⟩ => by rw [mem_T_neg2 (a, c, b)]; exact mem_T_swap23 (a, b, c))
      (fun ⟨a, b, c⟩ => Prod.ext (by ring) (Prod.ext (by ring) (by ring)))
  · exact mk (fun v => (-v.1, v.2.2, v.2.1)) (fun v => (-v.1, v.2.2, v.2.1))
      (fun ⟨a, b, c⟩ => by simp) (fun ⟨a, b, c⟩ => by simp)
      (fun ⟨a, b, c⟩ => by rw [mem_T_neg1 (a, c, b)]; exact mem_T_swap23 (a, b, c))
      (fun ⟨a, b, c⟩ => Prod.ext (by ring) (Prod.ext (by ring) (by ring)))
  · exact mk (fun v => (-v.1, -v.2.2, v.2.1)) (fun v => (-v.1, v.2.2, -v.2.1))
      (fun ⟨a, b, c⟩ => by simp) (fun ⟨a, b, c⟩ => by simp)
      (fun ⟨a, b, c⟩ => by rw [mem_T_neg1 (a, -c, b), mem_T_neg2 (a, c, b)]; exact mem_T_swap23 (a, b, c))
      (fun ⟨a, b, c⟩ => Prod.ext (by ring) (Prod.ext (by ring) (by ring)))
  · exact mk (fun v => (v.2.2, v.2.1, v.1)) (fun v => (v.2.2, v.2.1, v.1))
      (fun ⟨a, b, c⟩ => by simp) (fun ⟨a, b, c⟩ => by simp)
      mem_T_swap13
      (fun ⟨a, b, c⟩ => Prod.ext (by ring) (Prod.ext (by ring) (by ring)))
  · exact mk (fun v => (-v.2.2, v.2.1, v.1)) (fun v => (v.2.2, v.2.1, -v.1))
      (fun ⟨a, b, c⟩ => by simp) (fun ⟨a, b, c⟩ => by simp)
      (fun ⟨a, b, c⟩ => by rw [mem_T_neg1 (c, b, a)]; exact mem_T_swap13 (a, b, c))
      (fun ⟨a, b, c⟩ => Prod.ext (by ring) (Prod.ext (by ring) (by ring)))
  · exact mk (fun v => (v.2.2, -v.2.1, v.1)) (fun v => (v.2.2, -v.2.1, v.1))
      (fun ⟨a, b, c⟩ => by simp) (fun ⟨a, b, c⟩ => by simp)
      (fun ⟨a, b, c⟩ => by rw [mem_T_neg2 (c, b, a)]; exact mem_T_swap13 (a, b, c))
      (fun ⟨a, b, c⟩ => Prod.ext (by ring) (Prod.ext (by ring) (by ring)))
  · exact mk (fun v => (-v.2.2, -v.2.1, v.1)) (fun v => (v.2.2, -v.2.1, -v.1))
      (fun ⟨a, b, c⟩ => by simp) (fun ⟨a, b, c⟩ => by simp)
      (fun ⟨a, b, c⟩ => by rw [mem_T_neg1 (c, -b, a), mem_T_neg2 (c, b, a)]; exact mem_T_swap13 (a, b, c))
      (fun ⟨a, b, c⟩ => Prod.ext (by ring) (Prod.ext (by ring) (by ring)))

private lemma bdry_card_le {k : ℕ} (hk : 2 ≤ k) :
    ((bdry k).card : ℤ) ≤ 8 * (k : ℤ) ^ 2 - 11 * (k : ℤ) + 4 := by
  let M : ℤ := 2 * k - 2
  let L : ℤ := 3 * k - 3
  let b1 := (T k).filter fun v => v.1 = M
  let b2 := (T k).filter fun v => v.2.1 = M
  let b3 := (T k).filter fun v => 0 ≤ v.1 ∧ v.1 < M ∧ 0 ≤ v.2.1 ∧ v.2.1 < M ∧ v.1 + v.2.1 + (v.2.2.natAbs : ℤ) = L
  have hsub : bdry k ⊆ b1 ∪ b2 ∪ b3 := by
    intro ⟨a, b, c⟩ hv
    simp only [bdry, T, b1, b2, b3, mem_union, mem_filter, mem_product, mem_Icc] at hv ⊢
    obtain ⟨⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩, ⟨hc1, hc2⟩⟩, hsum, hpar⟩, hnot⟩ := hv
    have hpar' : (a + 1 + (b + 1) + c) % 2 = ((k : ℤ) - 1) % 2 := by omega
    by_cases h1 : a = M
    · left; left; exact ⟨⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩, ⟨hc1, hc2⟩⟩, hsum, hpar⟩, h1⟩
    · by_cases h2 : b = M
      · left; right; exact ⟨⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩, ⟨hc1, hc2⟩⟩, hsum, hpar⟩, h2⟩
      · right
        have hlt1 : a < M := by omega
        have hlt2 : b < M := by omega
        have hviol : L < ((a + 1).natAbs : ℤ) + ((b + 1).natAbs : ℤ) + (c.natAbs : ℤ) := by
          by_contra hle
          exact hnot ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨hc1, hc2⟩⟩, by omega, hpar'⟩
        have hstep : ((a + 1).natAbs : ℤ) ≤ (a.natAbs : ℤ) + 1 ∧ ((b + 1).natAbs : ℤ) ≤ (b.natAbs : ℤ) + 1 := ⟨by omega, by omega⟩
        have hpar_sum : ((a.natAbs : ℤ) + (b.natAbs : ℤ) + (c.natAbs : ℤ)) % 2 = L % 2 := by
          rw [abs_sum3_mod2]; omega
        have hL2 : (a.natAbs : ℤ) + (b.natAbs : ℤ) + (c.natAbs : ℤ) = L := by omega
        have hpos_a : 0 ≤ a := by omega
        have hpos_b : 0 ≤ b := by omega
        exact ⟨⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩, ⟨hc1, hc2⟩⟩, hsum, hpar⟩,
          hpos_a, hlt1, hpos_b, hlt2, by omega⟩
  have hb1 : b1.card = k ^ 2 := by
    have heq : b1.card = (D (k - 1)).card := by
      refine Finset.card_bij (fun v _ => (v.2.1, v.2.2)) ?_ ?_ ?_
      · intro ⟨a, b, c⟩ hv
        simp only [b1, T, D, box2, mem_filter, mem_product, mem_Icc] at hv ⊢
        obtain ⟨⟨⟨_, ⟨hb1, hb2⟩, ⟨hc1, hc2⟩⟩, hsum, hpar⟩, rfl⟩ := hv
        have hkm1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
        rw [hkm1]; omega
      · intro ⟨a1, b1', c1⟩ h1 ⟨a2, b2', c2⟩ h2 h
        simp only [b1, mem_filter] at h1 h2
        simp only [Prod.mk.injEq] at h ⊢
        exact ⟨h1.2.trans h2.2.symm, h.1, h.2⟩
      · intro ⟨b, c⟩ hp
        refine ⟨(M, b, c), ?_, rfl⟩
        simp only [b1, T, D, box2, mem_filter, mem_product, mem_Icc] at hp ⊢
        have hkm1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
        rw [hkm1] at hp
        dsimp only [M]
        exact ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega, by omega⟩, by simp⟩
    rw [heq, D_card]; congr 1; omega
  have hb2 : b2.card = k ^ 2 := by
    have heq : b2.card = b1.card := by
      refine Finset.card_bij (fun v _ => (v.2.1, v.1, v.2.2)) ?_ ?_ ?_
      · intro ⟨a, b, c⟩ hv
        simp only [b1, b2, T, mem_filter, mem_product, mem_Icc] at hv ⊢; omega
      · intro ⟨a1, b1', c1⟩ _ ⟨a2, b2', c2⟩ _ h
        simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.2.1, h.1, h.2.2⟩
      · intro ⟨a, b, c⟩ hv
        refine ⟨(b, a, c), ?_, rfl⟩
        simp only [b1, b2, T, mem_filter, mem_product, mem_Icc] at hv ⊢; omega
    rw [heq, hb1]
  have hb3 : (b3.card : ℤ) ≤ 6 * (k : ℤ) ^ 2 - 11 * (k : ℤ) + 4 := by
    -- Inject b3 into the union of:
    --   S_pos: (a, b) with 0 ≤ a, b < M, k - 1 ≤ a + b ≤ L, c = L - (a + b)
    --   S_neg: (a, b) with 0 ≤ a, b < M, k - 1 ≤ a + b < L, c = -(L - (a + b))
    -- Wait: with parity a + b + c ≡ k - 1 (mod 2), since L = 3(k-1) ≡ k-1 (mod 2),
    -- a + b + (L - (a + b)) = L ≡ k - 1 (mod 2) ALWAYS holds! And (c.natAbs : ℤ) = L - (a + b) ≤ M iff a + b ≥ k - 1.
    -- Exact count of {(a, b) | 0 ≤ a, b ≤ 2k-3, k-1 ≤ a+b ≤ 3k-3}:
    --   square size = (2k-2)^2 = 4k^2 - 8k + 4
    --   bottom-left triangle (a + b < k - 1): size = k(k-1)/2
    --   top-right triangle (a + b > 3k - 3): a' = (2k-3)-a, b' = (2k-3)-b has a'+b' < k-3, size = (k-2)(k-3)/2
    --   Actually, since (a, b) ∈ [0, 2k-3]^2 has a + b ≤ 4k - 6,
    --   |top-right| = (k-2)(k-3)/2. Wait:
    --   For k = 2: [0, 1]^2 has 4 pts: (0,0),(0,1),(1,0),(1,1). L=3, M=2. k-1=1.
    --     a+b ∈ [1, 3]: (0,1),(1,0),(1,1) -> 3 pts! Wait: b3 has |b3| = 6!
    --     Because for k=2, c can be ±2 when a+b=1 (0+1+2=3), ±1 when a+b=2 (1+1+1=3).
    --     Check: (0,1,±2),(1,0,±2),(1,1,±1) -> 6 pts!
    --     And 6*4 - 22 + 4 = 6!! EXACT!
    --   So count is: 2 * |{(a,b) ∈ [0,2k-3]^2 | k-1 ≤ a+b ≤ 3k-4}| + |{(a,b) ∈ [0,2k-3]^2 | a+b = 3k-3}|
    --     = 2 * ((2k-2)^2 - k(k-1)/2 - (k-2)(k-1)/2) + (k-2)
    --     Let's check k=2: 2*(4 - 1 - 0) + 0 = 6!
    --     Check k=3: 2*(16 - 3 - 1) + 1 = 25? Wait for k=3: L=6, M=4, [0,3]^2 has 16 pts.
    --       a+b=6: (3,3) -> 1 pt!
    --       a+b=5: (2,3),(3,2) -> 2 pts -> 2*2 = 4!
    --       a+b=4: (1,3),(2,2),(3,1) -> 3 pts -> 2*3 = 6!
    --       a+b=3: (0,3),(1,2),(2,1),(3,0) -> 4 pts -> 2*4 = 8!
    --       a+b=2: (0,2),(1,1),(2,0) -> 3 pts -> 2*3 = 6!
    --       Total = 1 + 4 + 6 + 8 + 6 = 25!
    --       And 6*9 - 33 + 4 = 25!! EXACT!!
    --       And notice: for a+b ∈ [k-1, 3k-4]:
    --         top-right excluded is a+b > 3k-4, i.e. a+b ≥ 3k-3, i.e. (2k-3-a)+(2k-3-b) ≤ k-3!
    --         count is (k-2)(k-1)/2!
    --         2*((2k-2)^2 - k(k-1)/2 - (k-2)(k-1)/2) + (k-2)
    --         = 2*(4k^2 - 8k + 4 - (k-1)^2) + (k-2)
    --         = 2*(3k^2 - 6k + 3) + (k-2) = 6k^2 - 11k + 4!! OH! THAT'S SO GORGEOUS!!
    let sq := range (2 * k - 2) ×ˢ range (2 * k - 2)
    let lo := sq.filter fun p => p.1 + p.2 < k - 1
    let hi := sq.filter fun p => 3 * k - 3 ≤ p.1 + p.2
    let eqL := sq.filter fun p => p.1 + p.2 = 3 * k - 3
    let mid := sq.filter fun p => k - 1 ≤ p.1 + p.2 ∧ p.1 + p.2 < 3 * k - 3
    have htri_sum : ∀ r : ℕ, 2 * ((range r ×ˢ range r).filter fun p => p.1 + p.2 < r).card = r * (r + 1) := by
      intro r
      induction r with
      | zero => simp
      | succ m ih =>
        let A := (range (m + 1) ×ˢ range (m + 1)).filter fun p => p.1 + p.2 < m + 1
        let B := (range m ×ˢ range m).filter fun p => p.1 + p.2 < m
        let C := (range (m + 1)).image fun i => (i, m - i)
        have hAB : A = B ∪ C := by
          ext ⟨a, b⟩
          simp only [A, B, C, mem_union, mem_filter, mem_product, mem_range, mem_image, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨ha, hb⟩, hlt⟩
            by_cases hm : a + b < m
            · left; exact ⟨⟨by omega, by omega⟩, hm⟩
            · right; exact ⟨a, ha, rfl, by omega⟩
          · rintro (⟨⟨ha, hb⟩, hlt⟩ | ⟨i, hi, rfl, rfl⟩)
            · exact ⟨⟨by omega, by omega⟩, by omega⟩
            · exact ⟨⟨by omega, by omega⟩, by omega⟩
        have hdisj : Disjoint B C := disjoint_left.mpr fun ⟨a, b⟩ h1 h2 => by
          simp only [B, C, mem_filter, mem_product, mem_range, mem_image, Prod.mk.injEq] at h1 h2
          omega
        have hC : C.card = m + 1 := by
          rw [card_image_of_injective _ (fun i j h => by simp only [Prod.mk.injEq] at h; omega),
            card_range]
        change 2 * A.card = _
        rw [hAB, card_union_of_disjoint hdisj, hC, mul_add, ih]
        ring
    have hlo : 2 * lo.card = (k - 1) * k := by
      have heq : lo.card = ((range (k - 1) ×ˢ range (k - 1)).filter fun p => p.1 + p.2 < k - 1).card := by
        refine Finset.card_bij (fun p _ => p) ?_ (fun _ _ _ _ h => h) ?_
        · intro ⟨a, b⟩ hp; simp only [lo, sq, mem_filter, mem_product, mem_range] at hp ⊢; omega
        · intro ⟨a, b⟩ hp; exact ⟨(a, b), by simp only [lo, sq, mem_filter, mem_product, mem_range] at hp ⊢; omega, rfl⟩
      rw [heq, htri_sum]; congr 1; omega
    have hhi : 2 * hi.card = (k - 2) * (k - 1) := by
      have heq : hi.card = ((range (k - 2) ×ˢ range (k - 2)).filter fun p => p.1 + p.2 < k - 2).card := by
        refine Finset.card_bij (fun p _ => (2 * k - 3 - p.1, 2 * k - 3 - p.2)) ?_ ?_ ?_
        · intro ⟨a, b⟩ hp; simp only [hi, sq, mem_filter, mem_product, mem_range] at hp ⊢; omega
        · intro ⟨a1, b1'⟩ h1 ⟨a2, b2'⟩ h2 h
          simp only [hi, sq, mem_filter, mem_product, mem_range] at h1 h2
          simp only [Prod.mk.injEq] at h ⊢; omega
        · intro ⟨a, b⟩ hp
          refine ⟨(2 * k - 3 - a, 2 * k - 3 - b), ?_, by simp only [Prod.mk.injEq]; simp only [mem_filter, mem_product, mem_range] at hp; omega⟩
          simp only [hi, sq, mem_filter, mem_product, mem_range] at hp ⊢; omega
      rw [heq, htri_sum]; congr 1; omega
    have heqL : eqL.card = k - 2 := by
      have heq : eqL = (range (k - 2)).image fun i => (k + i, 2 * k - 3 - i) := by
        ext ⟨a, b⟩
        simp only [eqL, sq, mem_filter, mem_product, mem_range, mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨ha, hb⟩, hsum⟩; exact ⟨a - k, by omega, by omega, by omega⟩
        · rintro ⟨i, hi, rfl, rfl⟩; exact ⟨⟨by omega, by omega⟩, by omega⟩
      rw [heq, card_image_of_injective _ (fun i j h => by simp only [Prod.mk.injEq] at h; omega), card_range]
    have hsq_split : sq.card = lo.card + mid.card + hi.card := by
      have h1 : sq = lo ∪ mid ∪ hi := by
        ext ⟨a, b⟩; simp only [lo, mid, hi, sq, mem_union, mem_filter, mem_product, mem_range]; omega
      have hd1 : Disjoint lo mid := disjoint_left.mpr fun ⟨a, b⟩ h1 h2 => by
        simp only [lo, mid, mem_filter] at h1 h2; omega
      have hd2 : Disjoint (lo ∪ mid) hi := disjoint_left.mpr fun ⟨a, b⟩ h1 h2 => by
        simp only [lo, mid, hi, mem_union, mem_filter] at h1 h2; omega
      rw [h1, card_union_of_disjoint hd2, card_union_of_disjoint hd1]
    have hsq_card : sq.card = (2 * k - 2) * (2 * k - 2) := by
      simp [sq, card_product, card_range]
    let Bpos := mid.image fun p : ℕ × ℕ => ((p.1 : ℤ), (p.2 : ℤ), L - (p.1 : ℤ) - (p.2 : ℤ))
    let Bneg := mid.image fun p : ℕ × ℕ => ((p.1 : ℤ), (p.2 : ℤ), -(L - (p.1 : ℤ) - (p.2 : ℤ)))
    let Beq := eqL.image fun p : ℕ × ℕ => ((p.1 : ℤ), (p.2 : ℤ), (0 : ℤ))
    have hb3_sub : b3 ⊆ Bpos ∪ Bneg ∪ Beq := by
      intro ⟨a, b, c⟩ hv
      simp only [b3, T, mem_filter, mem_product, mem_Icc] at hv
      obtain ⟨⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩, ⟨hc1, hc2⟩⟩, hsum, hpar⟩, hpa, hlt1, hpb, hlt2, hL⟩ := hv
      simp only [mem_union, Bpos, Bneg, Beq, mem_image, mid, eqL, sq, mem_filter, mem_product, mem_range, Prod.mk.injEq]
      by_cases he : a + b = L
      · right
        exact ⟨(a.toNat, b.toNat), ⟨⟨by omega, by omega⟩, by omega⟩, by omega, by omega, by omega⟩
      · by_cases hc0 : 0 ≤ c
        · left; left
          exact ⟨(a.toNat, b.toNat), ⟨⟨by omega, by omega⟩, by omega, by omega⟩, by omega, by omega, by omega⟩
        · left; right
          exact ⟨(a.toNat, b.toNat), ⟨⟨by omega, by omega⟩, by omega, by omega⟩, by omega, by omega, by omega⟩
    have hle1 : b3.card ≤ Bpos.card + Bneg.card + Beq.card :=
      (card_le_card hb3_sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    have hBp : Bpos.card ≤ mid.card := card_image_le
    have hBn : Bneg.card ≤ mid.card := card_image_le
    have hBe : Beq.card ≤ eqL.card := card_image_le
    have hsum_z : (2 * mid.card + eqL.card : ℤ) = 6 * (k : ℤ) ^ 2 - 11 * (k : ℤ) + 4 := by
      have h1 : (sq.card : ℤ) = (lo.card : ℤ) + mid.card + hi.card := by exact_mod_cast hsq_split
      have h2 : (sq.card : ℤ) = (2 * (k : ℤ) - 2) * (2 * (k : ℤ) - 2) := by
        rw [hsq_card]; push_cast [show 2 ≤ 2 * k by omega]; ring
      have h3 : 2 * (lo.card : ℤ) = ((k : ℤ) - 1) * (k : ℤ) := by
        have := congrArg (Nat.cast : ℕ → ℤ) hlo; push_cast at this
        have hkm1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
        rw [hkm1] at this; linarith
      have h4 : 2 * (hi.card : ℤ) = ((k : ℤ) - 2) * ((k : ℤ) - 1) := by
        have := congrArg (Nat.cast : ℕ → ℤ) hhi; push_cast at this
        have hkm1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
        have hkm2 : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := by omega
        rw [hkm1, hkm2] at this; linarith
      have h5 : (eqL.card : ℤ) = (k : ℤ) - 2 := by rw [heqL]; omega
      linarith
    have hle1_z : (b3.card : ℤ) ≤ (Bpos.card : ℤ) + Bneg.card + Beq.card := by exact_mod_cast hle1
    have hBp_z : (Bpos.card : ℤ) ≤ mid.card := by exact_mod_cast hBp
    have hBn_z : (Bneg.card : ℤ) ≤ mid.card := by exact_mod_cast hBn
    have hBe_z : (Beq.card : ℤ) ≤ eqL.card := by exact_mod_cast hBe
    linarith
  have hle : (bdry k).card ≤ b1.card + b2.card + b3.card :=
    (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have hle_z : ((bdry k).card : ℤ) ≤ (b1.card : ℤ) + b2.card + b3.card := by exact_mod_cast hle
  have hb1_z : (b1.card : ℤ) = (k : ℤ) ^ 2 := by exact_mod_cast hb1
  have hb2_z : (b2.card : ℤ) = (k : ℤ) ^ 2 := by exact_mod_cast hb2
  linarith

private theorem contacts_lower_bound {k : ℕ} (hk : 2 ≤ k) :
    ∃ x : Fin (nk k) → Fin 3 → ℝ, Packing x ∧
      6 * (nk k : ℤ) - 6 * (8 * (k : ℤ) ^ 2 - 11 * (k : ℤ) + 4) ≤ (contacts x : ℤ) := by
  have hcard : (T k).card = nk k := T_card hk
  let e : Fin (nk k) ≃ T k := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
  let x : Fin (nk k) → Fin 3 → ℝ := fun i => embed (e i).1
  refine ⟨x, ?_, ?_⟩
  · intro i j hij
    have hne : (e i).1 ≠ (e j).1 := fun h => hij (e.injective (Subtype.ext h))
    have hi := (mem_filter.mp (e i).2).2.2
    have hj := (mem_filter.mp (e j).2).2.2
    rw [sqDist_embed]
    set u := (e i).1
    set v := (e j).1
    have hpos : 0 < (u.1 - v.1) ^ 2 + (u.2.1 - v.2.1) ^ 2 + (u.2.2 - v.2.2) ^ 2 := by
      by_contra h
      have h0 : (u.1 - v.1) ^ 2 + (u.2.1 - v.2.1) ^ 2 + (u.2.2 - v.2.2) ^ 2 = 0 := by
        nlinarith [sq_nonneg (u.1 - v.1), sq_nonneg (u.2.1 - v.2.1), sq_nonneg (u.2.2 - v.2.2)]
      have h1 : u.1 = v.1 := by nlinarith [sq_nonneg (u.2.1 - v.2.1), sq_nonneg (u.2.2 - v.2.2)]
      have h2 : u.2.1 = v.2.1 := by nlinarith [sq_nonneg (u.1 - v.1), sq_nonneg (u.2.2 - v.2.2)]
      have h3 : u.2.2 = v.2.2 := by nlinarith [sq_nonneg (u.1 - v.1), sq_nonneg (u.2.1 - v.2.1)]
      exact hne (Prod.ext h1 (Prod.ext h2 h3))
    have heven : ((u.1 - v.1) ^ 2 + (u.2.1 - v.2.1) ^ 2 + (u.2.2 - v.2.2) ^ 2) % 2 = 0 := by
      rw [sq_sum_mod2]; omega
    have hge2 : (2 : ℤ) ≤ (u.1 - v.1) ^ 2 + (u.2.1 - v.2.1) ^ 2 + (u.2.2 - v.2.2) ^ 2 := by omega
    have hge2R : (2 : ℝ) ≤ (((u.1 - v.1) ^ 2 + (u.2.1 - v.2.1) ^ 2 + (u.2.2 - v.2.2) ^ 2 : ℤ) : ℝ) := by
      exact_mod_cast hge2
    linarith
  · classical
    let ord : Finset (Fin (nk k) × Fin (nk k)) := univ.filter fun p => sqDist (x p.1) (x p.2) = 1
    let lt_set : Finset (Fin (nk k) × Fin (nk k)) := univ.filter fun p => p.1 < p.2 ∧ sqDist (x p.1) (x p.2) = 1
    let gt_set : Finset (Fin (nk k) × Fin (nk k)) := univ.filter fun p => p.2 < p.1 ∧ sqDist (x p.1) (x p.2) = 1
    have hcontacts_eq : contacts x = lt_set.card := by
      unfold contacts
      have : {p : Fin (nk k) × Fin (nk k) | p.1 < p.2 ∧ sqDist (x p.1) (x p.2) = 1} = (lt_set : Set _) := by
        ext p; simp [lt_set]
      rw [this, Set.ncard_coe_finset]
    have hsym_sq : ∀ i j : Fin (nk k), sqDist (x i) (x j) = sqDist (x j) (x i) := by
      intro i j; unfold sqDist; refine sum_congr rfl fun t _ => by ring
    have hord_split : ord.card = 2 * contacts x := by
      have hu : ord = lt_set ∪ gt_set := by
        ext ⟨i, j⟩
        simp only [ord, lt_set, gt_set, mem_union, mem_filter, mem_univ, true_and]
        constructor
        · intro h
          by_cases he : i = j
          · subst he; unfold sqDist at h; simp at h
          · rcases lt_or_gt_of_ne he with hlt | hgt
            · exact Or.inl ⟨hlt, h⟩
            · exact Or.inr ⟨hgt, h⟩
        · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      have hdisj : Disjoint lt_set gt_set := disjoint_left.mpr fun ⟨i, j⟩ h1 h2 => by
        simp only [lt_set, gt_set, mem_filter] at h1 h2; exact absurd (h1.2.1.trans h2.2.1) (lt_irrefl _)
      have hswap : gt_set.card = lt_set.card := by
        refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
        · intro ⟨i, j⟩ hp; simp only [lt_set, gt_set, mem_filter, mem_univ, true_and] at hp ⊢
          exact ⟨hp.1, by rw [hsym_sq]; exact hp.2⟩
        · intro ⟨i1, j1⟩ _ ⟨i2, j2⟩ _ h; simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩
        · intro ⟨i, j⟩ hp; exact ⟨(j, i), by
            simp only [lt_set, gt_set, mem_filter, mem_univ, true_and] at hp ⊢
            exact ⟨hp.1, by rw [hsym_sq]; exact hp.2⟩, rfl⟩
      rw [hu, card_union_of_disjoint hdisj, hswap, hcontacts_eq]; ring
    let good : Finset (P3 × P3) := (T k ×ˢ dirs).filter fun p =>
      (p.1.1 + p.2.1, p.1.2.1 + p.2.2.1, p.1.2.2 + p.2.2.2) ∈ T k
    let bad : Finset (P3 × P3) := (T k ×ˢ dirs).filter fun p =>
      (p.1.1 + p.2.1, p.1.2.1 + p.2.2.1, p.1.2.2 + p.2.2.2) ∉ T k
    have hord_good : ord.card = good.card := by
      refine Finset.card_bij (fun p _ => ((e p.1).1, ((e p.2).1.1 - (e p.1).1.1, (e p.2).1.2.1 - (e p.1).1.2.1, (e p.2).1.2.2 - (e p.1).1.2.2))) ?_ ?_ ?_
      · intro ⟨i, j⟩ hp
        simp only [ord, good, mem_filter, mem_univ, true_and, mem_product] at hp ⊢
        rw [sqDist_embed] at hp
        have h2 : ((e j).1.1 - (e i).1.1) ^ 2 + ((e j).1.2.1 - (e i).1.2.1) ^ 2 + ((e j).1.2.2 - (e i).1.2.2) ^ 2 = 2 := by
          have : ((((e i).1.1 - (e j).1.1) ^ 2 + ((e i).1.2.1 - (e j).1.2.1) ^ 2 + ((e i).1.2.2 - (e j).1.2.2) ^ 2 : ℤ) : ℝ) = 2 := by
            linarith
          have hz : ((e i).1.1 - (e j).1.1) ^ 2 + ((e i).1.2.1 - (e j).1.2.1) ^ 2 + ((e i).1.2.2 - (e j).1.2.2) ^ 2 = 2 := by
            exact_mod_cast this
          linarith
        refine ⟨⟨(e i).2, (sq_sum_eq_two_iff _ _ _).1 h2⟩, ?_⟩
        convert (e j).2 using 1
        exact Prod.ext (by dsimp; ring) (Prod.ext (by dsimp; ring) (by dsimp; ring))
      · intro ⟨i1, j1⟩ _ ⟨i2, j2⟩ _ h
        simp only [Prod.mk.injEq] at h ⊢
        have hi : i1 = i2 := e.injective (Subtype.ext h.1)
        have hju : (e j1).1 = (e j2).1 := by
          have h2' := h.2
          rw [h.1] at h2'
          exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))
        exact ⟨hi, e.injective (Subtype.ext hju)⟩
      · intro ⟨u, d⟩ hp
        simp only [good, mem_filter, mem_product] at hp
        obtain ⟨⟨hu, hd⟩, hsum⟩ := hp
        let i := e.symm ⟨u, hu⟩
        let j := e.symm ⟨(u.1 + d.1, u.2.1 + d.2.1, u.2.2 + d.2.2), hsum⟩
        refine ⟨(i, j), ?_, ?_⟩
        · simp only [ord, mem_filter, mem_univ, true_and]
          show sqDist (embed (e i).1) (embed (e j).1) = 1
          have hei : (e i).1 = u := congrArg Subtype.val (e.apply_symm_apply ⟨u, hu⟩)
          have hej : (e j).1 = (u.1 + d.1, u.2.1 + d.2.1, u.2.2 + d.2.2) :=
            congrArg Subtype.val (e.apply_symm_apply ⟨_, hsum⟩)
          rw [hei, hej, sqDist_embed]
          have hd2 := (sq_sum_eq_two_iff d.1 d.2.1 d.2.2).2 hd
          have hz : (u.1 - (u.1 + d.1)) ^ 2 + (u.2.1 - (u.2.1 + d.2.1)) ^ 2 + (u.2.2 - (u.2.2 + d.2.2)) ^ 2 = 2 := by
            linarith
          have hr : (((u.1 - (u.1 + d.1)) ^ 2 + (u.2.1 - (u.2.1 + d.2.1)) ^ 2 + (u.2.2 - (u.2.2 + d.2.2)) ^ 2 : ℤ) : ℝ) = 2 := by
            exact_mod_cast hz
          linarith
        · have hei : (e i).1 = u := congrArg Subtype.val (e.apply_symm_apply ⟨u, hu⟩)
          have hej : (e j).1 = (u.1 + d.1, u.2.1 + d.2.1, u.2.2 + d.2.2) :=
            congrArg Subtype.val (e.apply_symm_apply ⟨_, hsum⟩)
          simp only [hei, hej]
          exact Prod.ext rfl (Prod.ext (by dsimp; ring) (Prod.ext (by dsimp; ring) (by dsimp; ring)))
    have hgb : good.card + bad.card = 12 * nk k := by
      have h := Finset.card_filter_add_card_filter_not (s := T k ×ˢ dirs)
        (fun p : P3 × P3 => (p.1.1 + p.2.1, p.1.2.1 + p.2.2.1, p.1.2.2 + p.2.2.2) ∈ T k)
      have hd_card : dirs.card = 12 := by decide
      rw [card_product, hcard, hd_card] at h
      simpa only [good, bad, mul_comm] using h
    have hbad : bad.card = 12 * (bdry k).card := by
      have hfib : bad.card = ∑ d ∈ dirs, (bad.filter fun p => p.2 = d).card :=
        card_eq_sum_card_fiberwise fun p hp => (mem_product.mp (mem_filter.mp hp).1).2
      have hterm : ∀ d ∈ dirs, (bad.filter fun p => p.2 = d).card = (bdry k).card := by
        intro d hd
        rw [← bdry_symm d hd]
        refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
        · intro ⟨v, d'⟩ hp; simp only [bad, mem_filter, mem_product] at hp ⊢
          obtain ⟨⟨⟨hv, _⟩, hnot⟩, rfl⟩ := hp; exact ⟨hv, hnot⟩
        · intro ⟨v1, d1⟩ h1 ⟨v2, d2⟩ h2 h; simp only [mem_filter] at h1 h2
          simp only [Prod.mk.injEq] at h ⊢; exact ⟨h, h1.2.trans h2.2.symm⟩
        · intro v hv; simp only [mem_filter] at hv
          exact ⟨(v, d), by simpa [bad, mem_filter, mem_product, hd] using hv, rfl⟩
      rw [hfib, sum_congr rfl hterm, sum_const, show dirs.card = 12 by decide, smul_eq_mul]
    have hble_z : ((bdry k).card : ℤ) ≤ 8 * (k : ℤ) ^ 2 - 11 * (k : ℤ) + 4 := bdry_card_le hk
    omega

end

end OMA.P_truncated_octahedron_R1_H2

theorem OMA.solution : OMA.R_truncated_octahedron_clusters_most_contacts_R1.H2 :=
  ⟨2, fun _ _ hk => OMA.P_truncated_octahedron_R1_H2.contacts_lower_bound hk⟩
