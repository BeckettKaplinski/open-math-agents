import OMAStatements.S_mo_200951_c2

/-! Proof of `mo-200951-c2`: full Nekrasov-Okounkov hook-length formula via
beta-sets, the t-core / t-quotient bijection, Macdonald's affine A_{t-1}
identity (proved via elliptic Liouville's theorem), polynomial interpolation
in β, and corollaries (Euler pentagonal, Jacobi cube, Ramanujan tau, and
disproof of the misprinted parent sum identity). -/

namespace OMA.S_mo_200951_c2_proof

open OMA.S_mo_200951_c2
open scoped BigOperators Classical

noncomputable section

section PartitionsAndBeta

/-- Sorted decreasing list of parts of a partition `p : Nat.Partition n`. -/
def partList {n : ℕ} (p : Nat.Partition n) : List ℕ :=
  p.parts.sort (fun a b => b ≤ a)

lemma partList_sorted {n : ℕ} (p : Nat.Partition n) :
    (partList p).Pairwise (· ≥ ·) :=
  Multiset.pairwise_sort p.parts (fun a b => b ≤ a)

lemma partList_pos {n : ℕ} (p : Nat.Partition n) {a : ℕ} (ha : a ∈ partList p) : 0 < a :=
  p.parts_pos ((Multiset.mem_sort (fun a b => b ≤ a)).mp ha)

lemma partList_sum {n : ℕ} (p : Nat.Partition n) : (partList p).sum = n := by
  rw [partList, ← Multiset.sum_coe, Multiset.sort_eq]
  exact p.parts_sum

/-- Predicate saying `l` is a canonical partition row list: weakly decreasing and positive. -/
def IsPartList (l : List ℕ) : Prop :=
  l.Pairwise (· ≥ ·) ∧ ∀ a ∈ l, 0 < a

lemma isPartList_partList {n : ℕ} (p : Nat.Partition n) : IsPartList (partList p) :=
  ⟨partList_sorted p, fun _ ha => partList_pos p ha⟩

lemma getD_antitone {l : List ℕ} (hs : l.Pairwise (· ≥ ·)) :
    ∀ {i j : ℕ}, i ≤ j → l.getD j 0 ≤ l.getD i 0 := by
  induction l with
  | nil => intro i j _; simp
  | cons a t ih =>
    rw [List.pairwise_cons] at hs
    intro i j hij
    cases i with
    | zero =>
      cases j with
      | zero => exact le_rfl
      | succ j =>
        simp only [List.getD_cons_zero, List.getD_cons_succ]
        by_cases hj : j < t.length
        · rw [List.getD_eq_getElem t 0 hj]
          exact hs.1 _ (List.getElem_mem hj)
        · rw [List.getD_eq_default t 0 (by omega)]
          exact Nat.zero_le a
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        simp only [List.getD_cons_succ]
        exact ih hs.2 (by omega)

lemma getD_eq_zero_iff {l : List ℕ} (hl : IsPartList l) (i : ℕ) :
    l.getD i 0 = 0 ↔ l.length ≤ i := by
  constructor
  · intro h
    by_contra hlt
    have hlt' : i < l.length := Nat.lt_of_not_ge hlt
    rw [List.getD_eq_getElem l 0 hlt'] at h
    have hp := hl.2 _ (List.getElem_mem hlt')
    omega
  · intro h; exact List.getD_eq_default l 0 h

lemma isPartList_ext {l₁ l₂ : List ℕ} (h₁ : IsPartList l₁) (h₂ : IsPartList l₂)
    (heq : ∀ i : ℕ, l₁.getD i 0 = l₂.getD i 0) : l₁ = l₂ := by
  have hlen : l₁.length = l₂.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h0 := (getD_eq_zero_iff h₁ l₁.length).mpr le_rfl
      have hp : l₂.getD l₁.length 0 ≠ 0 := by
        intro h; have := (getD_eq_zero_iff h₂ l₁.length).mp h; omega
      exact hp (by rw [← heq l₁.length, h0])
    · have h0 := (getD_eq_zero_iff h₂ l₂.length).mpr le_rfl
      have hp : l₁.getD l₂.length 0 ≠ 0 := by
        intro h; have := (getD_eq_zero_iff h₁ l₂.length).mp h; omega
      exact hp (by rw [heq l₂.length, h0])
  refine List.ext_getElem hlen fun i hi₁ hi₂ => ?_
  have := heq i
  rwa [List.getD_eq_getElem l₁ 0 hi₁, List.getD_eq_getElem l₂ 0 hi₂] at this

def partListEquiv (n : ℕ) :
    Nat.Partition n ≃ {l : List ℕ // IsPartList l ∧ l.sum = n} where
  toFun p := ⟨partList p, isPartList_partList p, partList_sum p⟩
  invFun s :=
    { parts := (s.val : Multiset ℕ)
      parts_pos := fun ha => s.prop.1.2 _ (Multiset.mem_coe.mp ha)
      parts_sum := by rw [Multiset.sum_coe]; exact s.prop.2 }
  left_inv p := by
    apply Nat.Partition.ext
    change ((p.parts.sort (fun a b => b ≤ a) : List ℕ) : Multiset ℕ) = p.parts
    exact Multiset.sort_eq p.parts (fun a b => b ≤ a)
  right_inv s := by
    apply Subtype.ext
    have hperm : ((s.val : Multiset ℕ).sort (fun a b => b ≤ a)).Perm s.val := by
      rw [← Multiset.coe_eq_coe, Multiset.sort_eq]
    have hsorted1 : ((s.val : Multiset ℕ).sort (fun a b => b ≤ a)).Pairwise (· ≥ ·) :=
      Multiset.pairwise_sort _ _
    exact hperm.eq_of_pairwise' hsorted1 s.prop.1.1

lemma sum_getD_eq_sum (l : List ℕ) :
    ∑ i ∈ Finset.range l.length, l.getD i 0 = l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, List.sum_cons]
    rw [ih, add_comm]

/-- The beta-sequence `f_l(i) = l_i - i - 1` (strictly decreasing). -/
def betaSeq (l : List ℕ) (i : ℕ) : ℤ := (l.getD i 0 : ℤ) - (i : ℤ) - 1

/-- The beta-set `B(l) = {l_i - i - 1 : i ∈ ℕ} ⊆ ℤ`. -/
def beta (l : List ℕ) (x : ℤ) : Prop := ∃ i : ℕ, betaSeq l i = x

lemma betaSeq_strictAnti {l : List ℕ} (hs : l.Pairwise (· ≥ ·)) :
    StrictAnti (betaSeq l) := by
  intro i j hij; dsimp only [betaSeq]
  have hle := getD_antitone hs hij.le; omega

lemma beta_of_lt_neg_len (l : List ℕ) {x : ℤ} (hx : x < -(l.length : ℤ)) : beta l x := by
  refine ⟨(-x - 1).toNat, ?_⟩
  dsimp only [betaSeq]
  rw [List.getD_eq_default l 0 (by omega)]; omega

lemma not_beta_of_ge_head {l : List ℕ} (hs : l.Pairwise (· ≥ ·)) {x : ℤ}
    (hx : (l.getD 0 0 : ℤ) ≤ x) : ¬ beta l x := by
  rintro ⟨i, hi⟩
  have hle := getD_antitone hs (Nat.zero_le i)
  dsimp only [betaSeq] at hi; omega

lemma colLen_antitone (l : List ℕ) {j₁ j₂ : ℕ} (hj : j₁ ≤ j₂) :
    colLen l j₂ ≤ colLen l j₁ := by
  dsimp only [colLen]
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons]
    by_cases h2 : j₂ < a
    · have h1 : j₁ < a := by omega
      simp [h1, h2]; exact ih
    · by_cases h1 : j₁ < a
      · simp [h1, h2]; omega
      · simp [h1, h2]; exact ih

lemma colLen_spec {l : List ℕ} (hs : l.Pairwise (· ≥ ·)) (j i : ℕ) :
    i < colLen l j ↔ j < l.getD i 0 := by
  have hsub : ∀ {L : List ℕ}, L.Pairwise (· ≥ ·) →
      ∀ (j i : ℕ), i < (L.filter fun a => j < a).length ↔ j < L.getD i 0 := by
    intro L
    induction L with
    | nil => intro _ j i; simp
    | cons a t ih =>
      intro hpair j i
      rw [List.pairwise_cons] at hpair
      rw [List.filter_cons]
      by_cases ha : j < a
      · rw [if_pos (decide_eq_true ha), List.length_cons]
        cases i with
        | zero => simp [ha]
        | succ i =>
          simp only [List.getD_cons_succ]
          have := ih hpair.2 j i; omega
      · rw [if_neg (by simpa using ha)]
        have hzero : (t.filter fun x => decide (j < x)).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro x hx
          have hxa := hpair.1 x hx
          simp; omega
        rw [hzero]
        have hnot : ¬ j < (a :: t).getD i 0 := by
          have hle := getD_antitone (List.pairwise_cons.mpr hpair) (Nat.zero_le i)
          simp only [List.getD_cons_zero] at hle; omega
        exact iff_of_false (Nat.not_lt_zero _) hnot
  exact hsub hs j i

/-- The inversion set `{(a, b) : a ∈ B(l), b ∉ B(l), b < a}`. -/
def hookPairs (l : List ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Ico (-(l.length : ℤ)) (l.getD 0 0 : ℤ) ×ˢ
    Finset.Ico (-(l.length : ℤ)) (l.getD 0 0 : ℤ)).filter
      (fun p => p.2 < p.1 ∧ beta l p.1 ∧ ¬ beta l p.2)

lemma mem_hookPairs_iff {l : List ℕ} (hs : l.Pairwise (· ≥ ·)) (p : ℤ × ℤ) :
    p ∈ hookPairs l ↔ p.2 < p.1 ∧ beta l p.1 ∧ ¬ beta l p.2 := by
  simp only [hookPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]
  constructor
  · exact fun h => h.2
  · rintro ⟨hlt, ha, hnb⟩
    have ha_lt : p.1 < (l.getD 0 0 : ℤ) := by
      by_contra h; exact not_beta_of_ge_head hs (not_lt.mp h) ha
    have hb_ge : -(l.length : ℤ) ≤ p.2 := by
      by_contra h; exact hnb (beta_of_lt_neg_len l (not_le.mp h))
    exact ⟨⟨⟨by omega, ha_lt⟩, ⟨hb_ge, by omega⟩⟩, hlt, ha, hnb⟩

lemma cellProd_eq_hookPairs {l : List ℕ} (hl : IsPartList l) (β : ℚ) :
    cellProd β l =
      ∏ p ∈ hookPairs l, (1 - β / (((p.1 - p.2 : ℤ) : ℚ) ^ 2)) := by
  have hinj := betaSeq_strictAnti hl.1
  let cells : Finset (Σ _ : ℕ, ℕ) :=
    (Finset.range l.length).sigma (fun i => Finset.range (l.getD i 0))
  have hlhs : cellProd β l = ∏ p ∈ cells, (1 - β / ((hook l p.1 p.2 : ℚ) ^ 2)) := by
    dsimp only [cellProd, cells]
    rw [Finset.prod_sigma]
  rw [hlhs]
  refine Finset.prod_bij (fun (p : Σ _ : ℕ, ℕ) _ => (betaSeq l p.1, (p.2 : ℤ) - (colLen l p.2 : ℤ)))
    ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ hp
    simp only [cells, Finset.mem_sigma, Finset.mem_range] at hp
    rw [mem_hookPairs_iff hl.1]
    have hci : i < colLen l j := (colLen_spec hl.1 j i).mpr hp.2
    refine ⟨by dsimp only [betaSeq]; omega, ⟨i, rfl⟩, ?_⟩
    rintro ⟨m, hm⟩; dsimp only [betaSeq] at hm
    by_cases hmc : m < colLen l j
    · have := (colLen_spec hl.1 j m).mp hmc; omega
    · have := (colLen_spec hl.1 j m).not.mp hmc; omega
  · rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq
    have hi : i₁ = i₂ := hinj.injective (congrArg Prod.fst heq)
    have h2 : (j₁ : ℤ) - (colLen l j₁ : ℤ) = (j₂ : ℤ) - (colLen l j₂ : ℤ) := congrArg Prod.snd heq
    have hj : j₁ = j₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hcl := colLen_antitone l hlt.le; omega
      · have hcl := colLen_antitone l hgt.le; omega
    subst hi; subst hj; rfl
  · rintro ⟨a, b⟩ hab
    rw [mem_hookPairs_iff hl.1] at hab
    rcases hab with ⟨hlt, ⟨i, rfl⟩, hnb⟩
    have hb_ge : -(l.length : ℤ) ≤ b := by
      by_contra h; exact hnb (beta_of_lt_neg_len l (not_le.mp h))
    have hi_lt : i < l.length := by
      by_contra hge
      dsimp only [betaSeq] at hlt
      rw [List.getD_eq_default l 0 (by omega)] at hlt; omega
    let m : ℕ := ((Finset.range l.length).filter (fun r => b < betaSeq l r)).card
    have hm_gt : ∀ r : ℕ, r < m ↔ b < betaSeq l r := by
      intro r
      have hset : (Finset.range l.length).filter (fun s => b < betaSeq l s) = Finset.range m := by
        have hdown : ∀ s₁ s₂ : ℕ, s₁ ≤ s₂ → b < betaSeq l s₂ → b < betaSeq l s₁ :=
          fun s₁ s₂ hle hs => lt_of_lt_of_le hs (hinj.antitone hle)
        have hmem_lt : ∀ s ∈ (Finset.range l.length).filter (fun s => b < betaSeq l s), s < m := by
          intro s hs
          have hsub : Finset.range (s + 1) ⊆ (Finset.range l.length).filter (fun t => b < betaSeq l t) := by
            intro t ht
            have ht' : t ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
            simp only [Finset.mem_filter, Finset.mem_range] at hs ⊢
            exact ⟨by omega, hdown t s ht' hs.2⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_range] at hc; dsimp only [m]; omega
        refine Finset.eq_of_subset_of_card_le (fun s hs => Finset.mem_range.mpr (hmem_lt s hs)) ?_
        rw [Finset.card_range]
      have h1 : r ∈ (Finset.range l.length).filter (fun s => b < betaSeq l s) ↔ r < m := by
        rw [hset, Finset.mem_range]
      rw [← h1, Finset.mem_filter, Finset.mem_range]
      constructor
      · exact fun h => h.2
      · intro hrb; refine ⟨?_, hrb⟩
        by_contra hge
        dsimp only [betaSeq] at hrb; rw [List.getD_eq_default l 0 (by omega)] at hrb; omega
    have hnot_m : ¬ b < betaSeq l m := fun h => absurd ((hm_gt m).mpr h) (lt_irrefl m)
    have hne_m : b ≠ betaSeq l m := fun h => hnb ⟨m, h.symm⟩
    have hbm : betaSeq l m < b := lt_of_le_of_ne (not_lt.mp hnot_m) hne_m.symm
    have hbm_nn : 0 ≤ b + (m : ℤ) := by dsimp only [betaSeq] at hbm; omega
    let j0 : ℕ := (b + (m : ℤ)).toNat
    have hj0_eq : (j0 : ℤ) = b + (m : ℤ) := Int.toNat_of_nonneg hbm_nn
    have hcol_eq : colLen l j0 = m := by
      have hiff : ∀ r : ℕ, r < colLen l j0 ↔ r < m := by
        intro r; rw [colLen_spec hl.1 j0 r]
        constructor
        · intro hjr
          by_contra hrm
          have hmr : m ≤ r := not_lt.mp hrm
          have hle_m := getD_antitone hl.1 hmr
          dsimp only [betaSeq] at hbm; omega
        · intro hrm
          have h1 := (hm_gt (m - 1)).mp (by omega)
          have hle_r := getD_antitone hl.1 (by omega : r ≤ m - 1)
          dsimp only [betaSeq] at h1; omega
      by_contra hne
      rcases lt_or_gt_of_ne hne with h1 | h2
      · exact absurd ((hiff (colLen l j0)).mpr h1) (lt_irrefl _)
      · exact absurd ((hiff m).mp h2) (lt_irrefl _)
    have hj0_lt : j0 < l.getD i 0 := by
      have hi_lt_m : i < m := (hm_gt i).mpr hlt
      have h1 := (hm_gt (m - 1)).mp (by omega)
      have hle_i := getD_antitone hl.1 (by omega : i ≤ m - 1)
      dsimp only [betaSeq] at h1; omega
    refine ⟨⟨i, j0⟩, ?_, ?_⟩
    · simp only [cells, Finset.mem_sigma, Finset.mem_range]; exact ⟨hi_lt, hj0_lt⟩
    · exact Prod.ext rfl (by change (j0 : ℤ) - (colLen l j0 : ℤ) = b; rw [hcol_eq, hj0_eq]; ring)
  · rintro ⟨i, j⟩ hp
    simp only [cells, Finset.mem_sigma, Finset.mem_range] at hp
    have hci : i < colLen l j := (colLen_spec hl.1 j i).mpr hp.2
    have hcast : (hook l i j : ℤ) = betaSeq l i - ((j : ℤ) - (colLen l j : ℤ)) := by
      dsimp only [hook, betaSeq]; omega
    have hq : ((hook l i j : ℚ)) = ((betaSeq l i - ((j : ℤ) - (colLen l j : ℤ)) : ℤ) : ℚ) := by
      exact_mod_cast hcast
    dsimp only; rw [hq]

/-- Generic bounded beta-set predicate on `ℤ`. -/
def IsBetaBounded (B : ℤ → Prop) (M : ℕ) : Prop :=
  (∀ x : ℤ, x < -(M : ℤ) → B x) ∧ (∀ x : ℤ, (M : ℤ) ≤ x → ¬ B x)

def IsBetaSet (B : ℤ → Prop) : Prop := ∃ M : ℕ, IsBetaBounded B M

lemma isBetaBounded_mono {B : ℤ → Prop} {M N : ℕ} (h : IsBetaBounded B M) (hMN : M ≤ N) :
    IsBetaBounded B N :=
  ⟨fun x hx => h.1 x (by omega), fun x hx => h.2 x (by omega)⟩

/-- Charge of a beta-set with bound `M`. -/
def betaCharge (B : ℤ → Prop) (M : ℕ) : ℤ :=
  (((Finset.Ico (-(M : ℤ)) (M : ℤ)).filter B).card : ℤ) - (M : ℤ)

lemma betaCharge_eq_of_bound {B : ℤ → Prop} {M N : ℕ}
    (hM : IsBetaBounded B M) (hMN : M ≤ N) : betaCharge B N = betaCharge B M := by
  dsimp only [betaCharge]
  have hdisj : Disjoint
      ((Finset.Ico (-(N : ℤ)) (-(M : ℤ))).filter B)
      ((Finset.Ico (-(M : ℤ)) (M : ℤ)).filter B) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2; simp only [Finset.mem_filter, Finset.mem_Ico] at hx1 hx2; omega
  have heq : (Finset.Ico (-(N : ℤ)) (N : ℤ)).filter B =
      ((Finset.Ico (-(N : ℤ)) (-(M : ℤ))).filter B) ∪
      ((Finset.Ico (-(M : ℤ)) (M : ℤ)).filter B) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_union]
    constructor
    · rintro ⟨⟨h1, h2⟩, hB⟩
      by_cases hm : x < -(M : ℤ)
      · exact Or.inl ⟨⟨h1, hm⟩, hB⟩
      · have hlt : x < (M : ℤ) := by
          by_contra hc; exact hM.2 x (not_lt.mp hc) hB
        exact Or.inr ⟨⟨not_lt.mp hm, hlt⟩, hB⟩
    · rintro (⟨⟨h1, h2⟩, hB⟩ | ⟨⟨h1, h2⟩, hB⟩)
      · exact ⟨⟨h1, by omega⟩, hB⟩
      · exact ⟨⟨by omega, by omega⟩, hB⟩
  have hlo : (Finset.Ico (-(N : ℤ)) (-(M : ℤ))).filter B = Finset.Ico (-(N : ℤ)) (-(M : ℤ)) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_Ico, and_iff_left_iff_imp]
    intro hx; exact hM.1 x hx.2
  rw [heq, Finset.card_union_of_disjoint hdisj, hlo, Int.card_Ico]; omega

lemma betaCharge_uniq {B : ℤ → Prop} {M N : ℕ}
    (hM : IsBetaBounded B M) (hN : IsBetaBounded B N) : betaCharge B M = betaCharge B N := by
  have := betaCharge_eq_of_bound hM (le_max_left M N)
  have := betaCharge_eq_of_bound hN (le_max_right M N)
  omega

/-- Canonical charge of a bounded beta-set. -/
def chargeOf (B : ℤ → Prop) : ℤ :=
  if h : IsBetaSet B then betaCharge B (Classical.choose h) else 0

lemma chargeOf_eq {B : ℤ → Prop} {M : ℕ} (hM : IsBetaBounded B M) :
    chargeOf B = betaCharge B M := by
  have h : IsBetaSet B := ⟨M, hM⟩
  dsimp only [chargeOf]; rw [dif_pos h]
  exact betaCharge_uniq (Classical.choose_spec h) hM

/-- Weight of a beta-set relative to its charge `c = chargeOf B` (equals `|μ|` for the
corresponding partition `μ`). -/
def betaWtRel (B : ℤ → Prop) (M : ℕ) (c : ℤ) : ℤ :=
  (∑ x ∈ (Finset.Ico (-(M : ℤ)) (M : ℤ)).filter B, x) - ∑ x ∈ Finset.Ico (-(M : ℤ)) c, x

lemma betaWtRel_eq_of_bound {B : ℤ → Prop} {M N : ℕ} {c : ℤ}
    (hM : IsBetaBounded B M) (hMN : M ≤ N) (hc : -(M : ℤ) ≤ c) :
    betaWtRel B N c = betaWtRel B M c := by
  dsimp only [betaWtRel]
  have h1 : ∑ x ∈ (Finset.Ico (-(N : ℤ)) (N : ℤ)).filter B, x =
      (∑ x ∈ Finset.Ico (-(N : ℤ)) (-(M : ℤ)), x) +
      ∑ x ∈ (Finset.Ico (-(M : ℤ)) (M : ℤ)).filter B, x := by
    have hdisj : Disjoint (Finset.Ico (-(N : ℤ)) (-(M : ℤ)))
        ((Finset.Ico (-(M : ℤ)) (M : ℤ)).filter B) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_Ico, Finset.mem_filter] at hx1 hx2; omega
    have heq : (Finset.Ico (-(N : ℤ)) (N : ℤ)).filter B =
        Finset.Ico (-(N : ℤ)) (-(M : ℤ)) ∪ (Finset.Ico (-(M : ℤ)) (M : ℤ)).filter B := by
      ext x; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_union]
      constructor
      · rintro ⟨⟨ha, hb⟩, hB⟩
        by_cases hm : x < -(M : ℤ)
        · exact Or.inl ⟨ha, hm⟩
        · have hlt : x < (M : ℤ) := by by_contra hc'; exact hM.2 x (not_lt.mp hc') hB
          exact Or.inr ⟨⟨not_lt.mp hm, hlt⟩, hB⟩
      · rintro (⟨ha, hb⟩ | ⟨⟨ha, hb⟩, hB⟩)
        · exact ⟨⟨ha, by omega⟩, hM.1 x hb⟩
        · exact ⟨⟨by omega, by omega⟩, hB⟩
    rw [heq, Finset.sum_union hdisj]
  have h2 : ∑ x ∈ Finset.Ico (-(N : ℤ)) c, x =
      (∑ x ∈ Finset.Ico (-(N : ℤ)) (-(M : ℤ)), x) + ∑ x ∈ Finset.Ico (-(M : ℤ)) c, x := by
    have hdisj : Disjoint (Finset.Ico (-(N : ℤ)) (-(M : ℤ))) (Finset.Ico (-(M : ℤ)) c) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_Ico] at hx1 hx2; omega
    have heq : Finset.Ico (-(N : ℤ)) c =
        Finset.Ico (-(N : ℤ)) (-(M : ℤ)) ∪ Finset.Ico (-(M : ℤ)) c := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_union]; omega
    rw [heq, Finset.sum_union hdisj]
  rw [h1, h2]; ring

/-- Standard beta-set bound for a partition list `l`. -/
lemma isBetaBounded_beta {l : List ℕ} (hl : IsPartList l) :
    IsBetaBounded (beta l) (max l.length (l.getD 0 0)) :=
  ⟨fun x hx => beta_of_lt_neg_len l (by omega),
   fun x hx => not_beta_of_ge_head hl.1 (by omega)⟩

lemma beta_set_Ico_eq_image {l : List ℕ} (hl : IsPartList l) {M : ℕ}
    (hM1 : l.length ≤ M) (hM2 : l.getD 0 0 ≤ M) :
    (Finset.Ico (-(M : ℤ)) (M : ℤ)).filter (beta l) = (Finset.range M).image (betaSeq l) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨⟨h1, _⟩, i, rfl⟩
    refine ⟨i, ?_, rfl⟩
    by_contra hge
    dsimp only [betaSeq] at h1
    rw [List.getD_eq_default l 0 (by omega)] at h1; omega
  · rintro ⟨i, hi, rfl⟩
    have h0 := getD_antitone hl.1 (Nat.zero_le i)
    refine ⟨⟨?_, ?_⟩, i, rfl⟩ <;> (dsimp only [betaSeq]; omega)

lemma chargeOf_beta {l : List ℕ} (hl : IsPartList l) : chargeOf (beta l) = 0 := by
  let M := max l.length (l.getD 0 0)
  rw [chargeOf_eq (isBetaBounded_beta hl)]
  dsimp only [betaCharge]
  rw [beta_set_Ico_eq_image hl (le_max_left _ _) (le_max_right _ _),
      Finset.card_image_of_injective _ (betaSeq_strictAnti hl.1).injective,
      Finset.card_range]
  omega

lemma sum_Ico_neg_zero (M : ℕ) :
    ∑ x ∈ Finset.Ico (-(M : ℤ)) 0, x = ∑ i ∈ Finset.range M, (-(i : ℤ) - 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ← ih]
    have heq : Finset.Ico (-((M + 1 : ℕ) : ℤ)) 0 = insert (-(M : ℤ) - 1) (Finset.Ico (-(M : ℤ)) 0) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [heq, Finset.sum_insert (by simp)]
    ring

lemma betaWtRel_beta {l : List ℕ} (hl : IsPartList l) {M : ℕ}
    (hM1 : l.length ≤ M) (hM2 : l.getD 0 0 ≤ M) :
    betaWtRel (beta l) M 0 = (l.sum : ℤ) := by
  dsimp only [betaWtRel]
  rw [beta_set_Ico_eq_image hl hM1 hM2,
      Finset.sum_image (fun i _ j _ h => (betaSeq_strictAnti hl.1).injective h),
      sum_Ico_neg_zero M, ← Finset.sum_sub_distrib]
  have hterm : ∀ i ∈ Finset.range M, betaSeq l i - (-(i : ℤ) - 1) = (l.getD i 0 : ℤ) := by
    intro i _; dsimp only [betaSeq]; ring
  rw [Finset.sum_congr rfl hterm]
  have hsplit : ∑ i ∈ Finset.range M, (l.getD i 0 : ℤ) =
      ∑ i ∈ Finset.range l.length, (l.getD i 0 : ℤ) := by
    refine (Finset.sum_subset (Finset.range_mono hM1) ?_).symm
    intro i hi hni
    simp only [Finset.mem_range] at hi hni
    rw [List.getD_eq_default l 0 (by omega)]; simp
  rw [hsplit]
  exact_mod_cast sum_getD_eq_sum l

/-- Bijection: any zero-charge bounded beta-set equals `beta l` for a unique `IsPartList l`. -/
lemma exists_unique_partList_of_beta {B : ℤ → Prop} (hB : IsBetaSet B) (hc : chargeOf B = 0) :
    ∃! l : List ℕ, IsPartList l ∧ ∀ x : ℤ, beta l x ↔ B x := by
  obtain ⟨M, hM⟩ := hB
  have hcard : ((Finset.Ico (-(M : ℤ)) (M : ℤ)).filter B).card = M := by
    have := chargeOf_eq hM; rw [hc] at this; dsimp only [betaCharge] at this; omega
  let E : Finset ℤ := (Finset.Ico (-(M : ℤ)) (M : ℤ)).filter B
  let a : List ℤ := E.sort (fun x y => y ≤ x)
  have halen : a.length = M := by rw [Finset.length_sort]; exact hcard
  have ha_sorted : a.Pairwise (· ≥ ·) := Finset.pairwise_sort E _
  have ha_nodup : a.Nodup := Finset.sort_nodup E _
  have ha_strict : ∀ {i j : ℕ}, i < j → j < M → a.getD j 0 < a.getD i 0 := by
    intro i j hij hj
    rw [List.getD_eq_getElem a 0 (by omega), List.getD_eq_getElem a 0 (by omega)]
    have hge : a[i]'(by omega) ≥ a[j]'(by omega) := List.pairwise_iff_getElem.mp ha_sorted i j (by omega) (by omega) hij
    have hne : a[i]'(by omega) ≠ a[j]'(by omega) := by
      intro heq
      have hfin := (List.nodup_iff_injective_getElem.mp ha_nodup)
        (a₁ := ⟨i, by omega⟩) (a₂ := ⟨j, by omega⟩) heq
      have hij' : i = j := by simpa using congrArg Fin.val hfin
      omega
    omega
  have ha_mem : ∀ i : ℕ, i < M → a.getD i 0 ∈ E := by
    intro i hi
    have hia : i < a.length := by rw [halen]; exact hi
    rw [List.getD_eq_getElem a 0 hia]
    exact (Finset.mem_sort (fun x y => y ≤ x)).mp (List.getElem_mem hia)
  have ha_ge : ∀ i : ℕ, i < M → -(i : ℤ) - 1 ≤ a.getD i 0 := by
    intro i hi
    have hstep : ∀ k : ℕ, i + k < M → a.getD (i + k) 0 + (k : ℤ) ≤ a.getD i 0 := by
      intro k; induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hlt := ha_strict (by omega : i + k < i + (k + 1)) hk
        have hprev := ih (by omega); omega
    have hlast := hstep (M - 1 - i) (by omega)
    have hmem := ha_mem (M - 1) (by omega)
    have hlo : -(M : ℤ) ≤ a.getD (M - 1) 0 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hmem).1).1
    have : i + (M - 1 - i) = M - 1 := by omega
    rw [this] at hlast; omega
  let raw : List ℕ := (List.range M).map (fun i => (a.getD i 0 + (i : ℤ) + 1).toNat)
  let l : List ℕ := raw.filter (fun x => decide (0 < x))
  have hraw_len : raw.length = M := by simp [raw]
  have hraw_get : ∀ i : ℕ, i < M → (raw.getD i 0 : ℤ) = a.getD i 0 + (i : ℤ) + 1 := by
    intro i hi
    rw [List.getD_eq_getElem raw 0 (by omega)]
    simp only [raw, List.getElem_map, List.getElem_range]
    exact Int.toNat_of_nonneg (by have := ha_ge i hi; omega)
  have hraw_sorted : raw.Pairwise (· ≥ ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [hraw_len] at hi hj
    have h1 := hraw_get i hi; have h2 := hraw_get j hj
    have hstep : ∀ k : ℕ, i + k < M → a.getD (i + k) 0 + (k : ℤ) ≤ a.getD i 0 := by
      intro k; induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk; have := ha_strict (by omega : i + k < i + (k + 1)) hk; have := ih (by omega); omega
    have hs := hstep (j - i) (by omega)
    have : i + (j - i) = j := by omega
    rw [this] at hs
    rw [← List.getD_eq_getElem raw 0 (by omega), ← List.getD_eq_getElem raw 0 (by omega)]
    omega
  have hl_sorted : l.Pairwise (· ≥ ·) := hraw_sorted.filter _
  have hl_pos : ∀ x ∈ l, 0 < x := by
    intro x hx; have := (List.mem_filter.mp hx).2; simpa using this
  have hl_part : IsPartList l := ⟨hl_sorted, hl_pos⟩
  have hl_get_eq : ∀ i : ℕ, i < M → l.getD i 0 = raw.getD i 0 := by
    have hpref : ∀ L : List ℕ, L.Pairwise (· ≥ ·) →
        ∀ i : ℕ, (L.filter (fun x => decide (0 < x))).getD i 0 = L.getD i 0 := by
      intro L; induction L with
      | nil => intro _ i; simp
      | cons x t ih =>
        intro hp i
        rw [List.pairwise_cons] at hp
        rw [List.filter_cons]
        by_cases hx : 0 < x
        · rw [if_pos (decide_eq_true hx)]
          cases i with
          | zero => simp
          | succ i => simp only [List.getD_cons_succ]; exact ih hp.2 i
        · have hx0 : x = 0 := by omega
          rw [if_neg (by simpa using hx)]
          have ht0 : t.filter (fun y => decide (0 < y)) = [] := by
            rw [List.filter_eq_nil_iff]; intro y hy
            have := hp.1 y hy; simp; omega
          rw [ht0]
          cases i with
          | zero => simp [hx0]
          | succ i =>
            have hti : t.getD i 0 = 0 := by
              by_cases hi : i < t.length
              · rw [List.getD_eq_getElem t 0 hi]
                have := hp.1 _ (List.getElem_mem hi); omega
              · exact List.getD_eq_default t 0 (by omega)
            simp only [List.getD_cons_succ, List.getD_nil, hti]
    intro i _; exact hpref raw hraw_sorted i
  have hl_len_le : l.length ≤ M := by
    calc l.length ≤ raw.length := List.length_filter_le _ _
      _ = M := hraw_len
  have hiff : ∀ x : ℤ, beta l x ↔ B x := by
    intro x
    by_cases hlo : x < -(M : ℤ)
    · constructor
      · intro _; exact hM.1 x hlo
      · intro _; exact beta_of_lt_neg_len l (by linarith [show (l.length : ℤ) ≤ M by exact_mod_cast hl_len_le])
    · by_cases hhi : (M : ℤ) ≤ x
      · constructor
        · rintro ⟨i, rfl⟩
          have hlt : i < M := by
            by_contra hge
            dsimp only [betaSeq] at hhi
            rw [List.getD_eq_default l 0 (by omega)] at hhi; omega
          have heq : betaSeq l i = a.getD i 0 := by
            dsimp only [betaSeq]; rw [hl_get_eq i hlt]; have := hraw_get i hlt; omega
          rw [heq] at hhi
          have hmem := (Finset.mem_Ico.mp (Finset.mem_filter.mp (ha_mem i hlt)).1).2
          omega
        · intro hBx; exact absurd hBx (hM.2 x hhi)
      · have hmem_iff : B x ↔ x ∈ E := by
          simp only [E, Finset.mem_filter, Finset.mem_Ico]
          exact ⟨fun h => ⟨⟨by omega, by omega⟩, h⟩, fun h => h.2⟩
        rw [hmem_iff]
        constructor
        · rintro ⟨i, rfl⟩
          have hlt : i < M := by
            by_contra hge
            dsimp only [betaSeq] at hlo
            rw [List.getD_eq_default l 0 (by omega)] at hlo; omega
          have heq : betaSeq l i = a.getD i 0 := by
            dsimp only [betaSeq]; rw [hl_get_eq i hlt]; have := hraw_get i hlt; omega
          rw [heq]; exact ha_mem i hlt
        · intro hxE
          have hxa : x ∈ a := (Finset.mem_sort _).mpr hxE
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxa
          have hiM : i < M := by omega
          refine ⟨i, ?_⟩
          dsimp only [betaSeq]
          rw [hl_get_eq i hiM]
          have := hraw_get i hiM
          rw [List.getD_eq_getElem a 0 hi] at this
          omega
  refine ⟨l, ⟨hl_part, hiff⟩, ?_⟩
  rintro l' ⟨hl', hiff'⟩
  -- Uniqueness: two strictly decreasing sequences with the same image must agree!
  have hsame : ∀ x : ℤ, beta l' x ↔ beta l x := fun x => (hiff' x).trans (hiff x).symm
  have hseq_eq : ∀ i : ℕ, betaSeq l' i = betaSeq l i := by
    intro i; induction i using Nat.strong_induction_on with
    | h i ih =>
      have h1 : betaSeq l' i ∈ Set.range (betaSeq l) := (hsame _).mp ⟨i, rfl⟩
      have h2 : betaSeq l i ∈ Set.range (betaSeq l') := (hsame _).mpr ⟨i, rfl⟩
      obtain ⟨j, hj⟩ := h1
      obtain ⟨k, hk⟩ := h2
      have hji : i ≤ j := by
        by_contra hlt; push Not at hlt
        have := ih j hlt
        have hlt' := betaSeq_strictAnti hl'.1 hlt
        omega
      have hki : i ≤ k := by
        by_contra hlt; push Not at hlt
        have := ih k hlt
        have hlt' := betaSeq_strictAnti hl_part.1 hlt
        omega
      have hle1 : betaSeq l' i ≤ betaSeq l i := by
        rw [← hj]; exact (betaSeq_strictAnti hl_part.1).antitone hji
      have hle2 : betaSeq l i ≤ betaSeq l' i := by
        rw [← hk]; exact (betaSeq_strictAnti hl'.1).antitone hki
      exact le_antisymm hle1 hle2
  refine isPartList_ext hl' hl_part fun i => ?_
  have := hseq_eq i; dsimp only [betaSeq] at this; omega

/-- Shift of a beta-set by `c`: `k ↦ B (k + c)`. -/
def betaShift (c : ℤ) (B : ℤ → Prop) : ℤ → Prop := fun k => B (k + c)

lemma isBetaBounded_shift {B : ℤ → Prop} {M : ℕ} {c : ℤ}
    (hM : IsBetaBounded B M) : IsBetaBounded (betaShift c B) (M + c.natAbs) :=
  ⟨fun x hx => hM.1 (x + c) (by omega), fun x hx => hM.2 (x + c) (by omega)⟩

lemma chargeOf_shift {B : ℤ → Prop} {M : ℕ} (hM : IsBetaBounded B M) (c : ℤ) :
    chargeOf (betaShift c B) = chargeOf B - c := by
  let N := M + c.natAbs
  rw [chargeOf_eq (isBetaBounded_shift hM), chargeOf_eq (isBetaBounded_mono hM (Nat.le_add_right M c.natAbs))]
  dsimp only [betaCharge]
  have hcard : ((Finset.Ico (-(N : ℤ)) (N : ℤ)).filter (betaShift c B)).card =
      ((Finset.Ico (-(N : ℤ) + c) ((N : ℤ) + c)).filter B).card := by
    refine Finset.card_bij (fun x _ => x + c) ?_ ?_ ?_
    · intro x hx; simp only [Finset.mem_filter, Finset.mem_Ico, betaShift] at hx ⊢
      exact ⟨⟨by omega, by omega⟩, hx.2⟩
    · intro a _ b _ h; omega
    · intro y hy; simp only [Finset.mem_filter, Finset.mem_Ico] at hy
      exact ⟨y - c, by simp only [Finset.mem_filter, Finset.mem_Ico, betaShift]; exact ⟨⟨by omega, by omega⟩, by simpa using hy.2⟩, by omega⟩
  rw [hcard]
  have hcomp : ((Finset.Ico (-(N : ℤ) + c) ((N : ℤ) + c)).filter B).card + c =
      ((Finset.Ico (-(N : ℤ)) (N : ℤ)).filter B).card := by
    by_cases hc : 0 ≤ c
    · have h1 : (Finset.Ico (-(N : ℤ)) (N : ℤ)).filter B =
          Finset.Ico (-(N : ℤ)) (-(N : ℤ) + c) ∪ (Finset.Ico (-(N : ℤ) + c) (N : ℤ)).filter B := by
        ext x; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_union]
        constructor
        · rintro ⟨⟨ha, hb⟩, hB⟩
          by_cases hm : x < -(N : ℤ) + c
          · exact Or.inl ⟨ha, hm⟩
          · exact Or.inr ⟨⟨not_lt.mp hm, hb⟩, hB⟩
        · rintro (⟨ha, hb⟩ | ⟨⟨ha, hb⟩, hB⟩)
          · exact ⟨⟨ha, by omega⟩, hM.1 x (by omega)⟩
          · exact ⟨⟨by omega, hb⟩, hB⟩
      have h2 : (Finset.Ico (-(N : ℤ) + c) ((N : ℤ) + c)).filter B =
          (Finset.Ico (-(N : ℤ) + c) (N : ℤ)).filter B := by
        ext x; simp only [Finset.mem_filter, Finset.mem_Ico]
        constructor
        · rintro ⟨⟨ha, _⟩, hB⟩
          exact ⟨⟨ha, by by_contra hge; exact hM.2 x (by omega) hB⟩, hB⟩
        · rintro ⟨⟨ha, hb⟩, hB⟩; exact ⟨⟨ha, by omega⟩, hB⟩
      have hdisj : Disjoint (Finset.Ico (-(N : ℤ)) (-(N : ℤ) + c))
          ((Finset.Ico (-(N : ℤ) + c) (N : ℤ)).filter B) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_Ico, Finset.mem_filter] at hx1 hx2; omega
      rw [h1, h2, Finset.card_union_of_disjoint hdisj, Int.card_Ico]; omega
    · push Not at hc
      have h1 : (Finset.Ico (-(N : ℤ) + c) ((N : ℤ) + c)).filter B =
          Finset.Ico (-(N : ℤ) + c) (-(N : ℤ)) ∪ (Finset.Ico (-(N : ℤ)) ((N : ℤ) + c)).filter B := by
        ext x; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_union]
        constructor
        · rintro ⟨⟨ha, hb⟩, hB⟩
          by_cases hm : x < -(N : ℤ)
          · exact Or.inl ⟨ha, hm⟩
          · exact Or.inr ⟨⟨not_lt.mp hm, hb⟩, hB⟩
        · rintro (⟨ha, hb⟩ | ⟨⟨ha, hb⟩, hB⟩)
          · exact ⟨⟨ha, by omega⟩, hM.1 x (by omega)⟩
          · exact ⟨⟨by omega, hb⟩, hB⟩
      have h2 : (Finset.Ico (-(N : ℤ)) (N : ℤ)).filter B =
          (Finset.Ico (-(N : ℤ)) ((N : ℤ) + c)).filter B := by
        ext x; simp only [Finset.mem_filter, Finset.mem_Ico]
        constructor
        · rintro ⟨⟨ha, _⟩, hB⟩
          exact ⟨⟨ha, by by_contra hge; exact hM.2 x (by omega) hB⟩, hB⟩
        · rintro ⟨⟨ha, hb⟩, hB⟩; exact ⟨⟨ha, by omega⟩, hB⟩
      have hdisj : Disjoint (Finset.Ico (-(N : ℤ) + c) (-(N : ℤ)))
          ((Finset.Ico (-(N : ℤ)) ((N : ℤ) + c)).filter B) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_Ico, Finset.mem_filter] at hx1 hx2; omega
      rw [h1, h2, Finset.card_union_of_disjoint hdisj, Int.card_Ico]; omega
  rw [show M + c.natAbs = N from rfl] at *
  omega

lemma sum_Ico_filter_split {B : ℤ → Prop} {M : ℕ} (hM : IsBetaBounded B M)
    {a b : ℤ} (ha : a ≤ -(M : ℤ)) (hb : (M : ℤ) ≤ b) :
    ∑ x ∈ (Finset.Ico a b).filter B, x =
      (∑ x ∈ Finset.Ico a (-(M : ℤ)), x) + ∑ x ∈ (Finset.Ico (-(M : ℤ)) (M : ℤ)).filter B, x := by
  have hdisj : Disjoint (Finset.Ico a (-(M : ℤ))) ((Finset.Ico (-(M : ℤ)) (M : ℤ)).filter B) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [Finset.mem_Ico, Finset.mem_filter] at h1 h2; omega
  have heq : (Finset.Ico a b).filter B =
      Finset.Ico a (-(M : ℤ)) ∪ (Finset.Ico (-(M : ℤ)) (M : ℤ)).filter B := by
    ext x; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_union]
    constructor
    · rintro ⟨⟨h1, _⟩, hB⟩
      by_cases hm : x < -(M : ℤ)
      · exact Or.inl ⟨h1, hm⟩
      · have hlt : x < (M : ℤ) := by by_contra hc; exact hM.2 x (not_lt.mp hc) hB
        exact Or.inr ⟨⟨not_lt.mp hm, hlt⟩, hB⟩
    · rintro (⟨h1, h2⟩ | ⟨⟨h1, h2⟩, hB⟩)
      · exact ⟨⟨h1, by omega⟩, hM.1 x h2⟩
      · exact ⟨⟨by omega, by omega⟩, hB⟩
  rw [heq, Finset.sum_union hdisj]

lemma card_Ico_filter_split {B : ℤ → Prop} {M : ℕ} (hM : IsBetaBounded B M)
    {a b : ℤ} (ha : a ≤ -(M : ℤ)) (hb : (M : ℤ) ≤ b) :
    (((Finset.Ico a b).filter B).card : ℤ) = (-(M : ℤ) - a) + (chargeOf B + (M : ℤ)) := by
  have hdisj : Disjoint (Finset.Ico a (-(M : ℤ))) ((Finset.Ico (-(M : ℤ)) (M : ℤ)).filter B) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [Finset.mem_Ico, Finset.mem_filter] at h1 h2; omega
  have heq : (Finset.Ico a b).filter B =
      Finset.Ico a (-(M : ℤ)) ∪ (Finset.Ico (-(M : ℤ)) (M : ℤ)).filter B := by
    ext x; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_union]
    constructor
    · rintro ⟨⟨h1, _⟩, hB⟩
      by_cases hm : x < -(M : ℤ)
      · exact Or.inl ⟨h1, hm⟩
      · have hlt : x < (M : ℤ) := by by_contra hc; exact hM.2 x (not_lt.mp hc) hB
        exact Or.inr ⟨⟨not_lt.mp hm, hlt⟩, hB⟩
    · rintro (⟨h1, h2⟩ | ⟨⟨h1, h2⟩, hB⟩)
      · exact ⟨⟨h1, by omega⟩, hM.1 x h2⟩
      · exact ⟨⟨by omega, by omega⟩, hB⟩
  rw [heq, Finset.card_union_of_disjoint hdisj, Int.card_Ico, chargeOf_eq hM]
  dsimp only [betaCharge]; omega

lemma sum_Ico_split {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) :
    ∑ x ∈ Finset.Ico a c, x = (∑ x ∈ Finset.Ico a b, x) + ∑ x ∈ Finset.Ico b c, x := by
  have hdisj : Disjoint (Finset.Ico a b) (Finset.Ico b c) := by
    rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Ico] at h1 h2; omega
  have heq : Finset.Ico a c = Finset.Ico a b ∪ Finset.Ico b c := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  rw [heq, Finset.sum_union hdisj]

lemma betaWtRel_shift {B : ℤ → Prop} {M : ℕ} (hM : IsBetaBounded B M)
    (hc_le : (chargeOf B).natAbs ≤ M) :
    betaWtRel (betaShift (chargeOf B) B) (2 * M) 0 = betaWtRel B (2 * M) (chargeOf B) := by
  set c : ℤ := chargeOf B with hc_def
  have h1 : (Finset.Ico (-(2 * M : ℤ)) (2 * M : ℤ)).filter (betaShift c B) =
      ((Finset.Ico (-(2 * M : ℤ) + c) ((2 * M : ℤ) + c)).filter B).image (fun y => y - c) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, betaShift]
    constructor
    · rintro ⟨⟨ha, hb⟩, hB⟩; exact ⟨x + c, ⟨⟨by omega, by omega⟩, hB⟩, by omega⟩
    · rintro ⟨y, ⟨⟨ha, hb⟩, hB⟩, rfl⟩; exact ⟨⟨by omega, by omega⟩, by simpa using hB⟩
  have hcard : (((Finset.Ico (-(2 * M : ℤ) + c) ((2 * M : ℤ) + c)).filter B).card : ℤ) = 2 * M := by
    rw [card_Ico_filter_split hM (by omega) (by omega), ← hc_def]; omega
  have hsum_eq : ∑ x ∈ (Finset.Ico (-(2 * M : ℤ)) (2 * M : ℤ)).filter (betaShift c B), x =
      (∑ y ∈ (Finset.Ico (-(2 * M : ℤ) + c) ((2 * M : ℤ) + c)).filter B, y) - c * (2 * M : ℤ) := by
    rw [h1, Finset.sum_image (fun a _ b _ h => by omega), Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, hcard]; ring
  have hshift_zero : ∑ x ∈ Finset.Ico (-(2 * M : ℤ)) 0, x =
      (∑ y ∈ Finset.Ico (-(2 * M : ℤ) + c) c, y) - c * (2 * M : ℤ) := by
    have heq : Finset.Ico (-(2 * M : ℤ)) 0 = (Finset.Ico (-(2 * M : ℤ) + c) c).image (fun y => y - c) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_image]
      constructor
      · intro hx; exact ⟨x + c, ⟨by omega, by omega⟩, by omega⟩
      · rintro ⟨y, hy, rfl⟩; omega
    rw [heq, Finset.sum_image (fun a _ b _ h => by omega), Finset.sum_sub_distrib,
        Finset.sum_const, Int.card_Ico, nsmul_eq_mul]
    have : ((c - (-(2 * M : ℤ) + c)).toNat : ℤ) = 2 * M := by omega
    rw [this]; ring
  dsimp only [betaWtRel]
  simp only [Nat.cast_mul, Nat.cast_ofNat]
  rw [hsum_eq, hshift_zero]
  have hs1 := sum_Ico_filter_split hM (a := -(2 * M : ℤ) + c) (b := (2 * M : ℤ) + c) (by omega) (by omega)
  have hs2 := sum_Ico_filter_split hM (a := -(2 * M : ℤ)) (b := (2 * M : ℤ)) (by omega) (by omega)
  have ht1 := sum_Ico_split (a := -(2 * M : ℤ) + c) (b := -(M : ℤ)) (c := c) (by omega) (by omega)
  have ht2 := sum_Ico_split (a := -(2 * M : ℤ)) (b := -(M : ℤ)) (c := c) (by omega) (by omega)
  rw [hs1, hs2, ht1, ht2]; ring

/-- Quadratic weight of a `t`-core vector `c : Fin t → ℤ` with `∑ c = 0`. -/
def coreQuadWt {t : ℕ} (c : Fin t → ℤ) : ℤ :=
  ((t : ℤ) * (∑ r : Fin t, (c r) ^ 2) + 2 * ∑ r : Fin t, (r.val : ℤ) * c r) / 2

lemma two_dvd_coreQuadWt {t : ℕ} (c : Fin t → ℤ) (hsum : ∑ r : Fin t, c r = 0) :
    (2 : ℤ) ∣ (t : ℤ) * (∑ r : Fin t, (c r) ^ 2) := by
  have hpar : ∀ x : ℤ, x ^ 2 % 2 = x % 2 := fun x => by
    have : x = 2 * (x / 2) + x % 2 := (Int.mul_ediv_add_emod x 2).symm
    have h01 : x % 2 = 0 ∨ x % 2 = 1 := by omega
    rcases h01 with h | h <;> rw [this, h] <;> ring_nf <;> omega
  have hmod : (∑ r : Fin t, (c r) ^ 2) % 2 = (∑ r : Fin t, c r) % 2 := by
    have : ∀ (s : Finset (Fin t)), (∑ r ∈ s, (c r) ^ 2) % 2 = (∑ r ∈ s, c r) % 2 := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        have := hpar (c a); omega
    exact this Finset.univ
  rw [hsum] at hmod
  exact dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero (by simpa using hmod)) _

lemma coreQuadWt_eq_sum {t : ℕ} (c : Fin t → ℤ) (hsum : ∑ r : Fin t, c r = 0) :
    coreQuadWt c = ∑ r : Fin t, ((t : ℤ) * (c r * (c r - 1)) / 2 + (r.val : ℤ) * c r) := by
  have h2even : ∀ x : ℤ, (2 : ℤ) ∣ x * (x - 1) := fun x => by
    have : x % 2 = 0 ∨ x % 2 = 1 := by omega
    rcases this with h | h <;> exact Int.dvd_of_emod_eq_zero (by
      have hd : x = 2 * (x / 2) + x % 2 := (Int.mul_ediv_add_emod x 2).symm
      rw [hd, h]; ring_nf; omega)
  have hmul2 : 2 * ∑ r : Fin t, ((t : ℤ) * (c r * (c r - 1)) / 2 + (r.val : ℤ) * c r) =
      (t : ℤ) * (∑ r : Fin t, (c r) ^ 2) + 2 * ∑ r : Fin t, (r.val : ℤ) * c r := by
    rw [Finset.mul_sum]
    have hterm : ∀ r : Fin t, 2 * ((t : ℤ) * (c r * (c r - 1)) / 2 + (r.val : ℤ) * c r) =
        (t : ℤ) * (c r) ^ 2 - (t : ℤ) * c r + 2 * ((r.val : ℤ) * c r) := by
      intro r
      have hd := Int.mul_ediv_cancel' (dvd_mul_of_dvd_right (h2even (c r)) (t : ℤ))
      linarith
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
    ring
  dsimp only [coreQuadWt]
  have hdvd : (2 : ℤ) ∣ (t : ℤ) * (∑ r : Fin t, (c r) ^ 2) + 2 * ∑ r : Fin t, (r.val : ℤ) * c r :=
    dvd_add (two_dvd_coreQuadWt c hsum) (dvd_mul_right 2 _)
  omega

/-- The `t`-core beta-set associated to `c : Fin t → ℤ`. -/
def coreBeta {t : ℕ} (ht : 0 < t) (c : Fin t → ℤ) (x : ℤ) : Prop :=
  x / (t : ℤ) < c ⟨(x % (t : ℤ)).toNat, by
    have ht' : (0 : ℤ) < t := by omega
    have h1 := Int.emod_nonneg x ht'.ne'
    have h2 := Int.emod_lt_of_pos x ht'
    omega⟩

lemma coreBeta_iff {t : ℕ} (ht : 0 < t) (c : Fin t → ℤ) (k : ℤ) (r : Fin t) :
    coreBeta ht c ((t : ℤ) * k + (r.val : ℤ)) ↔ k < c r := by
  dsimp only [coreBeta]
  have hdiv : ((t : ℤ) * k + (r.val : ℤ)) / (t : ℤ) = k := by
    rw [Int.mul_add_ediv_left _ _ (by omega : (t : ℤ) ≠ 0),
        Int.ediv_eq_zero_of_lt (by omega) (by omega), add_zero]
  have hmod : ((t : ℤ) * k + (r.val : ℤ)) % (t : ℤ) = (r.val : ℤ) := by
    rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  have hfin : (⟨(((t : ℤ) * k + (r.val : ℤ)) % (t : ℤ)).toNat, by
      have h1 := Int.emod_nonneg ((t : ℤ) * k + (r.val : ℤ)) (by omega : (t : ℤ) ≠ 0)
      have h2 := Int.emod_lt_of_pos ((t : ℤ) * k + (r.val : ℤ)) (by omega : (0 : ℤ) < t)
      omega⟩ : Fin t) = r := by
    ext; simp [hmod]
  rw [hdiv, hfin]

end PartitionsAndBeta

section TCoreAndQuotient

/-- A beta-set `B` is a `t`-core if it is closed under subtracting `t`. -/
def IsTCore (t : ℕ) (B : ℤ → Prop) : Prop := ∀ a : ℤ, B a → B (a - (t : ℤ))

/-- Helper: `x / t` and `x % t` reconstruct `x` as `t * q + r` with `r : Fin t`. -/
def intDivMod {t : ℕ} (ht : 0 < t) (x : ℤ) : ℤ × Fin t :=
  (x / (t : ℤ), ⟨(x % (t : ℤ)).toNat, by
    have ht' : (0 : ℤ) < t := by omega
    have h1 := Int.emod_nonneg x ht'.ne'
    have h2 := Int.emod_lt_of_pos x ht'
    omega⟩)

lemma intDivMod_spec {t : ℕ} (ht : 0 < t) (x : ℤ) :
    (t : ℤ) * (intDivMod ht x).1 + ((intDivMod ht x).2.val : ℤ) = x := by
  dsimp only [intDivMod]
  have ht' : (0 : ℤ) < t := by omega
  have h1 := Int.emod_nonneg x ht'.ne'
  rw [Int.toNat_of_nonneg h1]
  exact Int.mul_ediv_add_emod x (t : ℤ)

lemma intDivMod_apply {t : ℕ} (ht : 0 < t) (k : ℤ) (r : Fin t) :
    intDivMod ht ((t : ℤ) * k + (r.val : ℤ)) = (k, r) := by
  dsimp only [intDivMod]
  have hdiv : ((t : ℤ) * k + (r.val : ℤ)) / (t : ℤ) = k := by
    rw [Int.mul_add_ediv_left _ _ (by omega : (t : ℤ) ≠ 0),
        Int.ediv_eq_zero_of_lt (by omega) (by omega), add_zero]
  have hmod : ((t : ℤ) * k + (r.val : ℤ)) % (t : ℤ) = (r.val : ℤ) := by
    rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  exact Prod.ext hdiv (by ext; simp [hmod])

/-- The `r`-th runner (residue class mod `t`) of a beta-set `B`. -/
def runner {t : ℕ} (B : ℤ → Prop) (r : Fin t) : ℤ → Prop :=
  fun k => B ((t : ℤ) * k + (r.val : ℤ))

lemma intDivMod_Ico_iff {t : ℕ} (ht : 0 < t) (K : ℕ) (x : ℤ) :
    (-((t * K : ℕ) : ℤ) ≤ x ∧ x < ((t * K : ℕ) : ℤ)) ↔
    (-(K : ℤ) ≤ (intDivMod ht x).1 ∧ (intDivMod ht x).1 < (K : ℤ)) := by
  have hs := intDivMod_spec ht x
  have hrlt : ((intDivMod ht x).2.val : ℤ) < (t : ℤ) := by exact_mod_cast (intDivMod ht x).2.isLt
  have hrnn : (0 : ℤ) ≤ ((intDivMod ht x).2.val : ℤ) := Nat.cast_nonneg _
  have hcast : ((t * K : ℕ) : ℤ) = (t : ℤ) * (K : ℤ) := by push_cast; rfl
  rw [hcast]
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> nlinarith
  · rintro ⟨h1, h2⟩; constructor <;> nlinarith

lemma isBetaBounded_runner {t : ℕ} (ht : 0 < t) {B : ℤ → Prop} {M : ℕ}
    (hM : IsBetaBounded B (t * M)) (r : Fin t) :
    IsBetaBounded (runner B r) (M + 1) := by
  have hrlt : (r.val : ℤ) < (t : ℤ) := by exact_mod_cast r.isLt
  have hrnn : (0 : ℤ) ≤ (r.val : ℤ) := Nat.cast_nonneg _
  have hcast : ((t * M : ℕ) : ℤ) = (t : ℤ) * (M : ℤ) := by push_cast; rfl
  refine ⟨fun k hk => hM.1 _ ?_, fun k hk => hM.2 _ ?_⟩
  · push_cast at hk; rw [hcast]; nlinarith
  · push_cast at hk; rw [hcast]; nlinarith

/-- Sum of runner charges equals the charge of `B`. -/
lemma sum_chargeOf_runner {t : ℕ} (ht : 0 < t) {B : ℤ → Prop} {M : ℕ}
    (hM : IsBetaBounded B (t * M)) :
    ∑ r : Fin t, chargeOf (runner B r) = chargeOf B := by
  have hM1 : IsBetaBounded B (t * (M + 1)) :=
    isBetaBounded_mono hM (Nat.mul_le_mul_left t (Nat.le_succ M))
  have hr : ∀ r : Fin t, IsBetaBounded (runner B r) (M + 1) :=
    fun r => isBetaBounded_runner ht hM r
  have hch_r : ∀ r : Fin t, chargeOf (runner B r) = betaCharge (runner B r) (M + 1) :=
    fun r => chargeOf_eq (hr r)
  simp_rw [hch_r]
  rw [chargeOf_eq hM1]
  dsimp only [betaCharge]
  have hbij : ((Finset.Ico (-((t * (M + 1) : ℕ) : ℤ)) ((t * (M + 1) : ℕ) : ℤ)).filter B).card =
      ∑ r : Fin t, ((Finset.Ico (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ)).filter (runner B r)).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun x _ => ⟨(intDivMod ht x).2, (intDivMod ht x).1⟩) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_Ico] at hx
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_Ico, runner]
      refine ⟨(intDivMod_Ico_iff ht (M + 1) x).mp hx.1, ?_⟩
      rw [intDivMod_spec ht x]; exact hx.2
    · intro x₁ _ x₂ _ heq
      have h1 : (intDivMod ht x₁).2 = (intDivMod ht x₂).2 := congrArg Sigma.fst heq
      have h2 : (intDivMod ht x₁).1 = (intDivMod ht x₂).1 := by
        simpa using congrArg Sigma.snd heq
      have hs1 := intDivMod_spec ht x₁
      have hs2 := intDivMod_spec ht x₂
      rw [h1, h2] at hs1; linarith
    · rintro ⟨r, k⟩ hrk
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_Ico, runner] at hrk
      refine ⟨(t : ℤ) * k + (r.val : ℤ), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_Ico]
        refine ⟨(intDivMod_Ico_iff ht (M + 1) _).mpr ?_, hrk.2⟩
        rw [intDivMod_apply ht k r]; exact hrk.1
      · have hdm := intDivMod_apply ht k r
        exact Sigma.ext (congrArg Prod.snd hdm) (by simp [hdm])
  rw [hbij]
  push_cast
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Weight decomposition: for zero-charge `B`, `wt(B) = coreQuadWt c + t * ∑_r wt(shifted runner r)`. -/
lemma weight_decomp {t : ℕ} (ht : 0 < t) {B : ℤ → Prop} {M : ℕ}
    (hM : IsBetaBounded B (t * M)) (hch : chargeOf B = 0)
    (hc_le : ∀ r : Fin t, (chargeOf (runner B r)).natAbs ≤ M + 1) :
    let c : Fin t → ℤ := fun r => chargeOf (runner B r)
    betaWtRel B (t * (2 * (M + 1))) 0 =
      coreQuadWt c + (t : ℤ) * ∑ r : Fin t, betaWtRel (betaShift (c r) (runner B r)) (2 * (M + 1)) 0 := by
  intro c
  set K : ℕ := 2 * (M + 1) with hK_def
  have hc_sum : ∑ r : Fin t, c r = 0 := by
    dsimp only [c]; rw [sum_chargeOf_runner ht hM, hch]
  have hrM : ∀ r : Fin t, IsBetaBounded (runner B r) (M + 1) := fun r => isBetaBounded_runner ht hM r
  have hrK : ∀ r : Fin t, IsBetaBounded (runner B r) K :=
    fun r => isBetaBounded_mono (hrM r) (by omega)
  have hshift_eq : ∀ r : Fin t,
      betaWtRel (betaShift (c r) (runner B r)) K 0 = betaWtRel (runner B r) K (c r) :=
    fun r => betaWtRel_shift (hrM r) (hc_le r)
  simp_rw [hshift_eq]
  rw [coreQuadWt_eq_sum c hc_sum]
  have hsumB : ∑ x ∈ (Finset.Ico (-((t * K : ℕ) : ℤ)) ((t * K : ℕ) : ℤ)).filter B, x =
      ∑ r : Fin t, ((t : ℤ) * (∑ k ∈ (Finset.Ico (-(K : ℤ)) (K : ℤ)).filter (runner B r), k) +
        (r.val : ℤ) * ((K : ℤ) + c r)) := by
    have hbij : ∑ x ∈ (Finset.Ico (-((t * K : ℕ) : ℤ)) ((t * K : ℕ) : ℤ)).filter B, x =
        ∑ p ∈ (Finset.univ.sigma fun r : Fin t =>
          (Finset.Ico (-(K : ℤ)) (K : ℤ)).filter (runner B r)),
          ((t : ℤ) * p.2 + (p.1.val : ℤ)) := by
      refine Finset.sum_bij (fun x _ => ⟨(intDivMod ht x).2, (intDivMod ht x).1⟩) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_Ico] at hx
        simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_Ico, runner]
        refine ⟨(intDivMod_Ico_iff ht K x).mp hx.1, ?_⟩
        rw [intDivMod_spec ht x]; exact hx.2
      · intro x₁ _ x₂ _ heq
        have h1 : (intDivMod ht x₁).2 = (intDivMod ht x₂).2 := congrArg Sigma.fst heq
        have h2 : (intDivMod ht x₁).1 = (intDivMod ht x₂).1 := by simpa using congrArg Sigma.snd heq
        have hs1 := intDivMod_spec ht x₁; have hs2 := intDivMod_spec ht x₂
        rw [h1, h2] at hs1; linarith
      · rintro ⟨r, k⟩ hrk
        simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_Ico, runner] at hrk
        refine ⟨(t : ℤ) * k + (r.val : ℤ), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_Ico]
          refine ⟨(intDivMod_Ico_iff ht K _).mpr ?_, hrk.2⟩
          rw [intDivMod_apply ht k r]; exact hrk.1
        · have hdm := intDivMod_apply ht k r
          exact Sigma.ext (congrArg Prod.snd hdm) (by simp [hdm])
      · intro x _; exact (intDivMod_spec ht x).symm
    rw [hbij, Finset.sum_sigma]
    apply Finset.sum_congr rfl; intro r _
    dsimp only
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hcr : (((Finset.Ico (-(K : ℤ)) (K : ℤ)).filter (runner B r)).card : ℤ) = (K : ℤ) + c r := by
      have := chargeOf_eq (hrK r); dsimp only [betaCharge] at this; dsimp only [c]; omega
    rw [hcr, mul_comm _ (r.val : ℤ)]
  have hsum0 : ∑ x ∈ Finset.Ico (-((t * K : ℕ) : ℤ)) 0, x =
      ∑ r : Fin t, ((t : ℤ) * (∑ k ∈ Finset.Ico (-(K : ℤ)) 0, k) + (r.val : ℤ) * (K : ℤ)) := by
    have hbij : ∑ x ∈ Finset.Ico (-((t * K : ℕ) : ℤ)) 0, x =
        ∑ p ∈ (Finset.univ.sigma fun _ : Fin t => Finset.Ico (-(K : ℤ)) 0),
          ((t : ℤ) * p.2 + (p.1.val : ℤ)) := by
      refine Finset.sum_bij (fun x _ => ⟨(intDivMod ht x).2, (intDivMod ht x).1⟩) ?_ ?_ ?_ ?_
      · intro x hx; simp only [Finset.mem_Ico] at hx
        simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_Ico]
        have hs := intDivMod_spec ht x
        have hrlt : ((intDivMod ht x).2.val : ℤ) < (t : ℤ) := by exact_mod_cast (intDivMod ht x).2.isLt
        have hrnn : (0 : ℤ) ≤ ((intDivMod ht x).2.val : ℤ) := Nat.cast_nonneg _
        have hcast : ((t * K : ℕ) : ℤ) = (t : ℤ) * (K : ℤ) := by push_cast; rfl
        rw [hcast] at hx
        constructor <;> nlinarith
      · intro x₁ _ x₂ _ heq
        have h1 : (intDivMod ht x₁).2 = (intDivMod ht x₂).2 := congrArg Sigma.fst heq
        have h2 : (intDivMod ht x₁).1 = (intDivMod ht x₂).1 := by simpa using congrArg Sigma.snd heq
        have hs1 := intDivMod_spec ht x₁; have hs2 := intDivMod_spec ht x₂
        rw [h1, h2] at hs1; linarith
      · rintro ⟨r, k⟩ hrk
        simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_Ico] at hrk
        refine ⟨(t : ℤ) * k + (r.val : ℤ), ?_, ?_⟩
        · simp only [Finset.mem_Ico]
          have hrlt : (r.val : ℤ) < (t : ℤ) := by exact_mod_cast r.isLt
          have hrnn : (0 : ℤ) ≤ (r.val : ℤ) := Nat.cast_nonneg _
          have hcast : ((t * K : ℕ) : ℤ) = (t : ℤ) * (K : ℤ) := by push_cast; rfl
          rw [hcast]
          constructor <;> nlinarith
        · have hdm := intDivMod_apply ht k r
          exact Sigma.ext (congrArg Prod.snd hdm) (by simp [hdm])
      · intro x _; exact (intDivMod_spec ht x).symm
    rw [hbij, Finset.sum_sigma]
    apply Finset.sum_congr rfl; intro r _
    dsimp only
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Int.card_Ico, nsmul_eq_mul]
    have : ((0 - -(K : ℤ)).toNat : ℤ) = K := by omega
    rw [this, mul_comm _ (r.val : ℤ)]
  -- Also compute ∑_{k ∈ Ico 0 (c r)} k (with sign if c r < 0) = c r * (c r - 1) / 2
  have htri : ∀ d : ℤ, -(K : ℤ) ≤ d →
      ∑ k ∈ Finset.Ico (-(K : ℤ)) d, k - ∑ k ∈ Finset.Ico (-(K : ℤ)) 0, k =
      d * (d - 1) / 2 := by
    intro d hK_ge
    have hstep : ∀ n : ℕ, 2 * ∑ k ∈ Finset.Ico (0 : ℤ) (n : ℤ), k = (n : ℤ) * ((n : ℤ) - 1) := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        have heq : Finset.Ico (0 : ℤ) ((n + 1 : ℕ) : ℤ) = insert (n : ℤ) (Finset.Ico (0 : ℤ) (n : ℤ)) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [heq, Finset.sum_insert (by simp)]; push_cast; linarith
    have hneg : ∀ n : ℕ, 2 * ∑ k ∈ Finset.Ico (-(n : ℤ)) (0 : ℤ), k = -(n : ℤ) * ((n : ℤ) + 1) := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        have heq : Finset.Ico (-((n + 1 : ℕ) : ℤ)) (0 : ℤ) = insert (-(n : ℤ) - 1) (Finset.Ico (-(n : ℤ)) (0 : ℤ)) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [heq, Finset.sum_insert (by simp)]; push_cast; linarith
    by_cases hd : 0 ≤ d
    · have hs := sum_Ico_split (a := -(K : ℤ)) (b := 0) (c := d) (by omega) hd
      have h2 := hstep d.toNat
      rw [Int.toNat_of_nonneg hd] at h2
      omega
    · push Not at hd
      have hs := sum_Ico_split (a := -(K : ℤ)) (b := d) (c := 0) hK_ge hd.le
      have h2 := hneg (-d).toNat
      rw [Int.toNat_of_nonneg (by omega : 0 ≤ -d)] at h2
      have hsq : 2 * (∑ k ∈ Finset.Ico d 0, k) = -(d * (d - 1)) := by
        rw [neg_neg] at h2; linarith
      have hdvd : (2 : ℤ) ∣ d * (d - 1) := by
        have : d % 2 = 0 ∨ d % 2 = 1 := by omega
        rcases this with h | h <;> exact Int.dvd_of_emod_eq_zero (by
          have hd' : d = 2 * (d / 2) + d % 2 := (Int.mul_ediv_add_emod d 2).symm
          rw [hd', h]; ring_nf; omega)
      have hdiv := Int.mul_ediv_cancel' hdvd
      linarith
  dsimp only [betaWtRel]
  rw [hsumB, hsum0, ← Finset.sum_sub_distrib, Finset.mul_sum (s := Finset.univ)
      (f := fun r : Fin t => (∑ k ∈ (Finset.Ico (-(K : ℤ)) (K : ℤ)).filter (runner B r), k) -
        ∑ k ∈ Finset.Ico (-(K : ℤ)) (c r), k), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro r _
  have hht := htri (c r) (by have := hc_le r; dsimp only [c]; omega)
  have h2even : (2 : ℤ) ∣ c r * (c r - 1) := by
    have : c r % 2 = 0 ∨ c r % 2 = 1 := by omega
    rcases this with h | h <;> exact Int.dvd_of_emod_eq_zero (by
      have hd : c r = 2 * (c r / 2) + c r % 2 := (Int.mul_ediv_add_emod (c r) 2).symm
      rw [hd, h]; ring_nf; omega)
  have hmul : (t : ℤ) * (c r * (c r - 1)) / 2 = (t : ℤ) * (c r * (c r - 1) / 2) :=
    Int.mul_ediv_assoc (t : ℤ) h2even
  rw [hmul, ← hht]; ring

/-- Key 1D telescoping product `G(m0 + k, x)`. -/
lemma telescope_G (t : ℕ) (x : ℤ) (m0 : ℤ) (k : ℕ)
    (hnz : ∀ m : ℕ, m ≤ k → (t : ℤ) * (m0 + (m : ℤ)) + x ≠ 0) :
    ∏ m ∈ Finset.range k,
      (((((t : ℤ) * (m0 + (m : ℤ) - 1) + x : ℤ) : ℚ) / (((t : ℤ) * (m0 + (m : ℤ)) + x : ℤ) : ℚ)) *
       ((((t : ℤ) * (m0 + (m : ℤ) + 1) + x : ℤ) : ℚ) / (((t : ℤ) * (m0 + (m : ℤ)) + x : ℤ) : ℚ))) ^ (k - m) =
    ((((t : ℤ) * (m0 + (k : ℤ)) + x : ℤ) : ℚ) / (((t : ℤ) * m0 + x : ℤ) : ℚ)) *
      ((((t : ℤ) * (m0 - 1) + x : ℤ) : ℚ) / (((t : ℤ) * m0 + x : ℤ) : ℚ)) ^ k := by
  let a : ℤ → ℚ := fun j => (((t : ℤ) * (m0 + j) + x : ℤ) : ℚ)
  have ha_nz : ∀ m : ℕ, m ≤ k → a (m : ℤ) ≠ 0 := fun m hm => by
    dsimp only [a]; exact_mod_cast hnz m hm
  have hinner : ∀ n : ℕ, (∀ m : ℕ, m ≤ n → a (m : ℤ) ≠ 0) →
      ∏ m ∈ Finset.range (n + 1), ((a ((m : ℤ) - 1) / a (m : ℤ)) * (a ((m : ℤ) + 1) / a (m : ℤ))) =
      (a (-1) / a 0) * (a ((n : ℤ) + 1) / a (n : ℤ)) := by
    intro n; induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      rw [Finset.prod_range_succ, ih (fun m hm => hn m (by omega))]
      have h1 : a (n : ℤ) ≠ 0 := hn n (by omega)
      have h2 : a ((n + 1 : ℕ) : ℤ) ≠ 0 := hn (n + 1) le_rfl
      have hcast1 : (((n + 1 : ℕ) : ℤ) - 1) = (n : ℤ) := by omega
      have hcast2 : ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) := by omega
      rw [hcast1, ← hcast2]
      field_simp
  have hrew : ∀ m : ℕ, (t : ℤ) * (m0 + (m : ℤ) - 1) + x = (t : ℤ) * (m0 + ((m : ℤ) - 1)) + x :=
    fun m => by ring
  have hrew2 : ∀ m : ℕ, (t : ℤ) * (m0 + (m : ℤ) + 1) + x = (t : ℤ) * (m0 + ((m : ℤ) + 1)) + x :=
    fun m => by ring
  have hrew0 : (t : ℤ) * m0 + x = (t : ℤ) * (m0 + 0) + x := by ring
  have hrewm1 : (t : ℤ) * (m0 - 1) + x = (t : ℤ) * (m0 + (-1)) + x := by ring
  simp_rw [hrew, hrew2, hrew0, hrewm1]
  change ∏ m ∈ Finset.range k,
      ((a ((m : ℤ) - 1) / a (m : ℤ)) * (a ((m : ℤ) + 1) / a (m : ℤ))) ^ (k - m) =
      (a (k : ℤ) / a 0) * (a (-1) / a 0) ^ k
  induction k with
  | zero => simp only [Finset.range_zero, Finset.prod_empty, Nat.cast_zero, pow_zero, mul_one]; exact (div_self (by simpa using ha_nz 0 le_rfl)).symm
  | succ k ih =>
    have hsplit : ∏ m ∈ Finset.range (k + 1),
        ((a ((m : ℤ) - 1) / a (m : ℤ)) * (a ((m : ℤ) + 1) / a (m : ℤ))) ^ (k + 1 - m) =
        (∏ m ∈ Finset.range k,
          ((a ((m : ℤ) - 1) / a (m : ℤ)) * (a ((m : ℤ) + 1) / a (m : ℤ))) ^ (k - m)) *
        (∏ m ∈ Finset.range (k + 1),
          ((a ((m : ℤ) - 1) / a (m : ℤ)) * (a ((m : ℤ) + 1) / a (m : ℤ)))) := by
      rw [Finset.prod_range_succ (f := fun m => ((a ((m : ℤ) - 1) / a (m : ℤ)) * (a ((m : ℤ) + 1) / a (m : ℤ))) ^ (k + 1 - m)),
          Finset.prod_range_succ (f := fun m => (a ((m : ℤ) - 1) / a (m : ℤ)) * (a ((m : ℤ) + 1) / a (m : ℤ)))]
      rw [Nat.add_sub_cancel_left, pow_one]
      have hmul : (∏ m ∈ Finset.range k,
            ((a ((m : ℤ) - 1) / a (m : ℤ)) * (a ((m : ℤ) + 1) / a (m : ℤ))) ^ (k - m)) *
          ((∏ m ∈ Finset.range k,
            ((a ((m : ℤ) - 1) / a (m : ℤ)) * (a ((m : ℤ) + 1) / a (m : ℤ)))) *
            ((a ((k : ℤ) - 1) / a (k : ℤ)) * (a ((k : ℤ) + 1) / a (k : ℤ)))) =
          ((∏ m ∈ Finset.range k,
            ((a ((m : ℤ) - 1) / a (m : ℤ)) * (a ((m : ℤ) + 1) / a (m : ℤ))) ^ (k - m)) *
           (∏ m ∈ Finset.range k,
            ((a ((m : ℤ) - 1) / a (m : ℤ)) * (a ((m : ℤ) + 1) / a (m : ℤ))))) *
            ((a ((k : ℤ) - 1) / a (k : ℤ)) * (a ((k : ℤ) + 1) / a (k : ℤ))) := by ring
      rw [hmul, ← Finset.prod_mul_distrib]
      congr 1; apply Finset.prod_congr rfl; intro m hm
      have hmk : m < k := Finset.mem_range.mp hm
      rw [show k + 1 - m = (k - m) + 1 by omega, pow_succ]
    rw [hsplit, ih (fun m hm => hnz m (by omega)) (fun m hm => ha_nz m (by omega)),
        hinner k (fun m hm => ha_nz m (by omega))]
    have ha0 : a 0 ≠ 0 := by simpa using ha_nz 0 (by omega)
    have hak : a (k : ℤ) ≠ 0 := ha_nz k (by omega)
    have hcast2 : ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) := by omega
    rw [← hcast2, pow_succ]; field_simp

/-- The Vandermonde ratio `∏_{r < s} (t (c_s - c_r) + (s - r)) / (s - r)` of a `t`-core vector. -/
def coreVandermonde {t : ℕ} (c : Fin t → ℤ) : ℚ :=
  ∏ r : Fin t, ∏ s ∈ Finset.univ.filter (fun s : Fin t => r.val < s.val),
    ((((t : ℤ) * (c s - c r) + ((s.val : ℤ) - (r.val : ℤ)) : ℤ) : ℚ) /
      ((((s.val : ℤ) - (r.val : ℤ)) : ℤ) : ℚ))

lemma prod_zpow_eq_zpow_sum' {ι : Type*} (s : Finset ι) (a : ℚ) (f : ι → ℤ) (ha : a ≠ 0) :
    ∏ i ∈ s, a ^ f i = a ^ ∑ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, zpow_add₀ ha]

/-- Product of `(- (t - (s - r)) / (s - r))^(c s - c r)` over all `r < s` equals `1` when `∑ c = 0`. -/
lemma prod_ratio_cancel {t : ℕ} (c : Fin t → ℤ) (hsum : ∑ r : Fin t, c r = 0) :
    ∏ r : Fin t, ∏ s ∈ Finset.univ.filter (fun s : Fin t => r.val < s.val),
      (-(((t : ℤ) - ((s.val : ℤ) - (r.val : ℤ)) : ℤ) : ℚ) /
        (((s.val : ℤ) - (r.val : ℤ) : ℤ) : ℚ)) ^ (c s - c r) = 1 := by
  let pairs : Finset (Fin t × Fin t) :=
    (Finset.univ ×ˢ Finset.univ).filter (fun p => p.1.val < p.2.val)
  have hlhs : ∏ r : Fin t, ∏ s ∈ Finset.univ.filter (fun s : Fin t => r.val < s.val),
      (-(((t : ℤ) - ((s.val : ℤ) - (r.val : ℤ)) : ℤ) : ℚ) /
        (((s.val : ℤ) - (r.val : ℤ) : ℤ) : ℚ)) ^ (c s - c r) =
      ∏ p ∈ pairs,
        (-(((t : ℤ) - ((p.2.val : ℤ) - (p.1.val : ℤ)) : ℤ) : ℚ) /
          (((p.2.val : ℤ) - (p.1.val : ℤ) : ℤ) : ℚ)) ^ (c p.2 - c p.1) := by
    rw [show pairs = (Finset.univ ×ˢ Finset.univ).filter (fun p => p.1.val < p.2.val) from rfl,
        Finset.prod_filter, Finset.prod_product]
    apply Finset.prod_congr rfl
    intro r _; rw [Finset.prod_filter]
  rw [hlhs]
  have hneg_split : ∀ p ∈ pairs,
      (-(((t : ℤ) - ((p.2.val : ℤ) - (p.1.val : ℤ)) : ℤ) : ℚ) /
        (((p.2.val : ℤ) - (p.1.val : ℤ) : ℤ) : ℚ)) ^ (c p.2 - c p.1) =
      (-1 : ℚ) ^ (c p.2 - c p.1) *
      ((((t : ℤ) - ((p.2.val : ℤ) - (p.1.val : ℤ)) : ℤ) : ℚ) ^ (c p.2 - c p.1) /
        (((p.2.val : ℤ) - (p.1.val : ℤ) : ℤ) : ℚ) ^ (c p.2 - c p.1)) := by
    intro p _
    set num : ℚ := (((t : ℤ) - ((p.2.val : ℤ) - (p.1.val : ℤ)) : ℤ) : ℚ)
    set den : ℚ := (((p.2.val : ℤ) - (p.1.val : ℤ) : ℤ) : ℚ)
    rw [show -num / den = (-1 : ℚ) * (num / den) by ring, mul_zpow, div_zpow]
  rw [Finset.prod_congr rfl hneg_split, Finset.prod_mul_distrib]
  have hsign_eq_one : ∏ p ∈ pairs, (-1 : ℚ) ^ (c p.2 - c p.1) = 1 := by
    rw [prod_zpow_eq_zpow_sum' _ _ _ (by norm_num)]
    have hsum_even : ∑ p ∈ pairs, (c p.2 - c p.1) = 2 * ∑ r : Fin t, (r.val : ℤ) * c r := by
      have h1 : ∑ p ∈ pairs, (c p.2 - c p.1) =
          ∑ r : Fin t, ∑ s : Fin t, (if r.val < s.val then c s - c r else 0) := by
        rw [show pairs = (Finset.univ ×ˢ Finset.univ).filter (fun p => p.1.val < p.2.val) from rfl,
            Finset.sum_filter, Finset.sum_product]
      rw [h1]
      have hsub : ∀ r : Fin t,
          ∑ s : Fin t, (if r.val < s.val then c s - c r else 0) =
          (∑ s : Fin t, if r.val < s.val then c s else 0) -
          (∑ s : Fin t, if r.val < s.val then c r else 0) := by
        intro r; rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun s _ => by split_ifs <;> ring
      simp_rw [hsub, Finset.sum_sub_distrib]
      have hs1 : ∑ r : Fin t, ∑ s : Fin t, (if r.val < s.val then c s else 0) =
          ∑ s : Fin t, (s.val : ℤ) * c s := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro s _
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        have hc : (Finset.univ.filter (fun r : Fin t => r.val < s.val)).card = s.val := by
          refine (Finset.card_bij (fun (r : Fin t) _ => r.val)
            (fun r hr => Finset.mem_range.mpr (Finset.mem_filter.mp hr).2)
            (fun _ _ _ _ h => Fin.ext h)
            (fun j hj => ⟨⟨j, lt_trans (Finset.mem_range.mp hj) s.isLt⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩)).trans (Finset.card_range s.val)
        rw [hc]
      have hs2 : ∑ r : Fin t, ∑ s : Fin t, (if r.val < s.val then c r else 0) =
          ∑ r : Fin t, ((t : ℤ) - 1 - (r.val : ℤ)) * c r := by
        apply Finset.sum_congr rfl; intro r _
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        have hc : (Finset.univ.filter (fun s : Fin t => r.val < s.val)).card = t - 1 - r.val := by
          have : (Finset.univ.filter (fun s : Fin t => r.val < s.val)).card =
              (Finset.Ico (r.val + 1) t).card :=
            Finset.card_bij (fun s _ => s.val)
              (fun s hs => Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hs).2, s.isLt⟩)
              (fun _ _ _ _ h => Fin.ext h)
              (fun j hj => ⟨⟨j, (Finset.mem_Ico.mp hj).2⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hj).1⟩, rfl⟩)
          rw [this, Nat.card_Ico]; omega
        rw [hc]; have : ((t - 1 - r.val : ℕ) : ℤ) = (t : ℤ) - 1 - (r.val : ℤ) := by
          have := r.isLt; omega
        rw [this]
      rw [hs1, hs2, ← Finset.sum_sub_distrib]
      have : ∀ r : Fin t, (r.val : ℤ) * c r - ((t : ℤ) - 1 - (r.val : ℤ)) * c r =
          2 * ((r.val : ℤ) * c r) - ((t : ℤ) - 1) * c r := fun _ => by ring
      simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_zero, sub_zero]
    rw [hsum_even, show (2 : ℤ) * ∑ r : Fin t, (r.val : ℤ) * c r = 2 * (∑ r : Fin t, (r.val : ℤ) * c r) from rfl,
        zpow_mul]; norm_num
  rw [hsign_eq_one, one_mul]
  -- Group by k = s.val - r.val ∈ Ico 1 t
  let e : ℕ → ℤ := fun k => ∑ p ∈ pairs.filter (fun p => p.2.val - p.1.val = k), (c p.2 - c p.1)
  have he_symm : ∀ k ∈ Finset.Ico 1 t, e (t - k) = e k := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hk2 : k < t := (Finset.mem_Ico.mp hk).2
    have he_eq : ∀ d : ℕ, 1 ≤ d → d < t →
        e d = (∑ s : Fin t, if d ≤ s.val then c s else 0) -
              (∑ r : Fin t, if r.val + d < t then c r else 0) := by
      intro d hd1 hd2
      dsimp only [e]
      have hsub : ∑ p ∈ pairs.filter (fun p => p.2.val - p.1.val = d), (c p.2 - c p.1) =
          (∑ p ∈ pairs.filter (fun p => p.2.val - p.1.val = d), c p.2) -
          (∑ p ∈ pairs.filter (fun p => p.2.val - p.1.val = d), c p.1) :=
        Finset.sum_sub_distrib _ _
      rw [hsub]
      congr 1
      · rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun p _ => p.2) ?_ ?_ ?_ ?_
        · intro p hp; simp only [Finset.mem_filter, pairs, Finset.mem_product, Finset.mem_univ, true_and] at hp
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        · intro p₁ hp₁ p₂ hp₂ heq
          simp only [Finset.mem_filter, pairs, Finset.mem_product, Finset.mem_univ, true_and] at hp₁ hp₂
          exact Prod.ext (Fin.ext (by have := congrArg Fin.val heq; omega)) heq
        · intro s hs; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
          refine ⟨(⟨s.val - d, by omega⟩, s), ?_, rfl⟩
          simp only [Finset.mem_filter, pairs, Finset.mem_product, Finset.mem_univ, true_and]; omega
        · intro _ _; rfl
      · rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
        · intro p hp; simp only [Finset.mem_filter, pairs, Finset.mem_product, Finset.mem_univ, true_and] at hp
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := p.2.isLt; omega⟩
        · intro p₁ hp₁ p₂ hp₂ heq
          simp only [Finset.mem_filter, pairs, Finset.mem_product, Finset.mem_univ, true_and] at hp₁ hp₂
          exact Prod.ext heq (Fin.ext (by have := congrArg Fin.val heq; omega))
        · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          refine ⟨(r, ⟨r.val + d, hr⟩), ?_, rfl⟩
          simp only [Finset.mem_filter, pairs, Finset.mem_product, Finset.mem_univ, true_and]; omega
        · intro _ _; rfl
    rw [he_eq (t - k) (by omega) (by omega), he_eq k hk1 hk2]
    have hsplit1 : ∑ s : Fin t, (if k ≤ s.val then c s else 0) +
        ∑ s : Fin t, (if s.val + (t - k) < t then c s else 0) = 0 := by
      rw [← Finset.sum_add_distrib]
      have : ∀ s : Fin t, (if k ≤ s.val then c s else 0) + (if s.val + (t - k) < t then c s else 0) = c s := by
        intro s; by_cases h : k ≤ s.val
        · rw [if_pos h, if_neg (by omega), add_zero]
        · rw [if_neg h, if_pos (by omega), zero_add]
      simp_rw [this]; exact hsum
    have hsplit2 : ∑ s : Fin t, (if t - k ≤ s.val then c s else 0) +
        ∑ s : Fin t, (if s.val + k < t then c s else 0) = 0 := by
      rw [← Finset.sum_add_distrib]
      have : ∀ s : Fin t, (if t - k ≤ s.val then c s else 0) + (if s.val + k < t then c s else 0) = c s := by
        intro s; by_cases h : t - k ≤ s.val
        · rw [if_pos h, if_neg (by omega), add_zero]
        · rw [if_neg h, if_pos (by omega), zero_add]
      simp_rw [this]; exact hsum
    linarith
  have hgroup : ∏ p ∈ pairs,
      ((((t : ℤ) - ((p.2.val : ℤ) - (p.1.val : ℤ)) : ℤ) : ℚ) ^ (c p.2 - c p.1) /
        (((p.2.val : ℤ) - (p.1.val : ℤ) : ℤ) : ℚ) ^ (c p.2 - c p.1)) =
      (∏ k ∈ Finset.Ico 1 t, (((t - k : ℕ) : ℤ) : ℚ) ^ (e k)) /
      (∏ k ∈ Finset.Ico 1 t, ((k : ℤ) : ℚ) ^ (e k)) := by
    rw [Finset.prod_div_distrib]
    congr 1
    · rw [← Finset.prod_fiberwise_of_maps_to (s := pairs) (t := Finset.Ico 1 t)
        (g := fun p => p.2.val - p.1.val) (fun p hp => by
          simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
          exact Finset.mem_Ico.mpr ⟨by omega, by have := p.2.isLt; omega⟩)]
      apply Finset.prod_congr rfl; intro k hk
      have hne : (((t - k : ℕ) : ℤ) : ℚ) ≠ 0 := by
        exact_mod_cast (by have := (Finset.mem_Ico.mp hk).2; omega : t - k ≠ 0)
      rw [show (((t - k : ℕ) : ℤ) : ℚ) ^ e k = ∏ p ∈ pairs.filter (fun p => p.2.val - p.1.val = k),
          (((t - k : ℕ) : ℤ) : ℚ) ^ (c p.2 - c p.1) from (prod_zpow_eq_zpow_sum' _ _ _ hne).symm]
      apply Finset.prod_congr rfl; intro p hp
      simp only [Finset.mem_filter, pairs, Finset.mem_product, Finset.mem_univ, true_and] at hp
      congr 1; exact_mod_cast (by omega : (t : ℤ) - ((p.2.val : ℤ) - (p.1.val : ℤ)) = ((t - k : ℕ) : ℤ))
    · rw [← Finset.prod_fiberwise_of_maps_to (s := pairs) (t := Finset.Ico 1 t)
        (g := fun p => p.2.val - p.1.val) (fun p hp => by
          simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
          exact Finset.mem_Ico.mpr ⟨by omega, by have := p.2.isLt; omega⟩)]
      apply Finset.prod_congr rfl; intro k hk
      have hne : ((k : ℤ) : ℚ) ≠ 0 := by
        exact_mod_cast (by have := (Finset.mem_Ico.mp hk).1; omega : k ≠ 0)
      rw [show ((k : ℤ) : ℚ) ^ e k = ∏ p ∈ pairs.filter (fun p => p.2.val - p.1.val = k),
          ((k : ℤ) : ℚ) ^ (c p.2 - c p.1) from (prod_zpow_eq_zpow_sum' _ _ _ hne).symm]
      apply Finset.prod_congr rfl; intro p hp
      simp only [Finset.mem_filter, pairs, Finset.mem_product, Finset.mem_univ, true_and] at hp
      congr 1; exact_mod_cast (by omega : (p.2.val : ℤ) - (p.1.val : ℤ) = (k : ℤ))
  rw [hgroup]
  have hnum_eq_den : ∏ k ∈ Finset.Ico 1 t, (((t - k : ℕ) : ℤ) : ℚ) ^ (e k) =
      ∏ k ∈ Finset.Ico 1 t, ((k : ℤ) : ℚ) ^ (e k) := by
    refine Finset.prod_bij (fun k _ => t - k) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Ico] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ heq; simp only [Finset.mem_Ico] at hk₁ hk₂; omega
    · intro j hj; simp only [Finset.mem_Ico] at hj
      exact ⟨t - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      have := he_symm k hk
      rw [this]
  have hden_nz : ∏ k ∈ Finset.Ico 1 t, ((k : ℤ) : ℚ) ^ (e k) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k hk =>
      zpow_ne_zero _ (by exact_mod_cast (by have := (Finset.mem_Ico.mp hk).1; omega : k ≠ 0))
  rw [hnum_eq_den, div_self hden_nz]

/-- Exact hook-length product formula for any `t`-core partition. -/
lemma cellProd_tCore {t : ℕ} (ht : 0 < t) {l : List ℕ} (hl : IsPartList l)
    {c : Fin t → ℤ} (hsum : ∑ r : Fin t, c r = 0)
    (hB : ∀ x : ℤ, beta l x ↔ coreBeta ht c x) :
    cellProd ((t : ℚ) ^ 2) l = coreVandermonde c := by
  rw [cellProd_eq_hookPairs hl ((t : ℚ) ^ 2)]
  -- Group hookPairs by residue classes (r, s)
  have hgroup : ∏ p ∈ hookPairs l, (1 - (t : ℚ) ^ 2 / (((p.1 - p.2 : ℤ) : ℚ) ^ 2)) =
      ∏ r : Fin t, ∏ s : Fin t,
        ∏ p ∈ (hookPairs l).filter (fun p => (intDivMod ht p.1).2 = r ∧ (intDivMod ht p.2).2 = s),
          (1 - (t : ℚ) ^ 2 / (((p.1 - p.2 : ℤ) : ℚ) ^ 2)) := by
    rw [← Finset.prod_product']
    rw [← Finset.prod_fiberwise_of_maps_to (s := hookPairs l)
      (t := (Finset.univ : Finset (Fin t)) ×ˢ (Finset.univ : Finset (Fin t)))
      (g := fun p => ((intDivMod ht p.1).2, (intDivMod ht p.2).2))
      (fun _ _ => Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)]
    apply Finset.prod_congr rfl; rintro ⟨r, s⟩ _
    congr 1; ext p; simp [Prod.ext_iff]
  rw [hgroup]
  -- Evaluate each block (r, s) using telescope_G
  have hblock : ∀ r s : Fin t,
      ∏ p ∈ (hookPairs l).filter (fun p => (intDivMod ht p.1).2 = r ∧ (intDivMod ht p.2).2 = s),
        (1 - (t : ℚ) ^ 2 / (((p.1 - p.2 : ℤ) : ℚ) ^ 2)) =
      if r = s then 1
      else
        let x : ℤ := (r.val : ℤ) - (s.val : ℤ)
        let d : ℤ := c r - c s
        let m0 : ℤ := if 0 < x then 0 else 1
        if m0 ≤ d then
          ((((t : ℤ) * d + x : ℤ) : ℚ) / (((t : ℤ) * m0 + x : ℤ) : ℚ)) *
            ((((t : ℤ) * (m0 - 1) + x : ℤ) : ℚ) / (((t : ℤ) * m0 + x : ℤ) : ℚ)) ^ (d - m0).toNat
        else 1 := by
    intro r s
    by_cases hrs : r = s
    · subst hrs; rw [if_pos rfl]
      refine Finset.prod_eq_one fun p hp => ?_
      exfalso
      simp only [Finset.mem_filter, mem_hookPairs_iff hl.1, hB] at hp
      rcases hp with ⟨⟨hlt, ha, hnb⟩, hr1, hr2⟩
      have h1 := intDivMod_spec ht p.1; have h2 := intDivMod_spec ht p.2
      rw [hr1] at h1; rw [hr2] at h2
      rw [← h1, coreBeta_iff] at ha
      rw [← h2, coreBeta_iff] at hnb
      nlinarith
    · rw [if_neg hrs]
      let x : ℤ := (r.val : ℤ) - (s.val : ℤ)
      let d : ℤ := c r - c s
      let m0 : ℤ := if 0 < x then 0 else 1
      have hx_ne : x ≠ 0 := fun h => hrs (Fin.ext (by dsimp only [x] at h; omega))
      have hx_bd : -(t : ℤ) < x ∧ x < (t : ℤ) := by
        dsimp only [x]; constructor <;> [linarith [s.isLt]; linarith [r.isLt]]
      have hm0_pos : 0 < (t : ℤ) * m0 + x := by
        dsimp only [m0]; split_ifs with h <;> linarith
      let k : ℕ := (d - m0).toNat
      have hbij : ∏ p ∈ (hookPairs l).filter (fun p => (intDivMod ht p.1).2 = r ∧ (intDivMod ht p.2).2 = s),
          (1 - (t : ℚ) ^ 2 / (((p.1 - p.2 : ℤ) : ℚ) ^ 2)) =
          ∏ q ∈ (Finset.range k).sigma (fun m => Finset.range (k - m)),
            (((((t : ℤ) * (m0 + (q.1 : ℤ) - 1) + x : ℤ) : ℚ) / (((t : ℤ) * (m0 + (q.1 : ℤ)) + x : ℤ) : ℚ)) *
             ((((t : ℤ) * (m0 + (q.1 : ℤ) + 1) + x : ℤ) : ℚ) / (((t : ℤ) * (m0 + (q.1 : ℤ)) + x : ℤ) : ℚ))) := by
        refine Finset.prod_bij
          (fun p _ => ⟨((intDivMod ht p.1).1 - (intDivMod ht p.2).1 - m0).toNat,
                       ((intDivMod ht p.2).1 - c s).toNat⟩) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, mem_hookPairs_iff hl.1, hB] at hp
          rcases hp with ⟨⟨hlt, ha, hnb⟩, hr1, hr2⟩
          have h1 := intDivMod_spec ht p.1; have h2 := intDivMod_spec ht p.2
          rw [hr1] at h1; rw [hr2] at h2
          rw [← h1, coreBeta_iff] at ha; rw [← h2, coreBeta_iff] at hnb
          have hdiff : p.1 - p.2 = (t : ℤ) * ((intDivMod ht p.1).1 - (intDivMod ht p.2).1) + x := by
            dsimp only [x]; linarith
          have hm0_le : m0 ≤ (intDivMod ht p.1).1 - (intDivMod ht p.2).1 := by
            dsimp only [m0]; split_ifs with h <;> nlinarith
          simp only [Finset.mem_sigma, Finset.mem_range]; dsimp only [k, d]; omega
        · intro p₁ hp₁ p₂ hp₂ heq
          simp only [Finset.mem_filter, mem_hookPairs_iff hl.1, hB] at hp₁ hp₂
          have h1₁ := intDivMod_spec ht p₁.1; have h2₁ := intDivMod_spec ht p₁.2
          have h1₂ := intDivMod_spec ht p₂.1; have h2₂ := intDivMod_spec ht p₂.2
          rw [hp₁.2.1] at h1₁; rw [hp₁.2.2] at h2₁
          rw [hp₂.2.1] at h1₂; rw [hp₂.2.2] at h2₂
          have ha₁ := hp₁.1.2.1; have hnb₁ := hp₁.1.2.2
          have ha₂ := hp₂.1.2.1; have hnb₂ := hp₂.1.2.2
          rw [← h1₁, coreBeta_iff] at ha₁; rw [← h2₁, coreBeta_iff] at hnb₁
          rw [← h1₂, coreBeta_iff] at ha₂; rw [← h2₂, coreBeta_iff] at hnb₂
          have hm0₁ : m0 ≤ (intDivMod ht p₁.1).1 - (intDivMod ht p₁.2).1 := by
            dsimp only [m0]; split_ifs with h <;> nlinarith [hp₁.1.1]
          have hm0₂ : m0 ≤ (intDivMod ht p₂.1).1 - (intDivMod ht p₂.2).1 := by
            dsimp only [m0]; split_ifs with h <;> nlinarith [hp₂.1.1]
          have hf1 : ((intDivMod ht p₁.1).1 - (intDivMod ht p₁.2).1 - m0).toNat =
              ((intDivMod ht p₂.1).1 - (intDivMod ht p₂.2).1 - m0).toNat := congrArg Sigma.fst heq
          have hf2 : ((intDivMod ht p₁.2).1 - c s).toNat =
              ((intDivMod ht p₂.2).1 - c s).toNat := by simpa using congrArg Sigma.snd heq
          have hq2 : (intDivMod ht p₁.2).1 = (intDivMod ht p₂.2).1 := by omega
          have hq1 : (intDivMod ht p₁.1).1 = (intDivMod ht p₂.1).1 := by omega
          exact Prod.ext (by rw [← h1₁, ← h1₂, hq1]) (by rw [← h2₁, ← h2₂, hq2])
        · rintro ⟨m, j⟩ hmj
          simp only [Finset.mem_sigma, Finset.mem_range] at hmj
          let q2 : ℤ := c s + (j : ℤ)
          let q1 : ℤ := q2 + m0 + (m : ℤ)
          refine ⟨((t : ℤ) * q1 + (r.val : ℤ), (t : ℤ) * q2 + (s.val : ℤ)), ?_, ?_⟩
          · simp only [Finset.mem_filter, mem_hookPairs_iff hl.1, hB]
            have hdm1 := intDivMod_apply ht q1 r
            have hdm2 := intDivMod_apply ht q2 s
            have hlt' : (t : ℤ) * q2 + (s.val : ℤ) < (t : ℤ) * q1 + (r.val : ℤ) := by
              have : (t : ℤ) * (m0 + (m : ℤ)) + x > 0 := by nlinarith
              dsimp only [q1, q2, x] at this ⊢; linarith
            refine ⟨⟨hlt', (coreBeta_iff ht c q1 r).mpr (by dsimp only [q1, q2, k, d] at *; omega),
              fun hb => absurd ((coreBeta_iff ht c q2 s).mp hb) (by dsimp only [q2]; omega)⟩,
              congrArg Prod.snd hdm1, congrArg Prod.snd hdm2⟩
          · have hdm1 := intDivMod_apply ht q1 r
            have hdm2 := intDivMod_apply ht q2 s
            exact Sigma.ext (by dsimp only; rw [congrArg Prod.fst hdm1, congrArg Prod.fst hdm2]; dsimp only [q1]; omega)
              (by simp [congrArg Prod.fst hdm2, q2])
        · intro p hp
          simp only [Finset.mem_filter, mem_hookPairs_iff hl.1, hB] at hp
          rcases hp with ⟨⟨hlt, ha, hnb⟩, hr1, hr2⟩
          have h1 := intDivMod_spec ht p.1; have h2 := intDivMod_spec ht p.2
          rw [hr1] at h1; rw [hr2] at h2
          have hdiff : p.1 - p.2 = (t : ℤ) * ((intDivMod ht p.1).1 - (intDivMod ht p.2).1) + x := by
            dsimp only [x]; linarith
          have hm0_le : m0 ≤ (intDivMod ht p.1).1 - (intDivMod ht p.2).1 := by
            dsimp only [m0]; split_ifs with h <;> nlinarith
          have harg : (t : ℤ) * (m0 + (((intDivMod ht p.1).1 - (intDivMod ht p.2).1 - m0).toNat : ℤ)) + x =
              p.1 - p.2 := by
            rw [Int.toNat_of_nonneg (by omega)]; linarith
          have hne : (((p.1 - p.2 : ℤ) : ℚ)) ≠ 0 := by exact_mod_cast (by omega : p.1 - p.2 ≠ 0)
          have hq_arg : ((p.1 - p.2 : ℤ) : ℚ) = (t : ℚ) * ((m0 : ℚ) + (((intDivMod ht p.1).1 - (intDivMod ht p.2).1 - m0).toNat : ℚ)) + (x : ℚ) := by
            have h := congrArg (fun z : ℤ => (z : ℚ)) harg.symm
            rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_add, Int.cast_natCast] at h
            exact h
          have harg1 : (((t : ℤ) * (m0 + (((intDivMod ht p.1).1 - (intDivMod ht p.2).1 - m0).toNat : ℤ) - 1) + x : ℤ) : ℚ) =
              (((p.1 - p.2 : ℤ) : ℚ)) - (t : ℚ) := by
            rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_one]
            linarith
          have harg2 : (((t : ℤ) * (m0 + (((intDivMod ht p.1).1 - (intDivMod ht p.2).1 - m0).toNat : ℤ) + 1) + x : ℤ) : ℚ) =
              (((p.1 - p.2 : ℤ) : ℚ)) + (t : ℚ) := by
            rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_add, Int.cast_add, Int.cast_natCast, Int.cast_one]
            linarith
          have harg0 : (((t : ℤ) * (m0 + (((intDivMod ht p.1).1 - (intDivMod ht p.2).1 - m0).toNat : ℤ)) + x : ℤ) : ℚ) =
              (((p.1 - p.2 : ℤ) : ℚ)) := by exact_mod_cast harg
          dsimp only; rw [harg1, harg2, harg0]; field_simp; ring
      rw [hbij, Finset.prod_sigma]
      have hconst : ∀ m ∈ Finset.range k,
          ∏ _j ∈ Finset.range (k - m),
            (((((t : ℤ) * (m0 + (m : ℤ) - 1) + x : ℤ) : ℚ) / (((t : ℤ) * (m0 + (m : ℤ)) + x : ℤ) : ℚ)) *
             ((((t : ℤ) * (m0 + (m : ℤ) + 1) + x : ℤ) : ℚ) / (((t : ℤ) * (m0 + (m : ℤ)) + x : ℤ) : ℚ))) =
          (((((t : ℤ) * (m0 + (m : ℤ) - 1) + x : ℤ) : ℚ) / (((t : ℤ) * (m0 + (m : ℤ)) + x : ℤ) : ℚ)) *
           ((((t : ℤ) * (m0 + (m : ℤ) + 1) + x : ℤ) : ℚ) / (((t : ℤ) * (m0 + (m : ℤ)) + x : ℤ) : ℚ))) ^ (k - m) := by
        intro m _; rw [Finset.prod_const, Finset.card_range]
      rw [Finset.prod_congr rfl hconst, telescope_G t x m0 k (fun m _ => by nlinarith)]
      by_cases hmd : m0 ≤ d
      · rw [if_pos hmd]
        have hk_eq : m0 + (k : ℤ) = d := by dsimp only [k]; omega
        rw [hk_eq]
      · rw [if_neg hmd]
        have hk0 : k = 0 := by dsimp only [k]; omega
        rw [hk0]; simp only [Nat.cast_zero, add_zero, pow_zero, mul_one]
        exact div_self (show (((t : ℤ) * m0 + x : ℤ) : ℚ) ≠ 0 from Int.cast_ne_zero.mpr hm0_pos.ne')
  -- Pair (r, s) with (s, r) for r < s
  have hpair : ∀ r s : Fin t, r.val < s.val →
      (let x : ℤ := (r.val : ℤ) - (s.val : ℤ)
       let d : ℤ := c r - c s
       let m0 : ℤ := if 0 < x then 0 else 1
       if m0 ≤ d then
         ((((t : ℤ) * d + x : ℤ) : ℚ) / (((t : ℤ) * m0 + x : ℤ) : ℚ)) *
           ((((t : ℤ) * (m0 - 1) + x : ℤ) : ℚ) / (((t : ℤ) * m0 + x : ℤ) : ℚ)) ^ (d - m0).toNat
       else 1) *
      (let x : ℤ := (s.val : ℤ) - (r.val : ℤ)
       let d : ℤ := c s - c r
       let m0 : ℤ := if 0 < x then 0 else 1
       if m0 ≤ d then
         ((((t : ℤ) * d + x : ℤ) : ℚ) / (((t : ℤ) * m0 + x : ℤ) : ℚ)) *
           ((((t : ℤ) * (m0 - 1) + x : ℤ) : ℚ) / (((t : ℤ) * m0 + x : ℤ) : ℚ)) ^ (d - m0).toNat
       else 1) =
      ((((t : ℤ) * (c s - c r) + ((s.val : ℤ) - (r.val : ℤ)) : ℤ) : ℚ) /
        (((s.val : ℤ) - (r.val : ℤ) : ℤ) : ℚ)) *
      (-(((t : ℤ) - ((s.val : ℤ) - (r.val : ℤ)) : ℤ) : ℚ) /
        (((s.val : ℤ) - (r.val : ℤ) : ℤ) : ℚ)) ^ (c s - c r) := by
    intro r s hrs
    set y : ℤ := (s.val : ℤ) - (r.val : ℤ)
    set e : ℤ := c s - c r
    have hy1 : 0 < y := by dsimp only [y]; omega
    have hy2 : y < (t : ℤ) := by dsimp only [y]; linarith [s.isLt]
    have hty : (0 : ℤ) < (t : ℤ) - y := by linarith
    have hy_ne : (y : ℚ) ≠ 0 := by exact_mod_cast hy1.ne'
    have hty_ne : (((t : ℤ) - y : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hty.ne'
    dsimp only
    rw [if_neg (by omega : ¬ 0 < (r.val : ℤ) - (s.val : ℤ)),
        if_pos (by omega : 0 < (s.val : ℤ) - (r.val : ℤ))]
    have hneg_e : c r - c s = -e := by dsimp only [e]; ring
    have hneg_y : (r.val : ℤ) - (s.val : ℤ) = -y := by dsimp only [y]; ring
    rw [hneg_e, hneg_y]
    by_cases he : 0 ≤ e
    · rw [if_neg (by omega : ¬ 1 ≤ -e), if_pos he, one_mul]
      have he_eq : (e.toNat : ℤ) = e := Int.toNat_of_nonneg he
      rw [show (e - 0).toNat = e.toNat by simp]
      conv_rhs => rw [show (e : ℤ) = (e.toNat : ℤ) from he_eq.symm, zpow_natCast]
      congr 1
      · simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, mul_zero,
            zero_add, he_eq]
      · congr 1; push_cast; ring
    · push Not at he
      rw [if_pos (by omega : 1 ≤ -e), if_neg (by omega : ¬ 0 ≤ e), mul_one]
      have hpos : 1 ≤ (-e).toNat := by omega
      have hneg_eq : ((-e - 1).toNat : ℤ) = -e - 1 := Int.toNat_of_nonneg (by omega)
      have hratio : (-(((t : ℤ) - y : ℤ) : ℚ) / (y : ℚ)) ^ e =
          (-((y : ℚ) / (((t : ℤ) - y : ℤ) : ℚ))) ^ ((-e).toNat) := by
        conv_lhs => rw [show e = -((-e).toNat : ℤ) by omega, zpow_neg, zpow_natCast, ← inv_pow]
        congr 1; field_simp
      rw [hratio, show (-e).toNat = (-e - 1).toNat + 1 by omega, pow_succ]
      push_cast; field_simp; ring
  -- Combine all blocks into product over r < s
  have hfold : ∏ r : Fin t, ∏ s : Fin t,
      ∏ p ∈ (hookPairs l).filter (fun p => (intDivMod ht p.1).2 = r ∧ (intDivMod ht p.2).2 = s),
        (1 - (t : ℚ) ^ 2 / (((p.1 - p.2 : ℤ) : ℚ) ^ 2)) =
      ∏ r : Fin t, ∏ s ∈ Finset.univ.filter (fun s : Fin t => r.val < s.val),
        (((((t : ℤ) * (c s - c r) + ((s.val : ℤ) - (r.val : ℤ)) : ℤ) : ℚ) /
          (((s.val : ℤ) - (r.val : ℤ) : ℤ) : ℚ)) *
        (-(((t : ℤ) - ((s.val : ℤ) - (r.val : ℤ)) : ℤ) : ℚ) /
          (((s.val : ℤ) - (r.val : ℤ) : ℤ) : ℚ)) ^ (c s - c r)) := by
    let F : Fin t → Fin t → ℚ := fun r s =>
      if r = s then 1 else
        let x : ℤ := (r.val : ℤ) - (s.val : ℤ)
        let d : ℤ := c r - c s
        let m0 : ℤ := if 0 < x then 0 else 1
        if m0 ≤ d then
          ((((t : ℤ) * d + x : ℤ) : ℚ) / (((t : ℤ) * m0 + x : ℤ) : ℚ)) *
            ((((t : ℤ) * (m0 - 1) + x : ℤ) : ℚ) / (((t : ℤ) * m0 + x : ℤ) : ℚ)) ^ (d - m0).toNat
        else 1
    calc ∏ r : Fin t, ∏ s : Fin t, _
        = ∏ r : Fin t, ∏ s : Fin t, F r s :=
          Finset.prod_congr rfl fun r _ => Finset.prod_congr rfl fun s _ => hblock r s
      _ = ∏ p ∈ (Finset.univ : Finset (Fin t)) ×ˢ (Finset.univ : Finset (Fin t)), F p.1 p.2 :=
          (Finset.prod_product' _ _ _).symm
      _ = (∏ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin t × Fin t => p.1.val < p.2.val), F p.1 p.2) *
          (∏ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin t × Fin t => p.2.val < p.1.val), F p.1 p.2) := by
          let U := (Finset.univ : Finset (Fin t)) ×ˢ (Finset.univ : Finset (Fin t))
          have hdiag : ∀ p ∈ U.filter (fun p => p.1.val = p.2.val), F p.1 p.2 = 1 := by
            rintro ⟨r, s⟩ hp; simp only [Finset.mem_filter] at hp
            have : r = s := Fin.ext hp.2
            simp [F, this]
          have hpart : U = U.filter (fun p => p.1.val < p.2.val) ∪
              (U.filter (fun p => p.2.val < p.1.val) ∪ U.filter (fun p => p.1.val = p.2.val)) := by
            ext ⟨r, s⟩
            simp only [U, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
            constructor
            · intro _; rcases lt_trichotomy r.val s.val with h | h | h
              · exact Or.inl h
              · exact Or.inr (Or.inr h)
              · exact Or.inr (Or.inl h)
            · intro _; trivial
          have hd1 : Disjoint (U.filter (fun p => p.1.val < p.2.val))
              (U.filter (fun p => p.2.val < p.1.val) ∪ U.filter (fun p => p.1.val = p.2.val)) := by
            rw [Finset.disjoint_left]; intro p h1 h2
            simp only [Finset.mem_union, Finset.mem_filter] at h1 h2; omega
          have hd2 : Disjoint (U.filter (fun p => p.2.val < p.1.val))
              (U.filter (fun p => p.1.val = p.2.val)) := by
            rw [Finset.disjoint_left]; intro p h1 h2
            simp only [Finset.mem_filter] at h1 h2; omega
          change ∏ p ∈ U, F p.1 p.2 = _
          rw [hpart, Finset.prod_union hd1, Finset.prod_union hd2,
              Finset.prod_eq_one hdiag, mul_one]
      _ = ∏ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin t × Fin t => p.1.val < p.2.val),
            (F p.1 p.2 * F p.2 p.1) := by
          have hswap : ∏ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin t × Fin t => p.2.val < p.1.val), F p.1 p.2 =
              ∏ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin t × Fin t => p.1.val < p.2.val), F p.2 p.1 :=
            Finset.prod_bij (fun p _ => (p.2, p.1))
              (fun p hp => by simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢; exact hp)
              (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h => by cases h; rfl)
              (fun p hp => ⟨(p.2, p.1), by simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢; exact hp, rfl⟩)
              (fun _ _ => rfl)
          rw [hswap, ← Finset.prod_mul_distrib]
      _ = ∏ r : Fin t, ∏ s ∈ Finset.univ.filter (fun s : Fin t => r.val < s.val), _ := by
          rw [Finset.prod_filter, Finset.prod_product]
          apply Finset.prod_congr rfl; intro r _
          rw [Finset.prod_filter]
          apply Finset.prod_congr rfl; intro s _
          by_cases hrs : r.val < s.val
          · rw [if_pos hrs, if_pos hrs]
            have hne1 : r ≠ s := fun h => by subst h; omega
            have hne2 : s ≠ r := Ne.symm hne1
            simp only [F, if_neg hne1, if_neg hne2]
            exact hpair r s hrs
          · rw [if_neg hrs, if_neg hrs]
  rw [hfold]
  have hsplit := Finset.prod_congr rfl fun r (_ : r ∈ Finset.univ) =>
    Finset.prod_mul_distrib (s := Finset.univ.filter (fun s : Fin t => r.val < s.val))
      (f := fun s => ((((t : ℤ) * (c s - c r) + ((s.val : ℤ) - (r.val : ℤ)) : ℤ) : ℚ) /
        (((s.val : ℤ) - (r.val : ℤ) : ℤ) : ℚ)))
      (g := fun s => (-(((t : ℤ) - ((s.val : ℤ) - (r.val : ℤ)) : ℤ) : ℚ) /
        (((s.val : ℤ) - (r.val : ℤ) : ℤ) : ℚ)) ^ (c s - c r))
  rw [hsplit, Finset.prod_mul_distrib, prod_ratio_cancel c hsum, mul_one]; rfl


/-- Any downward-closed bounded predicate `R : ℤ → Prop` equals `(· < chargeOf R)`. -/
lemma downward_closed_iff_lt_chargeOf {R : ℤ → Prop} {M : ℕ} (hM : IsBetaBounded R M)
    (hdc : ∀ k : ℤ, R k → R (k - 1)) :
    ∀ k : ℤ, R k ↔ k < chargeOf R := by
  classical
  have hdc_le : ∀ a b : ℤ, a ≤ b → R b → R a := by
    intro a b hab hb
    have hstep : ∀ n : ℕ, R (b - (n : ℤ)) := by
      intro n; induction n with
      | zero => simpa using hb
      | succ n ih =>
        have : b - ((n + 1 : ℕ) : ℤ) = b - (n : ℤ) - 1 := by push_cast; ring
        rw [this]; exact hdc _ ih
    have := hstep (b - a).toNat
    rw [Int.toNat_of_nonneg (by omega)] at this
    simpa using this
  -- Find the least integer d ≥ -M with ¬ R d
  let S := (Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (fun k => ¬ R k)
  have hSne : S.Nonempty := ⟨(M : ℤ), Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hM.2 (M : ℤ) le_rfl⟩⟩
  let d : ℤ := S.min' hSne
  have hd_mem : d ∈ S := Finset.min'_mem S hSne
  have hd_lo : -(M : ℤ) ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd_mem).1).1
  have hd_hi : d ≤ (M : ℤ) := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd_mem).1).2
  have hd_not : ¬ R d := (Finset.mem_filter.mp hd_mem).2
  have hiff : ∀ k : ℤ, R k ↔ k < d := by
    intro k
    constructor
    · intro hk
      by_contra hge; push Not at hge
      exact hd_not (hdc_le d k hge hk)
    · intro hlt
      by_cases hlo : k < -(M : ℤ)
      · exact hM.1 k hlo
      · push Not at hlo
        by_contra hnk
        have hk_mem : k ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hlo, by omega⟩, hnk⟩
        have := Finset.min'_le S k hk_mem
        omega
  have hch : chargeOf R = d := by
    rw [chargeOf_eq hM]; dsimp only [betaCharge]
    have hflt : (Finset.Ico (-(M : ℤ)) (M : ℤ)).filter R = Finset.Ico (-(M : ℤ)) d := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Ico, hiff]; omega
    rw [hflt, Int.card_Ico]; omega
  rw [hch]; exact hiff

/-- `B` is a `t`-core iff it equals `coreBeta` of its runner charges. -/
lemma tCore_iff_coreBeta {t : ℕ} (ht : 0 < t) {B : ℤ → Prop} {M : ℕ}
    (hM : IsBetaBounded B (t * M)) :
    IsTCore t B ↔ ∀ x : ℤ, B x ↔ coreBeta ht (fun r => chargeOf (runner B r)) x := by
  constructor
  · intro htc x
    have hr_iff : ∀ r : Fin t, ∀ k : ℤ, runner B r k ↔ k < chargeOf (runner B r) := fun r =>
      downward_closed_iff_lt_chargeOf (isBetaBounded_runner ht hM r) fun k hk => by
        dsimp only [runner] at hk ⊢
        have := htc ((t : ℤ) * k + (r.val : ℤ)) hk
        convert this using 1; ring
    have := hr_iff (intDivMod ht x).2 (intDivMod ht x).1
    dsimp only [runner] at this
    rw [intDivMod_spec ht x] at this
    exact this
  · intro hB a ha
    have ha' := (hB a).mp ha
    apply (hB (a - (t : ℤ))).mpr
    change (intDivMod ht a).1 < chargeOf (runner B (intDivMod ht a).2) at ha'
    change (intDivMod ht (a - (t : ℤ))).1 < chargeOf (runner B (intDivMod ht (a - (t : ℤ))).2)
    have hmod : intDivMod ht (a - (t : ℤ)) = ((intDivMod ht a).1 - 1, (intDivMod ht a).2) := by
      have hs := intDivMod_spec ht a
      have : a - (t : ℤ) = (t : ℤ) * ((intDivMod ht a).1 - 1) + ((intDivMod ht a).2.val : ℤ) := by
        linarith
      rw [this, intDivMod_apply ht]
    rw [hmod]; dsimp only; omega

/-- `cellProd (t^2) l = 0` iff `beta l` is not a `t`-core. -/
lemma cellProd_t_sq_eq_zero_iff {t : ℕ} (ht : 0 < t) {l : List ℕ} (hl : IsPartList l) :
    cellProd ((t : ℚ) ^ 2) l = 0 ↔ ¬ IsTCore t (beta l) := by
  rw [cellProd_eq_hookPairs hl ((t : ℚ) ^ 2), Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨⟨a, b⟩, hab, hz⟩ htc
    have hmem := (mem_hookPairs_iff hl.1 (a, b)).mp hab
    have hpos : (0 : ℤ) < a - b := by omega
    have hne : ((a - b : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hpos.ne'
    have hsq : (((a - b : ℤ) : ℚ)) ^ 2 = (t : ℚ) ^ 2 := by
      have h1 : (t : ℚ) ^ 2 / (((a - b : ℤ) : ℚ)) ^ 2 = 1 := by linarith
      exact ((div_eq_one_iff_eq (pow_ne_zero 2 hne)).mp h1).symm
    have hsqZ : (a - b) ^ 2 = (t : ℤ) ^ 2 := by exact_mod_cast hsq
    have hab_eq : a - b = (t : ℤ) := by nlinarith
    have hba : b = a - (t : ℤ) := by omega
    exact hmem.2.2 (hba ▸ htc a hmem.2.1)
  · intro hntc
    dsimp only [IsTCore] at hntc
    push Not at hntc
    obtain ⟨a, ha, hna⟩ := hntc
    refine ⟨(a, a - (t : ℤ)), (mem_hookPairs_iff hl.1 (a, a - (t : ℤ))).mpr ⟨by omega, ha, hna⟩, ?_⟩
    have hdiff : a - (a - (t : ℤ)) = (t : ℤ) := by ring
    rw [hdiff]
    have ht_ne : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
    push_cast; field_simp; ring

/-- Bound on each coordinate `c r` of a balanced `t`-core vector of weight `n`. -/
lemma abs_le_of_coreQuadWt_eq {t n : ℕ} (ht : 0 < t) {c : Fin t → ℤ}
    (hsum : ∑ r : Fin t, c r = 0) (hw : coreQuadWt c = (n : ℤ)) (r0 : Fin t) :
    -(2 * (n : ℤ) + (t : ℤ) + 1) ≤ c r0 ∧ c r0 ≤ 2 * (n : ℤ) + (t : ℤ) + 1 := by
  have h2 := coreQuadWt_eq_sum c hsum
  have hnonneg : ∀ r : Fin t, ((t : ℤ) * c r + (r.val : ℤ)) ^ 2 ≥ 0 := fun _ => sq_nonneg _
  have hsum_sq : ∑ r : Fin t, ((t : ℤ) * c r + (r.val : ℤ)) ^ 2 =
      2 * (t : ℤ) * (n : ℤ) + ∑ r : Fin t, ((r.val : ℤ)) ^ 2 := by
    have hexp : ∀ r : Fin t, ((t : ℤ) * c r + (r.val : ℤ)) ^ 2 =
        (t : ℤ) * ((t : ℤ) * c r ^ 2 + 2 * (r.val : ℤ) * c r) + ((r.val : ℤ)) ^ 2 := by
      intro r; ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h2' : ∑ r : Fin t, ((t : ℤ) * c r ^ 2 + 2 * (r.val : ℤ) * c r) = 2 * (n : ℤ) := by
      have hmul2 : 2 * coreQuadWt c = ∑ r : Fin t, ((t : ℤ) * c r ^ 2 + 2 * (r.val : ℤ) * c r) := by
        rw [h2, Finset.mul_sum]
        have hstep : ∑ r : Fin t, 2 * ((t : ℤ) * (c r * (c r - 1)) / 2 + (r.val : ℤ) * c r) =
            ∑ r : Fin t, ((t : ℤ) * c r ^ 2 + 2 * (r.val : ℤ) * c r - (t : ℤ) * c r) := by
          apply Finset.sum_congr rfl; intro r _
          have hdvd : (2 : ℤ) ∣ c r * (c r - 1) := by
            have : c r % 2 = 0 ∨ c r % 2 = 1 := by omega
            rcases this with h | h <;> exact Int.dvd_of_emod_eq_zero (by
              have hd : c r = 2 * (c r / 2) + c r % 2 := (Int.mul_ediv_add_emod (c r) 2).symm
              rw [hd, h]; ring_nf; omega)
          have hcancel := Int.mul_ediv_cancel' (dvd_mul_of_dvd_right hdvd (t : ℤ))
          linarith
        rw [hstep, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_zero, sub_zero]
      linarith
    rw [h2']; ring
  have hsingle : ((t : ℤ) * c r0 + (r0.val : ℤ)) ^ 2 ≤
      ∑ r : Fin t, ((t : ℤ) * c r + (r.val : ℤ)) ^ 2 :=
    Finset.single_le_sum (f := fun r : Fin t => ((t : ℤ) * c r + (r.val : ℤ)) ^ 2)
      (fun r _ => sq_nonneg _) (Finset.mem_univ r0)
  have hsum_r_le : ∑ r : Fin t, ((r.val : ℤ)) ^ 2 ≤ (t : ℤ) ^ 3 := by
    calc ∑ r : Fin t, ((r.val : ℤ)) ^ 2
        ≤ ∑ _r : Fin t, ((t : ℤ)) ^ 2 :=
          Finset.sum_le_sum fun r _ => by nlinarith [r.isLt]
      _ = (t : ℤ) ^ 3 := by simp; ring
  have hbd : ((t : ℤ) * c r0 + (r0.val : ℤ)) ^ 2 ≤ 2 * (t : ℤ) * (n : ℤ) + (t : ℤ) ^ 3 := by
    linarith
  have ht1 : (1 : ℤ) ≤ (t : ℤ) := by omega
  have hr_bd : 0 ≤ (r0.val : ℤ) ∧ (r0.val : ℤ) < (t : ℤ) := ⟨by omega, by omega⟩
  have ht_sq : (t : ℤ) ≤ (t : ℤ) ^ 2 := by nlinarith
  have htn : (0 : ℤ) ≤ (t : ℤ) * (n : ℤ) := mul_nonneg (by omega) (by omega)
  constructor
  · by_contra hlt; push Not at hlt
    have h1 : (t : ℤ) * (2 * (n : ℤ) + (t : ℤ)) ≤ -((t : ℤ) * c r0 + (r0.val : ℤ)) := by nlinarith
    have h2 : ((t : ℤ) * (2 * (n : ℤ) + (t : ℤ))) ^ 2 ≤ ((t : ℤ) * c r0 + (r0.val : ℤ)) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (2 * (t : ℤ) * (n : ℤ))]
  · by_contra hgt; push Not at hgt
    have h1 : (t : ℤ) * (2 * (n : ℤ) + (t : ℤ)) ≤ (t : ℤ) * c r0 + (r0.val : ℤ) := by nlinarith
    have h2 : ((t : ℤ) * (2 * (n : ℤ) + (t : ℤ))) ^ 2 ≤ ((t : ℤ) * c r0 + (r0.val : ℤ)) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (2 * (t : ℤ) * (n : ℤ))]

/-- Finite set of balanced `t`-core charge vectors of weight `n`. -/
def coreFinset (t n : ℕ) : Finset (Fin t → ℤ) :=
  (Fintype.piFinset fun _ : Fin t =>
    Finset.Icc (-(2 * (n : ℤ) + (t : ℤ) + 1)) (2 * (n : ℤ) + (t : ℤ) + 1)).filter
    fun c => ∑ r : Fin t, c r = 0 ∧ coreQuadWt c = (n : ℤ)

lemma mem_coreFinset_iff {t n : ℕ} (ht : 0 < t) (c : Fin t → ℤ) :
    c ∈ coreFinset t n ↔ ∑ r : Fin t, c r = 0 ∧ coreQuadWt c = (n : ℤ) := by
  simp only [coreFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · exact fun h => h.2
  · rintro ⟨hsum, hw⟩
    exact ⟨fun r => abs_le_of_coreQuadWt_eq ht hsum hw r, hsum, hw⟩

/-- Runner of `coreBeta ht c` is `(· < c r)`. -/
lemma bounds_of_isBetaBounded_beta {l : List ℕ} (hl : IsPartList l) {M : ℕ}
    (hM : IsBetaBounded (beta l) M) : l.length ≤ M ∧ l.getD 0 0 ≤ M := by
  constructor
  · by_contra hgt; push Not at hgt
    have hmem : beta l (-(l.length : ℤ)) := hM.1 (-(l.length : ℤ)) (by omega)
    obtain ⟨j, hj⟩ := hmem
    dsimp only [betaSeq] at hj
    by_cases hjl : j < l.length
    · have hpos : 1 ≤ l.getD j 0 := by
        rw [List.getD_eq_getElem l 0 hjl]
        exact hl.2 _ (List.getElem_mem hjl)
      omega
    · have hzero : l.getD j 0 = 0 := List.getD_eq_default l 0 (by omega)
      omega
  · by_contra hgt; push Not at hgt
    have hnot : ¬ beta l (M : ℤ) := hM.2 (M : ℤ) le_rfl
    have h0 : 0 < l.length := by
      by_contra hlen; push Not at hlen
      have : l.length = 0 := by omega
      have : l.getD 0 0 = 0 := List.getD_eq_default l 0 (by omega)
      omega
    have hmax : beta l ((l.getD 0 0 : ℤ) - 1) := ⟨0, by simp [betaSeq]⟩
    exact hM.2 ((l.getD 0 0 : ℤ) - 1) (by omega) hmax

lemma runner_coreBeta {t : ℕ} (ht : 0 < t) (c : Fin t → ℤ) (r : Fin t) (k : ℤ) :
    runner (coreBeta ht c) r k ↔ k < c r :=
  coreBeta_iff ht c k r

/-- `coreBeta ht c` is bounded when `M ≥ |c r|` for all `r`. -/
lemma isBetaBounded_coreBeta {t : ℕ} (ht : 0 < t) (c : Fin t → ℤ) (M : ℕ)
    (hM : ∀ r : Fin t, -(M : ℤ) ≤ c r ∧ c r ≤ (M : ℤ)) :
    IsBetaBounded (coreBeta ht c) (t * M) := by
  constructor
  · intro x hx
    change (intDivMod ht x).1 < c (intDivMod ht x).2
    have hsp := intDivMod_spec ht x
    have hr_ge : (0 : ℤ) ≤ ((intDivMod ht x).2.val : ℤ) := by omega
    push_cast at hx
    have hk_lt : (intDivMod ht x).1 < -(M : ℤ) := by nlinarith
    have := (hM (intDivMod ht x).2).1; omega
  · intro x hx
    change ¬ (intDivMod ht x).1 < c (intDivMod ht x).2
    have hsp := intDivMod_spec ht x
    have hr_lt : ((intDivMod ht x).2.val : ℤ) < (t : ℤ) := by omega
    push_cast at hx
    have hk_ge : (M : ℤ) ≤ (intDivMod ht x).1 := by nlinarith
    have := (hM (intDivMod ht x).2).2; omega

/-- Charge of `runner (coreBeta ht c) r` equals `c r`. -/
lemma chargeOf_runner_coreBeta {t : ℕ} (ht : 0 < t) (c : Fin t → ℤ) (r : Fin t) :
    chargeOf (runner (coreBeta ht c) r) = c r := by
  let M : ℕ := (c r).natAbs + 1
  have hM : IsBetaBounded (runner (coreBeta ht c) r) M := by
    constructor
    · intro k hk; rw [runner_coreBeta]; omega
    · intro k hk; rw [runner_coreBeta]; omega
  rw [chargeOf_eq hM]; dsimp only [betaCharge]
  have hflt : (Finset.Ico (-(M : ℤ)) (M : ℤ)).filter (runner (coreBeta ht c) r) =
      Finset.Ico (-(M : ℤ)) (c r) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_Ico, runner_coreBeta]; omega
  rw [hflt, Int.card_Ico]; omega

/-- `betaWtRel (betaShift (c r) (runner (coreBeta ht c) r)) K 0 = 0`. -/
lemma betaWtRel_shifted_coreBeta {t : ℕ} (ht : 0 < t) (c : Fin t → ℤ) (r : Fin t)
    (K : ℕ) (_hK : (c r).natAbs ≤ K) :
    betaWtRel (betaShift (c r) (runner (coreBeta ht c) r)) K 0 = 0 := by
  dsimp only [betaWtRel]
  have hflt : (Finset.Ico (-(K : ℤ)) (K : ℤ)).filter (betaShift (c r) (runner (coreBeta ht c) r)) =
      Finset.Ico (-(K : ℤ)) 0 := by
    ext k; simp only [Finset.mem_filter, Finset.mem_Ico, betaShift, runner_coreBeta]; omega
  rw [hflt, sub_self]

/-- Nonnegativity of `coreQuadWt c` for balanced `c`, via `weight_decomp`. -/
lemma coreQuadWt_nonneg' {t : ℕ} (ht : 0 < t) {c : Fin t → ℤ}
    (hsum : ∑ r : Fin t, c r = 0) : 0 ≤ coreQuadWt c := by
  let M : ℕ := Finset.univ.sup (fun r : Fin t => (c r).natAbs) + 1
  have hMle : ∀ r : Fin t, -(M : ℤ) ≤ c r ∧ c r ≤ (M : ℤ) := fun r => by
    have : (c r).natAbs ≤ Finset.univ.sup (fun r : Fin t => (c r).natAbs) :=
      Finset.le_sup (f := fun r : Fin t => (c r).natAbs) (Finset.mem_univ r)
    omega
  have hB := isBetaBounded_coreBeta ht c M hMle
  have hch : chargeOf (coreBeta ht c) = 0 := by
    rw [← sum_chargeOf_runner ht hB]
    simp_rw [chargeOf_runner_coreBeta]; exact hsum
  obtain ⟨l, ⟨hl, hbl⟩, _⟩ := exists_unique_partList_of_beta ⟨t * M, hB⟩ hch
  have hc_le : ∀ r : Fin t, (chargeOf (runner (coreBeta ht c) r)).natAbs ≤ M + 1 := fun r => by
    rw [chargeOf_runner_coreBeta]; have := hMle r; omega
  have hwd := weight_decomp ht hB hch hc_le
  have hzero : ∀ r : Fin t, betaWtRel (betaShift (chargeOf (runner (coreBeta ht c) r))
      (runner (coreBeta ht c) r)) (2 * (M + 1)) 0 = 0 := fun r => by
    rw [chargeOf_runner_coreBeta]
    exact betaWtRel_shifted_coreBeta ht c r (2 * (M + 1)) (by have := hMle r; omega)
  simp_rw [hzero, Finset.sum_const_zero, mul_zero, add_zero, chargeOf_runner_coreBeta] at hwd
  have hM1 : IsBetaBounded (coreBeta ht c) (t * (2 * (M + 1))) :=
    isBetaBounded_mono hB (by nlinarith)
  have hM1_l : IsBetaBounded (beta l) (t * (2 * (M + 1))) :=
    ⟨fun x hx => (hbl x).mpr (hM1.1 x hx), fun x hx hb => hM1.2 x hx ((hbl x).mp hb)⟩
  have hbd_l := bounds_of_isBetaBounded_beta hl hM1_l
  have hwt := betaWtRel_beta hl (M := t * (2 * (M + 1))) hbd_l.1 hbd_l.2
  have heq : betaWtRel (coreBeta ht c) (t * (2 * (M + 1))) 0 =
      betaWtRel (beta l) (t * (2 * (M + 1))) 0 := by
    dsimp only [betaWtRel]; congr 1
    apply Finset.sum_congr (by ext x; simp only [Finset.mem_filter, hbl]) (fun _ _ => rfl)
  rw [← hwd, heq, hwt]; omega

/-- `hookSum (t^2) n` equals the sum of `coreVandermonde c` over `c ∈ coreFinset t n`. -/
lemma hookSum_t_sq_eq_core_sum {t : ℕ} (ht : 0 < t) (n : ℕ) :
    hookSum ((t : ℚ) ^ 2) n = ∑ c ∈ coreFinset t n, coreVandermonde c := by
  classical
  dsimp only [hookSum]
  have hflt : ∑ p : Nat.Partition n, cellProd ((t : ℚ) ^ 2) (partList p) =
      ∑ p ∈ Finset.univ.filter (fun p : Nat.Partition n => IsTCore t (beta (partList p))),
        cellProd ((t : ℚ) ^ 2) (partList p) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro p _
    by_cases htc : IsTCore t (beta (partList p))
    · rw [if_pos htc]
    · rw [if_neg htc, (cellProd_t_sq_eq_zero_iff ht (isPartList_partList p)).mpr htc]
  change ∑ p : Nat.Partition n, cellProd ((t : ℚ) ^ 2) (partList p) = _
  rw [hflt]
  let φ : Nat.Partition n → (Fin t → ℤ) := fun p r => chargeOf (runner (beta (partList p)) r)
  refine Finset.sum_bij (fun p _ => φ p) ?_ ?_ ?_ ?_
  · intro p hp
    have htc : IsTCore t (beta (partList p)) := (Finset.mem_filter.mp hp).2
    have hl := isPartList_partList p
    have hM0 := isBetaBounded_beta hl
    let M : ℕ := max (partList p).length ((partList p).getD 0 0) + 1
    have hM : IsBetaBounded (beta (partList p)) (t * M) :=
      isBetaBounded_mono hM0 (Nat.le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ ht))
    have hch : chargeOf (beta (partList p)) = 0 := chargeOf_beta hl
    have hsum : ∑ r : Fin t, φ p r = 0 := by
      dsimp only [φ]; rw [sum_chargeOf_runner ht hM, hch]
    have hB : ∀ x : ℤ, beta (partList p) x ↔ coreBeta ht (φ p) x :=
      (tCore_iff_coreBeta ht hM).mp htc
    have hc_le : ∀ r : Fin t, (chargeOf (runner (beta (partList p)) r)).natAbs ≤ M + 1 := fun r => by
      have hrM := isBetaBounded_runner ht hM r
      rw [chargeOf_eq hrM]; dsimp only [betaCharge]
      have hcard_le : ((Finset.Ico (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ)).filter
          (runner (beta (partList p)) r)).card ≤ 2 * (M + 1) := by
        calc _ ≤ (Finset.Ico (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ)).card := Finset.card_filter_le _ _
          _ = 2 * (M + 1) := by rw [Int.card_Ico]; omega
      omega
    have hwd := weight_decomp ht hM hch hc_le
    have hzero : ∀ r : Fin t, betaWtRel (betaShift (φ p r) (runner (beta (partList p)) r))
        (2 * (M + 1)) 0 = 0 := fun r => by
      have hrb : ∀ k : ℤ, runner (beta (partList p)) r k ↔ k < φ p r := fun k => by
        have := hB ((t : ℤ) * k + (r.val : ℤ))
        change runner (beta (partList p)) r k ↔ (intDivMod ht ((t : ℤ) * k + (r.val : ℤ))).1 <
          φ p (intDivMod ht ((t : ℤ) * k + (r.val : ℤ))).2 at this
        rw [intDivMod_apply ht k r] at this
        exact this
      dsimp only [betaWtRel]
      have hfl : (Finset.Ico (-((2 * (M + 1) : ℕ) : ℤ)) ((2 * (M + 1) : ℕ) : ℤ)).filter
          (betaShift (φ p r) (runner (beta (partList p)) r)) =
          Finset.Ico (-((2 * (M + 1) : ℕ) : ℤ)) 0 := by
        have hcle := hc_le r
        ext k; simp only [Finset.mem_filter, Finset.mem_Ico, betaShift, hrb]
        dsimp only [φ] at *; omega
      rw [hfl, sub_self]
    have hwd' : betaWtRel (beta (partList p)) (t * (2 * (M + 1))) 0 = coreQuadWt (φ p) := by
      rw [hwd]
      simp_rw [show ∀ r : Fin t, betaWtRel (betaShift (chargeOf (runner (beta (partList p)) r))
        (runner (beta (partList p)) r)) (2 * (M + 1)) 0 = 0 from hzero]
      simp [φ]
    have hM1 := isBetaBounded_mono hM (show t * M ≤ t * (2 * (M + 1)) by nlinarith)
    have hbd_p := bounds_of_isBetaBounded_beta hl hM1
    have hwt := betaWtRel_beta hl (M := t * (2 * (M + 1))) hbd_p.1 hbd_p.2
    rw [hwt, partList_sum p] at hwd'
    exact (mem_coreFinset_iff ht (φ p)).mpr ⟨hsum, hwd'.symm⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    have htc₁ : IsTCore t (beta (partList p₁)) := (Finset.mem_filter.mp hp₁).2
    have htc₂ : IsTCore t (beta (partList p₂)) := (Finset.mem_filter.mp hp₂).2
    have hM₁ := isBetaBounded_beta (isPartList_partList p₁)
    have hM₂ := isBetaBounded_beta (isPartList_partList p₂)
    let M₁ : ℕ := max (partList p₁).length ((partList p₁).getD 0 0)
    let M₂ : ℕ := max (partList p₂).length ((partList p₂).getD 0 0)
    have hB₁ := (tCore_iff_coreBeta ht (isBetaBounded_mono hM₁ (by nlinarith : M₁ ≤ t * (M₁ + 1)))).mp htc₁
    have hB₂ := (tCore_iff_coreBeta ht (isBetaBounded_mono hM₂ (by nlinarith : M₂ ≤ t * (M₂ + 1)))).mp htc₂
    have hbeq : ∀ x : ℤ, beta (partList p₁) x ↔ beta (partList p₂) x := fun x =>
      (hB₁ x).trans (by rw [show (fun r => chargeOf (runner (beta (partList p₁)) r)) =
        (fun r => chargeOf (runner (beta (partList p₂)) r)) from heq]; exact (hB₂ x).symm)
    have hM1 := isBetaBounded_mono hM₁ (show M₁ ≤ max M₁ M₂ by omega)
    obtain ⟨_, _, huniq⟩ := exists_unique_partList_of_beta ⟨max M₁ M₂, hM1⟩ (chargeOf_beta (isPartList_partList p₁))
    have hl_eq : partList p₁ = partList p₂ :=
      (huniq (partList p₁) ⟨isPartList_partList p₁, fun _ => Iff.rfl⟩).trans
      (huniq (partList p₂) ⟨isPartList_partList p₂, fun x => (hbeq x).symm⟩).symm
    exact (partListEquiv n).injective (Subtype.ext hl_eq)
  · intro c hc
    obtain ⟨hsum, hw⟩ := (mem_coreFinset_iff ht c).mp hc
    let M : ℕ := Finset.univ.sup (fun r : Fin t => (c r).natAbs) + 1
    have hMle : ∀ r : Fin t, -(M : ℤ) ≤ c r ∧ c r ≤ (M : ℤ) := fun r => by
      have : (c r).natAbs ≤ Finset.univ.sup (fun r : Fin t => (c r).natAbs) :=
        Finset.le_sup (f := fun r : Fin t => (c r).natAbs) (Finset.mem_univ r)
      omega
    have hB := isBetaBounded_coreBeta ht c M hMle
    have hch : chargeOf (coreBeta ht c) = 0 := by
      rw [← sum_chargeOf_runner ht hB]; simp_rw [chargeOf_runner_coreBeta]; exact hsum
    obtain ⟨l, ⟨hl, hbl⟩, _⟩ := exists_unique_partList_of_beta ⟨t * M, hB⟩ hch
    have hc_le : ∀ r : Fin t, (chargeOf (runner (coreBeta ht c) r)).natAbs ≤ M + 1 := fun r => by
      rw [chargeOf_runner_coreBeta]; have := hMle r; omega
    have hwd := weight_decomp ht hB hch hc_le
    have hzero : ∀ r : Fin t, betaWtRel (betaShift (chargeOf (runner (coreBeta ht c) r))
        (runner (coreBeta ht c) r)) (2 * (M + 1)) 0 = 0 := fun r => by
      rw [chargeOf_runner_coreBeta]
      exact betaWtRel_shifted_coreBeta ht c r (2 * (M + 1)) (by have := hMle r; omega)
    simp_rw [hzero, Finset.sum_const_zero, mul_zero, add_zero, chargeOf_runner_coreBeta] at hwd
    have hM1 := isBetaBounded_mono hB (show t * M ≤ t * (2 * (M + 1)) by nlinarith)
    have hM1_l : IsBetaBounded (beta l) (t * (2 * (M + 1))) :=
      ⟨fun x hx => (hbl x).mpr (hM1.1 x hx), fun x hx hb => hM1.2 x hx ((hbl x).mp hb)⟩
    have hbd_l := bounds_of_isBetaBounded_beta hl hM1_l
    have hwt := betaWtRel_beta hl (M := t * (2 * (M + 1))) hbd_l.1 hbd_l.2
    have heq : betaWtRel (coreBeta ht c) (t * (2 * (M + 1))) 0 =
        betaWtRel (beta l) (t * (2 * (M + 1))) 0 := by
      dsimp only [betaWtRel]; congr 1
      apply Finset.sum_congr (by ext x; simp only [Finset.mem_filter, hbl]) (fun _ _ => rfl)
    rw [heq, hwt, hw] at hwd; have hlsum : l.sum = n := by omega
    let p : Nat.Partition n := (partListEquiv n).symm ⟨l, hl, hlsum⟩
    have hpl : partList p = l := congrArg Subtype.val ((partListEquiv n).apply_symm_apply ⟨l, hl, hlsum⟩)
    refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, ?_⟩, ?_⟩
    · intro a ha
      rw [hpl] at ha ⊢
      have htc : IsTCore t (coreBeta ht c) :=
        (tCore_iff_coreBeta ht hB).mpr fun x => by simp_rw [chargeOf_runner_coreBeta]
      exact (hbl _).mpr (htc a ((hbl a).mp ha))
    · ext r; dsimp only [φ]; rw [hpl]
      have hreq : runner (beta l) r = runner (coreBeta ht c) r := by
        funext k; dsimp only [runner]; exact propext (hbl _)
      rw [hreq, chargeOf_runner_coreBeta]
  · intro p hp
    have htc : IsTCore t (beta (partList p)) := (Finset.mem_filter.mp hp).2
    have hl := isPartList_partList p
    have hM := isBetaBounded_beta hl
    let M : ℕ := max (partList p).length ((partList p).getD 0 0)
    have hM' := isBetaBounded_mono hM (show M ≤ t * (M + 1) by nlinarith)
    have hB := (tCore_iff_coreBeta ht hM').mp htc
    have hsum : ∑ r : Fin t, φ p r = 0 := by
      dsimp only [φ]; rw [sum_chargeOf_runner ht hM', chargeOf_beta hl]
    exact cellProd_tCore ht hl hsum hB

end TCoreAndQuotient

end


namespace CoreGenFun

/-- Generating function of `t`-core counts: `∑_n (#coreFinset t n) X^n`. -/
noncomputable def coreGenFun (t : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => ((coreFinset t n).card : ℚ)

/-- Generating function of partition counts: `∑_n p(n) X^n`. -/
noncomputable def partGenFun : PowerSeries ℚ :=
  Nat.Partition.genFun (fun _ _ => (1 : ℚ))

lemma coeff_partGenFun (n : ℕ) :
    partGenFun.coeff n = (Fintype.card (Nat.Partition n) : ℚ) := by
  simp [partGenFun, Nat.Partition.coeff_genFun, Finsupp.prod]

lemma coeff_coreGenFun (t n : ℕ) :
    (coreGenFun t).coeff n = ((coreFinset t n).card : ℚ) :=
  PowerSeries.coeff_mk _ _

/-- Congruence of power series multiplication on coefficients `≤ N`. -/
lemma coeff_mul_congr_le {f₁ f₂ g₁ g₂ : PowerSeries ℚ} {N : ℕ}
    (hf : ∀ d ≤ N, f₁.coeff d = f₂.coeff d)
    (hg : ∀ d ≤ N, g₁.coeff d = g₂.coeff d) :
    ∀ d ≤ N, (f₁ * g₁).coeff d = (f₂ * g₂).coeff d := by
  intro d hd
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl; rintro ⟨a, b⟩ hab
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
  rw [hf a (by omega), hg b (by omega)]

/-- Congruence of `k`-th powers of power series on coefficients `≤ N`. -/
lemma coeff_pow_congr_le {f₁ f₂ : PowerSeries ℚ} {N : ℕ}
    (hf : ∀ d ≤ N, f₁.coeff d = f₂.coeff d) (k : ℕ) :
    ∀ d ≤ N, (f₁ ^ k).coeff d = (f₂ ^ k).coeff d := by
  induction k with
  | zero => intro d _; rfl
  | succ k ih =>
    simpa [pow_succ] using coeff_mul_congr_le ih hf

/-- Multiplying by `1 - X^(k+1)` with `k ≥ N` preserves coefficients `≤ N`. -/
lemma coeff_mul_one_sub_X_pow_of_ge {f : PowerSeries ℚ} {N k d : ℕ}
    (hk : N ≤ k) (hd : d ≤ N) :
    (f * (1 - (PowerSeries.X : PowerSeries ℚ) ^ (k + 1))).coeff d = f.coeff d := by
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow']
  simp [show ¬ k + 1 ≤ d by omega]

/-- Geometric series `∑_{m ≥ 0} X^((k+1)*m)` in `ℚ⟦X⟧`. -/
noncomputable def geomSeries (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun d => if (k + 1) ∣ d then 1 else 0

lemma coeff_geomSeries (k d : ℕ) :
    (geomSeries k).coeff d = if (k + 1) ∣ d then 1 else 0 :=
  PowerSeries.coeff_mk _ _

/-- `geomSeries k * (1 - X^(k+1)) = 1` in `ℚ⟦X⟧`. -/
lemma geomSeries_mul_one_sub (k : ℕ) :
    geomSeries k * (1 - (PowerSeries.X : PowerSeries ℚ) ^ (k + 1)) = 1 := by
  ext d
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow', coeff_geomSeries, coeff_geomSeries,
      PowerSeries.coeff_one]
  by_cases hd0 : d = 0
  · subst hd0; simp
  · rw [if_neg hd0]
    by_cases hle : k + 1 ≤ d
    · rw [if_pos hle]
      have hiff : (k + 1) ∣ d ↔ (k + 1) ∣ d - (k + 1) := by
        constructor
        · rintro ⟨q, hq⟩; exact ⟨q - 1, by
            have : 1 ≤ q := by cases q with | zero => exact absurd (by simpa using hq) hd0 | succ q => exact Nat.succ_le_succ (Nat.zero_le q)
            rw [Nat.mul_sub_left_distrib, mul_one, ← hq]⟩
        · rintro ⟨q, hq⟩; exact ⟨q + 1, by rw [mul_add, mul_one, ← hq]; omega⟩
      by_cases h : (k + 1) ∣ d
      · rw [if_pos h, if_pos (hiff.mp h), sub_self]
      · rw [if_neg h, if_neg (mt hiff.mpr h), sub_self]
    · rw [if_neg hle, sub_zero, if_neg]
      rintro ⟨q, hq⟩
      have : 1 ≤ q := by cases q with | zero => exact absurd (by simpa using hq) hd0 | succ q => exact Nat.succ_le_succ (Nat.zero_le q)
      nlinarith

/-- `(∏_{k < N} geomSeries k).coeff d = partGenFun.coeff d` for all `d ≤ N`. -/
lemma coeff_prod_geomSeries_eq_partGenFun {N d : ℕ} (hd : d ≤ N) :
    (∏ k ∈ Finset.range N, geomSeries k).coeff d = partGenFun.coeff d := by
  classical
  rw [PowerSeries.coeff_prod, coeff_partGenFun]
  have hterm : ∀ g ∈ (Finset.range N).finsuppAntidiag d,
      (∏ k ∈ Finset.range N, (geomSeries k).coeff (g k)) =
        if ∀ k ∈ Finset.range N, (k + 1) ∣ g k then (1 : ℚ) else 0 := by
    intro g _
    simp_rw [coeff_geomSeries]
    by_cases h : ∀ k ∈ Finset.range N, (k + 1) ∣ g k
    · rw [if_pos h]; exact Finset.prod_eq_one fun k hk => if_pos (h k hk)
    · rw [if_neg h]; push Not at h
      obtain ⟨k, hk, hnd⟩ := h
      exact Finset.prod_eq_zero hk (if_neg hnd)
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  -- Bijection between valid g : ℕ →₀ ℕ and Nat.Partition d
  rw [← Finset.card_univ]
  symm
  let toG : Nat.Partition d → (ℕ →₀ ℕ) := fun p =>
    Finsupp.onFinset (Finset.range N) (fun k => (k + 1) * p.parts.count (k + 1)) fun k hk => by
      have hcnt : p.parts.count (k + 1) ≠ 0 := by
        intro hz; simp [hz] at hk
      have hmem : k + 1 ∈ p.parts := Multiset.count_pos.mp (Nat.pos_of_ne_zero hcnt)
      have hle : k + 1 ≤ d := by
        have := Multiset.single_le_sum (fun x _ => Nat.zero_le x) _ hmem
        simpa [p.parts_sum] using this
      exact Finset.mem_range.mpr (by omega)
  refine Finset.card_bij (fun p _ => toG p) ?_ ?_ ?_
  · intro p _
    simp only [Finset.mem_filter, Finset.mem_finsuppAntidiag, toG]
    refine ⟨⟨?_, ?_⟩, fun k _ => dvd_mul_right (k + 1) _⟩
    · change ∑ k ∈ Finset.range N, (k + 1) * p.parts.count (k + 1) = d
      have hsum : ∑ i ∈ p.parts.toFinset, i * p.parts.count i = d := by
        have hsum' : ∀ m : Multiset ℕ, (∑ i ∈ m.toFinset, i * m.count i) = m.sum := by
          intro m; induction m using Multiset.induction_on with
          | empty => simp
          | @cons a m ih =>
            rw [Multiset.toFinset_cons, Multiset.sum_cons]
            by_cases ha : a ∈ m.toFinset
            · rw [Finset.insert_eq_of_mem ha]
              have : ∑ i ∈ m.toFinset, i * (a ::ₘ m).count i =
                  a + ∑ i ∈ m.toFinset, i * m.count i := by
                rw [← Finset.sum_erase_add m.toFinset (fun i => i * (a ::ₘ m).count i) ha, ← Finset.sum_erase_add m.toFinset (fun i => i * m.count i) ha]
                have hrest : ∑ i ∈ m.toFinset.erase a, i * (a ::ₘ m).count i =
                    ∑ i ∈ m.toFinset.erase a, i * m.count i :=
                  Finset.sum_congr rfl fun i hi => by
                    rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hi)]
                rw [hrest, Multiset.count_cons_self]; ring
              rw [this, ih]
            · rw [Finset.sum_insert ha, Multiset.count_cons_self,
                  Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr ha), zero_add, mul_one]
              have hrest : ∑ i ∈ m.toFinset, i * (a ::ₘ m).count i =
                  ∑ i ∈ m.toFinset, i * m.count i :=
                Finset.sum_congr rfl fun i hi => by
                  rw [Multiset.count_cons_of_ne (fun heq => ha (by rw [← heq]; exact hi))]
              rw [hrest, ih]
        rw [hsum' p.parts, p.parts_sum]
      refine Eq.trans ?_ hsum
      have hsub : p.parts.toFinset.image (· - 1) ⊆ Finset.range N := by
        intro k hk
        simp only [Finset.mem_image, Multiset.mem_toFinset] at hk
        obtain ⟨i, hi, rfl⟩ := hk
        have hpos := p.parts_pos hi
        have hle : i ≤ d := by
          have := Multiset.single_le_sum (fun x _ => Nat.zero_le x) _ hi
          simpa [p.parts_sum] using this
        exact Finset.mem_range.mpr (by omega)
      symm; refine Eq.trans ?_ (Finset.sum_subset hsub ?_)
      · refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
        · intro i hi; exact Finset.mem_image_of_mem _ hi
        · intro i₁ hi₁ i₂ hi₂ heq
          have h1 := p.parts_pos (Multiset.mem_toFinset.mp hi₁)
          have h2 := p.parts_pos (Multiset.mem_toFinset.mp hi₂)
          omega
        · intro k hk; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk; exact ⟨i, hi, rfl⟩
        · intro i hi; have h1 := p.parts_pos (Multiset.mem_toFinset.mp hi); rw [Nat.sub_add_cancel h1]
      · intro k _ hknot
        have hnot : k + 1 ∉ p.parts := fun hmem =>
          hknot (Finset.mem_image.mpr ⟨k + 1, Multiset.mem_toFinset.mpr hmem, by omega⟩)
        rw [Multiset.count_eq_zero.mpr hnot, mul_zero]
    · intro k hk
      simp only [Finsupp.mem_support_iff, Finsupp.onFinset_apply] at hk
      by_contra hnr
      have hcnt : p.parts.count (k + 1) = 0 := by
        by_contra hc
        have hmem : k + 1 ∈ p.parts := Multiset.count_pos.mp (Nat.pos_of_ne_zero hc)
        have hle : k + 1 ≤ d := by
          have := Multiset.single_le_sum (fun x _ => Nat.zero_le x) _ hmem
          simpa [p.parts_sum] using this
        exact hnr (Finset.mem_range.mpr (by omega))
      exact hk (by simp [hcnt])
  · intro p₁ _ p₂ _ heq
    ext i
    by_cases hi : i = 0
    · subst hi
      rw [Multiset.count_eq_zero.mpr (fun h => (Nat.lt_irrefl 0) (p₁.parts_pos h)),
          Multiset.count_eq_zero.mpr (fun h => (Nat.lt_irrefl 0) (p₂.parts_pos h))]
    · have hk := congrArg (fun g : ℕ →₀ ℕ => g (i - 1)) heq
      change (i - 1 + 1) * p₁.parts.count (i - 1 + 1) = (i - 1 + 1) * p₂.parts.count (i - 1 + 1) at hk
      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)] at hk
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hi) hk
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_finsuppAntidiag] at hg
    obtain ⟨⟨hsum, hsupp⟩, hdvd⟩ := hg
    let m : Multiset ℕ := ∑ k ∈ Finset.range N, Multiset.replicate (g k / (k + 1)) (k + 1)
    have hm_pos : ∀ i ∈ m, 0 < i := by
      intro i hi
      simp only [m, Multiset.mem_sum, Finset.mem_range, Multiset.mem_replicate] at hi
      obtain ⟨k, _, _, rfl⟩ := hi; omega
    have hm_sum : m.sum = d := by
      simp only [m, Multiset.sum_sum, Multiset.sum_replicate, smul_eq_mul]
      rw [← hsum]
      apply Finset.sum_congr rfl; intro k hk
      exact Nat.div_mul_cancel (hdvd k hk)
    refine ⟨⟨m, fun hi => hm_pos _ hi, hm_sum⟩, Finset.mem_univ _, ?_⟩
    ext k
    change (k + 1) * m.count (k + 1) = g k
    by_cases hk : k ∈ Finset.range N
    · have hcnt : m.count (k + 1) = g k / (k + 1) := by
        simp only [m, Multiset.count_sum', Multiset.count_replicate]
        rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hjk; simp [hjk]
        · intro h; exact absurd hk h
      rw [hcnt, mul_comm]
      exact Nat.div_mul_cancel (hdvd k hk)
    · have hgk : g k = 0 := by
        by_contra hne; exact hk (hsupp (Finsupp.mem_support_iff.mpr hne))
      have hcnt : m.count (k + 1) = 0 := by
        simp only [m, Multiset.count_sum', Multiset.count_replicate]
        apply Finset.sum_eq_zero; intro j hj
        have : j ≠ k := fun h => hk (h ▸ hj)
        simp [this]
      rw [hcnt, hgk, mul_zero]

/-- Truncated Euler identity: `(partGenFun * ∏_{k<N} (1 - X^(k+1))).coeff d = (1 : ℚ⟦X⟧).coeff d` for `d ≤ N`. -/
lemma partGenFun_mul_prod_coeff {N d : ℕ} (hd : d ≤ N) :
    (partGenFun * ∏ k ∈ Finset.range N, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (k + 1))).coeff d =
      (1 : PowerSeries ℚ).coeff d := by
  have h1 := coeff_mul_congr_le
    (f₁ := partGenFun) (f₂ := ∏ k ∈ Finset.range N, geomSeries k)
    (g₁ := ∏ k ∈ Finset.range N, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (k + 1)))
    (g₂ := ∏ k ∈ Finset.range N, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (k + 1)))
    (fun j hj => (coeff_prod_geomSeries_eq_partGenFun (by omega)).symm)
    (fun _ _ => rfl) d le_rfl
  rw [h1, ← Finset.prod_mul_distrib,
      Finset.prod_eq_one (fun k _ => geomSeries_mul_one_sub k)]

/-- Formula for `(f ^ t).coeff s` as sum over `Fin t → ℕ` summing to `s`. -/
lemma coeff_pow_eq_sum (f : PowerSeries ℚ) (t s : ℕ) :
    (f ^ t).coeff s =
      ∑ q ∈ (Fintype.piFinset fun _ : Fin t => Finset.range (s + 1)).filter
        (fun q => ∑ r : Fin t, q r = s), ∏ r : Fin t, f.coeff (q r) := by
  induction t generalizing s with
  | zero =>
    rw [pow_zero, PowerSeries.coeff_one]
    by_cases hs : s = 0
    · subst hs
      have : (Fintype.piFinset fun _ : Fin 0 => Finset.range 1).filter (fun q => ∑ r : Fin 0, q r = 0) = {Fin.elim0} := by
        ext q; simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Finset.mem_singleton]
        constructor
        · intro _; funext i; exact Fin.elim0 i
        · rintro rfl; simp
      rw [this]; simp
    · rw [if_neg hs]
      have : (Fintype.piFinset fun _ : Fin 0 => Finset.range (s + 1)).filter (fun q => ∑ r : Fin 0, q r = s) = ∅ := by
        ext q; simp [Ne.symm hs]
      rw [this]; simp
  | succ t ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    simp_rw [ih]
    have hsplit : ∑ a ∈ Finset.HasAntidiagonal.antidiagonal s,
        (∑ q ∈ (Fintype.piFinset fun _ : Fin t => Finset.range (a.1 + 1)).filter (fun q => ∑ r : Fin t, q r = a.1),
          ∏ r : Fin t, f.coeff (q r)) * f.coeff a.2 =
        ∑ a ∈ Finset.HasAntidiagonal.antidiagonal s,
          ∑ q ∈ (Fintype.piFinset fun _ : Fin t => Finset.range (a.1 + 1)).filter (fun q => ∑ r : Fin t, q r = a.1),
            (∏ r : Fin t, f.coeff (q r)) * f.coeff a.2 := by
      apply Finset.sum_congr rfl; intro a _; exact Finset.sum_mul _ _ _
    rw [hsplit]
    have hsig : ∑ a ∈ Finset.HasAntidiagonal.antidiagonal s,
        ∑ q ∈ (Fintype.piFinset fun _ : Fin t => Finset.range (a.1 + 1)).filter (fun q => ∑ r : Fin t, q r = a.1),
          (∏ r : Fin t, f.coeff (q r)) * f.coeff a.2 =
        ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal s).sigma (fun a =>
          (Fintype.piFinset fun _ : Fin t => Finset.range (a.1 + 1)).filter (fun q => ∑ r : Fin t, q r = a.1)),
          (∏ r : Fin t, f.coeff (x.2 r)) * f.coeff x.1.2 :=
      (Finset.sum_sigma (Finset.HasAntidiagonal.antidiagonal s)
        (fun a => (Fintype.piFinset fun _ : Fin t => Finset.range (a.1 + 1)).filter (fun q => ∑ r : Fin t, q r = a.1))
        (fun x => (∏ r : Fin t, f.coeff (x.2 r)) * f.coeff x.1.2)).symm
    rw [hsig]
    refine Finset.sum_bij (fun x _ => Fin.snoc x.2 x.1.2) ?_ ?_ ?_ ?_
    · rintro ⟨⟨a₁, a₂⟩, q⟩ hx
      simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_filter,
        Fintype.mem_piFinset, Finset.mem_range] at hx ⊢
      refine ⟨fun r => ?_, ?_⟩
      · refine Fin.lastCases ?_ ?_ r
        · simp; omega
        · intro i; simp; have := hx.2.1 i; omega
      · rw [Fin.sum_univ_castSucc]; simp [hx.2.2, hx.1]
    · rintro ⟨⟨a₁, a₂⟩, q₁⟩ h₁ ⟨⟨b₁, b₂⟩, q₂⟩ h₂ heq
      simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_filter] at h₁ h₂
      have ha2 : a₂ = b₂ := by
        have := congrFun heq (Fin.last t); simpa using this
      have hq : q₁ = q₂ := by
        ext i; have := congrFun heq i.castSucc; simpa using this
      have ha1 : a₁ = b₁ := by omega
      subst ha1 ha2 hq; rfl
    · intro q hq
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hq
      let a₁ : ℕ := ∑ i : Fin t, q i.castSucc
      let a₂ : ℕ := q (Fin.last t)
      have hsum : a₁ + a₂ = s := by
        have := hq.2; rw [Fin.sum_univ_castSucc] at this; exact this
      refine ⟨⟨(a₁, a₂), fun i => q i.castSucc⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_filter,
          Fintype.mem_piFinset, Finset.mem_range]
        refine ⟨hsum, fun i => ?_, rfl⟩
        have : q i.castSucc ≤ a₁ := Finset.single_le_sum (f := fun j : Fin t => q j.castSucc)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      · ext r; refine Fin.lastCases ?_ ?_ r <;> simp [a₂]
    · rintro ⟨⟨a₁, a₂⟩, q⟩ _
      rw [Fin.prod_univ_castSucc]; simp

/-- `t`-core / `t`-quotient identity in `ℚ⟦X⟧`:
`coreGenFun t * (expand t partGenFun)^t = partGenFun`. -/
lemma coreGenFun_mul_expand_partGenFun_pow {t : ℕ} (ht : 0 < t) :
    coreGenFun t * (PowerSeries.expand t ht.ne' partGenFun) ^ t = partGenFun := by
  classical
  ext n
  rw [coeff_partGenFun, ← map_pow, PowerSeries.coeff_mul]
  let P := (Finset.HasAntidiagonal.antidiagonal n).sigma fun a =>
    (coreFinset t a.1) ×ˢ
      ((Fintype.piFinset fun _ : Fin t => Finset.range (n + 1)).filter
        fun q => t * ∑ r : Fin t, q r = a.2).sigma
      (fun q => Fintype.piFinset fun r : Fin t => (Finset.univ : Finset (Nat.Partition (q r))))
  have hrhs_eq : ∑ a ∈ Finset.HasAntidiagonal.antidiagonal n,
      (coreGenFun t).coeff a.1 * (PowerSeries.expand t ht.ne' (partGenFun ^ t)).coeff a.2 =
      (P.card : ℚ) := by
    rw [show P.card = ∑ a ∈ Finset.HasAntidiagonal.antidiagonal n,
        (coreFinset t a.1).card *
          ∑ q ∈ (Fintype.piFinset fun _ : Fin t => Finset.range (n + 1)).filter
            (fun q => t * ∑ r : Fin t, q r = a.2),
            ∏ r : Fin t, Fintype.card (Nat.Partition (q r)) by
      rw [Finset.card_sigma]
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.card_product, Finset.card_sigma]
      congr 1; apply Finset.sum_congr rfl; intro q _
      rw [Fintype.card_piFinset]; simp]
    push_cast
    apply Finset.sum_congr rfl; rintro ⟨a₁, a₂⟩ ha
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at ha
    rw [coeff_coreGenFun]; congr 1
    by_cases hdvd : t ∣ a₂
    · obtain ⟨s, hs⟩ := hdvd
      rw [hs, PowerSeries.coeff_expand_mul, coeff_pow_eq_sum]
      simp_rw [coeff_partGenFun]
      have hflt : (Fintype.piFinset fun _ : Fin t => Finset.range (s + 1)).filter
            (fun q => ∑ r : Fin t, q r = s) =
          (Fintype.piFinset fun _ : Fin t => Finset.range (n + 1)).filter
            (fun q => t * ∑ r : Fin t, q r = t * s) := by
        ext q; simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
        constructor
        · rintro ⟨hq, hsum⟩
          refine ⟨fun r => ?_, congrArg (t * ·) hsum⟩
          have := hq r; nlinarith
        · rintro ⟨hq, hsum⟩
          have hsum' : ∑ r : Fin t, q r = s := Nat.eq_of_mul_eq_mul_left ht hsum
          refine ⟨fun r => ?_, hsum'⟩
          have : q r ≤ s := hsum' ▸ Finset.single_le_sum (f := q)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
          omega
      rw [hflt]
    · rw [PowerSeries.coeff_expand_of_not_dvd t ht.ne' _ hdvd]
      have hempty : (Fintype.piFinset fun _ : Fin t => Finset.range (n + 1)).filter
            (fun q => t * ∑ r : Fin t, q r = a₂) = ∅ := by
        ext q; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _ h; exact hdvd ⟨∑ r : Fin t, q r, h.symm⟩
      rw [hempty]; simp
  rw [hrhs_eq]
  have hcard : P.card = Fintype.card (Nat.Partition n) := by
    rw [← Finset.card_univ]
    symm
    let Mof : Nat.Partition n → ℕ := fun p => max (partList p).length ((partList p).getD 0 0) + 1
    let cOf : Nat.Partition n → Fin t → ℤ := fun p r => chargeOf (runner (beta (partList p)) r)
    have hMof : ∀ p : Nat.Partition n, IsBetaBounded (beta (partList p)) (t * Mof p) := fun p =>
      isBetaBounded_mono (isBetaBounded_beta (isPartList_partList p)) (Nat.le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ ht))
    have hcle_of : ∀ (p : Nat.Partition n) (r : Fin t), (cOf p r).natAbs ≤ Mof p + 1 := by
      intro p r
      have hrM := isBetaBounded_runner ht (hMof p) r
      dsimp only [cOf]; rw [chargeOf_eq hrM]; dsimp only [betaCharge]
      have hcl : ((Finset.Ico (-((Mof p + 1 : ℕ) : ℤ)) ((Mof p + 1 : ℕ) : ℤ)).filter
          (runner (beta (partList p)) r)).card ≤ 2 * (Mof p + 1) := by
        calc _ ≤ (Finset.Ico (-((Mof p + 1 : ℕ) : ℤ)) ((Mof p + 1 : ℕ) : ℤ)).card := Finset.card_filter_le _ _
          _ = 2 * (Mof p + 1) := by rw [Int.card_Ico]; omega
      omega
    have hq_ex : ∀ (p : Nat.Partition n) (r : Fin t),
        ∃ l : List ℕ, IsPartList l ∧ ∀ k : ℤ, beta l k ↔ betaShift (cOf p r) (runner (beta (partList p)) r) k := by
      intro p r
      have hrM := isBetaBounded_runner ht (hMof p) r
      have hcl := hcle_of p r
      have hR := isBetaBounded_shift (c := cOf p r) hrM
      have hchR : chargeOf (betaShift (cOf p r) (runner (beta (partList p)) r)) = 0 := by
        rw [chargeOf_shift hrM]; dsimp only [cOf]; omega
      exact (exists_unique_partList_of_beta ⟨_, hR⟩ hchR).imp fun _ h => h.1
    let ql : Nat.Partition n → Fin t → List ℕ := fun p r => Classical.choose (hq_ex p r)
    have hql : ∀ p r, IsPartList (ql p r) ∧
        ∀ k : ℤ, beta (ql p r) k ↔ betaShift (cOf p r) (runner (beta (partList p)) r) k :=
      fun p r => Classical.choose_spec (hq_ex p r)
    let mOf : Nat.Partition n → Fin t → ℕ := fun p r => (ql p r).sum
    let qpOf : ∀ (p : Nat.Partition n) (r : Fin t), Nat.Partition (mOf p r) :=
      fun p r => (partListEquiv (mOf p r)).symm ⟨ql p r, (hql p r).1, rfl⟩
    have hwt_of : ∀ p : Nat.Partition n,
        coreQuadWt (cOf p) + (t : ℤ) * ∑ r : Fin t, (mOf p r : ℤ) = (n : ℤ) := by
      intro p
      have hch : chargeOf (beta (partList p)) = 0 := chargeOf_beta (isPartList_partList p)
      have hwd := weight_decomp ht (hMof p) hch (hcle_of p)
      have hM1 := isBetaBounded_mono (hMof p) (show t * Mof p ≤ t * (2 * (Mof p + 1)) by nlinarith)
      have hbd := bounds_of_isBetaBounded_beta (isPartList_partList p) hM1
      have hwtB := betaWtRel_beta (isPartList_partList p) hbd.1 hbd.2
      rw [partList_sum p] at hwtB
      have hwtR : ∀ r : Fin t,
          betaWtRel (betaShift (cOf p r) (runner (beta (partList p)) r)) (2 * (Mof p + 1)) 0 = (mOf p r : ℤ) := by
        intro r
        have hrb := isBetaBounded_runner ht (hMof p) r
        have hcl := hcle_of p r
        have hR : IsBetaBounded (betaShift (cOf p r) (runner (beta (partList p)) r)) (2 * (Mof p + 1)) :=
          isBetaBounded_mono (isBetaBounded_shift (c := cOf p r) hrb) (by omega)
        have hqlb : IsBetaBounded (beta (ql p r)) (2 * (Mof p + 1)) :=
          ⟨fun k hk => ((hql p r).2 k).mpr (hR.1 k hk),
           fun k hk hb => hR.2 k hk (((hql p r).2 k).mp hb)⟩
        have hqbd := bounds_of_isBetaBounded_beta (hql p r).1 hqlb
        have hwtq := betaWtRel_beta (hql p r).1 hqbd.1 hqbd.2
        have heq : betaWtRel (betaShift (cOf p r) (runner (beta (partList p)) r)) (2 * (Mof p + 1)) 0 =
            betaWtRel (beta (ql p r)) (2 * (Mof p + 1)) 0 := by
          dsimp only [betaWtRel]; congr 1
          apply Finset.sum_congr (by ext k; simp only [Finset.mem_filter, (hql p r).2]) (fun _ _ => rfl)
        rw [heq, hwtq]
      rw [hwtB] at hwd
      dsimp only [cOf] at hwd ⊢
      have hrsum : ∑ r : Fin t,
          betaWtRel (betaShift (chargeOf (runner (beta (partList p)) r)) (runner (beta (partList p)) r))
            (2 * (Mof p + 1)) 0 = ∑ r : Fin t, (mOf p r : ℤ) :=
        Finset.sum_congr rfl fun r _ => hwtR r
      rw [hrsum] at hwd
      exact hwd.symm
    let φ : Nat.Partition n → Σ a : ℕ × ℕ, (Fin t → ℤ) × Σ q : Fin t → ℕ, (∀ r : Fin t, Nat.Partition (q r)) :=
      fun p => ⟨((coreQuadWt (cOf p)).toNat, t * ∑ r : Fin t, mOf p r), cOf p, mOf p, qpOf p⟩
    refine Finset.card_bij (fun p _ => φ p) ?_ ?_ ?_
    · intro p _
      have hsum : ∑ r : Fin t, cOf p r = 0 := by
        dsimp only [cOf]; rw [sum_chargeOf_runner ht (hMof p), chargeOf_beta (isPartList_partList p)]
      have hnn := coreQuadWt_nonneg' ht hsum
      have hw := hwt_of p
      have hwt_nat : (coreQuadWt (cOf p)).toNat + t * ∑ r : Fin t, mOf p r = n := by
        have : (coreQuadWt (cOf p)).toNat = coreQuadWt (cOf p) := Int.toNat_of_nonneg hnn
        have : ((coreQuadWt (cOf p)).toNat : ℤ) + (t : ℤ) * ∑ r : Fin t, (mOf p r : ℤ) = (n : ℤ) := by omega
        exact_mod_cast this
      simp only [P, φ, Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_product,
        Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Finset.mem_univ, implies_true, and_true]
      refine ⟨hwt_nat, (mem_coreFinset_iff ht (cOf p)).mpr ⟨hsum, (Int.toNat_of_nonneg hnn).symm⟩, ?_⟩
      intro r
      have hle : mOf p r ≤ ∑ s : Fin t, mOf p s :=
        Finset.single_le_sum (f := mOf p) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
      nlinarith
    · intro p₁ _ p₂ _ heq
      have h1 : φ p₁ = φ p₂ := heq
      have hc_eq : cOf p₁ = cOf p₂ := by
        have := congrArg (fun x => x.2.1) h1; exact this
      have hm_eq : mOf p₁ = mOf p₂ := by
        have := congrArg (fun x => x.2.2.1) h1; exact this
      have hql_eq : ∀ r : Fin t, ql p₁ r = ql p₂ r := by
        intro r
        have hqp_eq : HEq (qpOf p₁ r) (qpOf p₂ r) := by
          have := congrArg (fun x => x.2.2) h1
          have hdep : ∀ (q₁ q₂ : Fin t → ℕ) (f₁ : ∀ r, Nat.Partition (q₁ r)) (f₂ : ∀ r, Nat.Partition (q₂ r)),
              (⟨q₁, f₁⟩ : Σ q : Fin t → ℕ, ∀ r, Nat.Partition (q r)) = ⟨q₂, f₂⟩ →
              HEq (f₁ r) (f₂ r) := by intro q₁ q₂ f₁ f₂ h; cases h; exact HEq.rfl
          exact hdep _ _ _ _ this
        have hlist_eq : ∀ (m₁ m₂ : ℕ) (a₁ : Nat.Partition m₁) (a₂ : Nat.Partition m₂),
            m₁ = m₂ → HEq a₁ a₂ → partList a₁ = partList a₂ := by
          intro m₁ m₂ a₁ a₂ hm ha; subst hm; cases eq_of_heq ha; rfl
        have hpl1 : partList (qpOf p₁ r) = ql p₁ r :=
          congrArg Subtype.val ((partListEquiv (mOf p₁ r)).apply_symm_apply ⟨ql p₁ r, (hql p₁ r).1, rfl⟩)
        have hpl2 : partList (qpOf p₂ r) = ql p₂ r :=
          congrArg Subtype.val ((partListEquiv (mOf p₂ r)).apply_symm_apply ⟨ql p₂ r, (hql p₂ r).1, rfl⟩)
        rw [← hpl1, ← hpl2]
        exact hlist_eq _ _ _ _ (congrFun hm_eq r) hqp_eq
      have hbeq : ∀ x : ℤ, beta (partList p₁) x ↔ beta (partList p₂) x := by
        intro x
        set k := (intDivMod ht x).1
        set r := (intDivMod ht x).2
        have hsp := intDivMod_spec ht x
        have h1' := (hql p₁ r).2 (k - cOf p₁ r)
        have h2' := (hql p₂ r).2 (k - cOf p₂ r)
        rw [hql_eq r, hc_eq] at h1'
        have hi := h1'.symm.trans h2'
        dsimp only [betaShift, runner] at hi
        rw [show k - cOf p₂ r + cOf p₂ r = k by ring] at hi
        rw [← hsp]; exact hi
      have hM := max (Mof p₁) (Mof p₂)
      have hB1 := isBetaBounded_mono (hMof p₁) (Nat.mul_le_mul_left t (le_max_left (Mof p₁) (Mof p₂)))
      obtain ⟨_, _, huniq⟩ := exists_unique_partList_of_beta ⟨t * max (Mof p₁) (Mof p₂), hB1⟩ (chargeOf_beta (isPartList_partList p₁))
      have hpl_eq : partList p₁ = partList p₂ :=
        (huniq (partList p₁) ⟨isPartList_partList p₁, fun _ => Iff.rfl⟩).trans
        (huniq (partList p₂) ⟨isPartList_partList p₂, fun x => (hbeq x).symm⟩).symm
      exact (partListEquiv n).injective (Subtype.ext hpl_eq)
    · rintro ⟨⟨a₁, a₂⟩, c, q, qp⟩ hmem
      simp only [P, Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_product,
        Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Finset.mem_univ, implies_true, and_true] at hmem
      obtain ⟨ha, hc_mem, _, hq_wt⟩ := hmem
      obtain ⟨hc_sum, hc_wt⟩ := (mem_coreFinset_iff ht c).mp hc_mem
      let B : ℤ → Prop := fun x =>
        beta (partList (qp (intDivMod ht x).2)) ((intDivMod ht x).1 - c (intDivMod ht x).2)
      let M : ℕ := Finset.univ.sup (fun r : Fin t =>
        (c r).natAbs + max (partList (qp r)).length ((partList (qp r)).getD 0 0)) + 1
      have hM_ge : ∀ r : Fin t,
          (c r).natAbs + max (partList (qp r)).length ((partList (qp r)).getD 0 0) < M := fun r => by
        have := Finset.le_sup (f := fun r : Fin t =>
          (c r).natAbs + max (partList (qp r)).length ((partList (qp r)).getD 0 0)) (Finset.mem_univ r)
        omega
      have hB_bd : IsBetaBounded B (t * M) := by
        constructor
        · intro x hx
          dsimp only [B]
          have hsp := intDivMod_spec ht x
          have hr_ge : (0 : ℤ) ≤ ((intDivMod ht x).2.val : ℤ) := by omega
          push_cast at hx
          have hk_lt : (intDivMod ht x).1 < -(M : ℤ) := by nlinarith
          have hmg := hM_ge (intDivMod ht x).2
          exact (isBetaBounded_beta (isPartList_partList (qp (intDivMod ht x).2))).1 _ (by omega)
        · intro x hx
          dsimp only [B]
          have hsp := intDivMod_spec ht x
          have hr_lt : ((intDivMod ht x).2.val : ℤ) < (t : ℤ) := by omega
          push_cast at hx
          have hk_ge : (M : ℤ) ≤ (intDivMod ht x).1 := by nlinarith
          have hmg := hM_ge (intDivMod ht x).2
          exact (isBetaBounded_beta (isPartList_partList (qp (intDivMod ht x).2))).2 _ (by omega)
      have hrun : ∀ r : Fin t, runner B r = betaShift (-c r) (beta (partList (qp r))) := by
        intro r; funext k; apply propext
        change B ((t : ℤ) * k + (r.val : ℤ)) ↔ beta (partList (qp r)) (k + -c r)
        dsimp only [B]; rw [intDivMod_apply ht k r, sub_eq_add_neg]
      have hch_r : ∀ r : Fin t, chargeOf (runner B r) = c r := by
        intro r; rw [hrun r]
        have hqb := isBetaBounded_beta (isPartList_partList (qp r))
        rw [chargeOf_shift hqb (-c r), chargeOf_beta (isPartList_partList (qp r))]; ring
      have hch : chargeOf B = 0 := by
        rw [← sum_chargeOf_runner ht hB_bd]; simp_rw [hch_r]; exact hc_sum
      have hcle : ∀ r : Fin t, (chargeOf (runner B r)).natAbs ≤ M + 1 := fun r => by
        rw [hch_r r]; have := hM_ge r; omega
      have hwd := weight_decomp ht hB_bd hch hcle
      have hwt_r : ∀ r : Fin t,
          betaWtRel (betaShift (chargeOf (runner B r)) (runner B r)) (2 * (M + 1)) 0 = (q r : ℤ) := by
        intro r
        rw [hch_r r, hrun r]
        have hsh : betaShift (c r) (betaShift (-c r) (beta (partList (qp r)))) = beta (partList (qp r)) := by
          funext k; dsimp only [betaShift]; congr 1; ring
        rw [hsh]
        have hmg := hM_ge r
        have hwtq := betaWtRel_beta (isPartList_partList (qp r)) (M := 2 * (M + 1)) (by omega) (by omega)
        rw [hwtq, partList_sum (qp r)]
      simp_rw [hwt_r, hch_r] at hwd
      obtain ⟨l, ⟨hl, hbl⟩, _⟩ := exists_unique_partList_of_beta ⟨t * M, hB_bd⟩ hch
      have hM1 := isBetaBounded_mono hB_bd (show t * M ≤ t * (2 * (M + 1)) by nlinarith)
      have hMl : IsBetaBounded (beta l) (t * (2 * (M + 1))) :=
        ⟨fun x hx => (hbl x).mpr (hM1.1 x hx), fun x hx hb => hM1.2 x hx ((hbl x).mp hb)⟩
      have hbdl := bounds_of_isBetaBounded_beta hl hMl
      have hwtl := betaWtRel_beta hl hbdl.1 hbdl.2
      have heq_wt : betaWtRel B (t * (2 * (M + 1))) 0 = betaWtRel (beta l) (t * (2 * (M + 1))) 0 := by
        dsimp only [betaWtRel]; congr 1
        apply Finset.sum_congr (by ext x; simp only [Finset.mem_filter, hbl]) (fun _ _ => rfl)
      have hlsum : l.sum = n := by
        rw [heq_wt, hwtl] at hwd
        have hsum_cast : coreQuadWt c + (t : ℤ) * ∑ r : Fin t, (q r : ℤ) = (n : ℤ) := by
          rw [hc_wt]; exact_mod_cast (by omega : a₁ + t * ∑ r : Fin t, q r = n)
        rw [← hwd] at hsum_cast
        exact_mod_cast hsum_cast
      let p : Nat.Partition n := (partListEquiv n).symm ⟨l, hl, hlsum⟩
      have hpl : partList p = l := congrArg Subtype.val ((partListEquiv n).apply_symm_apply ⟨l, hl, hlsum⟩)
      have hc_eq : cOf p = c := by
        ext r; dsimp only [cOf]; rw [hpl]
        have hr_eq : runner (beta l) r = runner B r := by
          funext k; dsimp only [runner]; exact propext (hbl _)
        rw [hr_eq, hch_r r]
      have hql_eq : ∀ r : Fin t, ql p r = partList (qp r) := by
        intro r
        have h1 := (hql p r).1
        have h2 := (hql p r).2
        have hsh_eq : ∀ k : ℤ, betaShift (cOf p r) (runner (beta (partList p)) r) k ↔ beta (partList (qp r)) k := by
          intro k; rw [hc_eq, hpl]
          dsimp only [betaShift, runner]
          rw [hbl]
          change runner B r (k + c r) ↔ beta (partList (qp r)) k
          rw [congrFun (hrun r) (k + c r)]; dsimp only [betaShift]; ring
        have hiff : ∀ k : ℤ, beta (ql p r) k ↔ beta (partList (qp r)) k := fun k => (h2 k).trans (hsh_eq k)
        obtain ⟨_, _, huniq⟩ := exists_unique_partList_of_beta ⟨_, isBetaBounded_beta (isPartList_partList (qp r))⟩
          (chargeOf_beta (isPartList_partList (qp r)))
        exact (huniq (ql p r) ⟨h1, hiff⟩).trans
          (huniq (partList (qp r)) ⟨isPartList_partList (qp r), fun _ => Iff.rfl⟩).symm
      have hm_eq : mOf p = q := by
        ext r; dsimp only [mOf]; rw [hql_eq r, partList_sum (qp r)]
      refine ⟨p, Finset.mem_univ p, ?_⟩
      dsimp only [φ]
      have ha_eq : ((coreQuadWt (cOf p)).toNat, t * ∑ r : Fin t, mOf p r) = (a₁, a₂) := by
        rw [hc_eq, hm_eq, hc_wt, hq_wt]; simp
      have hpair_eq : ∀ (a₁' a₂' : ℕ × ℕ) (c' : Fin t → ℤ) (c'' : Fin t → ℤ)
          (m' m'' : Fin t → ℕ) (f' : ∀ r, Nat.Partition (m' r)) (f'' : ∀ r, Nat.Partition (m'' r)),
          a₁' = a₂' → c' = c'' → m' = m'' →
          (∀ r, partList (f' r) = partList (f'' r)) →
          (⟨a₁', c', m', f'⟩ : Σ a : ℕ × ℕ, (Fin t → ℤ) × Σ q : Fin t → ℕ, ∀ r, Nat.Partition (q r)) =
            ⟨a₂', c'', m'', f''⟩ := by
        rintro a _ c _ m _ f' f'' rfl rfl rfl hf
        congr 1; congr 1; congr 1; funext r
        exact (partListEquiv (m r)).injective (Subtype.ext (hf r))
      exact hpair_eq _ _ _ _ _ _ _ _ ha_eq hc_eq hm_eq fun r => by
        have hpl1 : partList (qpOf p r) = ql p r :=
          congrArg Subtype.val ((partListEquiv (mOf p r)).apply_symm_apply ⟨ql p r, (hql p r).1, rfl⟩)
        rw [hpl1, hql_eq r]
  exact_mod_cast hcard

/-- Truncated `t`-core generating function identity:
`(coreGenFun t * ∏_{k<N} (1 - X^(k+1))).coeff d = (∏_{k<N} (1 - X^(t*(k+1)))^t).coeff d` for `d ≤ N`. -/
lemma coreGenFun_mul_prod_coeff {t N d : ℕ} (ht : 0 < t) (hd : d ≤ N) :
    (coreGenFun t * ∏ k ∈ Finset.range N, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (k + 1))).coeff d =
      (∏ k ∈ Finset.range N, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (t * (k + 1))) ^ t).coeff d := by
  let Q : PowerSeries ℚ := ∏ k ∈ Finset.range N, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (k + 1))
  let R : PowerSeries ℚ := ∏ k ∈ Finset.range N, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (t * (k + 1)))
  have hR_eq : PowerSeries.expand t ht.ne' Q = R := by
    dsimp only [Q, R]
    rw [map_prod]
    apply Finset.prod_congr rfl; intro k _
    rw [map_sub, map_one, map_pow, PowerSeries.expand_X, ← pow_mul]
  have hPQ : ∀ j ≤ N, (partGenFun * Q).coeff j = (1 : PowerSeries ℚ).coeff j :=
    fun j hj => partGenFun_mul_prod_coeff hj
  have hER : ∀ j ≤ N, (PowerSeries.expand t ht.ne' partGenFun * R).coeff j = (1 : PowerSeries ℚ).coeff j := by
    intro j hj
    rw [← hR_eq, ← map_mul]
    by_cases hdvd : t ∣ j
    · obtain ⟨s, rfl⟩ := hdvd
      rw [PowerSeries.coeff_expand_mul, hPQ s (by nlinarith)]
      simp [PowerSeries.coeff_one, ht.ne']
    · rw [PowerSeries.coeff_expand_of_not_dvd t ht.ne' _ hdvd, PowerSeries.coeff_one, if_neg]
      intro h0; subst h0; exact hdvd (dvd_zero t)
  have hER_pow : ∀ j ≤ N, ((PowerSeries.expand t ht.ne' partGenFun * R) ^ t).coeff j = (1 : PowerSeries ℚ).coeff j := by
    simpa [one_pow] using coeff_pow_congr_le hER t
  have hstep1 : (coreGenFun t * Q).coeff d =
      ((coreGenFun t * Q) * (PowerSeries.expand t ht.ne' partGenFun * R) ^ t).coeff d := by
    have := coeff_mul_congr_le (f₁ := coreGenFun t * Q) (f₂ := coreGenFun t * Q)
      (g₁ := 1) (g₂ := (PowerSeries.expand t ht.ne' partGenFun * R) ^ t)
      (fun _ _ => rfl) (fun j hj => (hER_pow j hj).symm) d hd
    simpa using this
  have hrearr : (coreGenFun t * Q) * (PowerSeries.expand t ht.ne' partGenFun * R) ^ t =
      (partGenFun * Q) * R ^ t := by
    rw [mul_pow, show (coreGenFun t * Q) * ((PowerSeries.expand t ht.ne' partGenFun) ^ t * R ^ t) = ((coreGenFun t * (PowerSeries.expand t ht.ne' partGenFun) ^ t) * Q) * R ^ t by ring, coreGenFun_mul_expand_partGenFun_pow ht]
  have hstep2 : ((partGenFun * Q) * R ^ t).coeff d = (R ^ t).coeff d := by
    have := coeff_mul_congr_le (f₁ := partGenFun * Q) (f₂ := 1)
      (g₁ := R ^ t) (g₂ := R ^ t) hPQ (fun _ _ => rfl) d hd
    simpa using this
  have hRt : R ^ t = ∏ k ∈ Finset.range N, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (t * (k + 1))) ^ t :=
    (Finset.prod_pow _ _ _).symm
  rw [show (coreGenFun t * ∏ k ∈ Finset.range N, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (k + 1))) =
      coreGenFun t * Q from rfl, hstep1, hrearr, hstep2, hRt]

end CoreGenFun


namespace Macdonald

open Complex Filter Topology
open scoped BigOperators Real

/-- `e2pi z = exp(2πiz)`. -/
noncomputable def e2pi (z : ℂ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * z)

lemma e2pi_ne_zero (z : ℂ) : e2pi z ≠ 0 := Complex.exp_ne_zero _
lemma e2pi_zero : e2pi 0 = 1 := by simp [e2pi]
lemma e2pi_add (a b : ℂ) : e2pi (a + b) = e2pi a * e2pi b := by
  dsimp only [e2pi]; rw [mul_add, Complex.exp_add]
lemma e2pi_neg (a : ℂ) : e2pi (-a) = (e2pi a)⁻¹ := by
  dsimp only [e2pi]; rw [mul_neg, Complex.exp_neg]
lemma e2pi_sub (a b : ℂ) : e2pi (a - b) = e2pi a / e2pi b := by
  rw [sub_eq_add_neg, e2pi_add, e2pi_neg, div_eq_mul_inv]
lemma e2pi_int (k : ℤ) : e2pi (k : ℂ) = 1 := by
  dsimp only [e2pi]
  have : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I]
lemma e2pi_one : e2pi 1 = 1 := by simpa using e2pi_int 1
lemma e2pi_int_mul (m : ℤ) (z : ℂ) : e2pi ((m : ℂ) * z) = e2pi z ^ m := by
  dsimp only [e2pi]
  have : 2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) * z) = (m : ℂ) * (2 * Real.pi * Complex.I * z) := by ring
  rw [this, Complex.exp_int_mul]
lemma e2pi_nat_mul (m : ℕ) (z : ℂ) : e2pi ((m : ℂ) * z) = e2pi z ^ m := by
  simpa using e2pi_int_mul (m : ℤ) z
lemma e2pi_eq_one_iff (z : ℂ) : e2pi z = 1 ↔ ∃ k : ℤ, z = (k : ℂ) := by
  dsimp only [e2pi]
  rw [Complex.exp_eq_one_iff]
  have hne : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, mul_left_cancel₀ hne ?_⟩
    rw [hk]; ring
  · rintro ⟨k, rfl⟩; exact ⟨k, by ring⟩
lemma norm_e2pi (z : ℂ) : ‖e2pi z‖ = Real.exp (-2 * Real.pi * z.im) := by
  dsimp only [e2pi]; rw [Complex.norm_exp]
  congr 1
  have : (2 * (Real.pi : ℂ) * Complex.I * z) = ((2 * Real.pi : ℝ) : ℂ) * (z * Complex.I) := by
    push_cast; ring
  rw [this, Complex.re_ofReal_mul, Complex.mul_I_re]; ring
lemma hasDerivAt_e2pi (z : ℂ) : HasDerivAt e2pi (2 * Real.pi * Complex.I * e2pi z) z := by
  have h : HasDerivAt (fun w : ℂ => 2 * (Real.pi : ℂ) * Complex.I * w) (2 * (Real.pi : ℂ) * Complex.I) z := by
    simpa using (hasDerivAt_id z).const_mul (2 * (Real.pi : ℂ) * Complex.I)
  have hc : HasDerivAt e2pi (cexp (2 * (Real.pi : ℂ) * Complex.I * z) * (2 * (Real.pi : ℂ) * Complex.I)) z :=
    h.cexp
  convert hc using 1; dsimp only [e2pi]; ring
lemma differentiable_e2pi : Differentiable ℂ e2pi := fun z => (hasDerivAt_e2pi z).differentiableAt
lemma continuous_e2pi : Continuous e2pi := differentiable_e2pi.continuous

/-- Balanced integer vectors of length `t`. -/
abbrev BalVec (t : ℕ) := {c : Fin t → ℤ // ∑ r : Fin t, c r = 0}

/-- Pairs `(r, s)` in `Fin t` with `r < s`. -/
def pairsLt (t : ℕ) : Finset (Fin t × Fin t) :=
  (Finset.univ ×ˢ Finset.univ).filter fun p => p.1.val < p.2.val

lemma mem_pairsLt {t : ℕ} {p : Fin t × Fin t} : p ∈ pairsLt t ↔ p.1.val < p.2.val := by
  simp [pairsLt]

lemma card_pairsLt (t : ℕ) : 2 * (pairsLt t).card = t * (t - 1) := by
  let U : Finset (Fin t × Fin t) := Finset.univ ×ˢ Finset.univ
  have hpart : U.card =
      (pairsLt t).card + (U.filter (fun p => p.2.val < p.1.val)).card +
      (U.filter (fun p => p.1.val = p.2.val)).card := by
    have hU : U = (pairsLt t ∪ U.filter (fun p => p.2.val < p.1.val)) ∪ U.filter (fun p => p.1.val = p.2.val) := by
      ext ⟨r, s⟩
      simp only [U, pairsLt, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      constructor
      · intro _; rcases lt_trichotomy r.val s.val with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
        · exact Or.inl (Or.inr h)
      · intro _; trivial
    have hd1 : Disjoint (pairsLt t) (U.filter (fun p => p.2.val < p.1.val)) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [pairsLt, U, Finset.mem_filter] at h1 h2; omega
    have hd2 : Disjoint (pairsLt t ∪ U.filter (fun p => p.2.val < p.1.val))
        (U.filter (fun p => p.1.val = p.2.val)) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [pairsLt, U, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
    conv_lhs => rw [hU]
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  have hswap : (U.filter (fun p => p.2.val < p.1.val)).card = (pairsLt t).card :=
    Finset.card_bij (fun p _ => (p.2, p.1))
      (fun p hp => by simp only [U, pairsLt, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢; exact hp)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h => by cases h; rfl)
      (fun p hp => ⟨(p.2, p.1), by simp only [U, pairsLt, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢; exact hp, rfl⟩)
  have hdiag : (U.filter (fun p => p.1.val = p.2.val)).card = t := by
    have hbij : (U.filter (fun p => p.1.val = p.2.val)).card = (Finset.univ : Finset (Fin t)).card :=
      Finset.card_bij (fun p _ => p.1)
        (fun _ _ => Finset.mem_univ _)
        (fun ⟨r₁, s₁⟩ h₁ ⟨r₂, s₂⟩ h₂ heq => by
          simp only [U, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at h₁ h₂
          exact Prod.ext heq (Fin.ext (by change s₁.val = s₂.val; rw [← h₁, ← h₂]; exact congrArg Fin.val heq)))
        (fun r _ => ⟨(r, r), by simp [U], rfl⟩)
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have htot : U.card = t * t := by simp [U]
  rw [htot, hswap, hdiag] at hpart
  have : t * t = t * (t - 1) + t := by
    cases t with
    | zero => simp
    | succ n => rw [Nat.add_sub_cancel, Nat.mul_succ]
  omega

/-- Gaussian summability over `ℤ`. -/
lemma summable_gaussian_int {α : ℝ} (hα : 0 < α) (β : ℝ) :
    Summable (fun k : ℤ => Real.exp (-α * (k : ℝ) ^ 2 + β * |(k : ℝ)|)) := by
  have hnat : Summable (fun n : ℕ => Real.exp (-α * (n : ℝ) ^ 2 + |β| * (n : ℝ))) := by
    have hgeom : Summable (fun n : ℕ => Real.exp (-α / 2) ^ n) :=
      summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
    refine Summable.of_norm_bounded_eventually (g := fun n : ℕ => Real.exp (-α / 2) ^ n) hgeom ?_
    let N : ℕ := Nat.ceil ((|β| + α / 2) / α) + 1
    rw [Nat.cofinite_eq_atTop]; refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hN : (|β| + α / 2) / α ≤ (n : ℝ) := by
      have h1 := Nat.le_ceil ((|β| + α / 2) / α)
      have h2 : (Nat.ceil ((|β| + α / 2) / α) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : Nat.ceil ((|β| + α / 2) / α) ≤ n)
      linarith
    have hmul : |β| + α / 2 ≤ α * (n : ℝ) := by
      have := (div_le_iff₀ hα).mp hN; linarith
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  apply summable_int_iff_summable_nat_and_neg.mpr; constructor
  · refine hnat.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) fun n => ?_
    apply Real.exp_le_exp.mpr
    have : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (Nat.cast_nonneg n)
    push_cast; rw [this]
    have := le_abs_self β; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  · refine hnat.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) fun n => ?_
    apply Real.exp_le_exp.mpr
    have : |(-(n : ℝ))| = (n : ℝ) := by rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg n)]
    push_cast; rw [this]
    have := le_abs_self β; nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-- Product summability over `Fin t → ℤ`. -/
lemma summable_prod_pi_fin {f : ℤ → ℝ} (hnn : ∀ x, 0 ≤ f x) (hf : Summable f) :
    ∀ t : ℕ, Summable (fun c : Fin t → ℤ => ∏ j : Fin t, f (c j)) := by
  intro t
  induction t with
  | zero =>
    refine ⟨1, ?_⟩
    have huniq : ∀ c : Fin 0 → ℤ, c = Fin.elim0 := fun c => funext fun i => Fin.elim0 i
    have hs := hasSum_single (Fin.elim0 : Fin 0 → ℤ) (f := fun c : Fin 0 → ℤ => ∏ j : Fin 0, f (c j)) fun c hc => absurd (huniq c) hc
    simp only [Fin.prod_univ_zero] at hs ⊢; exact hs
  | succ t ih =>
    have hnn_t : ∀ c : Fin t → ℤ, 0 ≤ ∏ j : Fin t, f (c j) :=
      fun c => Finset.prod_nonneg fun j _ => hnn (c j)
    have hpair : Summable (fun p : ℤ × (Fin t → ℤ) => f p.1 * ∏ j : Fin t, f (p.2 j)) :=
      (summable_prod_of_nonneg (fun p : ℤ × (Fin t → ℤ) => mul_nonneg (hnn p.1) (hnn_t p.2))).mpr
        ⟨fun x => ih.mul_left (f x), by simp_rw [tsum_mul_left]; exact hf.mul_right _⟩
    have hinj : Function.Injective (fun c : Fin (t + 1) → ℤ => (c 0, fun j : Fin t => c j.succ)) := by
      intro c₁ c₂ h
      have h0 : c₁ 0 = c₂ 0 := congrArg Prod.fst h
      have hs : ∀ j : Fin t, c₁ j.succ = c₂ j.succ := fun j => congrFun (congrArg Prod.snd h) j
      ext i; exact Fin.cases h0 hs i
    exact (hpair.comp_injective hinj).congr fun c => (Fin.prod_univ_succ (fun j => f (c j))).symm

/-- Lower bound on `coreQuadWt c` for `t ≥ 2`: `∑ r, c r ^ 2 - t^3 ≤ 2 * coreQuadWt c`. -/
lemma coreQuadWt_lower_bound {t : ℕ} (ht2 : 2 ≤ t) {c : Fin t → ℤ}
    (hsum : ∑ r : Fin t, c r = 0) :
    ∑ r : Fin t, (c r) ^ 2 - (t : ℤ) ^ 3 ≤ 2 * coreQuadWt c := by
  have h2 := coreQuadWt_eq_sum c hsum
  have hmul2 : 2 * coreQuadWt c = ∑ r : Fin t, ((t : ℤ) * (c r) ^ 2 + 2 * (r.val : ℤ) * c r) := by
    rw [h2, Finset.mul_sum]
    have hstep : ∑ r : Fin t, 2 * ((t : ℤ) * (c r * (c r - 1)) / 2 + (r.val : ℤ) * c r) =
        ∑ r : Fin t, ((t : ℤ) * (c r) ^ 2 + 2 * (r.val : ℤ) * c r - (t : ℤ) * c r) := by
      apply Finset.sum_congr rfl; intro r _
      have hdvd : (2 : ℤ) ∣ c r * (c r - 1) := by
        have : c r % 2 = 0 ∨ c r % 2 = 1 := by omega
        rcases this with h | h <;> exact Int.dvd_of_emod_eq_zero (by
          have hd : c r = 2 * (c r / 2) + c r % 2 := (Int.mul_ediv_add_emod (c r) 2).symm
          rw [hd, h]; ring_nf; omega)
      have hcancel := Int.mul_ediv_cancel' (dvd_mul_of_dvd_right hdvd (t : ℤ))
      linarith
    rw [hstep, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_zero, sub_zero]
  rw [hmul2]
  have hterm : ∀ r : Fin t, (c r) ^ 2 - (t : ℤ) ^ 2 ≤ (t : ℤ) * (c r) ^ 2 + 2 * (r.val : ℤ) * c r := by
    intro r
    have hr : (0 : ℤ) ≤ (r.val : ℤ) ∧ (r.val : ℤ) < (t : ℤ) := ⟨by omega, by omega⟩
    have ht' : (2 : ℤ) ≤ (t : ℤ) := by omega
    have hsq : 0 ≤ (|c r| - (t : ℤ)) ^ 2 := sq_nonneg _
    have habs : -|c r| ≤ c r ∧ c r ≤ |c r| := ⟨neg_abs_le _, le_abs_self _⟩
    have hcsq : (c r) ^ 2 = |c r| ^ 2 := (sq_abs _).symm
    nlinarith
  calc ∑ r : Fin t, (c r) ^ 2 - (t : ℤ) ^ 3
      = ∑ r : Fin t, ((c r) ^ 2 - (t : ℤ) ^ 2) := by rw [Finset.sum_sub_distrib]; simp; ring
    _ ≤ ∑ r : Fin t, ((t : ℤ) * (c r) ^ 2 + 2 * (r.val : ℤ) * c r) :=
        Finset.sum_le_sum fun r _ => hterm r

/-- Master Gaussian summability over `BalVec t`. -/
lemma summable_balVec_master {t : ℕ} (ht2 : 2 ≤ t) {τ : ℂ} (hτ : 0 < τ.im) (C : ℝ) :
    Summable (fun c : BalVec t =>
      ‖e2pi τ‖ ^ (coreQuadWt c.1).toNat *
      Real.exp (C * ∑ r : Fin t, |(c.1 r : ℝ)|)) := by
  have hα : 0 < Real.pi * τ.im := mul_pos Real.pi_pos hτ
  have hprod_sum : Summable (fun c : Fin t → ℤ =>
      ∏ r : Fin t, Real.exp (-(Real.pi * τ.im) * (c r : ℝ) ^ 2 + C * |(c r : ℝ)|)) :=
    summable_prod_pi_fin (fun _ => (Real.exp_pos _).le) (summable_gaussian_int hα C) t
  have hdom : Summable (fun c : BalVec t =>
      Real.exp (Real.pi * τ.im * (t : ℝ) ^ 3) *
      ∏ r : Fin t, Real.exp (-(Real.pi * τ.im) * (c.1 r : ℝ) ^ 2 + C * |(c.1 r : ℝ)|)) :=
    (hprod_sum.comp_injective Subtype.val_injective).mul_left _
  refine hdom.of_nonneg_of_le (fun _ => mul_nonneg (pow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le) ?_
  intro c
  have hnn : 0 ≤ coreQuadWt c.1 := coreQuadWt_nonneg' (by omega) c.2
  rw [norm_e2pi, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_sum, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hlbR : ∑ r : Fin t, (c.1 r : ℝ) ^ 2 - (t : ℝ) ^ 3 ≤ 2 * (coreQuadWt c.1 : ℝ) := by
    exact_mod_cast coreQuadWt_lower_bound ht2 c.2
  have htoNat : ((coreQuadWt c.1).toNat : ℝ) = (coreQuadWt c.1 : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hnn
  rw [htoNat, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  nlinarith

/-- Quadratic weight shift identity for `c' = c + m (e_a - e_b)`. -/
lemma coreQuadWt_shift_pair {t : ℕ} (c : Fin t → ℤ) (hsum : ∑ r : Fin t, c r = 0)
    (a b : Fin t) (hab : a ≠ b) (m : ℤ) :
    let c' := Function.update (Function.update c a (c a + m)) b (c b - m)
    (∑ r : Fin t, c' r = 0) ∧
    coreQuadWt c' - coreQuadWt c =
      m * ((t : ℤ) * (c a - c b) + ((a.val : ℤ) - (b.val : ℤ))) + (t : ℤ) * m ^ 2 := by
  intro c'
  have hc'_eq : ∀ r : Fin t, c' r = c r + (if r = a then m else 0) - (if r = b then m else 0) := by
    intro r; dsimp only [c']
    by_cases hrb : r = b
    · subst hrb; simp [Ne.symm hab]
    · by_cases hra : r = a
      · subst hra; simp [hab]
      · simp [hra, hrb]
  have hsum' : ∑ r : Fin t, c' r = 0 := by
    simp_rw [hc'_eq, Finset.sum_sub_distrib, Finset.sum_add_distrib, hsum]; simp
  refine ⟨hsum', ?_⟩
  have h2eq : ∀ d : Fin t → ℤ, ∑ r : Fin t, d r = 0 →
      2 * coreQuadWt d = ∑ r : Fin t, ((t : ℤ) * (d r) ^ 2 + 2 * (r.val : ℤ) * d r) := by
    intro d hd
    rw [coreQuadWt_eq_sum d hd, Finset.mul_sum]
    have hstep : ∑ r : Fin t, 2 * ((t : ℤ) * (d r * (d r - 1)) / 2 + (r.val : ℤ) * d r) =
        ∑ r : Fin t, ((t : ℤ) * (d r) ^ 2 + 2 * (r.val : ℤ) * d r - (t : ℤ) * d r) := by
      apply Finset.sum_congr rfl; intro r _
      have hdvd : (2 : ℤ) ∣ d r * (d r - 1) := by
        have : d r % 2 = 0 ∨ d r % 2 = 1 := by omega
        rcases this with h | h <;> exact Int.dvd_of_emod_eq_zero (by
          have hd' : d r = 2 * (d r / 2) + d r % 2 := (Int.mul_ediv_add_emod (d r) 2).symm
          rw [hd', h]; ring_nf; omega)
      have hcancel := Int.mul_ediv_cancel' (dvd_mul_of_dvd_right hdvd (t : ℤ))
      linarith
    rw [hstep, Finset.sum_sub_distrib, ← Finset.mul_sum, hd, mul_zero, sub_zero]
  have hdiff : 2 * (coreQuadWt c' - coreQuadWt c) =
      ∑ r : Fin t, (((t : ℤ) * (c' r) ^ 2 + 2 * (r.val : ℤ) * c' r) -
        ((t : ℤ) * (c r) ^ 2 + 2 * (r.val : ℤ) * c r)) := by
    rw [mul_sub, h2eq c' hsum', h2eq c hsum, ← Finset.sum_sub_distrib]
  have hterm : ∀ r : Fin t,
      ((t : ℤ) * (c' r) ^ 2 + 2 * (r.val : ℤ) * c' r) -
        ((t : ℤ) * (c r) ^ 2 + 2 * (r.val : ℤ) * c r) =
      (if r = a then (t : ℤ) * (2 * m * c a + m ^ 2) + 2 * (a.val : ℤ) * m else 0) +
      (if r = b then (t : ℤ) * (-2 * m * c b + m ^ 2) - 2 * (b.val : ℤ) * m else 0) := by
    intro r; rw [hc'_eq r]
    by_cases hrb : r = b
    · subst hrb; simp [Ne.symm hab]; ring
    · by_cases hra : r = a
      · subst hra; simp [hab]; ring
      · simp [hra, hrb]
  simp_rw [hterm, Finset.sum_add_distrib] at hdiff
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true] at hdiff
  linarith

/-- Summand of the Macdonald numerator `A(u)`. -/
noncomputable def A_summand {t : ℕ} (_ht : 0 < t) (τ : ℂ) (u : Fin t → ℂ)
    (p : BalVec t × Equiv.Perm (Fin t)) : ℂ :=
  e2pi ((coreQuadWt p.1.1 : ℂ) * τ) *
    ((Equiv.Perm.sign p.2 : ℤˣ) : ℂ) *
    ∏ l : Fin t, e2pi (((t : ℤ) * p.1.1 l + (l.val : ℤ) : ℤ) * u (p.2 l))

/-- Macdonald numerator `A(u)`. -/
noncomputable def A_func {t : ℕ} (ht : 0 < t) (τ : ℂ) (u : Fin t → ℂ) : ℂ :=
  ∑' p : BalVec t × Equiv.Perm (Fin t), A_summand ht τ u p

lemma norm_A_summand_le {t : ℕ} (ht : 0 < t) {τ : ℂ} {u : Fin t → ℂ} {S : ℝ}
    (_hS : 0 ≤ S) (hu : ∀ j : Fin t, |(u j).im| ≤ S)
    (p : BalVec t × Equiv.Perm (Fin t)) :
    ‖A_summand ht τ u p‖ ≤
      Real.exp (2 * Real.pi * S * (t : ℝ) ^ 2) *
        (‖e2pi τ‖ ^ (coreQuadWt p.1.1).toNat *
          Real.exp ((2 * Real.pi * S * (t : ℝ)) * ∑ l : Fin t, |(p.1.1 l : ℝ)|)) := by
  dsimp only [A_summand]
  have hnn : 0 ≤ coreQuadWt p.1.1 := coreQuadWt_nonneg' ht p.1.2
  have hq : ‖e2pi ((coreQuadWt p.1.1 : ℂ) * τ)‖ = ‖e2pi τ‖ ^ (coreQuadWt p.1.1).toNat := by
    have h1 : e2pi ((coreQuadWt p.1.1 : ℂ) * τ) = e2pi τ ^ (coreQuadWt p.1.1).toNat := by
      have := e2pi_int_mul (coreQuadWt p.1.1) τ
      rw [show coreQuadWt p.1.1 = ((coreQuadWt p.1.1).toNat : ℤ) from (Int.toNat_of_nonneg hnn).symm,
          zpow_natCast] at this
      simpa [Int.toNat_of_nonneg hnn] using this
    rw [h1, norm_pow]
  have hsgn : ‖((Equiv.Perm.sign p.2 : ℤˣ) : ℂ)‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign p.2) with h | h <;> simp [h]
  rw [norm_mul, norm_mul, hq, hsgn, mul_one, norm_prod]
  have hprod_le : ∏ l : Fin t, ‖e2pi (((t : ℤ) * p.1.1 l + (l.val : ℤ) : ℤ) * u (p.2 l))‖ ≤
      Real.exp (2 * Real.pi * S * (t : ℝ) ^ 2 +
        (2 * Real.pi * S * (t : ℝ)) * ∑ l : Fin t, |(p.1.1 l : ℝ)|) := by
    have heach : ∀ l : Fin t,
        ‖e2pi (((t : ℤ) * p.1.1 l + (l.val : ℤ) : ℤ) * u (p.2 l))‖ ≤
        Real.exp (2 * Real.pi * S * ((t : ℝ) * |(p.1.1 l : ℝ)| + (t : ℝ))) := by
      intro l
      rw [norm_e2pi]
      apply Real.exp_le_exp.mpr
      have him : ((((t : ℤ) * p.1.1 l + (l.val : ℤ) : ℤ) : ℂ) * u (p.2 l)).im =
          ((t : ℝ) * (p.1.1 l : ℝ) + (l.val : ℝ)) * (u (p.2 l)).im := by
        rw [show (((t : ℤ) * p.1.1 l + (l.val : ℤ) : ℤ) : ℂ) = (((t : ℝ) * (p.1.1 l : ℝ) + (l.val : ℝ) : ℝ) : ℂ) by push_cast; ring,
            Complex.im_ofReal_mul]
      rw [him]
      have h1 : |((t : ℝ) * (p.1.1 l : ℝ) + (l.val : ℝ)) * (u (p.2 l)).im| ≤
          ((t : ℝ) * |(p.1.1 l : ℝ)| + (t : ℝ)) * S := by
        rw [abs_mul]
        apply mul_le_mul _ (hu (p.2 l)) (abs_nonneg _) (by positivity)
        calc |(t : ℝ) * (p.1.1 l : ℝ) + (l.val : ℝ)|
            ≤ |(t : ℝ) * (p.1.1 l : ℝ)| + |(l.val : ℝ)| := abs_add_le _ _
          _ = (t : ℝ) * |(p.1.1 l : ℝ)| + (l.val : ℝ) := by
              rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (t : ℝ) from Nat.cast_nonneg t), abs_of_nonneg (show (0 : ℝ) ≤ (l.val : ℝ) from Nat.cast_nonneg l.val)]
          _ ≤ (t : ℝ) * |(p.1.1 l : ℝ)| + (t : ℝ) := by
              have : (l.val : ℝ) ≤ (t : ℝ) := by exact_mod_cast l.isLt.le
              linarith
      have h2 := neg_abs_le (((t : ℝ) * (p.1.1 l : ℝ) + (l.val : ℝ)) * (u (p.2 l)).im)
      nlinarith [Real.pi_pos]
    calc ∏ l : Fin t, ‖e2pi (((t : ℤ) * p.1.1 l + (l.val : ℤ) : ℤ) * u (p.2 l))‖
        ≤ ∏ l : Fin t, Real.exp (2 * Real.pi * S * ((t : ℝ) * |(p.1.1 l : ℝ)| + (t : ℝ))) :=
          Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun l _ => heach l)
      _ = Real.exp (∑ l : Fin t, (2 * Real.pi * S * ((t : ℝ) * |(p.1.1 l : ℝ)| + (t : ℝ)))) :=
          (Real.exp_sum _ _).symm
      _ = Real.exp (2 * Real.pi * S * (t : ℝ) ^ 2 +
            (2 * Real.pi * S * (t : ℝ)) * ∑ l : Fin t, |(p.1.1 l : ℝ)|) := by
          congr 1; rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]; simp; ring
  calc ‖e2pi τ‖ ^ (coreQuadWt p.1.1).toNat *
        ∏ l : Fin t, ‖e2pi (((t : ℤ) * p.1.1 l + (l.val : ℤ) : ℤ) * u (p.2 l))‖
      ≤ ‖e2pi τ‖ ^ (coreQuadWt p.1.1).toNat *
          Real.exp (2 * Real.pi * S * (t : ℝ) ^ 2 +
            (2 * Real.pi * S * (t : ℝ)) * ∑ l : Fin t, |(p.1.1 l : ℝ)|) :=
        mul_le_mul_of_nonneg_left hprod_le (pow_nonneg (norm_nonneg _) _)
    _ = Real.exp (2 * Real.pi * S * (t : ℝ) ^ 2) *
          (‖e2pi τ‖ ^ (coreQuadWt p.1.1).toNat *
            Real.exp ((2 * Real.pi * S * (t : ℝ)) * ∑ l : Fin t, |(p.1.1 l : ℝ)|)) := by
        rw [Real.exp_add]; ring

lemma summable_balVec_perm_master {t : ℕ} (ht2 : 2 ≤ t) {τ : ℂ} (hτ : 0 < τ.im) (S : ℝ) :
    Summable (fun p : BalVec t × Equiv.Perm (Fin t) =>
      Real.exp (2 * Real.pi * S * (t : ℝ) ^ 2) *
        (‖e2pi τ‖ ^ (coreQuadWt p.1.1).toNat *
          Real.exp ((2 * Real.pi * S * (t : ℝ)) * ∑ l : Fin t, |(p.1.1 l : ℝ)|))) := by
  have h1 := (summable_balVec_master ht2 hτ (2 * Real.pi * S * (t : ℝ))).mul_left
    (Real.exp (2 * Real.pi * S * (t : ℝ) ^ 2))
  exact h1.mul_of_nonneg (hasSum_fintype (fun _ : Equiv.Perm (Fin t) => (1 : ℝ))).summable
    (fun _ => mul_nonneg (Real.exp_pos _).le (mul_nonneg (pow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le))
    (fun _ => zero_le_one) |>.congr fun p => by ring

lemma summable_A_summand {t : ℕ} (ht2 : 2 ≤ t) {τ : ℂ} (hτ : 0 < τ.im) (u : Fin t → ℂ) :
    Summable (A_summand (by omega) τ u) := by
  let SNN : NNReal := Finset.univ.sup (fun j : Fin t => (⟨|(u j).im|, abs_nonneg _⟩ : NNReal))
  let S : ℝ := SNN
  have hS : 0 ≤ S := NNReal.coe_nonneg SNN
  have hu : ∀ j : Fin t, |(u j).im| ≤ S := fun j => by
    exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun j : Fin t => (⟨|(u j).im|, abs_nonneg _⟩ : NNReal)) (Finset.mem_univ j))
  exact Summable.of_norm_bounded (summable_balVec_perm_master ht2 hτ S)
    (norm_A_summand_le (by omega) hS hu)

/-- `A_func` is alternating under permuting coordinates. -/
lemma A_func_perm {t : ℕ} (ht2 : 2 ≤ t) {τ : ℂ} (u : Fin t → ℂ) (ρ : Equiv.Perm (Fin t)) :
    A_func (by omega) τ (u ∘ ρ) = ((Equiv.Perm.sign ρ : ℤˣ) : ℂ) * A_func (by omega) τ u := by
  dsimp only [A_func]
  rw [← tsum_mul_left]
  let e : BalVec t × Equiv.Perm (Fin t) ≃ BalVec t × Equiv.Perm (Fin t) :=
    Equiv.prodCongr (Equiv.refl _) (Equiv.mulLeft ρ⁻¹)
  rw [← e.tsum_eq]
  apply tsum_congr; rintro ⟨c, σ⟩
  change A_summand (by omega) τ (u ∘ ρ) (c, ρ⁻¹ * σ) = _
  dsimp only [A_summand]
  have hsgn : ((Equiv.Perm.sign (ρ⁻¹ * σ) : ℤˣ) : ℂ) =
      ((Equiv.Perm.sign ρ : ℤˣ) : ℂ) * ((Equiv.Perm.sign σ : ℤˣ) : ℂ) := by
    rw [map_mul, map_inv]
    rcases Int.units_eq_one_or (Equiv.Perm.sign ρ) with h | h <;> simp [h]
  have hprod : ∏ l : Fin t, e2pi (((t : ℤ) * c.1 l + (l.val : ℤ) : ℤ) * (u ∘ ρ) ((ρ⁻¹ * σ) l)) =
      ∏ l : Fin t, e2pi (((t : ℤ) * c.1 l + (l.val : ℤ) : ℤ) * u (σ l)) := by
    apply Finset.prod_congr rfl; intro l _
    change e2pi (((t : ℤ) * c.1 l + (l.val : ℤ) : ℤ) * u (ρ (ρ.symm (σ l)))) = _
    rw [Equiv.apply_symm_apply]
  rw [hsgn, hprod]; ring

/-- `A_func` is homogeneous under adding a constant `a` to all coordinates. -/
lemma A_func_add_const {t : ℕ} (ht2 : 2 ≤ t) {τ : ℂ} (u : Fin t → ℂ) (a : ℂ) :
    A_func (by omega) τ (fun j => u j + a) =
      e2pi (((t * (t - 1) / 2 : ℕ) : ℂ) * a) * A_func (by omega) τ u := by
  dsimp only [A_func]
  rw [← tsum_mul_left]
  apply tsum_congr; rintro ⟨c, σ⟩
  dsimp only [A_summand]
  have hprod : ∏ l : Fin t, e2pi (((t : ℤ) * c.1 l + (l.val : ℤ) : ℤ) * (u (σ l) + a)) =
      e2pi (((t * (t - 1) / 2 : ℕ) : ℂ) * a) *
      ∏ l : Fin t, e2pi (((t : ℤ) * c.1 l + (l.val : ℤ) : ℤ) * u (σ l)) := by
    have h1 : ∀ l : Fin t,
        e2pi (((t : ℤ) * c.1 l + (l.val : ℤ) : ℤ) * (u (σ l) + a)) =
        e2pi (((t : ℤ) * c.1 l + (l.val : ℤ) : ℤ) * a) *
        e2pi (((t : ℤ) * c.1 l + (l.val : ℤ) : ℤ) * u (σ l)) := fun l => by
      rw [mul_add, e2pi_add, mul_comm]
    simp_rw [h1, Finset.prod_mul_distrib]
    congr 1
    dsimp only [e2pi]; rw [← Complex.exp_sum, ← Finset.mul_sum, ← Finset.sum_mul]
    congr 2
    have hsum_l : ∑ l : Fin t, ((t : ℤ) * c.1 l + (l.val : ℤ)) = ((t * (t - 1) / 2 : ℕ) : ℤ) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, c.2, mul_zero, zero_add]
      have hfin : ∑ l : Fin t, l.val = t * (t - 1) / 2 := by
        rw [Fin.sum_univ_eq_sum_range (fun i => i) t, Finset.sum_range_id]
      exact_mod_cast hfin
    have hC : ((∑ x : Fin t, ((t : ℤ) * c.1 x + (x.val : ℤ)) : ℤ) : ℂ) = ((t * (t - 1) / 2 : ℕ) : ℂ) := by rw [hsum_l, Int.cast_natCast]
    rw [show (∑ x : Fin t, ((((t : ℤ) * c.1 x + (x.val : ℤ) : ℤ) : ℂ))) = ((∑ x : Fin t, ((t : ℤ) * c.1 x + (x.val : ℤ)) : ℤ) : ℂ) by rw [Int.cast_sum], hC]
  rw [hprod]; ring

/-- Shift coordinates `(0, 1)` by `(s, -s)`. -/
def lineShift {t : ℕ} (ht2 : 2 ≤ t) (u : Fin t → ℂ) (s : ℂ) : Fin t → ℂ :=
  Function.update (Function.update u ⟨0, by omega⟩ (u ⟨0, by omega⟩ + s))
    ⟨1, by omega⟩ (u ⟨1, by omega⟩ - s)

lemma lineShift_add {t : ℕ} (ht2 : 2 ≤ t) (u : Fin t → ℂ) (s₁ s₂ : ℂ) :
    lineShift ht2 u (s₁ + s₂) = lineShift ht2 (lineShift ht2 u s₁) s₂ := by
  ext j
  have h01 : (⟨0, by omega⟩ : Fin t) ≠ ⟨1, by omega⟩ := fun h => by exact Nat.zero_ne_one (congrArg Fin.val h)
  by_cases h1 : j = ⟨1, by omega⟩
  · subst h1; simp [lineShift]; ring
  · by_cases h0 : j = ⟨0, by omega⟩
    · subst h0; simp [lineShift, h01]; ring
    · simp [lineShift, h0, h1]

lemma lineShift_apply_zero {t : ℕ} (ht2 : 2 ≤ t) (u : Fin t → ℂ) (s : ℂ) :
    lineShift ht2 u s ⟨0, by omega⟩ = u ⟨0, by omega⟩ + s := by
  have h01 : (⟨0, by omega⟩ : Fin t) ≠ ⟨1, by omega⟩ := fun h => by exact Nat.zero_ne_one (congrArg Fin.val h)
  simp [lineShift, h01]

lemma lineShift_apply_one {t : ℕ} (ht2 : 2 ≤ t) (u : Fin t → ℂ) (s : ℂ) :
    lineShift ht2 u s ⟨1, by omega⟩ = u ⟨1, by omega⟩ - s := by
  simp [lineShift]

lemma lineShift_apply_of_ne {t : ℕ} (ht2 : 2 ≤ t) (u : Fin t → ℂ) (s : ℂ) {j : Fin t}
    (h0 : j ≠ ⟨0, by omega⟩) (h1 : j ≠ ⟨1, by omega⟩) :
    lineShift ht2 u s j = u j := by
  simp [lineShift, h0, h1]

lemma A_func_shift_one {t : ℕ} (ht2 : 2 ≤ t) (τ : ℂ) (u : Fin t → ℂ) (s : ℂ) :
    A_func (by omega) τ (lineShift ht2 u (s + 1)) = A_func (by omega) τ (lineShift ht2 u s) := by
  dsimp only [A_func]
  apply tsum_congr; rintro ⟨c, σ⟩
  dsimp only [A_summand]; congr 1; apply Finset.prod_congr rfl; intro l _
  by_cases h1 : σ l = ⟨1, by omega⟩
  · rw [h1, lineShift_apply_one, lineShift_apply_one]
    rw [show u ⟨1, by omega⟩ - (s + 1) = (u ⟨1, by omega⟩ - s) - 1 by ring, mul_sub, mul_one,
        e2pi_sub, e2pi_int, div_one]
  · by_cases h0 : σ l = ⟨0, by omega⟩
    · rw [h0, lineShift_apply_zero, lineShift_apply_zero]
      rw [show u ⟨0, by omega⟩ + (s + 1) = (u ⟨0, by omega⟩ + s) + 1 by ring, mul_add, mul_one,
          e2pi_add, e2pi_int, mul_one]
    · rw [lineShift_apply_of_ne ht2 u (s + 1) h0 h1, lineShift_apply_of_ne ht2 u s h0 h1]

/-- Quasi-periodicity of `A_func` under `s ↦ s + τ` (shifting `c ↦ c - e_a + e_b`). -/
lemma A_func_shift_tau {t : ℕ} (ht2 : 2 ≤ t) (τ : ℂ) (u : Fin t → ℂ) (s : ℂ) :
    A_func (by omega) τ (lineShift ht2 u (s + τ)) =
      e2pi (-(t : ℤ) * τ + (t : ℤ) * (u ⟨1, by omega⟩ - u ⟨0, by omega⟩ - 2 * s)) *
        A_func (by omega) τ (lineShift ht2 u s) := by
  let v := lineShift ht2 u s
  rw [lineShift_add]
  dsimp only [A_func]
  rw [← tsum_mul_left]
  let i0 : Fin t := ⟨0, by omega⟩
  let i1 : Fin t := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  let shiftC : ℤ → BalVec t × Equiv.Perm (Fin t) → BalVec t := fun m ⟨c, σ⟩ =>
    let a := σ⁻¹ i0
    let b := σ⁻¹ i1
    ⟨Function.update (Function.update c.1 a (c.1 a + m)) b (c.1 b - m),
      (coreQuadWt_shift_pair c.1 c.2 a b
        (fun h => h01 (σ⁻¹.injective h)) m).1⟩
  let e : BalVec t × Equiv.Perm (Fin t) ≃ BalVec t × Equiv.Perm (Fin t) :=
    { toFun := fun p => (shiftC (-1) p, p.2)
      invFun := fun p => (shiftC 1 p, p.2)
      left_inv := fun ⟨c, σ⟩ => by
        dsimp only
        have hab : σ⁻¹ i0 ≠ σ⁻¹ i1 := fun h => h01 (σ⁻¹.injective h)
        refine Prod.ext (Subtype.ext (funext fun r => ?_)) rfl
        by_cases hrb : r = σ⁻¹ i1
        · subst hrb; simp only [shiftC, Function.update_apply, hab, Ne.symm hab, if_true, if_false]; ring
        · by_cases hra : r = σ⁻¹ i0
          · subst hra; simp only [shiftC, Function.update_apply, hab, Ne.symm hab, if_true, if_false]; ring
          · simp only [shiftC, Function.update_apply, hra, hrb, if_false]
      right_inv := fun ⟨c, σ⟩ => by
        dsimp only
        have hab : σ⁻¹ i0 ≠ σ⁻¹ i1 := fun h => h01 (σ⁻¹.injective h)
        refine Prod.ext (Subtype.ext (funext fun r => ?_)) rfl
        by_cases hrb : r = σ⁻¹ i1
        · subst hrb; simp only [shiftC, Function.update_apply, hab, Ne.symm hab, if_true, if_false]; ring
        · by_cases hra : r = σ⁻¹ i0
          · subst hra; simp only [shiftC, Function.update_apply, hab, Ne.symm hab, if_true, if_false]; ring
          · simp only [shiftC, Function.update_apply, hra, hrb, if_false] }
  rw [← e.tsum_eq]
  apply tsum_congr; rintro ⟨c, σ⟩
  dsimp only [e, Equiv.coe_fn_mk, A_summand, shiftC]
  set a := σ⁻¹ i0
  set b := σ⁻¹ i1
  have hab : a ≠ b := fun h => h01 (σ⁻¹.injective h)
  have hσa : σ a = i0 := σ.apply_symm_apply i0
  have hσb : σ b = i1 := σ.apply_symm_apply i1
  set c' : Fin t → ℤ := Function.update (Function.update c.1 a (c.1 a + -1)) b (c.1 b - -1)
  have hwt := (coreQuadWt_shift_pair c.1 c.2 a b hab (-1)).2
  have hc'a : c' a = c.1 a - 1 := by simp [c', hab]; ring
  have hc'b : c' b = c.1 b + 1 := by simp [c']
  have hc'_other : ∀ l : Fin t, l ≠ a → l ≠ b → c' l = c.1 l := fun l ha hb => by simp [c', ha, hb]
  have hprod_eq : ∏ l : Fin t, e2pi (((t : ℤ) * c' l + (l.val : ℤ) : ℤ) * lineShift ht2 v τ (σ l)) =
      e2pi ((((t : ℤ) * c.1 a + (a.val : ℤ) - ((t : ℤ) * c.1 b + (b.val : ℤ)) - 2 * (t : ℤ) : ℤ) : ℂ) * τ +
        (t : ℤ) * (v i1 - v i0)) *
      ∏ l : Fin t, e2pi (((t : ℤ) * c.1 l + (l.val : ℤ) : ℤ) * v (σ l)) := by
    have hsplit : ∀ (F : Fin t → ℂ),
        ∏ l : Fin t, F l = F a * F b * ∏ l ∈ (Finset.univ.erase a).erase b, F l := by
      intro F
      have hba : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩
      rw [← Finset.mul_prod_erase Finset.univ F (Finset.mem_univ a),
          ← Finset.mul_prod_erase (Finset.univ.erase a) F hba, mul_assoc]
    rw [hsplit, hsplit]
    have hrest : ∏ l ∈ (Finset.univ.erase a).erase b,
        e2pi (((t : ℤ) * c' l + (l.val : ℤ) : ℤ) * lineShift ht2 v τ (σ l)) =
        ∏ l ∈ (Finset.univ.erase a).erase b,
        e2pi (((t : ℤ) * c.1 l + (l.val : ℤ) : ℤ) * v (σ l)) := by
      apply Finset.prod_congr rfl; intro l hl
      have hlb : l ≠ b := (Finset.mem_erase.mp hl).1
      have hla : l ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
      have hσ0 : σ l ≠ i0 := fun h => hla (σ.injective (h.trans hσa.symm))
      have hσ1 : σ l ≠ i1 := fun h => hlb (σ.injective (h.trans hσb.symm))
      rw [hc'_other l hla hlb, lineShift_apply_of_ne ht2 v τ hσ0 hσ1]
    rw [hrest, hc'a, hc'b, hσa, hσb, lineShift_apply_zero, lineShift_apply_one]
    have hpair : e2pi ((((t : ℤ) * (c.1 a - 1) + (a.val : ℤ) : ℤ) : ℂ) * (v i0 + τ)) *
        e2pi ((((t : ℤ) * (c.1 b + 1) + (b.val : ℤ) : ℤ) : ℂ) * (v i1 - τ)) =
        e2pi ((((t : ℤ) * c.1 a + (a.val : ℤ) - ((t : ℤ) * c.1 b + (b.val : ℤ)) - 2 * (t : ℤ) : ℤ) : ℂ) * τ +
          (t : ℤ) * (v i1 - v i0)) *
        (e2pi ((((t : ℤ) * c.1 a + (a.val : ℤ) : ℤ) : ℂ) * v i0) *
         e2pi ((((t : ℤ) * c.1 b + (b.val : ℤ) : ℤ) : ℂ) * v i1)) := by
      rw [← e2pi_add, ← e2pi_add, ← e2pi_add]
      congr 1; push_cast; ring
    rw [hpair]; ring
  have hvv : v i1 - v i0 = u i1 - u i0 - 2 * s := by
    dsimp only [v, i0, i1]; rw [lineShift_apply_one, lineShift_apply_zero]; ring
  rw [hprod_eq, hvv]
  have hcomb : e2pi ((coreQuadWt c' : ℂ) * τ) *
      e2pi ((((t : ℤ) * c.1 a + (a.val : ℤ) - ((t : ℤ) * c.1 b + (b.val : ℤ)) - 2 * (t : ℤ) : ℤ) : ℂ) * τ +
        (t : ℤ) * (u i1 - u i0 - 2 * s)) =
      e2pi (-(t : ℤ) * τ + (t : ℤ) * (u i1 - u i0 - 2 * s)) *
      e2pi ((coreQuadWt c.1 : ℂ) * τ) := by
    rw [← e2pi_add, ← e2pi_add]; congr 1
    have hwtC : (coreQuadWt c' : ℂ) = (coreQuadWt c.1 : ℂ) -
        ((t : ℂ) * (c.1 a - c.1 b) + ((a.val : ℂ) - (b.val : ℂ))) + (t : ℂ) := by
      have : coreQuadWt c' = coreQuadWt c.1 -
          ((t : ℤ) * (c.1 a - c.1 b) + ((a.val : ℤ) - (b.val : ℤ))) + (t : ℤ) := by linarith
      exact_mod_cast this
    rw [hwtC]; push_cast; ring
  linear_combination (norm := ring) hcomb * (((Equiv.Perm.sign σ : ℤˣ) : ℂ) *
    ∏ l : Fin t, e2pi (((t : ℤ) * c.1 l + (l.val : ℤ) : ℤ) * v (σ l)))

/-- Zero cancellation: `A_func u = 0` whenever `u i - u j ∈ ℤ + τ ℤ` for some `i ≠ j`. -/
lemma A_func_eq_zero_of_diff {t : ℕ} (ht2 : 2 ≤ t) {τ : ℂ} {u : Fin t → ℂ}
    {i j : Fin t} (hij : i ≠ j) {m k : ℤ} (hdiff : u i - u j = (m : ℂ) * τ + (k : ℂ)) :
    A_func (by omega) τ u = 0 := by
  let shiftInv : BalVec t × Equiv.Perm (Fin t) → BalVec t × Equiv.Perm (Fin t) := fun ⟨c, σ⟩ =>
    let a := σ⁻¹ i
    let b := σ⁻¹ j
    have hab : a ≠ b := fun h => hij (σ⁻¹.injective h)
    (⟨Function.update (Function.update c.1 a (c.1 a + m)) b (c.1 b - m),
      (coreQuadWt_shift_pair c.1 c.2 a b hab m).1⟩, Equiv.swap i j * σ)
  have hinv : Function.Involutive shiftInv := by
    rintro ⟨c, σ⟩
    have hab : σ⁻¹ i ≠ σ⁻¹ j := fun h => hij (σ⁻¹.injective h)
    have hσ' : (Equiv.swap i j * σ)⁻¹ = σ⁻¹ * Equiv.swap i j := by
      rw [mul_inv_rev, Equiv.swap_inv]
    have ha' : (Equiv.swap i j * σ)⁻¹ i = σ⁻¹ j := by simp [hσ']
    have hb' : (Equiv.swap i j * σ)⁻¹ j = σ⁻¹ i := by simp [hσ']
    apply Prod.ext
    · apply Subtype.ext; ext r
      dsimp only [shiftInv]
      rw [ha', hb']
      by_cases hrb : r = σ⁻¹ j
      · subst hrb; simp only [Function.update_apply, hab, Ne.symm hab, if_true, if_false]; ring
      · by_cases hra : r = σ⁻¹ i
        · subst hra; simp only [Function.update_apply, hab, Ne.symm hab, if_true, if_false]; ring
        · simp only [Function.update_apply, hra, hrb, if_false]
    · dsimp only [shiftInv]; rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
  let e : BalVec t × Equiv.Perm (Fin t) ≃ BalVec t × Equiv.Perm (Fin t) := hinv.toPerm shiftInv
  have hneg : A_func (by omega) τ u = - A_func (by omega) τ u := by
    dsimp only [A_func]
    conv_lhs => rw [← e.tsum_eq]
    rw [← tsum_neg]
    apply tsum_congr; rintro ⟨c, σ⟩
    change A_summand (by omega) τ u (shiftInv (c, σ)) = - A_summand (by omega) τ u (c, σ)
    dsimp only [shiftInv, A_summand]
    set a := σ⁻¹ i
    set b := σ⁻¹ j
    have hab : a ≠ b := fun h => hij (σ⁻¹.injective h)
    have hσa : σ a = i := σ.apply_symm_apply i
    have hσb : σ b = j := σ.apply_symm_apply j
    set c' : Fin t → ℤ := Function.update (Function.update c.1 a (c.1 a + m)) b (c.1 b - m)
    have hwt := (coreQuadWt_shift_pair c.1 c.2 a b hab m).2
    have hc'a : c' a = c.1 a + m := by simp [c', hab]
    have hc'b : c' b = c.1 b - m := by simp [c']
    have hc'_other : ∀ l : Fin t, l ≠ a → l ≠ b → c' l = c.1 l := fun l ha hb => by simp [c', ha, hb]
    have hsgn : ((Equiv.Perm.sign (Equiv.swap i j * σ) : ℤˣ) : ℂ) =
        -((Equiv.Perm.sign σ : ℤˣ) : ℂ) := by
      rw [map_mul, Equiv.Perm.sign_swap hij]; push_cast; ring
    have hprod_eq : ∏ l : Fin t, e2pi (((t : ℤ) * c' l + (l.val : ℤ) : ℤ) * u ((Equiv.swap i j * σ) l)) =
        e2pi ((-(m * ((t : ℤ) * (c.1 a - c.1 b) + ((a.val : ℤ) - (b.val : ℤ))) + (t : ℤ) * m ^ 2) : ℤ) * τ) *
        ∏ l : Fin t, e2pi (((t : ℤ) * c.1 l + (l.val : ℤ) : ℤ) * u (σ l)) := by
      have hsplit : ∀ (F : Fin t → ℂ),
          ∏ l : Fin t, F l = F a * F b * ∏ l ∈ (Finset.univ.erase a).erase b, F l := by
        intro F
        have hba : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩
        rw [← Finset.mul_prod_erase Finset.univ F (Finset.mem_univ a),
            ← Finset.mul_prod_erase (Finset.univ.erase a) F hba, mul_assoc]
      rw [hsplit, hsplit]
      have hrest : ∏ l ∈ (Finset.univ.erase a).erase b,
          e2pi (((t : ℤ) * c' l + (l.val : ℤ) : ℤ) * u ((Equiv.swap i j * σ) l)) =
          ∏ l ∈ (Finset.univ.erase a).erase b,
          e2pi (((t : ℤ) * c.1 l + (l.val : ℤ) : ℤ) * u (σ l)) := by
        apply Finset.prod_congr rfl; intro l hl
        have hlb : l ≠ b := (Finset.mem_erase.mp hl).1
        have hla : l ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
        have hσi : σ l ≠ i := fun h => hla (σ.injective (h.trans hσa.symm))
        have hσj : σ l ≠ j := fun h => hlb (σ.injective (h.trans hσb.symm))
        rw [hc'_other l hla hlb, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hσi hσj]
      rw [hrest, hc'a, hc'b, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hσa, hσb,
          Equiv.swap_apply_left, Equiv.swap_apply_right]
      have hpair : e2pi ((((t : ℤ) * (c.1 a + m) + (a.val : ℤ) : ℤ) : ℂ) * u j) *
          e2pi ((((t : ℤ) * (c.1 b - m) + (b.val : ℤ) : ℤ) : ℂ) * u i) =
          e2pi (((-(m * ((t : ℤ) * (c.1 a - c.1 b) + ((a.val : ℤ) - (b.val : ℤ))) + (t : ℤ) * m ^ 2) : ℤ) : ℂ) * τ) *
          (e2pi ((((t : ℤ) * c.1 a + (a.val : ℤ) : ℤ) : ℂ) * u i) *
           e2pi ((((t : ℤ) * c.1 b + (b.val : ℤ) : ℤ) : ℂ) * u j)) := by
        rw [← e2pi_add, ← e2pi_add, ← e2pi_add]
        have hsub : ((((t : ℤ) * (c.1 a + m) + (a.val : ℤ) : ℤ) : ℂ) * u j +
            (((t : ℤ) * (c.1 b - m) + (b.val : ℤ) : ℤ) : ℂ) * u i) -
            ((((t : ℤ) * c.1 a + (a.val : ℤ) : ℤ) : ℂ) * u i +
             (((t : ℤ) * c.1 b + (b.val : ℤ) : ℤ) : ℂ) * u j) =
            (((-(m * ((t : ℤ) * (c.1 a - c.1 b) + ((a.val : ℤ) - (b.val : ℤ))) + (t : ℤ) * m ^ 2) : ℤ) : ℂ) * τ) +
            ((-(t : ℤ) * (c.1 a - c.1 b) - ((a.val : ℤ) - (b.val : ℤ)) - (t : ℤ) * m) * (k : ℤ) : ℤ) := by
          have hui : u i = u j + (m : ℂ) * τ + (k : ℂ) := by linear_combination hdiff
          rw [hui]; push_cast; ring
        have heq_e := congrArg e2pi hsub
        conv_rhs at heq_e => rw [e2pi_add, e2pi_int, mul_one]
        rw [e2pi_sub, div_eq_iff (e2pi_ne_zero _), ← e2pi_add] at heq_e
        exact heq_e
      rw [hpair]; ring
    rw [hsgn, hprod_eq]
    have hq_cancel : e2pi ((coreQuadWt c' : ℂ) * τ) *
        e2pi (((-(m * ((t : ℤ) * (c.1 a - c.1 b) + ((a.val : ℤ) - (b.val : ℤ))) + (t : ℤ) * m ^ 2) : ℤ) : ℂ) * τ) =
        e2pi ((coreQuadWt c.1 : ℂ) * τ) := by
      rw [← e2pi_add]; congr 1
      have hwtC : (coreQuadWt c' : ℂ) = (coreQuadWt c.1 : ℂ) +
          ((m : ℂ) * ((t : ℂ) * (c.1 a - c.1 b) + ((a.val : ℂ) - (b.val : ℂ))) + (t : ℂ) * (m : ℂ) ^ 2) := by
        exact_mod_cast (by linarith : coreQuadWt c' = coreQuadWt c.1 +
          (m * ((t : ℤ) * (c.1 a - c.1 b) + ((a.val : ℤ) - (b.val : ℤ))) + (t : ℤ) * m ^ 2))
      rw [hwtC]; push_cast; ring
    linear_combination (norm := ring) -hq_cancel * (((Equiv.Perm.sign σ : ℤˣ) : ℂ) *
      ∏ l : Fin t, e2pi (((t : ℤ) * c.1 l + (l.val : ℤ) : ℤ) * u (σ l)))
  linear_combination (norm := ring) hneg / 2

lemma differentiable_A_func_line {t : ℕ} (ht2 : 2 ≤ t) {τ : ℂ} (hτ : 0 < τ.im) (u : Fin t → ℂ) :
    Differentiable ℂ (fun s : ℂ => A_func (by omega) τ (lineShift ht2 u s)) := by
  intro s0
  let S0NN : NNReal := Finset.univ.sup (fun j : Fin t => (⟨|(u j).im|, abs_nonneg _⟩ : NNReal))
  let S0 : ℝ := S0NN
  let S : ℝ := S0 + |s0.im| + 1
  have hS : 0 ≤ S := by dsimp only [S, S0]; positivity
  have hd_on : DifferentiableOn ℂ (fun s : ℂ => ∑' p : BalVec t × Equiv.Perm (Fin t),
      A_summand (by omega) τ (lineShift ht2 u s) p) (Metric.ball s0 1) := by
    refine Complex.differentiableOn_tsum_of_summable_norm (summable_balVec_perm_master ht2 hτ S)
      (fun p => ?_) Metric.isOpen_ball (fun p s hs => ?_)
    · refine (Differentiable.differentiableOn ?_)
      dsimp only [A_summand]
      refine Differentiable.const_mul ?_ _
      rw [show (fun s : ℂ => ∏ l : Fin t, e2pi (((t : ℤ) * p.1.1 l + (l.val : ℤ) : ℤ) * lineShift ht2 u s (p.2 l))) = ∏ l : Fin t, fun s : ℂ => e2pi (((t : ℤ) * p.1.1 l + (l.val : ℤ) : ℤ) * lineShift ht2 u s (p.2 l)) by ext s; simp]; refine Differentiable.finsetProd fun l _ => ?_
      have hl : Differentiable ℂ (fun s : ℂ => lineShift ht2 u s (p.2 l)) := by
        by_cases h1 : p.2 l = ⟨1, by omega⟩
        · simp_rw [h1, lineShift_apply_one]; exact (differentiable_const _).sub differentiable_id
        · by_cases h0 : p.2 l = ⟨0, by omega⟩
          · simp_rw [h0, lineShift_apply_zero]; exact (differentiable_const _).add differentiable_id
          · simp_rw [lineShift_apply_of_ne ht2 u _ h0 h1]; exact differentiable_const _
      exact differentiable_e2pi.comp (hl.const_mul _)
    · apply norm_A_summand_le (by omega) hS
      intro j
      have hdist : |s.im - s0.im| ≤ 1 := by
        have h1 : |s.im - s0.im| ≤ ‖s - s0‖ := by simpa [Complex.sub_im] using Complex.abs_im_le_norm (s - s0)
        have h2 : ‖s - s0‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hs
        linarith
      have hj : |(u j).im| ≤ S0 := by
        exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun j : Fin t => (⟨|(u j).im|, abs_nonneg _⟩ : NNReal)) (Finset.mem_univ j))
      have hsim : |s.im| ≤ |s0.im| + 1 := by
        have := abs_add_le (s.im - s0.im) s0.im; simp only [sub_add_cancel] at this; linarith
      by_cases h1 : j = ⟨1, by omega⟩
      · rw [h1, lineShift_apply_one, Complex.sub_im]
        calc |(u ⟨1, by omega⟩).im - s.im| ≤ |(u ⟨1, by omega⟩).im| + |s.im| := abs_sub _ _
          _ ≤ S := by have := hj; rw [h1] at this; linarith
      · by_cases h0 : j = ⟨0, by omega⟩
        · rw [h0, lineShift_apply_zero, Complex.add_im]
          calc |(u ⟨0, by omega⟩).im + s.im| ≤ |(u ⟨0, by omega⟩).im| + |s.im| := abs_add_le _ _
            _ ≤ S := by have := hj; rw [h0] at this; linarith
        · rw [lineShift_apply_of_ne ht2 u s h0 h1]; have : 0 ≤ |s0.im| := abs_nonneg _; dsimp only [S]; linarith
  exact hd_on.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))

lemma continuous_A_func {t : ℕ} (ht2 : 2 ≤ t) {τ : ℂ} (hτ : 0 < τ.im) :
    Continuous (A_func (Nat.lt_of_lt_of_le (by decide) ht2) τ) := by
  rw [continuous_iff_continuousAt]
  intro u0
  let S0NN : NNReal := Finset.univ.sup (fun j : Fin t => (⟨|(u0 j).im|, abs_nonneg _⟩ : NNReal))
  let S0 : ℝ := S0NN
  let S : ℝ := S0 + 1
  let U : Set (Fin t → ℂ) := {u | ∀ j : Fin t, |(u j).im| < S}
  have hU_open : IsOpen U := by
    rw [show U = ⋂ j : Fin t, {u : Fin t → ℂ | |(u j).im| < S} by ext u; simp [U]]
    exact isOpen_iInter_of_finite fun j =>
    isOpen_lt ((continuous_abs.comp (Complex.continuous_im.comp (continuous_apply j)))) continuous_const
  have hu0_mem : u0 ∈ U := fun j => by
    have hj : |(u0 j).im| ≤ S0 := by
      exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun j : Fin t => (⟨|(u0 j).im|, abs_nonneg _⟩ : NNReal)) (Finset.mem_univ j))
    dsimp only [S]; linarith
  have hcts_on : ContinuousOn (A_func (by omega) τ) U := by
    refine continuousOn_tsum (fun p => ?_) (summable_balVec_perm_master ht2 hτ S) (fun p u hu => ?_)
    · dsimp only [A_summand]
      refine Continuous.continuousOn ?_
      refine continuous_const.mul ?_
      refine continuous_finsetProd _ fun l _ => ?_
      exact continuous_e2pi.comp (continuous_const.mul (continuous_apply (p.2 l)))
    · exact norm_A_summand_le (by omega) (by positivity) (fun j => (hu j).le) p
  exact hcts_on.continuousAt (hU_open.mem_nhds hu0_mem)


/-- Theta factor `P_theta q w = (1 - w) * ∏' n, (1 - q^(n+1)*w)*(1 - q^(n+1)*w⁻¹)`. -/
noncomputable def P_theta (q w : ℂ) : ℂ :=
  (1 - w) * ∏' n : ℕ, ((1 - q ^ (n + 1) * w) * (1 - q ^ (n + 1) * w⁻¹))

lemma multipliable_one_sub_q_mul {q c : ℂ} (hq : ‖q‖ < 1) :
    Multipliable (fun n : ℕ => 1 - q ^ (n + 1) * c) := by
  have hs : Summable (fun n : ℕ => -q ^ (n + 1) * c) := by
    have hg := (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_right ‖c‖
    have hg1 : Summable (fun n : ℕ => ‖q‖ ^ (n + 1) * ‖c‖) :=
      ((summable_nat_add_iff 1).mpr hg)
    exact Summable.of_norm_bounded hg1 fun n => by
      simp [norm_pow]
  simpa [sub_eq_add_neg, neg_mul] using Complex.multipliable_one_add_of_summable hs

lemma multipliable_one_sub_q_pow_add {q c : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    Multipliable (fun n : ℕ => 1 - q ^ (n + k) * c) := by
  have hs : Summable (fun n : ℕ => -q ^ (n + k) * c) := by
    have hg : Summable (fun n : ℕ => ‖q‖ ^ (n + k) * ‖c‖) :=
      ((summable_nat_add_iff k).mpr (summable_geometric_of_lt_one (norm_nonneg q) hq)).mul_right ‖c‖
    exact Summable.of_norm_bounded hg fun n => by simp [norm_pow]
  simpa [sub_eq_add_neg, neg_mul] using Complex.multipliable_one_add_of_summable hs

lemma complex_prod_mul_tprod_nat_add {f : ℕ → ℂ} (k : ℕ) (h : Multipliable f)
    (hm2 : Multipliable (fun i : ℕ => f (i + k))) :
    (∏ i ∈ Finset.range k, f i) * (∏' i : ℕ, f (i + k)) = ∏' i : ℕ, f i := by
  have ht1 : Filter.Tendsto (fun n : ℕ => ∏ i ∈ Finset.range (n + k), f i) Filter.atTop (nhds (∏' i : ℕ, f i)) :=
    h.hasProd.tendsto_prod_nat.comp (Filter.tendsto_add_atTop_nat k)
  have ht2 : Filter.Tendsto (fun n : ℕ => (∏ i ∈ Finset.range k, f i) * ∏ i ∈ Finset.range n, f (i + k)) Filter.atTop
      (nhds ((∏ i ∈ Finset.range k, f i) * ∏' i : ℕ, f (i + k))) :=
    hm2.hasProd.tendsto_prod_nat.const_mul _
  have heq : (fun n : ℕ => (∏ i ∈ Finset.range k, f i) * ∏ i ∈ Finset.range n, f (i + k)) =
      (fun n : ℕ => ∏ i ∈ Finset.range (n + k), f i) := by
    funext n; rw [add_comm n k, Finset.prod_range_add]; congr 1; apply Finset.prod_congr rfl; intro i _; rw [add_comm]
  rw [heq] at ht2
  exact tendsto_nhds_unique ht2 ht1

lemma P_theta_eq_mul {q w : ℂ} (hq : ‖q‖ < 1) :
    P_theta q w = (1 - w) * (∏' n : ℕ, (1 - q ^ (n + 1) * w)) * (∏' n : ℕ, (1 - q ^ (n + 1) * w⁻¹)) := by
  dsimp only [P_theta]
  rw [(multipliable_one_sub_q_mul (c := w) hq).tprod_mul (multipliable_one_sub_q_mul (c := w⁻¹) hq), mul_assoc]

lemma P_theta_inv {q w : ℂ} (hq : ‖q‖ < 1) (hw : w ≠ 0) :
    P_theta q w⁻¹ = (-w⁻¹) * P_theta q w := by
  rw [P_theta_eq_mul hq, P_theta_eq_mul hq, inv_inv]
  have h1 : 1 - w⁻¹ = (-w⁻¹) * (1 - w) := by field_simp; ring
  rw [h1]; ring

lemma P_theta_shift {q w : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hw : w ≠ 0) :
    P_theta q (q * w) = (-w⁻¹) * P_theta q w := by
  rw [P_theta_eq_mul hq, P_theta_eq_mul hq]
  have hm1 := multipliable_one_sub_q_mul (q := q) (c := w) hq
  have hm2 := multipliable_one_sub_q_mul (q := q) (c := w⁻¹) hq
  have hsplit1 : (∏' n : ℕ, (1 - q ^ (n + 1) * w)) =
      (1 - q * w) * (∏' n : ℕ, (1 - q ^ (n + 1) * (q * w))) := by
    have hm1' : Multipliable (fun i : ℕ => 1 - q ^ (i + 1 + 1) * w) := multipliable_one_sub_q_pow_add hq 2
    have := complex_prod_mul_tprod_nat_add 1 hm1 (by simpa [add_assoc] using hm1')
    rw [Finset.prod_range_one] at this
    rw [← this]; congr 1
    · ring
    · apply tprod_congr; intro n; ring
  have hm3 : Multipliable (fun n : ℕ => 1 - q ^ n * w⁻¹) :=
    by simpa using multipliable_one_sub_q_pow_add (c := w⁻¹) hq 0
  have hsplit2 : (∏' n : ℕ, (1 - q ^ (n + 1) * (q * w)⁻¹)) =
      (1 - w⁻¹) * (∏' n : ℕ, (1 - q ^ (n + 1) * w⁻¹)) := by
    have heq : (fun n : ℕ => 1 - q ^ (n + 1) * (q * w)⁻¹) = (fun n : ℕ => 1 - q ^ n * w⁻¹) := by
      funext n; rw [mul_inv, pow_succ]; field_simp
    rw [heq, ← complex_prod_mul_tprod_nat_add 1 hm3 hm2, Finset.prod_range_one]; simp
  rw [hsplit1, hsplit2]
  have hfac : 1 - w⁻¹ = (-w⁻¹) * (1 - w) := by field_simp; ring
  rw [hfac]; ring

lemma P_theta_shift_inv {q w : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hw : w ≠ 0) :
    P_theta q (q⁻¹ * w) = (-q⁻¹ * w) * P_theta q w := by
  have h := P_theta_shift hq hq0 (show q⁻¹ * w ≠ 0 from mul_ne_zero (inv_ne_zero hq0) hw)
  rw [show q * (q⁻¹ * w) = w by field_simp] at h
  calc P_theta q (q⁻¹ * w)
      = (-q⁻¹ * w) * ((-(q⁻¹ * w)⁻¹) * P_theta q (q⁻¹ * w)) := by field_simp
    _ = (-q⁻¹ * w) * P_theta q w := by rw [← h]

lemma P_theta_shift_sq {q w : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hw : w ≠ 0) :
    P_theta q (q ^ 2 * w) = (q⁻¹ * w⁻¹ ^ 2) * P_theta q w := by
  rw [show q ^ 2 * w = q * (q * w) by ring,
      P_theta_shift hq hq0 (mul_ne_zero hq0 hw),
      P_theta_shift hq hq0 hw]
  field_simp

/-- Pair factor `B_pair τ u r s = e2pi (u s) * P_theta (e2pi τ) (e2pi (u r - u s))`. -/
noncomputable def B_pair {t : ℕ} (τ : ℂ) (u : Fin t → ℂ) (r s : Fin t) : ℂ :=
  e2pi (u s) * P_theta (e2pi τ) (e2pi (u r - u s))

lemma norm_e2pi_lt_one {τ : ℂ} (hτ : 0 < τ.im) : ‖e2pi τ‖ < 1 := by
  rw [norm_e2pi]; exact Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])

lemma B_pair_swap {t : ℕ} {τ : ℂ} (hτ : 0 < τ.im) (u : Fin t → ℂ) (r s : Fin t) :
    B_pair τ u s r = - B_pair τ u r s := by
  dsimp only [B_pair]
  have hinv : e2pi (u s - u r) = (e2pi (u r - u s))⁻¹ := by rw [← e2pi_neg]; congr 1; ring
  rw [hinv, P_theta_inv (norm_e2pi_lt_one hτ) (e2pi_ne_zero _)]
  have heq : e2pi (u r) * (e2pi (u r - u s))⁻¹ = e2pi (u s) := by
    rw [e2pi_sub, inv_div, mul_div_cancel₀ _ (e2pi_ne_zero _)]
  linear_combination (norm := ring) -heq * P_theta (e2pi τ) (e2pi (u r - u s))

/-- Macdonald denominator `B(u)`. -/
noncomputable def B_func {t : ℕ} (τ : ℂ) (u : Fin t → ℂ) : ℂ :=
  ∏ p ∈ pairsLt t, B_pair τ u p.1 p.2

/-- `B_func` is alternating under a transposition `swap a b` (`a.val < b.val`). -/
lemma B_func_swap {t : ℕ} {τ : ℂ} (hτ : 0 < τ.im) (u : Fin t → ℂ)
    {a b : Fin t} (hab : a.val < b.val) :
    B_func τ (u ∘ Equiv.swap a b) = - B_func τ u := by
  dsimp only [B_func]
  let S := pairsLt t
  let f : Fin t × Fin t → Fin t × Fin t := fun p =>
    let x := Equiv.swap a b p.1
    let y := Equiv.swap a b p.2
    if x.val < y.val then (x, y) else (y, x)
  have hbij : ∀ p ∈ S, B_pair τ (u ∘ Equiv.swap a b) p.1 p.2 =
      (if p = (a, b) ∨ (a.val < p.1.val ∧ p.1.val < b.val ∧ p.2 = b) ∨
          (p.1 = a ∧ a.val < p.2.val ∧ p.2.val < b.val) then -1 else 1) *
      B_pair τ u (f p).1 (f p).2 := by
    rintro ⟨r, s⟩ hp
    have hrs : r.val < s.val := mem_pairsLt.mp hp
    dsimp only [B_pair, f, Function.comp_apply]
    by_cases h1 : (r, s) = (a, b)
    · cases h1
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, show ¬ b.val < a.val by omega,
        ↓reduceIte, true_or]
      have := B_pair_swap hτ u a b
      dsimp only [B_pair] at this; rw [this]; ring
    · by_cases hmid1 : a.val < r.val ∧ r.val < b.val ∧ s = b
      · obtain ⟨hr1, hr2, hsb⟩ := hmid1
        have hne_a : r ≠ a := fun h => by have := congrArg Fin.val h; omega
        have hne_b : r ≠ b := fun h => by have := congrArg Fin.val h; omega
        rw [if_pos (Or.inr (Or.inl ⟨hr1, hr2, hsb⟩)), hsb]
        simp only [Equiv.swap_apply_of_ne_of_ne hne_a hne_b, Equiv.swap_apply_right,
          show ¬ r.val < a.val by omega, ↓reduceIte]
        have := B_pair_swap hτ u a r
        dsimp only [B_pair] at this; rw [this]; ring
      · by_cases hmid2 : r = a ∧ a.val < s.val ∧ s.val < b.val
        · obtain ⟨hra, hs1, hs2⟩ := hmid2
          have hne_a : s ≠ a := fun h => by have := congrArg Fin.val h; omega
          have hne_b : s ≠ b := fun h => by have := congrArg Fin.val h; omega
          rw [if_pos (Or.inr (Or.inr ⟨hra, hs1, hs2⟩)), hra]
          simp only [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hne_a hne_b,
            show ¬ b.val < s.val by omega, ↓reduceIte]
          have := B_pair_swap hτ u s b
          dsimp only [B_pair] at this; rw [this]; ring
        · rw [if_neg (by tauto)]
          have hlt : (Equiv.swap a b r).val < (Equiv.swap a b s).val := by
            by_cases hra : r = a
            · rw [hra, Equiv.swap_apply_left]
              by_cases hsb : s = b
              · exact absurd (Prod.ext hra hsb) h1
              · by_cases hsa : s = a
                · have := congrArg Fin.val (hra.trans hsa.symm); omega
                · rw [Equiv.swap_apply_of_ne_of_ne hsa hsb]; rw [hra] at hrs; omega
            · by_cases hrb : r = b
              · rw [hrb, Equiv.swap_apply_right]
                have hsa : s ≠ a := fun h => by have := congrArg Fin.val h; rw [hrb] at hrs; omega
                have hsb : s ≠ b := fun h => by have := congrArg Fin.val h; rw [hrb] at hrs; omega
                rw [Equiv.swap_apply_of_ne_of_ne hsa hsb]; rw [hrb] at hrs; omega
              · rw [Equiv.swap_apply_of_ne_of_ne hra hrb]
                by_cases hsa : s = a
                · subst hsa; simp only [Equiv.swap_apply_left]; omega
                · by_cases hsb : s = b
                  · subst hsb; simp only [Equiv.swap_apply_right]; omega
                  · rw [Equiv.swap_apply_of_ne_of_ne hsa hsb]; exact hrs
          rw [if_pos hlt]; ring
  have hsgn_prod : ∏ p ∈ S,
      (if p = (a, b) ∨ (a.val < p.1.val ∧ p.1.val < b.val ∧ p.2 = b) ∨
          (p.1 = a ∧ a.val < p.2.val ∧ p.2.val < b.val) then (-1 : ℂ) else 1) = -1 := by
    let A1 : Finset (Fin t × Fin t) := S.filter fun p => p.1 = a ∧ a.val < p.2.val ∧ p.2.val < b.val
    let A2 : Finset (Fin t × Fin t) := S.filter fun p => a.val < p.1.val ∧ p.1.val < b.val ∧ p.2 = b
    have hcard_eq : A1.card = A2.card :=
      Finset.card_bij (fun p _ => (p.2, b))
        (fun p hp => by
          simp only [A1, A2, S, mem_pairsLt, Finset.mem_filter] at hp ⊢
          rcases hp with ⟨_, _, h1, h2⟩
          exact ⟨h2, h1, h2, trivial⟩)
        (fun ⟨r₁, s₁⟩ h₁ ⟨r₂, s₂⟩ h₂ heq => by
          simp only [A1, Finset.mem_filter] at h₁ h₂
          have hs : s₁ = s₂ := congrArg Prod.fst heq
          exact Prod.ext (h₁.2.1.trans h₂.2.1.symm) hs)
        (fun p hp => by
          simp only [A2, S, mem_pairsLt, Finset.mem_filter] at hp
          rcases hp with ⟨_, h1, h2, h3⟩
          exact ⟨(a, p.1), by simp only [A1, S, mem_pairsLt, Finset.mem_filter]; exact ⟨h1, trivial, h1, h2⟩, Prod.ext rfl h3.symm⟩)
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    have hflt_eq : S.filter (fun p => p = (a, b) ∨ (a.val < p.1.val ∧ p.1.val < b.val ∧ p.2 = b) ∨
        (p.1 = a ∧ a.val < p.2.val ∧ p.2.val < b.val)) = insert (a, b) (A1 ∪ A2) := by
      ext p; simp only [A1, A2, Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
      constructor
      · rintro ⟨hp, rfl | h2 | h1⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨hp, h2⟩)
        · exact Or.inr (Or.inl ⟨hp, h1⟩)
      · rintro (rfl | ⟨hp, h1⟩ | ⟨hp, h2⟩)
        · exact ⟨mem_pairsLt.mpr hab, Or.inl rfl⟩
        · exact ⟨hp, Or.inr (Or.inr h1)⟩
        · exact ⟨hp, Or.inr (Or.inl h2)⟩
    have hnot : (a, b) ∉ A1 ∪ A2 := by
      simp only [A1, A2, Finset.mem_union, Finset.mem_filter]; omega
    have hdisj : Disjoint A1 A2 := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [A1, A2, Finset.mem_filter] at h1 h2; omega
    rw [hflt_eq, Finset.card_insert_of_notMem hnot, Finset.card_union_of_disjoint hdisj,
        hcard_eq, show A2.card + A2.card + 1 = 2 * A2.card + 1 by omega, pow_succ, pow_mul]
    norm_num
  have hperm_prod : ∏ p ∈ S, B_pair τ u (f p).1 (f p).2 = ∏ p ∈ S, B_pair τ u p.1 p.2 := by
    have hinv : ∀ p ∈ S, f (f p) = p := by
      rintro ⟨r, s⟩ hp
      have hrs : r.val < s.val := mem_pairsLt.mp hp
      dsimp only [f]
      by_cases hlt : (Equiv.swap a b r).val < (Equiv.swap a b s).val
      · rw [if_pos hlt]; simp only [Equiv.swap_apply_self, if_pos hrs]
      · rw [if_neg hlt]; dsimp only; rw [Equiv.swap_apply_self, Equiv.swap_apply_self, if_neg (by omega : ¬ s.val < r.val)]
    refine Finset.prod_bij (fun p _ => f p) ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨r, s⟩ hp
      have hrs : r.val < s.val := mem_pairsLt.mp hp
      have hne : Equiv.swap a b r ≠ Equiv.swap a b s :=
        fun h => by have := (Equiv.swap a b).injective h; subst this; omega
      dsimp only [f]; split_ifs with h
      · exact mem_pairsLt.mpr h
      · exact mem_pairsLt.mpr (Nat.lt_of_le_of_ne (Nat.le_of_not_lt h) (Ne.symm (Fin.val_ne_of_ne hne)))
    · intro p₁ h₁ p₂ h₂ heq
      rw [← hinv p₁ h₁, ← hinv p₂ h₂, heq]
    · intro p hp
      refine ⟨f p, ?_, hinv p hp⟩
      rcases p with ⟨r, s⟩
      have hrs : r.val < s.val := mem_pairsLt.mp hp
      have hne : Equiv.swap a b r ≠ Equiv.swap a b s :=
        fun h => by have := (Equiv.swap a b).injective h; subst this; omega
      dsimp only [f]; split_ifs with h
      · exact mem_pairsLt.mpr h
      · exact mem_pairsLt.mpr (Nat.lt_of_le_of_ne (Nat.le_of_not_lt h) (Ne.symm (Fin.val_ne_of_ne hne)))
  rw [Finset.prod_congr rfl hbij, Finset.prod_mul_distrib, hsgn_prod, hperm_prod]; ring

lemma B_func_perm {t : ℕ} {τ : ℂ} (hτ : 0 < τ.im) (u : Fin t → ℂ) (ρ : Equiv.Perm (Fin t)) :
    B_func τ (u ∘ ρ) = ((Equiv.Perm.sign ρ : ℤˣ) : ℂ) * B_func τ u := by
  induction ρ using Equiv.Perm.swap_induction_on generalizing u with
  | one => simp
  | swap_mul σ a b hab ih =>
    have hcomp : u ∘ (Equiv.swap a b * σ) = (u ∘ Equiv.swap a b) ∘ σ := rfl
    rw [hcomp, ih (u ∘ Equiv.swap a b)]
    have hswap : B_func τ (u ∘ Equiv.swap a b) = - B_func τ u := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
      · exact B_func_swap hτ u h
      · rw [Equiv.swap_comm]; exact B_func_swap hτ u h
    rw [hswap, map_mul, Equiv.Perm.sign_swap hab]; push_cast; ring

lemma B_func_add_const {t : ℕ} (τ : ℂ) (u : Fin t → ℂ) (a : ℂ) :
    B_func τ (fun j => u j + a) =
      e2pi (((t * (t - 1) / 2 : ℕ) : ℂ) * a) * B_func τ u := by
  dsimp only [B_func]
  have h1 : ∀ p ∈ pairsLt t,
      B_pair τ (fun j => u j + a) p.1 p.2 = e2pi a * B_pair τ u p.1 p.2 := by
    rintro ⟨r, s⟩ _
    dsimp only [B_pair]
    rw [show u r + a - (u s + a) = u r - u s by ring, e2pi_add]; ring
  rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const]
  congr 1
  rw [← e2pi_nat_mul]
  congr 1
  have hc := card_pairsLt t
  have : (pairsLt t).card = t * (t - 1) / 2 := by omega
  rw [this]

lemma B_func_shift_one {t : ℕ} (ht2 : 2 ≤ t) (τ : ℂ) (u : Fin t → ℂ) (s : ℂ) :
    B_func τ (lineShift ht2 u (s + 1)) = B_func τ (lineShift ht2 u s) := by
  dsimp only [B_func]
  apply Finset.prod_congr rfl; rintro ⟨r, c⟩ _
  dsimp only [B_pair]
  have he : ∀ j : Fin t, e2pi (lineShift ht2 u (s + 1) j) = e2pi (lineShift ht2 u s j) := by
    intro j
    by_cases h1 : j = ⟨1, by omega⟩
    · rw [h1, lineShift_apply_one, lineShift_apply_one,
          show u ⟨1, by omega⟩ - (s + 1) = (u ⟨1, by omega⟩ - s) - 1 by ring,
          e2pi_sub, e2pi_one, div_one]
    · by_cases h0 : j = ⟨0, by omega⟩
      · rw [h0, lineShift_apply_zero, lineShift_apply_zero,
            show u ⟨0, by omega⟩ + (s + 1) = (u ⟨0, by omega⟩ + s) + 1 by ring,
            e2pi_add, e2pi_one, mul_one]
      · rw [lineShift_apply_of_ne ht2 u (s + 1) h0 h1, lineShift_apply_of_ne ht2 u s h0 h1]
  rw [he c, e2pi_sub, e2pi_sub, he r, he c]

lemma B_func_shift_tau {t : ℕ} (ht2 : 2 ≤ t) {τ : ℂ} (hτ : 0 < τ.im) (u : Fin t → ℂ) (s : ℂ) :
    B_func τ (lineShift ht2 u (s + τ)) =
      e2pi (-(t : ℤ) * τ + (t : ℤ) * (u ⟨1, by omega⟩ - u ⟨0, by omega⟩ - 2 * s)) *
        B_func τ (lineShift ht2 u s) := by
  let v := lineShift ht2 u s
  let i0 : Fin t := ⟨0, by omega⟩
  let i1 : Fin t := ⟨1, by omega⟩
  let q := e2pi τ
  have hq : ‖q‖ < 1 := norm_e2pi_lt_one hτ
  have hq0 : q ≠ 0 := e2pi_ne_zero τ
  rw [lineShift_add]
  dsimp only [B_func]
  let S := pairsLt t
  let S01 : Finset (Fin t × Fin t) := {(i0, i1)}
  let S0k : Finset (Fin t × Fin t) := (Finset.univ.filter (fun k : Fin t => 2 ≤ k.val)).image (fun k => (i0, k))
  let S1k : Finset (Fin t × Fin t) := (Finset.univ.filter (fun k : Fin t => 2 ≤ k.val)).image (fun k => (i1, k))
  let Srest : Finset (Fin t × Fin t) := S.filter (fun p => 2 ≤ p.1.val ∧ 2 ≤ p.2.val)
  have hpart : S = S01 ∪ (S0k ∪ S1k) ∪ Srest := by
    ext ⟨r, c⟩
    simp only [S, S01, S0k, S1k, Srest, mem_pairsLt, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, i0, i1]
    constructor
    · intro hrc
      by_cases hr0 : r.val = 0
      · by_cases hc1 : c.val = 1
        · exact Or.inl (Or.inl (Prod.ext (Fin.ext hr0) (Fin.ext hc1)))
        · exact Or.inl (Or.inr (Or.inl ⟨c, by omega, Prod.ext (Fin.ext hr0.symm) rfl⟩))
      · by_cases hr1 : r.val = 1
        · exact Or.inl (Or.inr (Or.inr ⟨c, by omega, Prod.ext (Fin.ext hr1.symm) rfl⟩))
        · exact Or.inr ⟨hrc, by omega, by omega⟩
    · rintro ((h | (⟨k, hk, h⟩ | ⟨k, hk, h⟩)) | ⟨hrc, _, _⟩)
      · have h1 := congrArg (fun p : Fin t × Fin t => p.1.val) h
        have h2 := congrArg (fun p : Fin t × Fin t => p.2.val) h
        dsimp only at h1 h2; omega
      · have h1 := congrArg (fun p : Fin t × Fin t => p.1.val) h
        have h2 := congrArg (fun p : Fin t × Fin t => p.2.val) h
        dsimp only at h1 h2; omega
      · have h1 := congrArg (fun p : Fin t × Fin t => p.1.val) h
        have h2 := congrArg (fun p : Fin t × Fin t => p.2.val) h
        dsimp only at h1 h2; omega
      · exact hrc
  have hd_rest : Disjoint (S01 ∪ (S0k ∪ S1k)) Srest := by
    rw [Finset.disjoint_left]; rintro ⟨r, c⟩ h1 h2
    simp only [S01, S0k, S1k, Srest, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and, i0, i1] at h1 h2
    rcases h1 with h | (⟨k, _, h⟩ | ⟨k, _, h⟩)
    · have := congrArg (fun p : Fin t × Fin t => p.1.val) h; dsimp only at this; omega
    · have := congrArg (fun p : Fin t × Fin t => p.1.val) h; dsimp only at this; omega
    · have := congrArg (fun p : Fin t × Fin t => p.1.val) h; dsimp only at this; omega
  have hd_01 : Disjoint S01 (S0k ∪ S1k) := by
    rw [Finset.disjoint_left]; rintro ⟨r, c⟩ h1 h2
    simp only [S01, S0k, S1k, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and, i0, i1] at h1 h2
    cases h1
    rcases h2 with ⟨k, hk, h⟩ | ⟨k, hk, h⟩
    · have := congrArg (fun p : Fin t × Fin t => p.2.val) h; dsimp at this; omega
    · have := congrArg (fun p : Fin t × Fin t => p.1.val) h; dsimp at this; omega
  have hd_0k1k : Disjoint S0k S1k := by
    rw [Finset.disjoint_left]; rintro ⟨r, c⟩ h1 h2
    simp only [S0k, S1k, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, i0, i1] at h1 h2
    obtain ⟨_, _, h1'⟩ := h1; obtain ⟨_, _, h2'⟩ := h2
    have := congrArg (fun p : Fin t × Fin t => p.1.val) (h1'.trans h2'.symm); dsimp at this; omega
  have hmul_01 : B_pair τ (lineShift ht2 v τ) i0 i1 =
      (q⁻¹ ^ 2 * e2pi (2 * (v i1 - v i0))) * B_pair τ v i0 i1 := by
    dsimp only [B_pair]
    rw [lineShift_apply_zero, lineShift_apply_one,
        show v i0 + τ - (v i1 - τ) = 2 * τ + (v i0 - v i1) by ring,
        show v i1 - τ = (v i1) - τ by ring,
        e2pi_sub, e2pi_add, show e2pi (2 * τ) = q ^ 2 by simpa using e2pi_nat_mul 2 τ,
        P_theta_shift_sq hq hq0 (e2pi_ne_zero _)]
    have hw : (e2pi (v i0 - v i1))⁻¹ = e2pi (v i1 - v i0) := by rw [← e2pi_neg]; congr 1; ring
    rw [show e2pi (2 * (v i1 - v i0)) = e2pi (v i1 - v i0) ^ 2 by simpa using e2pi_nat_mul 2 (v i1 - v i0),
        hw]; dsimp only [q]; field_simp
  have hmul_pair : ∀ k : Fin t, 2 ≤ k.val →
      B_pair τ (lineShift ht2 v τ) i0 k * B_pair τ (lineShift ht2 v τ) i1 k =
      (q⁻¹ * e2pi (v i1 - v i0)) * (B_pair τ v i0 k * B_pair τ v i1 k) := by
    intro k hk
    have hk0 : k ≠ i0 := fun h => by have := congrArg Fin.val h; dsimp [i0] at this; omega
    have hk1 : k ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [i1] at this; omega
    dsimp only [B_pair]
    rw [lineShift_apply_zero, lineShift_apply_one, lineShift_apply_of_ne ht2 v τ hk0 hk1,
        show v i0 + τ - v k = τ + (v i0 - v k) by ring,
        show v i1 - τ - v k = -τ + (v i1 - v k) by ring,
        e2pi_add, e2pi_add, e2pi_neg,
        P_theta_shift hq hq0 (e2pi_ne_zero _),
        P_theta_shift_inv hq hq0 (e2pi_ne_zero _)]
    have hprod_e : (e2pi (v i0 - v k))⁻¹ * e2pi (v i1 - v k) = e2pi (v i1 - v i0) := by
      rw [← e2pi_neg, ← e2pi_add]; congr 1; ring
    linear_combination (norm := ring) q⁻¹ * hprod_e *
      (e2pi (v k) * P_theta q (e2pi (v i0 - v k)) * (e2pi (v k) * P_theta q (e2pi (v i1 - v k))))
  have hmul_rest : ∀ p ∈ Srest, B_pair τ (lineShift ht2 v τ) p.1 p.2 = B_pair τ v p.1 p.2 := by
    rintro ⟨r, c⟩ hp
    simp only [Srest, Finset.mem_filter] at hp
    have hr0 : r ≠ i0 := fun h => by have := congrArg Fin.val h; dsimp [i0] at this; omega
    have hr1 : r ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [i1] at this; omega
    have hc0 : c ≠ i0 := fun h => by have := congrArg Fin.val h; dsimp [i0] at this; omega
    have hc1 : c ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [i1] at this; omega
    dsimp only [B_pair]
    rw [lineShift_apply_of_ne ht2 v τ hr0 hr1, lineShift_apply_of_ne ht2 v τ hc0 hc1]
  have hprod_split : ∀ f : Fin t × Fin t → ℂ,
      ∏ p ∈ S, f p = f (i0, i1) *
        (∏ k ∈ Finset.univ.filter (fun k : Fin t => 2 ≤ k.val), (f (i0, k) * f (i1, k))) *
        ∏ p ∈ Srest, f p := by
    intro f
    rw [hpart, Finset.prod_union hd_rest, Finset.prod_union hd_01, Finset.prod_union hd_0k1k,
        Finset.prod_singleton,
        Finset.prod_image (fun a _ b _ h => congrArg Prod.snd h),
        Finset.prod_image (fun a _ b _ h => congrArg Prod.snd h),
        ← Finset.prod_mul_distrib]
  rw [hprod_split, hprod_split, hmul_01,
      Finset.prod_congr rfl (fun k hk => hmul_pair k (Finset.mem_filter.mp hk).2),
      Finset.prod_mul_distrib, Finset.prod_const,
      Finset.prod_congr rfl hmul_rest]
  have hcard_k : (Finset.univ.filter (fun k : Fin t => 2 ≤ k.val)).card = t - 2 := by
    have hsub : (Finset.univ : Finset (Fin t)) =
        insert i0 (insert i1 (Finset.univ.filter (fun k : Fin t => 2 ≤ k.val))) := by
      ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, i0, i1, true_iff]
      by_cases h0 : k.val = 0
      · exact Or.inl (Fin.ext h0)
      · by_cases h1 : k.val = 1
        · exact Or.inr (Or.inl (Fin.ext h1))
        · exact Or.inr (Or.inr (by omega))
    have hc := congrArg Finset.card hsub
    rw [Finset.card_univ, Fintype.card_fin,
        Finset.card_insert_of_notMem (by simp [i0, i1]),
        Finset.card_insert_of_notMem (by simp [i1])] at hc
    omega
  rw [hcard_k]
  have hvv : v i1 - v i0 = u i1 - u i0 - 2 * s := by
    dsimp only [v, i0, i1]; rw [lineShift_apply_one, lineShift_apply_zero]; ring
  have hfac : (q⁻¹ ^ 2 * e2pi (2 * (v i1 - v i0))) * (q⁻¹ * e2pi (v i1 - v i0)) ^ (t - 2) =
      e2pi (-(t : ℤ) * τ + (t : ℤ) * (u i1 - u i0 - 2 * s)) := by
    rw [hvv, mul_pow, show e2pi (2 * (u i1 - u i0 - 2 * s)) = e2pi (u i1 - u i0 - 2 * s) ^ 2 by
          simpa using e2pi_nat_mul 2 (u i1 - u i0 - 2 * s),
        show (q⁻¹ ^ 2 * e2pi (u i1 - u i0 - 2 * s) ^ 2) * (q⁻¹ ^ (t - 2) * e2pi (u i1 - u i0 - 2 * s) ^ (t - 2)) =
          q⁻¹ ^ (2 + (t - 2)) * e2pi (u i1 - u i0 - 2 * s) ^ (2 + (t - 2)) by ring,
        show 2 + (t - 2) = t by omega, e2pi_add,
        show e2pi (-(t : ℤ) * τ) = q⁻¹ ^ t by
          rw [show (-(t : ℤ) : ℂ) * τ = (-(t : ℤ) : ℤ) * τ by push_cast; ring, e2pi_int_mul, zpow_neg, zpow_natCast, inv_pow],
        show e2pi ((t : ℤ) * (u i1 - u i0 - 2 * s)) = e2pi (u i1 - u i0 - 2 * s) ^ t by
          simpa using e2pi_nat_mul t (u i1 - u i0 - 2 * s)]
  linear_combination (norm := ring) hfac *
    (B_pair τ v i0 i1 * (∏ k ∈ Finset.univ.filter (fun k : Fin t => 2 ≤ k.val), (B_pair τ v i0 k * B_pair τ v i1 k)) *
      ∏ p ∈ Srest, B_pair τ v p.1 p.2)

/-- Holomorphy, exact zeros, and simple-zero derivatives of `s ↦ ∏' n, (1 - q^(n+1) * e2pi (α + β*s))`. -/
lemma tprod_one_sub_holo {q α β : ℂ} (hq : ‖q‖ < 1) :
    Differentiable ℂ (fun s : ℂ => ∏' n : ℕ, (1 - q ^ (n + 1) * e2pi (α + β * s))) := by
  intro s0
  let R : ℝ := |α.im| + |β.im| * (|s0.re| + 1) + |β.re| * (|s0.im| + 1)
  let C : ℝ := Real.exp (2 * Real.pi * R)
  have hu : Summable (fun n : ℕ => ‖q‖ ^ (n + 1) * C) :=
    ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg q) hq)).mul_right C
  have hprod := Summable.hasProdLocallyUniformlyOn_nat_one_add (K := Metric.ball s0 1) Metric.isOpen_ball
    (f := fun n s => -(q ^ (n + 1) * e2pi (α + β * s))) hu
    (Filter.Eventually.of_forall fun n s hs => by
      have hd : ‖s - s0‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hs
      have hre : |s.re| ≤ |s0.re| + 1 := by
        have h1 : |s.re - s0.re| ≤ 1 := (Complex.abs_re_le_norm (s - s0)).trans hd.le
        have h2 := abs_add_le (s.re - s0.re) s0.re; simp at h2; linarith
      have him : |s.im| ≤ |s0.im| + 1 := by
        have h1 : |s.im - s0.im| ≤ 1 := (Complex.abs_im_le_norm (s - s0)).trans hd.le
        have h2 := abs_add_le (s.im - s0.im) s0.im; simp at h2; linarith
      have haim : |(α + β * s).im| ≤ R := by
        rw [Complex.add_im, Complex.mul_im]
        have := abs_add_le α.im (β.re * s.im + β.im * s.re)
        have := abs_add_le (β.re * s.im) (β.im * s.re)
        rw [abs_mul, abs_mul] at *
        have h1 : |β.re| * |s.im| ≤ |β.re| * (|s0.im| + 1) := mul_le_mul_of_nonneg_left him (abs_nonneg _)
        have h2 : |β.im| * |s.re| ≤ |β.im| * (|s0.re| + 1) := mul_le_mul_of_nonneg_left hre (abs_nonneg _)
        dsimp only [R]; linarith
      rw [norm_neg, norm_mul, norm_pow, norm_e2pi]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg (norm_nonneg _) _)
      apply Real.exp_le_exp.mpr
      have := neg_abs_le (α + β * s).im; nlinarith [Real.pi_pos])
    (fun n => (continuous_const.mul (continuous_e2pi.comp (continuous_const.add (continuous_const.mul continuous_id))) |>.neg).continuousOn)
  have hd_on : DifferentiableOn ℂ (fun s => ∏' n : ℕ, (1 + -(q ^ (n + 1) * e2pi (α + β * s)))) (Metric.ball s0 1) :=
    hprod.differentiableOn (Filter.Eventually.of_forall fun t => by
      rw [show (fun s : ℂ => ∏ n ∈ t, (1 + -(q ^ (n + 1) * e2pi (α + β * s)))) = ∏ n ∈ t, fun s : ℂ => 1 + -(q ^ (n + 1) * e2pi (α + β * s)) by ext s; simp]
      exact DifferentiableOn.finsetProd fun n _ =>
        (differentiable_const 1).add ((differentiable_e2pi.comp ((differentiable_const α).add (differentiable_id.const_mul β))).const_mul _ |>.neg) |>.differentiableOn)
      Metric.isOpen_ball
  simpa [sub_eq_add_neg] using hd_on.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))

lemma tprod_one_sub_eq_zero_iff {q c : ℂ} (hq : ‖q‖ < 1) :
    (∏' n : ℕ, (1 - q ^ (n + 1) * c)) = 0 ↔ ∃ n : ℕ, 1 - q ^ (n + 1) * c = 0 := by
  have htend : Filter.Tendsto (fun n : ℕ => ‖q‖ ^ (n + 1) * ‖c‖) Filter.atTop (nhds 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).comp (Filter.tendsto_add_atTop_nat 1)
    simpa using this.mul_const ‖c‖
  obtain ⟨N, hN⟩ := (htend.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)).exists_forall_of_atTop
  have hm := multipliable_one_sub_q_mul (q := q) (c := c) hq
  have hmN : Multipliable (fun n : ℕ => 1 - q ^ (n + N + 1) * c) := by simpa [add_assoc] using multipliable_one_sub_q_pow_add (c := c) hq (N + 1)
  rw [← complex_prod_mul_tprod_nat_add N hm (by simpa [add_assoc] using hmN)]
  have htail_ne : (∏' n : ℕ, (1 - q ^ (n + N + 1) * c)) ≠ 0 := by
    have hlog_sum : Summable (fun n : ℕ => Complex.log (1 + -(q ^ (n + N + 1) * c))) := by
      have hg : Summable (fun n : ℕ => (3 / 2 : ℝ) * (‖q‖ ^ (n + N + 1) * ‖c‖)) :=
        (((summable_nat_add_iff (N + 1)).mpr (summable_geometric_of_lt_one (norm_nonneg q) hq)).mul_right ‖c‖).mul_left (3 / 2)
      exact Summable.of_norm_bounded hg fun n => by
        have hle : ‖-(q ^ (n + N + 1) * c)‖ ≤ 1 / 2 := by
          rw [norm_neg, norm_mul, norm_pow]; exact hN (n + N) (by omega)
        simpa [norm_neg, norm_mul, norm_pow] using Complex.norm_log_one_add_half_le_self hle
    have hne : ∀ n : ℕ, 1 - q ^ (n + N + 1) * c ≠ 0 := fun n h0 => by
      have h1 : ‖q ^ (n + N + 1) * c‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
      have h2 := hN (n + N) (by omega); rw [norm_mul, norm_pow] at h1; linarith
    have heq := Complex.cexp_tsum_eq_tprod hne (by simpa [sub_eq_add_neg] using hlog_sum)
    rw [← heq]; exact Complex.exp_ne_zero _
  rw [mul_eq_zero, or_iff_left htail_ne, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨n, _, hn⟩; exact ⟨n, hn⟩
  · rintro ⟨n, hn⟩
    refine ⟨n, Finset.mem_range.mpr ?_, hn⟩
    by_contra hge; push Not at hge
    have h1 : ‖q ^ (n + 1) * c‖ = 1 := by rw [(sub_eq_zero.mp hn).symm, norm_one]
    have h2 := hN n hge; rw [norm_mul, norm_pow] at h1; linarith

lemma hasDerivAt_tprod_one_sub_simple_zero {q α β s0 : ℂ} (hq : ‖q‖ < 1) (hβ : β ≠ 0)
    {n0 : ℕ} (hz : 1 - q ^ (n0 + 1) * e2pi (α + β * s0) = 0)
    (hother : ∀ n : ℕ, n ≠ n0 → 1 - q ^ (n + 1) * e2pi (α + β * s0) ≠ 0) :
    deriv (fun s : ℂ => ∏' n : ℕ, (1 - q ^ (n + 1) * e2pi (α + β * s))) s0 ≠ 0 := by
  let F : ℕ → ℂ → ℂ := fun n s => 1 - q ^ (n + 1) * e2pi (α + β * s)
  let N : ℕ := n0 + 1
  let G : ℂ → ℂ := fun s => (∏ n ∈ (Finset.range N).erase n0, F n s) * ∏' n : ℕ, F (n + N) s
  have hmemN : n0 ∈ Finset.range N := Finset.mem_range.mpr (Nat.lt_succ_self n0)
  have heq : (fun s : ℂ => ∏' n : ℕ, F n s) = fun s => F n0 s * G s := by
    funext s
    have hm := multipliable_one_sub_q_mul (q := q) (c := e2pi (α + β * s)) hq
    have hmN : Multipliable (fun n : ℕ => F (n + N) s) := by
      have h1 := multipliable_one_sub_q_mul (q := q) (c := q ^ N * e2pi (α + β * s)) hq
      exact h1.congr fun n => by dsimp only [F]; rw [← mul_assoc, ← pow_add, show n + 1 + N = n + N + 1 by omega]
    have hsplit := complex_prod_mul_tprod_nat_add N hm hmN
    have hprod_eq : (∏ n ∈ Finset.range N, F n s) = F n0 s * ∏ n ∈ (Finset.range N).erase n0, F n s :=
      (Finset.mul_prod_erase (Finset.range N) (fun n => F n s) hmemN).symm
    rw [show (∏' n : ℕ, F n s) = (∏ n ∈ Finset.range N, F n s) * ∏' n : ℕ, F (n + N) s from hsplit.symm,
        hprod_eq]
    dsimp only [G]; ring
  have hF0_d : HasDerivAt (F n0) (-(q ^ (n0 + 1) * (2 * Real.pi * Complex.I * β * e2pi (α + β * s0)))) s0 := by
    have hlin : HasDerivAt (fun s : ℂ => α + β * s) β s0 := by
      have h := (hasDerivAt_const s0 α).add ((hasDerivAt_id s0).const_mul β)
      rwa [zero_add, mul_one] at h
    have hce := (hasDerivAt_e2pi (α + β * s0)).comp s0 hlin
    have h1 := (hasDerivAt_const s0 (1 : ℂ)).sub (hce.const_mul (q ^ (n0 + 1)))
    have hd_eq : (0 : ℂ) - q ^ (n0 + 1) * (2 * Real.pi * Complex.I * e2pi (α + β * s0) * β) =
        -(q ^ (n0 + 1) * (2 * Real.pi * Complex.I * β * e2pi (α + β * s0))) := by ring
    exact hd_eq ▸ h1
  have hG_d : DifferentiableAt ℂ G s0 := by
    refine DifferentiableAt.mul ?_ ?_
    · rw [show (fun s : ℂ => ∏ n ∈ (Finset.range N).erase n0, F n s) =
          ∏ n ∈ (Finset.range N).erase n0, fun s => F n s by ext s; simp]
      exact (Differentiable.finsetProd fun n _ =>
        (differentiable_const 1).sub ((differentiable_e2pi.comp ((differentiable_const α).add (differentiable_id.const_mul β))).const_mul _)).differentiableAt
    · by_cases hq0 : q = 0
      · simp [F, hq0, N]
      · have hqN : ∃ τ0 : ℂ, q ^ N = e2pi τ0 :=
          ⟨Complex.log (q ^ N) / (2 * Real.pi * Complex.I), by
            dsimp only [e2pi]
            have hne : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
            rw [mul_div_cancel₀ _ hne, Complex.exp_log (pow_ne_zero N hq0)]⟩
        obtain ⟨τ0, hτ0⟩ := hqN
        have hft : (fun s : ℂ => ∏' n : ℕ, F (n + N) s) =
            (fun s : ℂ => ∏' n : ℕ, (1 - q ^ (n + 1) * e2pi ((α + τ0) + β * s))) := by
          funext s; apply tprod_congr; intro n; dsimp only [F]
          conv_rhs => rw [show α + τ0 + β * s = τ0 + (α + β * s) by ring, e2pi_add, ← hτ0, ← mul_assoc, ← pow_add, show n + 1 + N = n + N + 1 by omega]
        rw [hft]; exact (tprod_one_sub_holo hq) s0
  have hmd : HasDerivAt (fun s => F n0 s * G s) _ s0 := hF0_d.mul hG_d.hasDerivAt
  rw [heq, hmd.deriv, show F n0 s0 = 0 from hz, zero_mul, add_zero]
  have hG_ne : G s0 ≠ 0 := by
    dsimp only [G]
    apply mul_ne_zero
    · exact Finset.prod_ne_zero_iff.mpr fun n hn => hother n (Finset.ne_of_mem_erase hn)
    · have htail_eq : (∏' n : ℕ, F (n + N) s0) = ∏' n : ℕ, (1 - q ^ (n + 1) * (q ^ N * e2pi (α + β * s0))) :=
        tprod_congr fun n => by dsimp only [F]; rw [← mul_assoc, ← pow_add, show n + 1 + N = n + N + 1 by omega]
      rw [htail_eq, Ne, tprod_one_sub_eq_zero_iff hq]
      rintro ⟨m, hm0⟩
      apply hother (m + N) (by omega)
      rw [show m + N + 1 = m + 1 + N by omega, pow_add, mul_assoc]
      exact hm0
  apply mul_ne_zero _ hG_ne
  apply neg_ne_zero.mpr
  apply mul_ne_zero
  · exact pow_ne_zero _ (fun hq0 => by simp [hq0] at hz)
  · simp [Real.pi_ne_zero, Complex.I_ne_zero, hβ, e2pi_ne_zero]

lemma B_pair_eq_zero_iff {t : ℕ} {τ : ℂ} (hτ : 0 < τ.im) (u : Fin t → ℂ) (r s : Fin t) :
    B_pair τ u r s = 0 ↔ ∃ m k : ℤ, u r - u s = (m : ℂ) * τ + (k : ℂ) := by
  dsimp only [B_pair]
  have hq := norm_e2pi_lt_one hτ
  rw [mul_eq_zero, or_iff_right (e2pi_ne_zero _), P_theta_eq_mul hq,
      mul_eq_zero, mul_eq_zero, tprod_one_sub_eq_zero_iff hq, tprod_one_sub_eq_zero_iff hq]
  constructor
  · rintro ((h0 | ⟨n, hn⟩) | ⟨n, hn⟩)
    · have : e2pi (u r - u s) = 1 := (sub_eq_zero.mp h0).symm
      obtain ⟨k, hk⟩ := (e2pi_eq_one_iff _).mp this
      exact ⟨0, k, by simpa using hk⟩
    · have h1 : e2pi (((n + 1 : ℕ) : ℂ) * τ + (u r - u s)) = 1 := by
        rw [e2pi_add, e2pi_nat_mul]; exact (sub_eq_zero.mp hn).symm
      obtain ⟨k, hk⟩ := (e2pi_eq_one_iff _).mp h1
      exact ⟨-((n + 1 : ℕ) : ℤ), k, by rw [Int.cast_neg, Int.cast_natCast]; linear_combination hk⟩
    · have h1 : e2pi (((n + 1 : ℕ) : ℂ) * τ - (u r - u s)) = 1 := by
        rw [e2pi_sub, e2pi_nat_mul, div_eq_mul_inv]; exact (sub_eq_zero.mp hn).symm
      obtain ⟨k, hk⟩ := (e2pi_eq_one_iff _).mp h1
      exact ⟨((n + 1 : ℕ) : ℤ), -k, by rw [Int.cast_neg, Int.cast_natCast]; linear_combination -hk⟩
  · rintro ⟨m, k, hmk⟩
    by_cases hm : m = 0
    · left; left; subst hm; simp only [Int.cast_zero, zero_mul, zero_add] at hmk
      rw [hmk, e2pi_int, sub_self]
    · by_cases hlt : m < 0
      · left; right
        refine ⟨(-m).toNat - 1, ?_⟩
        rw [show (-m).toNat - 1 + 1 = (-m).toNat by omega, ← e2pi_nat_mul, ← e2pi_add]
        have : (((-m).toNat : ℕ) : ℂ) * τ + (u r - u s) = (k : ℂ) := by
          rw [hmk]; have : (((-m).toNat : ℕ) : ℤ) = -m := Int.toNat_of_nonneg (by omega)
          have hC : (((-m).toNat : ℕ) : ℂ) = -(m : ℂ) := by exact_mod_cast this
          rw [hC]; ring
        rw [this, e2pi_int, sub_self]
      · right
        refine ⟨m.toNat - 1, ?_⟩
        rw [show m.toNat - 1 + 1 = m.toNat by omega, ← e2pi_nat_mul, ← e2pi_neg, ← e2pi_add]
        have : ((m.toNat : ℕ) : ℂ) * τ + -(u r - u s) = ((-k : ℤ) : ℂ) := by
          rw [hmk]; have : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg (by omega)
          have hC : ((m.toNat : ℕ) : ℂ) = (m : ℂ) := by exact_mod_cast this
          rw [hC]; push_cast; ring
        rw [this, e2pi_int, sub_self]

lemma B_func_eq_zero_iff {t : ℕ} {τ : ℂ} (hτ : 0 < τ.im) (u : Fin t → ℂ) :
    B_func τ u = 0 ↔ ∃ p ∈ pairsLt t, ∃ m k : ℤ, u p.1 - u p.2 = (m : ℂ) * τ + (k : ℂ) := by
  dsimp only [B_func]; rw [Finset.prod_eq_zero_iff]
  simp_rw [B_pair_eq_zero_iff hτ]

lemma differentiable_B_func_line {t : ℕ} (ht2 : 2 ≤ t) {τ : ℂ} (hτ : 0 < τ.im) (u : Fin t → ℂ) :
    Differentiable ℂ (fun s : ℂ => B_func τ (lineShift ht2 u s)) := by
  have hq := norm_e2pi_lt_one hτ
  dsimp only [B_func]
  rw [show (fun s : ℂ => ∏ p ∈ pairsLt t, B_pair τ (lineShift ht2 u s) p.1 p.2) =
      ∏ p ∈ pairsLt t, fun s : ℂ => B_pair τ (lineShift ht2 u s) p.1 p.2 by ext s; simp]
  refine Differentiable.finsetProd fun p hp => ?_
  have hcoord : ∀ j : Fin t, Differentiable ℂ (fun s : ℂ => lineShift ht2 u s j) := fun j => by
    by_cases h1 : j = ⟨1, by omega⟩
    · simp_rw [h1, lineShift_apply_one]; exact (differentiable_const _).sub differentiable_id
    · by_cases h0 : j = ⟨0, by omega⟩
      · simp_rw [h0, lineShift_apply_zero]; exact (differentiable_const _).add differentiable_id
      · simp_rw [lineShift_apply_of_ne ht2 u _ h0 h1]; exact differentiable_const _
  have hdiff_eq : ∃ α β : ℂ, ∀ s : ℂ, lineShift ht2 u s p.1 - lineShift ht2 u s p.2 = α + β * s := by
    by_cases h10 : p.1 = ⟨0, by omega⟩
    · by_cases h21 : p.2 = ⟨1, by omega⟩
      · exact ⟨u p.1 - u p.2, 2, fun s => by rw [h10, h21, lineShift_apply_zero, lineShift_apply_one]; ring⟩
      · have h20 : p.2 ≠ ⟨0, by omega⟩ := fun h => by have hp' := mem_pairsLt.mp hp; rw [h10, h] at hp'; omega
        exact ⟨u p.1 - u p.2, 1, fun s => by rw [h10, lineShift_apply_zero, lineShift_apply_of_ne ht2 u s h20 h21]; ring⟩
    · by_cases h11 : p.1 = ⟨1, by omega⟩
      · have h20 : p.2 ≠ ⟨0, by omega⟩ := fun h => by
          have := mem_pairsLt.mp (by assumption : p ∈ pairsLt t); rw [h11, h] at this; dsimp at this; omega
        have h21 : p.2 ≠ ⟨1, by omega⟩ := fun h => by
          have := mem_pairsLt.mp (by assumption : p ∈ pairsLt t); rw [h11, h] at this; omega
        exact ⟨u p.1 - u p.2, -1, fun s => by rw [h11, lineShift_apply_one, lineShift_apply_of_ne ht2 u s h20 h21]; ring⟩
      · by_cases h20 : p.2 = ⟨0, by omega⟩
        · exact ⟨u p.1 - u p.2, -1, fun s => by rw [lineShift_apply_of_ne ht2 u s h10 h11, h20, lineShift_apply_zero]; ring⟩
        · by_cases h21 : p.2 = ⟨1, by omega⟩
          · exact ⟨u p.1 - u p.2, 1, fun s => by rw [lineShift_apply_of_ne ht2 u s h10 h11, h21, lineShift_apply_one]; ring⟩
          · exact ⟨u p.1 - u p.2, 0, fun s => by rw [lineShift_apply_of_ne ht2 u s h10 h11, lineShift_apply_of_ne ht2 u s h20 h21]; ring⟩
  obtain ⟨α, β, hαβ⟩ := hdiff_eq
  have heq : (fun s : ℂ => B_pair τ (lineShift ht2 u s) p.1 p.2) = fun s =>
      e2pi (lineShift ht2 u s p.2) *
      ((1 - e2pi (α + β * s)) *
       (∏' n : ℕ, (1 - (e2pi τ) ^ (n + 1) * e2pi (α + β * s))) *
       (∏' n : ℕ, (1 - (e2pi τ) ^ (n + 1) * e2pi ((-α) + (-β) * s)))) := by
    funext s; dsimp only [B_pair]; rw [P_theta_eq_mul hq, hαβ s, ← e2pi_neg]
    congr 3; ring
  rw [heq]
  exact (differentiable_e2pi.comp (hcoord p.2)).mul
    (((differentiable_const 1).sub (differentiable_e2pi.comp ((differentiable_const α).add (differentiable_id.const_mul β)))).mul
      (tprod_one_sub_holo hq) |>.mul (tprod_one_sub_holo hq))

/-- Genericity condition for moving `(u 0, u 1)` along `lineShift`. -/
def LineGeneric {t : ℕ} (ht2 : 2 ≤ t) (τ : ℂ) (u : Fin t → ℂ) : Prop :=
  (∀ a b : Fin t, 2 ≤ a.val → a.val < b.val → ∀ m k : ℤ, u a - u b ≠ (m : ℂ) * τ + (k : ℂ)) ∧
  (∀ a b : Fin t, 2 ≤ a.val → 2 ≤ b.val → ∀ m k : ℤ,
    u ⟨0, by omega⟩ + u ⟨1, by omega⟩ - u a - u b ≠ (m : ℂ) * τ + (k : ℂ))

/-- Helper: simple zero of `B_pair` along a nonconstant linear argument `α + β * s` (`β ≠ 0`). -/
lemma B_pair_simple_zero_linear {q τ α β s0 : ℂ} (hq_eq : q = e2pi τ) (hτ : 0 < τ.im) (hβ : β ≠ 0)
    (hz : ∃ m k : ℤ, α + β * s0 = (m : ℂ) * τ + (k : ℂ)) :
    deriv (fun s : ℂ => P_theta q (e2pi (α + β * s))) s0 ≠ 0 := by
  subst hq_eq
  have hq : ‖e2pi τ‖ < 1 := norm_e2pi_lt_one hτ
  obtain ⟨m, k, hmk⟩ := hz
  have hm_uniq : ∀ m' k' : ℤ, α + β * s0 = (m' : ℂ) * τ + (k' : ℂ) → m' = m := by
    intro m' k' h'
    have him := congrArg Complex.im (h'.symm.trans hmk)
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      zero_mul, add_zero] at him
    have : (m' : ℝ) = (m : ℝ) := mul_right_cancel₀ hτ.ne' (by linarith)
    exact_mod_cast this
  have heq : (fun s : ℂ => P_theta (e2pi τ) (e2pi (α + β * s))) = fun s =>
      (1 - e2pi (α + β * s)) *
      (∏' n : ℕ, (1 - (e2pi τ) ^ (n + 1) * e2pi (α + β * s))) *
      (∏' n : ℕ, (1 - (e2pi τ) ^ (n + 1) * e2pi ((-α) + (-β) * s))) := by
    funext s; rw [P_theta_eq_mul hq, ← e2pi_neg]; congr 2; ring
  rw [heq]
  have hf1_d : DifferentiableAt ℂ (fun s : ℂ => 1 - e2pi (α + β * s)) s0 :=
    ((differentiable_const 1).sub (differentiable_e2pi.comp ((differentiable_const α).add (differentiable_id.const_mul β)))) s0
  have hf2_d : DifferentiableAt ℂ (fun s : ℂ => ∏' n : ℕ, (1 - (e2pi τ) ^ (n + 1) * e2pi (α + β * s))) s0 :=
    (tprod_one_sub_holo hq) s0
  have hf3_d : DifferentiableAt ℂ (fun s : ℂ => ∏' n : ℕ, (1 - (e2pi τ) ^ (n + 1) * e2pi ((-α) + (-β) * s))) s0 :=
    (tprod_one_sub_holo hq) s0
  have hne_0 : ∀ n : ℕ, 1 - (e2pi τ) ^ (n + 1) * e2pi (α + β * s0) = 0 → m = -((n + 1 : ℕ) : ℤ) := by
    intro n hn
    have h1 : e2pi (((n + 1 : ℕ) : ℂ) * τ + (α + β * s0)) = 1 := by
      rw [e2pi_add, e2pi_nat_mul]; exact (sub_eq_zero.mp hn).symm
    obtain ⟨k', hk'⟩ := (e2pi_eq_one_iff _).mp h1
    exact (hm_uniq (-((n + 1 : ℕ) : ℤ)) k' (by rw [Int.cast_neg, Int.cast_natCast]; linear_combination hk')).symm
  have hne_1 : ∀ n : ℕ, 1 - (e2pi τ) ^ (n + 1) * e2pi ((-α) + (-β) * s0) = 0 → m = ((n + 1 : ℕ) : ℤ) := by
    intro n hn
    have h1 : e2pi (((n + 1 : ℕ) : ℂ) * τ + ((-α) + (-β) * s0)) = 1 := by
      rw [e2pi_add, e2pi_nat_mul]; exact (sub_eq_zero.mp hn).symm
    obtain ⟨k', hk'⟩ := (e2pi_eq_one_iff _).mp h1
    exact (hm_uniq ((n + 1 : ℕ) : ℤ) (-k') (by rw [Int.cast_neg, Int.cast_natCast]; linear_combination -hk')).symm
  by_cases hm0 : m = 0
  · have h1z : 1 - e2pi (α + β * s0) = 0 := by
      subst hm0; simp only [Int.cast_zero, zero_mul, zero_add] at hmk; rw [hmk, e2pi_int, sub_self]
    have h2ne : (∏' n : ℕ, (1 - (e2pi τ) ^ (n + 1) * e2pi (α + β * s0))) ≠ 0 := by
      rw [Ne, tprod_one_sub_eq_zero_iff hq]; rintro ⟨n, hn⟩; have := hne_0 n hn; omega
    have h3ne : (∏' n : ℕ, (1 - (e2pi τ) ^ (n + 1) * e2pi ((-α) + (-β) * s0))) ≠ 0 := by
      rw [Ne, tprod_one_sub_eq_zero_iff hq]; rintro ⟨n, hn⟩; have := hne_1 n hn; omega
    have h1d : deriv (fun s : ℂ => 1 - e2pi (α + β * s)) s0 ≠ 0 := by
      have hd : HasDerivAt (fun s : ℂ => 1 - e2pi (α + β * s)) (-(2 * Real.pi * Complex.I * β * e2pi (α + β * s0))) s0 := by
        have hlin : HasDerivAt (fun s : ℂ => α + β * s) β s0 := by
          have h := (hasDerivAt_const s0 α).add ((hasDerivAt_id s0).const_mul β)
          rwa [zero_add, mul_one] at h
        have hd0 := (hasDerivAt_const s0 (1 : ℂ)).sub ((hasDerivAt_e2pi (α + β * s0)).comp s0 hlin)
        have hde : (0 : ℂ) - 2 * Real.pi * Complex.I * e2pi (α + β * s0) * β =
            -(2 * Real.pi * Complex.I * β * e2pi (α + β * s0)) := by ring
        exact hde ▸ hd0
      rw [hd.deriv]; simp [Real.pi_ne_zero, Complex.I_ne_zero, hβ, e2pi_ne_zero]
    have hmul_d : HasDerivAt (fun s : ℂ => ((1 - e2pi (α + β * s)) * ∏' n : ℕ, (1 - (e2pi τ) ^ (n + 1) * e2pi (α + β * s))) * ∏' n : ℕ, (1 - (e2pi τ) ^ (n + 1) * e2pi ((-α) + (-β) * s))) _ s0 := (hf1_d.hasDerivAt.mul hf2_d.hasDerivAt).mul hf3_d.hasDerivAt
    rw [hmul_d.deriv]
    dsimp only [Pi.mul_apply]; rw [h1z, zero_mul, add_zero, zero_mul, zero_mul, add_zero]
    exact mul_ne_zero (mul_ne_zero h1d h2ne) h3ne
  · by_cases hlt : m < 0
    · let n0 : ℕ := (-m).toNat - 1
      have hn0 : 1 - (e2pi τ) ^ (n0 + 1) * e2pi (α + β * s0) = 0 := by
        rw [show n0 + 1 = (-m).toNat by omega, ← e2pi_nat_mul, ← e2pi_add]
        have : (((-m).toNat : ℕ) : ℂ) * τ + (α + β * s0) = (k : ℂ) := by
          rw [hmk]; have hC : (((-m).toNat : ℕ) : ℂ) = -(m : ℂ) := by exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ -m))
          rw [hC]; ring
        rw [this, e2pi_int, sub_self]
      have h1ne : 1 - e2pi (α + β * s0) ≠ 0 := fun h0 => by
        obtain ⟨k', hk'⟩ := (e2pi_eq_one_iff _).mp (sub_eq_zero.mp h0).symm
        exact hm0 (hm_uniq 0 k' (by simpa using hk')).symm
      have h3ne : (∏' n : ℕ, (1 - (e2pi τ) ^ (n + 1) * e2pi ((-α) + (-β) * s0))) ≠ 0 := by
        rw [Ne, tprod_one_sub_eq_zero_iff hq]; rintro ⟨n, hn⟩; have := hne_1 n hn; omega
      have h2d := hasDerivAt_tprod_one_sub_simple_zero hq hβ hn0 fun n hn h0 => by
        have := hne_0 n h0; omega
      have hmul_d : HasDerivAt (fun s : ℂ => ((1 - e2pi (α + β * s)) * ∏' n : ℕ, (1 - (e2pi τ) ^ (n + 1) * e2pi (α + β * s))) * ∏' n : ℕ, (1 - (e2pi τ) ^ (n + 1) * e2pi ((-α) + (-β) * s))) _ s0 := (hf1_d.hasDerivAt.mul hf2_d.hasDerivAt).mul hf3_d.hasDerivAt
      rw [hmul_d.deriv]
      have h2z : (∏' n : ℕ, (1 - (e2pi τ) ^ (n + 1) * e2pi (α + β * s0))) = 0 :=
        (tprod_one_sub_eq_zero_iff hq).mpr ⟨n0, hn0⟩
      dsimp only [Pi.mul_apply]; rw [h2z, mul_zero, mul_zero, zero_mul, add_zero, zero_add]
      exact mul_ne_zero (mul_ne_zero h1ne h2d) h3ne
    · let n0 : ℕ := m.toNat - 1
      have hn0 : 1 - (e2pi τ) ^ (n0 + 1) * e2pi ((-α) + (-β) * s0) = 0 := by
        rw [show n0 + 1 = m.toNat by omega, ← e2pi_nat_mul, ← e2pi_add]
        have : ((m.toNat : ℕ) : ℂ) * τ + ((-α) + (-β) * s0) = ((-k : ℤ) : ℂ) := by
          have hC : ((m.toNat : ℕ) : ℂ) = (m : ℂ) := by exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ m))
          rw [hC, show (-α) + (-β) * s0 = -(α + β * s0) by ring, hmk]; push_cast; ring
        rw [this, e2pi_int, sub_self]
      have h1ne : 1 - e2pi (α + β * s0) ≠ 0 := fun h0 => by
        obtain ⟨k', hk'⟩ := (e2pi_eq_one_iff _).mp (sub_eq_zero.mp h0).symm
        exact hm0 (hm_uniq 0 k' (by simpa using hk')).symm
      have h2ne : (∏' n : ℕ, (1 - (e2pi τ) ^ (n + 1) * e2pi (α + β * s0))) ≠ 0 := by
        rw [Ne, tprod_one_sub_eq_zero_iff hq]; rintro ⟨n, hn⟩; have := hne_0 n hn; omega
      have h3d := hasDerivAt_tprod_one_sub_simple_zero hq (neg_ne_zero.mpr hβ) hn0 fun n hn h0 => by
        have := hne_1 n h0; omega
      have hmul_d : HasDerivAt (fun s : ℂ => ((1 - e2pi (α + β * s)) * ∏' n : ℕ, (1 - (e2pi τ) ^ (n + 1) * e2pi (α + β * s))) * ∏' n : ℕ, (1 - (e2pi τ) ^ (n + 1) * e2pi ((-α) + (-β) * s))) _ s0 := (hf1_d.hasDerivAt.mul hf2_d.hasDerivAt).mul hf3_d.hasDerivAt
      rw [hmul_d.deriv]
      have h3z : (∏' n : ℕ, (1 - (e2pi τ) ^ (n + 1) * e2pi ((-α) + (-β) * s0))) = 0 :=
        (tprod_one_sub_eq_zero_iff hq).mpr ⟨n0, hn0⟩
      dsimp only [Pi.mul_apply]; rw [h3z, mul_zero, zero_add]
      exact mul_ne_zero (mul_ne_zero h1ne h2ne) h3d


/-- Under `LineGeneric`, every zero of `s ↦ B_func τ (lineShift ht2 u s)` is simple and kills `A_func`. -/
lemma lineGeneric_zero_props {t : ℕ} (ht2 : 2 ≤ t) {τ : ℂ} (hτ : 0 < τ.im)
    {u : Fin t → ℂ} (hg : LineGeneric ht2 τ u) {s0 : ℂ}
    (hz : B_func τ (lineShift ht2 u s0) = 0) :
    A_func (by omega) τ (lineShift ht2 u s0) = 0 ∧
    deriv (fun s : ℂ => B_func τ (lineShift ht2 u s)) s0 ≠ 0 := by
  let v := lineShift ht2 u s0
  obtain ⟨p0, hp0, m0, k0, hmk0⟩ := (B_func_eq_zero_iff hτ v).mp hz
  have hp0_lt : p0.1.val < p0.2.val := mem_pairsLt.mp hp0
  have hp0_ne : p0.1 ≠ p0.2 := Fin.ne_of_lt hp0_lt
  refine ⟨A_func_eq_zero_of_diff ht2 hp0_ne hmk0, ?_⟩
  -- Helper: compute linear coeff β for any pair in pairsLt t
  have hlin_pair : ∀ p ∈ pairsLt t,
      ∃ α β : ℂ, (∀ s : ℂ, lineShift ht2 u s p.1 - lineShift ht2 u s p.2 = α + β * s) ∧
      ((p.1.val = 0 ∧ p.2.val = 1 → β = 2) ∧
       (p.1.val = 0 ∧ 2 ≤ p.2.val → β = 1) ∧
       (p.1.val = 1 ∧ 2 ≤ p.2.val → β = -1) ∧
       (2 ≤ p.1.val ∧ 2 ≤ p.2.val → β = 0)) := by
    intro p hp
    have hlt := mem_pairsLt.mp hp
    by_cases h10 : p.1.val = 0
    · have hp1 : p.1 = ⟨0, by omega⟩ := Fin.ext h10
      by_cases h21 : p.2.val = 1
      · have hp2 : p.2 = ⟨1, by omega⟩ := Fin.ext h21
        exact ⟨u p.1 - u p.2, 2, fun s => by rw [hp1, hp2, lineShift_apply_zero, lineShift_apply_one]; ring,
          ⟨fun _ => rfl, fun h => by omega, fun h => by omega, fun h => by omega⟩⟩
      · have hp20 : p.2 ≠ ⟨0, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
        have hp21 : p.2 ≠ ⟨1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
        exact ⟨u p.1 - u p.2, 1, fun s => by rw [hp1, lineShift_apply_zero, lineShift_apply_of_ne ht2 u s hp20 hp21]; ring,
          ⟨fun h => by omega, fun _ => rfl, fun h => by omega, fun h => by omega⟩⟩
    · by_cases h11 : p.1.val = 1
      · have hp1 : p.1 = ⟨1, by omega⟩ := Fin.ext h11
        have hp20 : p.2 ≠ ⟨0, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
        have hp21 : p.2 ≠ ⟨1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
        exact ⟨u p.1 - u p.2, -1, fun s => by rw [hp1, lineShift_apply_one, lineShift_apply_of_ne ht2 u s hp20 hp21]; ring,
          ⟨fun h => by omega, fun h => by omega, fun _ => rfl, fun h => by omega⟩⟩
      · have hp10 : p.1 ≠ ⟨0, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
        have hp11 : p.1 ≠ ⟨1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
        have hp20 : p.2 ≠ ⟨0, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
        have hp21 : p.2 ≠ ⟨1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
        exact ⟨u p.1 - u p.2, 0, fun s => by rw [lineShift_apply_of_ne ht2 u s hp10 hp11, lineShift_apply_of_ne ht2 u s hp20 hp21]; ring,
          ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl⟩⟩
  -- Uniqueness of vanishing pair p0 under LineGeneric
  have huniq : ∀ p ∈ pairsLt t, p ≠ p0 → B_pair τ v p.1 p.2 ≠ 0 := by
    intro p hp hne hzp
    obtain ⟨m1, k1, hmk1⟩ := (B_pair_eq_zero_iff hτ v p.1 p.2).mp hzp
    have hp_lt : p.1.val < p.2.val := mem_pairsLt.mp hp
    have hnot_rest : ∀ q ∈ pairsLt t, 2 ≤ q.1.val → ∀ m k : ℤ, v q.1 - v q.2 ≠ (m : ℂ) * τ + (k : ℂ) := by
      intro q hq hq2 m k hmk
      have hqlt := mem_pairsLt.mp hq
      have hq10 : q.1 ≠ ⟨0, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
      have hq11 : q.1 ≠ ⟨1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
      have hq20 : q.2 ≠ ⟨0, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
      have hq21 : q.2 ≠ ⟨1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
      dsimp only [v] at hmk
      rw [lineShift_apply_of_ne ht2 u s0 hq10 hq11, lineShift_apply_of_ne ht2 u s0 hq20 hq21] at hmk
      exact hg.1 q.1 q.2 hq2 hqlt m k hmk
    have heq_01 : ∀ q ∈ pairsLt t, ∀ m k : ℤ, v q.1 - v q.2 = (m : ℂ) * τ + (k : ℂ) →
        (q.1.val = 0 ∧ q.2.val = 1 → u ⟨0, by omega⟩ - u ⟨1, by omega⟩ + 2 * s0 = (m : ℂ) * τ + (k : ℂ)) ∧
        (q.1.val = 0 ∧ 2 ≤ q.2.val → u ⟨0, by omega⟩ + s0 - u q.2 = (m : ℂ) * τ + (k : ℂ)) ∧
        (q.1.val = 1 ∧ 2 ≤ q.2.val → u ⟨1, by omega⟩ - s0 - u q.2 = (m : ℂ) * τ + (k : ℂ)) := by
      intro q hq m k hmk
      refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
      · have q1 : q.1 = ⟨0, by omega⟩ := Fin.ext h1
        have q2 : q.2 = ⟨1, by omega⟩ := Fin.ext h2
        dsimp only [v] at hmk; rw [q1, q2, lineShift_apply_zero, lineShift_apply_one] at hmk; linear_combination hmk
      · have q1 : q.1 = ⟨0, by omega⟩ := Fin.ext h1
        have q20 : q.2 ≠ ⟨0, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
        have q21 : q.2 ≠ ⟨1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
        dsimp only [v] at hmk; rw [q1, lineShift_apply_zero, lineShift_apply_of_ne ht2 u s0 q20 q21] at hmk; linear_combination hmk
      · have q1 : q.1 = ⟨1, by omega⟩ := Fin.ext h1
        have q20 : q.2 ≠ ⟨0, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
        have q21 : q.2 ≠ ⟨1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
        dsimp only [v] at hmk; rw [q1, lineShift_apply_one, lineShift_apply_of_ne ht2 u s0 q20 q21] at hmk; linear_combination hmk
    have hc0 := heq_01 p0 hp0 m0 k0 hmk0
    have hc1 := heq_01 p hp m1 k1 hmk1
    by_cases h0_2 : 2 ≤ p0.1.val
    · exact hnot_rest p0 hp0 h0_2 m0 k0 hmk0
    by_cases h1_2 : 2 ≤ p.1.val
    · exact hnot_rest p hp h1_2 m1 k1 hmk1
    -- Both p0.1.val, p.1.val ∈ {0, 1}!
    have hcase : ∀ (a b : Fin t × Fin t) (ma ka mb kb : ℤ), a ∈ pairsLt t → b ∈ pairsLt t → a ≠ b →
        a.1.val ≤ 1 → b.1.val ≤ 1 →
        (a.1.val = 0 ∧ a.2.val = 1 → u ⟨0, by omega⟩ - u ⟨1, by omega⟩ + 2 * s0 = (ma : ℂ) * τ + (ka : ℂ)) →
        (a.1.val = 0 ∧ 2 ≤ a.2.val → u ⟨0, by omega⟩ + s0 - u a.2 = (ma : ℂ) * τ + (ka : ℂ)) →
        (a.1.val = 1 ∧ 2 ≤ a.2.val → u ⟨1, by omega⟩ - s0 - u a.2 = (ma : ℂ) * τ + (ka : ℂ)) →
        (b.1.val = 0 ∧ b.2.val = 1 → u ⟨0, by omega⟩ - u ⟨1, by omega⟩ + 2 * s0 = (mb : ℂ) * τ + (kb : ℂ)) →
        (b.1.val = 0 ∧ 2 ≤ b.2.val → u ⟨0, by omega⟩ + s0 - u b.2 = (mb : ℂ) * τ + (kb : ℂ)) →
        (b.1.val = 1 ∧ 2 ≤ b.2.val → u ⟨1, by omega⟩ - s0 - u b.2 = (mb : ℂ) * τ + (kb : ℂ)) → False := by
      intro a b ma ka mb kb ha hb hab ha1 hb1 ha01 ha0k ha1k hb01 hb0k hb1k
      have halt := mem_pairsLt.mp ha; have hblt := mem_pairsLt.mp hb
      have hbad : ∀ (x y : Fin t), 2 ≤ x.val → 2 ≤ y.val → x ≠ y →
          ∀ m k : ℤ, u x - u y = (m : ℂ) * τ + (k : ℂ) → False := by
        intro x y hx hy hxy m k hmk
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hxy) with hlt | hgt
        · exact hg.1 x y hx hlt m k hmk
        · exact hg.1 y x hy hgt (-m) (-k) (by push_cast; linear_combination -hmk)
      by_cases ha0 : a.1.val = 0
      · by_cases ha21 : a.2.val = 1
        · have ea := ha01 ⟨ha0, ha21⟩
          by_cases hb0 : b.1.val = 0
          · by_cases hb21 : b.2.val = 1
            · exact hab (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
            · have eb := hb0k ⟨hb0, by omega⟩
              exact hg.2 b.2 b.2 (by omega) (by omega) (2 * mb - ma) (2 * kb - ka)
                (by push_cast; linear_combination 2 * eb - ea)
          · have eb := hb1k ⟨by omega, by omega⟩
            exact hg.2 b.2 b.2 (by omega) (by omega) (ma + 2 * mb) (ka + 2 * kb)
              (by push_cast; linear_combination ea + 2 * eb)
        · have ea := ha0k ⟨ha0, by omega⟩
          by_cases hb0 : b.1.val = 0
          · by_cases hb21 : b.2.val = 1
            · have eb := hb01 ⟨hb0, hb21⟩
              exact hg.2 a.2 a.2 (by omega) (by omega) (2 * ma - mb) (2 * ka - kb)
                (by push_cast; linear_combination 2 * ea - eb)
            · have eb := hb0k ⟨hb0, by omega⟩
              have hne2 : a.2 ≠ b.2 := fun h => hab (Prod.ext (Fin.ext (by omega)) h)
              exact hbad b.2 a.2 (by omega) (by omega) (Ne.symm hne2) (ma - mb) (ka - kb)
                (by push_cast; linear_combination ea - eb)
          · have eb := hb1k ⟨by omega, by omega⟩
            exact hg.2 a.2 b.2 (by omega) (by omega) (ma + mb) (ka + kb)
              (by push_cast; linear_combination ea + eb)
      · have ea := ha1k ⟨by omega, by omega⟩
        by_cases hb0 : b.1.val = 0
        · by_cases hb21 : b.2.val = 1
          · have eb := hb01 ⟨hb0, hb21⟩
            exact hg.2 a.2 a.2 (by omega) (by omega) (mb + 2 * ma) (kb + 2 * ka)
              (by push_cast; linear_combination eb + 2 * ea)
          · have eb := hb0k ⟨hb0, by omega⟩
            exact hg.2 b.2 a.2 (by omega) (by omega) (mb + ma) (kb + ka)
              (by push_cast; linear_combination eb + ea)
        · have eb := hb1k ⟨by omega, by omega⟩
          have hne2 : a.2 ≠ b.2 := fun h => hab (Prod.ext (Fin.ext (by omega)) h)
          exact hbad b.2 a.2 (by omega) (by omega) (Ne.symm hne2) (ma - mb) (ka - kb)
            (by push_cast; linear_combination ea - eb)
    exact hcase p0 p m0 k0 m1 k1 hp0 hp (Ne.symm hne) (by omega) (by omega)
      hc0.1 hc0.2.1 hc0.2.2 hc1.1 hc1.2.1 hc1.2.2
  -- Factor B_func = B_pair p0 * rest
  let rest : ℂ → ℂ := fun s => ∏ p ∈ (pairsLt t).erase p0, B_pair τ (lineShift ht2 u s) p.1 p.2
  have hfac : (fun s : ℂ => B_func τ (lineShift ht2 u s)) = fun s => B_pair τ (lineShift ht2 u s) p0.1 p0.2 * rest s := by
    funext s; dsimp only [B_func, rest]; exact (Finset.mul_prod_erase (pairsLt t) _ hp0).symm
  have hpair_z : B_pair τ v p0.1 p0.2 = 0 := (B_pair_eq_zero_iff hτ v p0.1 p0.2).mpr ⟨m0, k0, hmk0⟩
  have hrest_ne : rest s0 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp =>
    huniq p (Finset.mem_of_mem_erase hp) (Finset.ne_of_mem_erase hp)
  obtain ⟨α, β, hαβ, hβ_val⟩ := hlin_pair p0 hp0
  have hβ_ne : β ≠ 0 := by
    by_cases h0 : p0.1.val = 0
    · by_cases h1 : p0.2.val = 1
      · rw [hβ_val.1 ⟨h0, h1⟩]; norm_num
      · rw [hβ_val.2.1 ⟨h0, by omega⟩]; norm_num
    · by_cases h1 : p0.1.val = 1
      · rw [hβ_val.2.2.1 ⟨h1, by omega⟩]; norm_num
      · exfalso
        have hp10 : p0.1 ≠ ⟨0, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
        have hp11 : p0.1 ≠ ⟨1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
        have hp20 : p0.2 ≠ ⟨0, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
        have hp21 : p0.2 ≠ ⟨1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
        dsimp only [v] at hmk0
        rw [lineShift_apply_of_ne ht2 u s0 hp10 hp11, lineShift_apply_of_ne ht2 u s0 hp20 hp21] at hmk0
        exact hg.1 p0.1 p0.2 (by omega) hp0_lt m0 k0 hmk0
  have hcoord_d : ∀ j : Fin t, Differentiable ℂ (fun s : ℂ => lineShift ht2 u s j) := fun j => by
    by_cases h1 : j = ⟨1, by omega⟩
    · simp_rw [h1, lineShift_apply_one]; exact (differentiable_const _).sub differentiable_id
    · by_cases h0 : j = ⟨0, by omega⟩
      · simp_rw [h0, lineShift_apply_zero]; exact (differentiable_const _).add differentiable_id
      · simp_rw [lineShift_apply_of_ne ht2 u _ h0 h1]; exact differentiable_const _
  have hP_d : DifferentiableAt ℂ (fun s : ℂ => P_theta (e2pi τ) (e2pi (α + β * s))) s0 := by
    have hq := norm_e2pi_lt_one hτ
    have heq : (fun s : ℂ => P_theta (e2pi τ) (e2pi (α + β * s))) = fun s =>
        (1 - e2pi (α + β * s)) *
        (∏' n : ℕ, (1 - (e2pi τ) ^ (n + 1) * e2pi (α + β * s))) *
        (∏' n : ℕ, (1 - (e2pi τ) ^ (n + 1) * e2pi ((-α) + (-β) * s))) := by
      funext s; rw [P_theta_eq_mul hq, ← e2pi_neg]; congr 2; ring
    rw [heq]
    exact (((differentiable_const 1).sub (differentiable_e2pi.comp ((differentiable_const α).add (differentiable_id.const_mul β)))).mul
      (tprod_one_sub_holo hq) |>.mul (tprod_one_sub_holo hq)) s0
  have hpair_d_ne : deriv (fun s : ℂ => B_pair τ (lineShift ht2 u s) p0.1 p0.2) s0 ≠ 0 := by
    have heq : (fun s : ℂ => B_pair τ (lineShift ht2 u s) p0.1 p0.2) =
        fun s => e2pi (lineShift ht2 u s p0.2) * P_theta (e2pi τ) (e2pi (α + β * s)) := by
      funext s; dsimp only [B_pair]; rw [hαβ s]
    have hPz : P_theta (e2pi τ) (e2pi (α + β * s0)) = 0 := by
      dsimp only [B_pair] at hpair_z; rw [hαβ s0] at hpair_z
      exact (mul_eq_zero.mp hpair_z).resolve_left (e2pi_ne_zero _)
    have hPd_ne := B_pair_simple_zero_linear rfl hτ hβ_ne ⟨m0, k0, by rw [← hαβ s0]; exact hmk0⟩
    have hmul_d : HasDerivAt (fun s => e2pi (lineShift ht2 u s p0.2) * P_theta (e2pi τ) (e2pi (α + β * s))) _ s0 :=
      (differentiable_e2pi.comp (hcoord_d p0.2) s0).hasDerivAt.mul hP_d.hasDerivAt
    rw [heq, hmul_d.deriv, hPz, mul_zero, zero_add]
    exact mul_ne_zero (e2pi_ne_zero _) hPd_ne
  have hrest_d : DifferentiableAt ℂ rest s0 := by
    have hq := norm_e2pi_lt_one hτ
    dsimp only [rest]
    rw [show (fun s : ℂ => ∏ p ∈ (pairsLt t).erase p0, B_pair τ (lineShift ht2 u s) p.1 p.2) =
        ∏ p ∈ (pairsLt t).erase p0, fun s : ℂ => B_pair τ (lineShift ht2 u s) p.1 p.2 by ext s; simp]
    refine (Differentiable.finsetProd fun p hp => ?_) s0
    obtain ⟨αp, βp, hαβp, _⟩ := hlin_pair p (Finset.mem_of_mem_erase hp)
    have heq : (fun s : ℂ => B_pair τ (lineShift ht2 u s) p.1 p.2) = fun s =>
        e2pi (lineShift ht2 u s p.2) *
        ((1 - e2pi (αp + βp * s)) *
         (∏' n : ℕ, (1 - (e2pi τ) ^ (n + 1) * e2pi (αp + βp * s))) *
         (∏' n : ℕ, (1 - (e2pi τ) ^ (n + 1) * e2pi ((-αp) + (-βp) * s)))) := by
      funext s; dsimp only [B_pair]; rw [P_theta_eq_mul hq, hαβp s, ← e2pi_neg]; congr 3; ring
    rw [heq]
    exact (differentiable_e2pi.comp (hcoord_d p.2)).mul
      (((differentiable_const 1).sub (differentiable_e2pi.comp ((differentiable_const αp).add (differentiable_id.const_mul βp)))).mul
        (tprod_one_sub_holo hq) |>.mul (tprod_one_sub_holo hq))
  have hpair_d : DifferentiableAt ℂ (fun s : ℂ => B_pair τ (lineShift ht2 u s) p0.1 p0.2) s0 := by
    rw [show (fun s : ℂ => B_pair τ (lineShift ht2 u s) p0.1 p0.2) =
        fun s => e2pi (lineShift ht2 u s p0.2) * P_theta (e2pi τ) (e2pi (α + β * s)) by
      funext s; dsimp only [B_pair]; rw [hαβ s]]
    exact (differentiable_e2pi.comp (hcoord_d p0.2) s0).mul hP_d
  have hmd : HasDerivAt (fun s => B_pair τ (lineShift ht2 u s) p0.1 p0.2 * rest s) _ s0 :=
    hpair_d.hasDerivAt.mul hrest_d.hasDerivAt
  rw [hfac, hmd.deriv, hpair_z, zero_mul, add_zero]
  exact mul_ne_zero hpair_d_ne hrest_ne

/-- Elliptic Liouville theorem: along a `LineGeneric` line, `A / B` is constant. -/
theorem macdonald_line_const {t : ℕ} (ht2 : 2 ≤ t) {τ : ℂ} (hτ : 0 < τ.im)
    {u : Fin t → ℂ} (hg : LineGeneric ht2 τ u) {s₁ s₂ : ℂ}
    (hb₁ : B_func τ (lineShift ht2 u s₁) ≠ 0) (hb₂ : B_func τ (lineShift ht2 u s₂) ≠ 0) :
    A_func (by omega) τ (lineShift ht2 u s₁) / B_func τ (lineShift ht2 u s₁) =
    A_func (by omega) τ (lineShift ht2 u s₂) / B_func τ (lineShift ht2 u s₂) := by
  let f : ℂ → ℂ := fun s => A_func (by omega) τ (lineShift ht2 u s)
  let g : ℂ → ℂ := fun s => B_func τ (lineShift ht2 u s)
  let h : ℂ → ℂ := fun s => if g s = 0 then deriv f s / deriv g s else f s / g s
  have hf_d : Differentiable ℂ f := differentiable_A_func_line ht2 hτ u
  have hg_d : Differentiable ℂ g := differentiable_B_func_line ht2 hτ u
  have hh_d : Differentiable ℂ h := by
    intro s0
    by_cases hgz : g s0 = 0
    · obtain ⟨hfz, hgd_ne⟩ := lineGeneric_zero_props ht2 hτ hg hgz
      have hslope_lim : Filter.Tendsto (fun s : ℂ => (g s - g s0) / (s - s0)) (nhdsWithin s0 {s0}ᶜ) (nhds (deriv g s0)) := by
        have hts := (hg_d s0).hasDerivAt.tendsto_slope
        exact hts.congr fun s => by rw [slope_def_field]
      have hne_ev : ∀ᶠ s : ℂ in nhdsWithin s0 {s0}ᶜ, g s ≠ 0 := by
        filter_upwards [hslope_lim.eventually_ne hgd_ne, self_mem_nhdsWithin] with s hs hne h0
        apply hs; rw [h0, hgz, sub_self, zero_div]
      obtain ⟨U, hU_mem, hU_ne⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hne_ev
      obtain ⟨V, hVU, hV_open, hs0V⟩ := mem_nhds_iff.mp hU_mem
      have hh_eq : ∀ s ∈ V, h s = dslope f s0 s / dslope g s0 s := by
        intro s hs
        by_cases heq : s = s0
        · subst heq; simp [h, hgz, dslope_same]
        · have hgs : g s ≠ 0 := hU_ne ⟨hVU hs, heq⟩
          have hfz' : f s0 = 0 := hfz
          simp only [h, if_neg hgs, dslope_of_ne _ heq, slope_def_field, hfz', hgz, sub_zero]
          have hsub_ne : s - s0 ≠ 0 := sub_ne_zero.mpr heq
          field_simp
      have hd_on : DifferentiableOn ℂ (fun s => dslope f s0 s / dslope g s0 s) (V \ {s0}) := by
        intro s hs
        have hne : s ≠ s0 := hs.2
        have hgs : g s ≠ 0 := hU_ne ⟨hVU hs.1, hne⟩
        have hdg_ne : dslope g s0 s ≠ 0 := by
          rw [dslope_of_ne _ hne, slope_def_field, hgz, sub_zero]
          exact div_ne_zero hgs (sub_ne_zero.mpr hne)
        exact ((differentiableAt_dslope_of_ne hne).mpr (hf_d s) |>.div
          ((differentiableAt_dslope_of_ne hne).mpr (hg_d s)) hdg_ne).differentiableWithinAt
      have hcts : ContinuousAt (fun s => dslope f s0 s / dslope g s0 s) s0 :=
        ((continuousAt_dslope_same.mpr (hf_d s0)).div (continuousAt_dslope_same.mpr (hg_d s0))
          (by simpa [dslope_same] using hgd_ne))
      have hd_V := (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (hV_open.mem_nhds hs0V)).mp ⟨hd_on, hcts⟩
      have hev : h =ᶠ[nhds s0] fun s => dslope f s0 s / dslope g s0 s :=
        Filter.eventually_of_mem (hV_open.mem_nhds hs0V) hh_eq
      exact (hd_V.differentiableAt (hV_open.mem_nhds hs0V)).congr_of_eventuallyEq hev
    · have hev : h =ᶠ[nhds s0] fun s => f s / g s :=
        Filter.eventually_of_mem ((hg_d.continuous.continuousAt.eventually_ne hgz)) fun s hs => by
          dsimp only [h]; exact if_neg hs
      exact ((hf_d s0).div (hg_d s0) hgz).congr_of_eventuallyEq hev
  have hh_per1 : ∀ s : ℂ, h (s + 1) = h s := by
    intro s
    have hfeq : (fun w => f (w + 1)) = f := funext fun w => A_func_shift_one ht2 τ u w
    have hgeq : (fun w => g (w + 1)) = g := funext fun w => B_func_shift_one ht2 τ u w
    have hdf : deriv f (s + 1) = deriv f s := by
      have := congrArg (fun φ : ℂ → ℂ => deriv φ s) hfeq
      simpa [deriv_comp_add_const] using this
    have hdg : deriv g (s + 1) = deriv g s := by
      have := congrArg (fun φ : ℂ → ℂ => deriv φ s) hgeq
      simpa [deriv_comp_add_const] using this
    dsimp only [h]
    rw [congrFun hgeq s, congrFun hfeq s, hdf, hdg]
  have hh_per_tau : ∀ s : ℂ, h (s + τ) = h s := by
    intro s
    let M : ℂ → ℂ := fun w => e2pi (-(t : ℤ) * τ + (t : ℤ) * (u ⟨1, by omega⟩ - u ⟨0, by omega⟩ - 2 * w))
    have hM_ne : ∀ w : ℂ, M w ≠ 0 := fun w => e2pi_ne_zero _
    have hM_d : Differentiable ℂ M :=
      differentiable_e2pi.comp ((differentiable_const _).add
        ((differentiable_const _).sub (differentiable_id.const_mul 2) |>.const_mul _))
    have hfeq : (fun w => f (w + τ)) = fun w => M w * f w := funext fun w => A_func_shift_tau ht2 τ u w
    have hgeq : (fun w => g (w + τ)) = fun w => M w * g w := funext fun w => B_func_shift_tau ht2 hτ u w
    dsimp only [h]
    rw [congrFun hgeq s, congrFun hfeq s]
    simp only [mul_eq_zero, hM_ne s, false_or]
    by_cases hgz : g s = 0
    · obtain ⟨hfz, _⟩ := lineGeneric_zero_props ht2 hτ hg hgz
      rw [if_pos hgz, if_pos hgz]
      have hdf : deriv f (s + τ) = M s * deriv f s := by
        have h1 : HasDerivAt (fun w => f (w + τ)) (deriv f (s + τ)) s := by
          have hc := ((hf_d (s + τ)).hasDerivAt.comp s ((hasDerivAt_id s).add_const τ))
          rw [mul_one] at hc; exact hc
        have h2 : HasDerivAt (fun w => M w * f w) (deriv M s * f s + M s * deriv f s) s :=
          (hM_d s).hasDerivAt.mul (hf_d s).hasDerivAt
        rw [hfeq] at h1
        have := h1.unique h2
        have hfz' : f s = 0 := hfz
        rw [hfz', mul_zero, zero_add] at this; exact this
      have hdg : deriv g (s + τ) = M s * deriv g s := by
        have h1 : HasDerivAt (fun w => g (w + τ)) (deriv g (s + τ)) s := by
          have hc := ((hg_d (s + τ)).hasDerivAt.comp s ((hasDerivAt_id s).add_const τ))
          rw [mul_one] at hc; exact hc
        have h2 : HasDerivAt (fun w => M w * g w) (deriv M s * g s + M s * deriv g s) s :=
          (hM_d s).hasDerivAt.mul (hg_d s).hasDerivAt
        rw [hgeq] at h1
        have := h1.unique h2
        rw [hgz, mul_zero, zero_add] at this; exact this
      rw [hdf, hdg, mul_div_mul_left _ _ (hM_ne s)]
    · rw [if_neg hgz, if_neg hgz, mul_div_mul_left _ _ (hM_ne s)]
  -- Double periodicity → bounded on compact parallelogram → bounded on ℂ → constant by Liouville
  have hh_int : ∀ (s : ℂ) (m n : ℤ), h (s + (m : ℂ) + (n : ℂ) * τ) = h s := by
    have h1 : ∀ (s : ℂ) (m : ℤ), h (s + (m : ℂ)) = h s := fun s m => by
      induction m using Int.induction_on with
      | zero => simp
      | succ k ih => rw [Int.cast_add, Int.cast_one, ← add_assoc, hh_per1, ih]
      | pred k ih =>
        have := hh_per1 (s + (-(k : ℤ) - 1 : ℤ))
        rw [show s + (-(k : ℤ) - 1 : ℤ) + 1 = s + (-(k : ℤ) : ℤ) by push_cast; ring] at this
        rw [← this, ih]
    have h2 : ∀ (s : ℂ) (n : ℤ), h (s + (n : ℂ) * τ) = h s := fun s n => by
      induction n using Int.induction_on with
      | zero => simp
      | succ k ih => rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← add_assoc, hh_per_tau, ih]
      | pred k ih =>
        have := hh_per_tau (s + (-(k : ℤ) - 1 : ℤ) * τ)
        rw [show s + (-(k : ℤ) - 1 : ℤ) * τ + τ = s + (-(k : ℤ) : ℤ) * τ by push_cast; ring] at this
        rw [← this, ih]
    intro s m n; rw [h2, h1]
  let K : Set ℂ := (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * τ) '' (Set.Icc 0 1 ×ˢ Set.Icc 0 1)
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image
    ((Complex.continuous_ofReal.comp continuous_fst).add ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hh_d.continuous.continuousOn
  have hbd : Bornology.IsBounded (Set.range h) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨C, ?_⟩
    rintro _ ⟨s, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    let y : ℝ := s.im / τ.im
    let x : ℝ := s.re - y * τ.re
    let m : ℤ := Int.floor x
    let n : ℤ := Int.floor y
    let s' : ℂ := ((x - (m : ℝ) : ℝ) : ℂ) + ((y - (n : ℝ) : ℝ) : ℂ) * τ
    have hs'_mem : s' ∈ K :=
      ⟨(x - m, y - n), ⟨⟨by linarith [Int.floor_le x], by linarith [Int.lt_floor_add_one x]⟩,
        ⟨by linarith [Int.floor_le y], by linarith [Int.lt_floor_add_one y]⟩⟩, rfl⟩
    have hs_eq : s = s' + (m : ℂ) + (n : ℂ) * τ := by
      apply Complex.ext
      · simp only [s', Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
          Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero]; dsimp only [x]; ring
      · simp only [s', Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero, zero_add]
        dsimp only [y]; field_simp [hτ.ne']; ring
    rw [hs_eq, hh_int]; exact hC s' hs'_mem
  have hconst := hh_d.apply_eq_apply_of_bounded hbd s₁ s₂
  dsimp only [h] at hconst; rw [if_neg hb₁, if_neg hb₂] at hconst; exact hconst

/-- Continuity of `w ↦ ∏' n, (1 - q^(n+1) * w)` on `ℂ` for `‖q‖ < 1`. -/
lemma continuous_tprod_one_sub {q : ℂ} (hq : ‖q‖ < 1) :
    Continuous (fun w : ℂ => ∏' n : ℕ, (1 - q ^ (n + 1) * w)) := by
  rw [continuous_iff_continuousAt]
  intro w0
  have hu : Summable (fun n : ℕ => ‖q‖ ^ (n + 1) * (‖w0‖ + 1)) :=
    ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg q) hq)).mul_right _
  have hprod := Summable.hasProdLocallyUniformlyOn_nat_one_add (K := Metric.ball w0 1) Metric.isOpen_ball
    (f := fun n w => -(q ^ (n + 1) * w)) hu
    (Filter.Eventually.of_forall fun n w hw => by
      have hd : ‖w - w0‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      have hw_le : ‖w‖ ≤ ‖w0‖ + 1 := by
        have h := norm_add_le (w - w0) w0; simp at h; linarith
      rw [norm_neg, norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left hw_le (pow_nonneg (norm_nonneg q) _))
    (fun n => ((continuous_const.mul continuous_id).neg).continuousOn)
  have hc_on : ContinuousOn (fun w : ℂ => ∏' n : ℕ, (1 + -(q ^ (n + 1) * w))) (Metric.ball w0 1) :=
    hprod.continuousOn (Filter.Frequently.of_forall fun s =>
      continuousOn_finsetProd s fun n _ =>
        continuousOn_const.add ((continuousOn_const.mul continuousOn_id).neg))
  have hc_at : ContinuousAt (fun w : ℂ => ∏' n : ℕ, (1 + -(q ^ (n + 1) * w))) w0 :=
    hc_on.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))
  simpa [sub_eq_add_neg] using hc_at

/-- Continuity of `B_func τ` on `Fin t → ℂ` for `0 < τ.im`. -/
lemma continuous_B_func {t : ℕ} {τ : ℂ} (hτ : 0 < τ.im) :
    Continuous (B_func (t := t) τ) := by
  have hq : ‖e2pi τ‖ < 1 := norm_e2pi_lt_one hτ
  change Continuous (fun u : Fin t → ℂ => ∏ p ∈ pairsLt t, B_pair τ u p.1 p.2)
  refine continuous_finsetProd (pairsLt t) fun p _ => ?_
  have heq : (fun u : Fin t → ℂ => B_pair τ u p.1 p.2) = fun u =>
      e2pi (u p.2) *
      ((1 - e2pi (u p.1 - u p.2)) *
       (∏' n : ℕ, (1 - (e2pi τ) ^ (n + 1) * e2pi (u p.1 - u p.2))) *
       (∏' n : ℕ, (1 - (e2pi τ) ^ (n + 1) * e2pi (u p.2 - u p.1)))) := by
    funext u; dsimp only [B_pair]
    rw [P_theta_eq_mul hq, show (e2pi (u p.1 - u p.2))⁻¹ = e2pi (u p.2 - u p.1) by
      rw [← e2pi_neg]; congr 1; ring]
  rw [heq]
  have hd12 : Continuous (fun u : Fin t → ℂ => e2pi (u p.1 - u p.2)) :=
    continuous_e2pi.comp ((continuous_apply p.1).sub (continuous_apply p.2))
  have hd21 : Continuous (fun u : Fin t → ℂ => e2pi (u p.2 - u p.1)) :=
    continuous_e2pi.comp ((continuous_apply p.2).sub (continuous_apply p.1))
  exact (continuous_e2pi.comp (continuous_apply p.2)).mul
    (((continuous_const.sub hd12).mul ((continuous_tprod_one_sub hq).comp hd12)).mul
      ((continuous_tprod_one_sub hq).comp hd21))

/-- Predicate: `b : Fin k → ℂ` is `ℤ`-linearly independent modulo `ℤ * τ + ℤ`. -/
def RatIndepMod {k : ℕ} (τ : ℂ) (b : Fin k → ℂ) : Prop :=
  ∀ (c : Fin k → ℤ) (p q : ℤ), ∑ i : Fin k, (c i : ℂ) * b i = (p : ℂ) * τ + (q : ℂ) → c = 0

/-- Extending a `RatIndepMod` family by `n` vectors perturbed within `ε` of `u`. -/
lemma exists_ratIndepMod_extend {τ : ℂ} {ε : ℝ} (hε : 0 < ε) :
    ∀ {k n : ℕ} (b : Fin k → ℂ) (u : Fin n → ℂ), RatIndepMod τ b →
      ∃ w : Fin n → ℂ, (∀ i : Fin n, ‖w i - u i‖ < ε) ∧ RatIndepMod τ (Fin.append b w)
  | _, 0, b, _, hb => by
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, ?_⟩
    intro c p q heq
    have hsum : ∑ i, (c i : ℂ) * Fin.append b Fin.elim0 i =
        ∑ i, (c (Fin.castAdd 0 i) : ℂ) * b i := by
      rw [Fin.sum_univ_add]; simp
    have h0 := hb (fun i => c (Fin.castAdd 0 i)) p q (by rw [← hsum]; exact heq)
    ext i; exact congrFun h0 (Fin.castAdd 0 i)
  | k, n + 1, b, u, hb => by
    obtain ⟨w, hw_near, hw_ind⟩ := exists_ratIndepMod_extend hε b (fun i => u i.castSucc) hb
    let last := u (Fin.last n)
    let bad : Set ℝ :=
      {x : ℝ | ∃ (c : Fin (k + n) → ℤ) (d p q : ℤ), d ≠ 0 ∧
        (d : ℂ) * (last + (x : ℂ)) + ∑ i : Fin (k + n), (c i : ℂ) * Fin.append b w i =
          (p : ℂ) * τ + (q : ℂ)}
    have hbad_ct : bad.Countable := by
      let idx := (Fin (k + n) → ℤ) × ℤ × ℤ × ℤ
      let f : idx → Set ℝ := fun ⟨c, d, p, q⟩ =>
        if d = 0 then ∅
        else {x : ℝ | (d : ℂ) * (last + (x : ℂ)) +
          ∑ i : Fin (k + n), (c i : ℂ) * Fin.append b w i = (p : ℂ) * τ + (q : ℂ)}
      have hsub : bad ⊆ ⋃ t : idx, f t := by
        intro x ⟨c, d, p, q, hd, hx⟩
        exact Set.mem_iUnion.mpr ⟨(c, d, p, q), by simp [f, hd, hx]⟩
      refine (Set.countable_iUnion fun ⟨c, d, p, q⟩ => ?_).mono hsub
      by_cases hd : d = 0
      · simp [f, hd]
      · simp only [f, if_neg hd]
        refine Set.Subsingleton.countable fun x hx y hy => ?_
        have hxy_eq : (d : ℂ) * (last + (x : ℂ)) + ∑ i : Fin (k + n), (c i : ℂ) * Fin.append b w i =
            (d : ℂ) * (last + (y : ℂ)) + ∑ i : Fin (k + n), (c i : ℂ) * Fin.append b w i := hx.trans hy.symm
        have hsub0 : (d : ℂ) * ((x : ℂ) - (y : ℂ)) = 0 := by linear_combination hxy_eq
        have hxy : (x : ℂ) = (y : ℂ) :=
          sub_eq_zero.mp ((mul_eq_zero.mp hsub0).resolve_left (Int.cast_ne_zero.mpr hd))
        exact_mod_cast hxy
    have hIoo_unct : ¬ (Set.Ioo (-ε) ε).Countable := by
      intro hct
      have hle : Cardinal.mk (Set.Ioo (-ε) ε) ≤ Cardinal.aleph0 :=
        Cardinal.le_aleph0_iff_set_countable.mpr hct
      rw [Cardinal.mk_Ioo_real (by linarith : -ε < ε)] at hle
      exact not_lt_of_ge hle Cardinal.aleph0_lt_continuum
    have hne : (Set.Ioo (-ε) ε \ bad).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
      exact hIoo_unct (hbad_ct.mono hempty)
    obtain ⟨δ, hδ_Ioo, hδ_nbad⟩ := hne
    let w' : Fin (n + 1) → ℂ := Fin.snoc w (last + (δ : ℂ))
    refine ⟨w', ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simp only [w', Fin.snoc_last, last, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]
        exact abs_lt.mpr hδ_Ioo
      · intro j
        simp only [w', Fin.snoc_castSucc]
        exact hw_near j
    · intro c p q heq
      let c_init : Fin (k + n) → ℤ := fun i => c (Fin.cast (by omega) i.castSucc)
      let d : ℤ := c (Fin.cast (by omega) (Fin.last (k + n)))
      have happ : ∀ i : Fin (k + n),
          Fin.append b w' (Fin.cast (by omega) i.castSucc) = Fin.append b w i := by
        intro i
        refine Fin.addCases ?_ ?_ i
        · intro i₁
          have h1 : Fin.cast (by omega : k + n + 1 = k + (n + 1)) (Fin.castAdd n i₁).castSucc =
              Fin.castAdd (n + 1) i₁ := by ext; simp
          rw [h1, Fin.append_left, Fin.append_left]
        · intro i₂
          have h1 : Fin.cast (by omega : k + n + 1 = k + (n + 1)) (Fin.natAdd k i₂).castSucc =
              Fin.natAdd k i₂.castSucc := by ext; simp
          rw [h1, Fin.append_right, Fin.append_right]
          simp [w', Fin.snoc_castSucc]
      have hlast_app : Fin.append b w' (Fin.cast (by omega) (Fin.last (k + n))) = last + (δ : ℂ) := by
        have h1 : Fin.cast (by omega : k + n + 1 = k + (n + 1)) (Fin.last (k + n)) =
            Fin.natAdd k (Fin.last n) := by ext; simp
        rw [h1, Fin.append_right]; simp [w', Fin.snoc_last]
      have hsum : ∑ i : Fin (k + (n + 1)), (c i : ℂ) * Fin.append b w' i =
          (d : ℂ) * (last + (δ : ℂ)) + ∑ i : Fin (k + n), (c_init i : ℂ) * Fin.append b w i := by
        rw [← Equiv.sum_comp (finCongr (by omega : k + n + 1 = k + (n + 1)))]
        rw [Fin.sum_univ_castSucc]
        simp only [finCongr_apply, hlast_app, happ, c_init, d]; ring
      rw [hsum] at heq
      by_cases hd0 : d = 0
      · rw [hd0, Int.cast_zero, zero_mul, zero_add] at heq
        have hc0 := hw_ind c_init p q heq
        ext i
        by_cases hli : i.val < k + n
        · have := congrFun hc0 ⟨i.val, hli⟩
          simpa [c_init] using this
        · have hi : i = Fin.cast (by omega) (Fin.last (k + n)) := by ext; simp; omega
          rw [hi]; exact hd0
      · exact absurd ⟨c_init, d, p, q, hd0, heq⟩ hδ_nbad

/-- Moving coordinates `0` and `j` (`j ≠ 0`) keeps `A / B` constant when `LineGeneric` holds after swapping `1 ↔ j`. -/
lemma macdonald_move_pair {t : ℕ} (ht2 : 2 ≤ t) {τ : ℂ} (hτ : 0 < τ.im)
    {u : Fin t → ℂ} {j : Fin t} (_hj0 : j.val ≠ 0) (s : ℂ)
    (hg : LineGeneric ht2 τ (u ∘ Equiv.swap ⟨1, by omega⟩ j))
    (hb₁ : B_func τ u ≠ 0)
    (hb₂ : B_func τ (lineShift ht2 (u ∘ Equiv.swap ⟨1, by omega⟩ j) s ∘ Equiv.swap ⟨1, by omega⟩ j) ≠ 0) :
    A_func (by omega) τ u / B_func τ u =
      A_func (by omega) τ (lineShift ht2 (u ∘ Equiv.swap ⟨1, by omega⟩ j) s ∘ Equiv.swap ⟨1, by omega⟩ j) /
      B_func τ (lineShift ht2 (u ∘ Equiv.swap ⟨1, by omega⟩ j) s ∘ Equiv.swap ⟨1, by omega⟩ j) := by
  let ρ : Equiv.Perm (Fin t) := Equiv.swap ⟨1, by omega⟩ j
  have hsgn_ne : ((Equiv.Perm.sign ρ : ℤˣ) : ℂ) ≠ 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign ρ) with h | h <;> simp [h]
  have hls0 : lineShift ht2 (u ∘ ρ) 0 = u ∘ ρ := by
    funext i
    by_cases h1 : i = ⟨1, by omega⟩
    · subst h1; rw [lineShift_apply_one, sub_zero]
    · by_cases h0 : i = ⟨0, by omega⟩
      · subst h0; rw [lineShift_apply_zero, add_zero]
      · exact lineShift_apply_of_ne ht2 (u ∘ ρ) 0 h0 h1
  have hB0 : B_func τ (lineShift ht2 (u ∘ ρ) 0) ≠ 0 := by
    rw [hls0, B_func_perm hτ u ρ]
    exact mul_ne_zero hsgn_ne hb₁
  have hBs : B_func τ (lineShift ht2 (u ∘ ρ) s) ≠ 0 := by
    intro h0
    apply hb₂
    rw [B_func_perm hτ _ ρ, h0, mul_zero]
  have hline := macdonald_line_const ht2 hτ hg hB0 hBs
  have hA0 : A_func (by omega) τ (lineShift ht2 (u ∘ ρ) 0) / B_func τ (lineShift ht2 (u ∘ ρ) 0) =
      A_func (by omega) τ u / B_func τ u := by
    rw [hls0,
        A_func_perm ht2 u ρ, B_func_perm hτ u ρ, mul_div_mul_left _ _ hsgn_ne]
  have hAs : A_func (by omega) τ (lineShift ht2 (u ∘ ρ) s) / B_func τ (lineShift ht2 (u ∘ ρ) s) =
      A_func (by omega) τ (lineShift ht2 (u ∘ ρ) s ∘ ρ) / B_func τ (lineShift ht2 (u ∘ ρ) s ∘ ρ) := by
    rw [A_func_perm ht2 _ ρ, B_func_perm hτ _ ρ, mul_div_mul_left _ _ hsgn_ne]
  rw [← hA0, hline, hAs]

/-- `A / B` is independent of `u` for all `u` with `B_func τ u ≠ 0`. -/
theorem macdonald_ratio_const {t : ℕ} (ht2 : 2 ≤ t) {τ : ℂ} (hτ : 0 < τ.im)
    {u₁ u₂ : Fin t → ℂ} (hb₁ : B_func τ u₁ ≠ 0) (hb₂ : B_func τ u₂ ≠ 0) :
    A_func (by omega) τ u₁ / B_func τ u₁ = A_func (by omega) τ u₂ / B_func τ u₂ := by
  -- Shift u₂ by a constant so ∑ u₁ = ∑ u₂ (leaves A / B unchanged).
  let shiftC : ℂ := ((∑ i : Fin t, u₁ i) - (∑ i : Fin t, u₂ i)) / (t : ℂ)
  let v₂ : Fin t → ℂ := fun i => u₂ i + shiftC
  have hratio_shift : A_func (by omega) τ v₂ / B_func τ v₂ = A_func (by omega) τ u₂ / B_func τ u₂ := by
    dsimp only [v₂]
    rw [A_func_add_const ht2 u₂ shiftC, B_func_add_const τ u₂ shiftC,
        mul_div_mul_left _ _ (e2pi_ne_zero _)]
  have hBv₂ : B_func τ v₂ ≠ 0 := by
    dsimp only [v₂]; rw [B_func_add_const τ u₂ shiftC]
    exact mul_ne_zero (e2pi_ne_zero _) hb₂
  have hsum_eq : ∑ i : Fin t, v₂ i = ∑ i : Fin t, u₁ i := by
    have htne : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [v₂, shiftC]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [htne]; ring
  suffices h : A_func (by omega) τ u₁ / B_func τ u₁ = A_func (by omega) τ v₂ / B_func τ v₂ by
    rw [h, hratio_shift]
  -- Construct sequences w₁_n → u₁ and w₂_n → v₂ with ratio w₁_n = ratio w₂_n.
  have happrox : ∀ ε : ℝ, 0 < ε → ∃ w₁ w₂ : Fin t → ℂ,
      (∀ i : Fin t, ‖w₁ i - u₁ i‖ < ε) ∧
      (∀ i : Fin t, ‖w₂ i - v₂ i‖ < (2 * (t : ℝ)) * ε) ∧
      B_func τ w₁ ≠ 0 ∧ B_func τ w₂ ≠ 0 ∧
      A_func (by omega) τ w₁ / B_func τ w₁ = A_func (by omega) τ w₂ / B_func τ w₂ := by
    intro ε hε
    have h0_ind : RatIndepMod τ (Fin.elim0 : Fin 0 → ℂ) := fun c _ _ _ => by ext i; exact Fin.elim0 i
    obtain ⟨w₁, hw₁_near, hw₁_ind⟩ := exists_ratIndepMod_extend hε (Fin.elim0 : Fin 0 → ℂ) u₁ h0_ind
    have hw₁_ind' : RatIndepMod τ w₁ := by
      intro c p q heq
      have h := hw₁_ind (fun i => c (Fin.cast (by omega) i)) p q (by
        have hsum : ∑ i, (c (Fin.cast (by omega) i) : ℂ) * Fin.append Fin.elim0 w₁ i =
            ∑ i, (c i : ℂ) * w₁ i := by
          rw [← Equiv.sum_comp (finCongr (by omega : t = 0 + t))]
          apply Finset.sum_congr rfl; intro i _; simp
        rw [hsum]; exact heq)
      ext i; exact congrFun h (Fin.cast (by omega) i)
    let v₂_tail : Fin (t - 1) → ℂ := fun j => v₂ ⟨j.val + 1, by omega⟩
    obtain ⟨w₂_tail, hw₂t_near, hall_ind⟩ := exists_ratIndepMod_extend hε w₁ v₂_tail hw₁_ind'
    -- Define the chain z k for k : ℕ (0 ≤ k ≤ t - 1) using Fin t filter (no bound issues!)
    let Sfilt : ℕ → Finset (Fin t) := fun k => Finset.univ.filter fun m : Fin t => 1 ≤ m.val ∧ m.val ≤ k
    let tailIdx : (m : Fin t) → Fin (t - 1) := fun m => ⟨m.val - 1, by omega⟩
    let z : ℕ → Fin t → ℂ := fun k l =>
      if l.val = 0 then
        w₁ ⟨0, by omega⟩ + ∑ m ∈ Sfilt k, (w₁ m - w₂_tail (tailIdx m))
      else if l.val ≤ k then w₂_tail (tailIdx l)
      else w₁ l
    let B : Fin (t + (t - 1)) → ℂ := Fin.append w₁ w₂_tail
    have hB_left : ∀ i : Fin t, B (Fin.castAdd (t - 1) i) = w₁ i := fun i => Fin.append_left w₁ w₂_tail i
    have hB_right : ∀ j : Fin (t - 1), B (Fin.natAdd t j) = w₂_tail j := fun j => Fin.append_right w₁ w₂_tail j
    let idx : ℕ → Fin t → Fin (t + (t - 1)) := fun k l =>
      if l.val ≤ k ∧ 1 ≤ l.val then Fin.natAdd t (tailIdx l)
      else Fin.castAdd (t - 1) l
    have hz_basis : ∀ (k : ℕ) (l : Fin t), l.val ≠ 0 → z k l = B (idx k l) := by
      intro k l hl0
      dsimp only [z, idx]
      rw [if_neg hl0]
      by_cases hle : l.val ≤ k
      · rw [if_pos hle, if_pos ⟨hle, by omega⟩, hB_right]
      · rw [if_neg hle, if_neg (fun h => hle h.1), hB_left]
    have hz_avoid_0 : ∀ (k : ℕ) (coeff : Fin t → ℤ) (_a _b : Fin t),
        coeff ⟨0, by omega⟩ = 0 → ∀ (m n : ℤ),
        z k ⟨0, by omega⟩ + (∑ l : Fin t, (coeff l : ℂ) * z k l) ≠ (m : ℂ) * τ + (n : ℂ) := by
      intro k coeff _ _ hc0 m n heq
      let e : Fin (t + (t - 1)) → (Fin (t + (t - 1)) → ℤ) := fun i j => if j = i then 1 else 0
      let i0 : Fin (t + (t - 1)) := Fin.castAdd (t - 1) ⟨0, by omega⟩
      let c0 : Fin (t + (t - 1)) → ℤ := fun j =>
        e i0 j + ∑ r ∈ Sfilt k, (e (Fin.castAdd (t - 1) r) j - e (Fin.natAdd t (tailIdx r)) j)
      let c1 : Fin (t + (t - 1)) → ℤ := fun j => ∑ l : Fin t, coeff l * e (idx k l) j
      let tot : Fin (t + (t - 1)) → ℤ := fun j => c0 j + c1 j
      have hbasis_e : ∀ i : Fin (t + (t - 1)), ∑ j : Fin (t + (t - 1)), ((e i j : ℤ) : ℂ) * B j = B i := by
        intro i; simp [e]
      have hc0_sum : ∑ j : Fin (t + (t - 1)), (c0 j : ℂ) * B j = z k ⟨0, by omega⟩ := by
        have hstep : ∀ j, (c0 j : ℂ) * B j = ((e i0 j : ℤ) : ℂ) * B j +
            ∑ r ∈ Sfilt k, (((e (Fin.castAdd (t - 1) r) j : ℤ) : ℂ) * B j -
              ((e (Fin.natAdd t (tailIdx r)) j : ℤ) : ℂ) * B j) := by
          intro j; dsimp only [c0]; push_cast; rw [add_mul, Finset.sum_mul]
          congr 1; apply Finset.sum_congr rfl; intro r _; ring
        simp_rw [hstep, Finset.sum_add_distrib]
        rw [hbasis_e i0, Finset.sum_comm, show B i0 = w₁ ⟨0, by omega⟩ from hB_left _]
        dsimp only [z]; rw [if_pos rfl]
        congr 1; apply Finset.sum_congr rfl; intro r _
        rw [Finset.sum_sub_distrib, hbasis_e, hbasis_e, hB_left, hB_right]
      have hc1_sum : ∑ j : Fin (t + (t - 1)), (c1 j : ℂ) * B j =
          ∑ l : Fin t, (coeff l : ℂ) * z k l := by
        have hstep : ∀ j, (c1 j : ℂ) * B j = ∑ l : Fin t, (coeff l : ℂ) * (((e (idx k l) j : ℤ) : ℂ) * B j) := by
          intro j; dsimp only [c1]; push_cast; rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro l _; ring
        simp_rw [hstep]; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro l _
        by_cases hl0 : l.val = 0
        · have hl_eq : l = ⟨0, by omega⟩ := Fin.ext hl0
          rw [hl_eq, hc0]; simp
        · rw [← Finset.mul_sum, hbasis_e, ← hz_basis k l hl0]
      have htot_sum : ∑ j : Fin (t + (t - 1)), (tot j : ℂ) * B j =
          z k ⟨0, by omega⟩ + ∑ l : Fin t, (coeff l : ℂ) * z k l := by
        have hstep : ∀ j, (tot j : ℂ) * B j = (c0 j : ℂ) * B j + (c1 j : ℂ) * B j := fun j => by
          dsimp only [tot]; push_cast; ring
        simp_rw [hstep, Finset.sum_add_distrib, hc0_sum, hc1_sum]
      have htot0 := hall_ind tot m n (htot_sum.trans heq)
      have hval0 : tot i0 = 1 := by
        dsimp only [tot, c0, c1]
        have hs1 : ∑ r ∈ Sfilt k, (e (Fin.castAdd (t - 1) r) i0 - e (Fin.natAdd t (tailIdx r)) i0) = 0 := by
          apply Finset.sum_eq_zero; intro r hr
          have hr1 : 1 ≤ r.val := (Finset.mem_filter.mp hr).2.1
          have hne1 : i0 ≠ Fin.castAdd (t - 1) r := fun h => by
            have hv := congrArg Fin.val h
            change (0 : ℕ) = r.val at hv; omega
          have hne2 : i0 ≠ Fin.natAdd t (tailIdx r) := fun h => by
            have hv := congrArg Fin.val h
            change (0 : ℕ) = t + (r.val - 1) at hv; omega
          simp [e, hne1, hne2]
        have hs2 : ∑ l : Fin t, coeff l * e (idx k l) i0 = 0 := by
          apply Finset.sum_eq_zero; intro l _
          by_cases hl0 : l.val = 0
          · have hl_eq : l = ⟨0, by omega⟩ := Fin.ext hl0; rw [hl_eq, hc0]; simp
          · have hne : i0 ≠ idx k l := by
              dsimp only [idx]
              split_ifs
              · intro h; have hv := congrArg Fin.val h; change (0 : ℕ) = t + (l.val - 1) at hv; omega
              · intro h; have hv := congrArg Fin.val h; change (0 : ℕ) = l.val at hv; omega
            simp [e, hne]
        have h1 : ∑ r ∈ Sfilt k, (e (Fin.castAdd (t - 1) r) i0 - e (Fin.natAdd t (tailIdx r)) i0) = 0 := hs1
        have h2 : ∑ l : Fin t, coeff l * e (idx k l) i0 = 0 := hs2
        rw [h1, h2]; simp [e]
      have hcontra := congrFun htot0 i0
      rw [hval0] at hcontra; norm_num at hcontra
    -- Helper: z k a - z k b ≠ m τ + n for all 1 ≤ a, b < t with a ≠ b
    have hz_diff_ne : ∀ (k : ℕ) (a b : Fin t), a.val ≠ 0 → b.val ≠ 0 → a ≠ b →
        ∀ m n : ℤ, z k a - z k b ≠ (m : ℂ) * τ + (n : ℂ) := by
      intro k a b ha hb hab m n heq
      have hidx_ne : idx k a ≠ idx k b := by
        intro h; have hv := congrArg Fin.val h
        dsimp only [idx, tailIdx] at hv
        split_ifs at hv <;> simp [Fin.natAdd, Fin.castAdd] at hv <;> exact hab (Fin.ext (by omega))
      let c : Fin (t + (t - 1)) → ℤ := fun i => if i = idx k a then 1 else if i = idx k b then -1 else 0
      have hsum : ∑ i, (c i : ℂ) * B i = z k a - z k b := by
        rw [hz_basis k a ha, hz_basis k b hb]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (idx k a))]
        rw [← Finset.add_sum_erase (Finset.univ.erase (idx k a)) _
          (Finset.mem_erase.mpr ⟨hidx_ne.symm, Finset.mem_univ (idx k b)⟩)]
        have hrest : ∑ i ∈ (Finset.univ.erase (idx k a)).erase (idx k b), (c i : ℂ) * B i = 0 := by
          apply Finset.sum_eq_zero; intro i hi
          have h1 := Finset.ne_of_mem_erase hi
          have h2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
          simp [c, h1, h2]
        rw [hrest]; simp [c, hidx_ne.symm]; ring
      have hc0 := hall_ind c m n (hsum.trans heq)
      have := congrFun hc0 (idx k a); simp [c] at this
    -- B_func τ (z k) ≠ 0 for all k
    have hBz : ∀ k : ℕ, B_func τ (z k) ≠ 0 := by
      intro k
      rw [Ne, B_func_eq_zero_iff hτ]
      rintro ⟨p, hp, m, n, hmn⟩
      have hlt := mem_pairsLt.mp hp
      by_cases hp1 : p.1.val = 0
      · have h0 : p.1 = ⟨0, by omega⟩ := Fin.ext hp1
        have hp2 : p.2.val ≠ 0 := by omega
        let coeff : Fin t → ℤ := fun l => if l = p.2 then -1 else 0
        have hc0 : coeff ⟨0, by omega⟩ = 0 := by simp [coeff]; intro h; have := congrArg Fin.val h; simp at this; omega
        have heq : z k ⟨0, by omega⟩ + ∑ l : Fin t, (coeff l : ℂ) * z k l = (m : ℂ) * τ + (n : ℂ) := by
          rw [show ∑ l : Fin t, (coeff l : ℂ) * z k l = - z k p.2 by simp [coeff], ← sub_eq_add_neg, ← h0]
          exact hmn
        exact hz_avoid_0 k coeff p.2 p.2 hc0 m n heq
      · exact hz_diff_ne k p.1 p.2 hp1 (by omega) (Fin.ne_of_lt hlt) m n hmn
    -- LineGeneric for moving (0, j) at step k = j - 1
    have hLg : ∀ (j : Fin t) (hj : 1 ≤ j.val),
        LineGeneric ht2 τ (z (j.val - 1) ∘ Equiv.swap ⟨1, by omega⟩ j) := by
      intro j hj
      let ρ := Equiv.swap ⟨1, by omega⟩ j
      have hρ0 : ρ ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
        Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by simp)) (Fin.ne_of_val_ne (by simp; omega))
      have hρ1 : ρ ⟨1, by omega⟩ = j := Equiv.swap_apply_left _ _
      have hρ_other : ∀ a : Fin t, 2 ≤ a.val → (ρ a).val ≠ 0 ∧ ρ a ≠ j := by
        intro a ha
        refine ⟨fun h0 => ?_, fun h => ?_⟩
        · have h0' : ρ a = ⟨0, by omega⟩ := Fin.ext h0
          have : a = ρ ⟨0, by omega⟩ := by rw [← h0']; exact (Equiv.swap_apply_self ⟨1, by omega⟩ j a).symm
          rw [hρ0] at this; have hv := congrArg Fin.val this; simp at hv; omega
        · have : a = ρ j := by rw [← h]; exact (Equiv.swap_apply_self ⟨1, by omega⟩ j a).symm
          have hρj : ρ j = ⟨1, by omega⟩ := Equiv.swap_apply_right ⟨1, by omega⟩ j
          rw [hρj] at this; have hv := congrArg Fin.val this; simp at hv; omega
      refine ⟨?_, ?_⟩
      · intro a b ha hab m n hmn
        exact hz_diff_ne (j.val - 1) (ρ a) (ρ b) (hρ_other a ha).1 (hρ_other b (by omega)).1
          (ρ.injective.ne (Fin.ne_of_lt hab)) m n hmn
      · intro a b ha hb m n hmn
        have hmn' : z (j.val - 1) ⟨0, by omega⟩ + z (j.val - 1) j - z (j.val - 1) (ρ a) - z (j.val - 1) (ρ b) = (m : ℂ) * τ + (n : ℂ) := by
          simpa only [Function.comp_apply, show Equiv.swap ⟨1, by omega⟩ j ⟨0, by omega⟩ = ⟨0, by omega⟩ from hρ0, show Equiv.swap ⟨1, by omega⟩ j ⟨1, by omega⟩ = j from hρ1] using hmn
        let coeff : Fin t → ℤ := fun l =>
          (if l = j then 1 else 0) - (if l = ρ a then 1 else 0) - (if l = ρ b then 1 else 0)
        have hjne0 : (⟨0, by omega⟩ : Fin t) ≠ j := Fin.ne_of_val_ne (by simp; omega)
        have hane0 : (⟨0, by omega⟩ : Fin t) ≠ ρ a := Fin.ne_of_val_ne (by simp; exact (hρ_other a ha).1.symm)
        have hbne0 : (⟨0, by omega⟩ : Fin t) ≠ ρ b := Fin.ne_of_val_ne (by simp; exact (hρ_other b hb).1.symm)
        have hc0 : coeff ⟨0, by omega⟩ = 0 := by simp [coeff, hjne0, hane0, hbne0]
        have heq : z (j.val - 1) ⟨0, by omega⟩ + ∑ l : Fin t, (coeff l : ℂ) * z (j.val - 1) l = (m : ℂ) * τ + (n : ℂ) := by
          have hs : ∑ l : Fin t, (coeff l : ℂ) * z (j.val - 1) l =
              z (j.val - 1) j - z (j.val - 1) (ρ a) - z (j.val - 1) (ρ b) := by
            have hite : ∀ x : Fin t, ∑ l : Fin t, ((if l = x then (1 : ℤ) else 0 : ℤ) : ℂ) * z (j.val - 1) l =
                z (j.val - 1) x := fun x => by simp
            dsimp only [coeff]
            simp_rw [Int.cast_sub, sub_mul, Finset.sum_sub_distrib, hite]
          rw [hs]; linear_combination hmn'
        exact hz_avoid_0 (j.val - 1) coeff (ρ a) (ρ b) hc0 m n heq
    -- Step lemma: ratio (z (k)) = ratio (z (k + 1)) for k + 1 < t
    have hstep : ∀ k : ℕ, k + 1 < t →
        A_func (by omega) τ (z k) / B_func τ (z k) =
        A_func (by omega) τ (z (k + 1)) / B_func τ (z (k + 1)) := by
      intro k hk
      let j : Fin t := ⟨k + 1, hk⟩
      let ρ := Equiv.swap ⟨1, by omega⟩ j
      let s : ℂ := w₁ j - w₂_tail ⟨k, by omega⟩
      have hzk1 : lineShift ht2 (z k ∘ ρ) s ∘ ρ = z (k + 1) := by
        funext l
        dsimp only [Function.comp_apply]
        by_cases hl0 : l = ⟨0, by omega⟩
        · rw [hl0]
          have hρ0 : ρ ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
            Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by simp)) (Fin.ne_of_val_ne (by simp [j]))
          change lineShift ht2 (z k ∘ ρ) s (ρ ⟨0, by omega⟩) = z (k + 1) ⟨0, by omega⟩
          rw [hρ0, lineShift_apply_zero]; simp only [Function.comp_apply, hρ0]
          dsimp only [z]
          rw [if_pos rfl, if_pos rfl]
          have hfilt : Sfilt (k + 1) = insert j (Sfilt k) := by
            ext m; simp only [Sfilt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, j]; omega
          have hnm : j ∉ Sfilt k := by
            simp only [Sfilt, Finset.mem_filter, Finset.mem_univ, true_and, j]; omega
          rw [hfilt, Finset.sum_insert hnm]
          have htidx : tailIdx j = ⟨k, by omega⟩ := Fin.ext (by dsimp only [tailIdx, j]; omega)
          rw [htidx]; dsimp only [s]; ring
        · by_cases hlj : l = j
          · rw [hlj]
            have hρj : ρ j = ⟨1, by omega⟩ := Equiv.swap_apply_right ⟨1, by omega⟩ j
            have hρ1 : ρ ⟨1, by omega⟩ = j := Equiv.swap_apply_left ⟨1, by omega⟩ j
            change lineShift ht2 (z k ∘ ρ) s (ρ j) = z (k + 1) j
            rw [hρj, lineShift_apply_one]; simp only [Function.comp_apply, hρ1]
            dsimp only [z]
            rw [if_neg (by simp [j]), if_neg (by simp [j]), if_neg (by simp [j]), if_pos (by simp [j])]
            have htidx : tailIdx j = ⟨k, by omega⟩ := Fin.ext (by dsimp only [tailIdx, j]; omega)
            rw [htidx]; dsimp only [s]; ring
          · have hρl0 : ρ l ≠ ⟨0, by omega⟩ := fun h => by
              have : l = ρ ⟨0, by omega⟩ := by rw [← h]; exact (Equiv.swap_apply_self _ _ _).symm
              rw [Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by simp)) (Fin.ne_of_val_ne (by simp [j]))] at this
              exact hl0 this
            have hρl1 : ρ l ≠ ⟨1, by omega⟩ := fun h => by
              have : l = ρ ⟨1, by omega⟩ := by rw [← h]; exact (Equiv.swap_apply_self _ _ _).symm
              rw [Equiv.swap_apply_left] at this; exact hlj this
            rw [lineShift_apply_of_ne ht2 _ s hρl0 hρl1, Function.comp_apply, Equiv.swap_apply_self]
            dsimp only [z]
            have hlv0 : l.val ≠ 0 := fun h => hl0 (Fin.ext h)
            have hlvj : l.val ≠ k + 1 := fun h => hlj (Fin.ext h)
            rw [if_neg hlv0, if_neg hlv0]
            by_cases hle : l.val ≤ k
            · rw [if_pos hle, if_pos (by omega)]
            · rw [if_neg hle, if_neg (by omega)]
      have hB_end : B_func τ (lineShift ht2 (z k ∘ Equiv.swap ⟨1, by omega⟩ j) s ∘ Equiv.swap ⟨1, by omega⟩ j) ≠ 0 := by
        have := hBz (k + 1); rwa [← hzk1] at this
      have hmv := macdonald_move_pair ht2 hτ (by simp [j] : j.val ≠ 0) s (hLg j (by simp [j])) (hBz k) hB_end
      have hj_sub : j.val - 1 = k := by dsimp only [j]; omega
      rw [hj_sub] at hmv
      rwa [hzk1] at hmv
    have hchain : ∀ k : ℕ, k ≤ t - 1 →
        A_func (by omega) τ (z 0) / B_func τ (z 0) =
        A_func (by omega) τ (z k) / B_func τ (z k) := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih => exact (ih (by omega)).trans (hstep k (by omega))
    have hz0 : z 0 = w₁ := by
      funext l; dsimp only [z]
      by_cases hl0 : l.val = 0
      · rw [if_pos hl0]
        have he : Sfilt 0 = ∅ := by ext m; simp [Sfilt]; omega
        rw [he, Finset.sum_empty, add_zero]; congr 1; exact Fin.ext hl0.symm
      · rw [if_neg hl0, if_neg (by omega)]
    refine ⟨w₁, z (t - 1), hw₁_near, ?_, by rw [← hz0]; exact hBz 0, hBz (t - 1), by rw [← hz0]; exact hchain (t - 1) le_rfl⟩
    intro i
    by_cases hi0 : i.val = 0
    · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi]
      have hdiff : z (t - 1) ⟨0, by omega⟩ - v₂ ⟨0, by omega⟩ =
          (∑ l : Fin t, (w₁ l - u₁ l)) - ∑ m : Fin (t - 1), (w₂_tail m - v₂_tail m) := by
        dsimp only [z]
        rw [if_pos rfl]
        have hsum_filt : ∑ m ∈ Sfilt (t - 1), (w₁ m - w₂_tail (tailIdx m)) =
            ∑ m : Fin (t - 1), (w₁ ⟨m.val + 1, by omega⟩ - w₂_tail m) := by
          refine Finset.sum_bij (fun m _ => tailIdx m) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro m₁ h₁ m₂ h₂ heq
            have h1 := (Finset.mem_filter.mp h₁).2.1
            have h2 := (Finset.mem_filter.mp h₂).2.1
            have hv := congrArg Fin.val heq; dsimp only [tailIdx] at hv
            exact Fin.ext (by omega)
          · intro j _
            refine ⟨⟨j.val + 1, by omega⟩, by simp [Sfilt], by ext; simp [tailIdx]⟩
          · intro m hm
            have h1 := (Finset.mem_filter.mp hm).2.1
            congr 2; ext; simp [tailIdx]; omega
        rw [hsum_filt]
        have h1 : ∑ l : Fin t, w₁ l = w₁ ⟨0, by omega⟩ + ∑ m : Fin (t - 1), w₁ ⟨m.val + 1, by omega⟩ := by
          have hfin_eq : ∀ (n : ℕ) (hn : t = n + 1) (f : Fin t → ℂ),
              ∑ l : Fin t, f l = f ⟨0, by omega⟩ + ∑ m : Fin n, f ⟨m.val + 1, by omega⟩ := by
            rintro n rfl f; exact Fin.sum_univ_succ f
          exact hfin_eq (t - 1) (by omega) w₁
        have h3 : ∑ l : Fin t, v₂ l = v₂ ⟨0, by omega⟩ + ∑ m : Fin (t - 1), v₂_tail m := by
          have hfin_eq : ∀ (n : ℕ) (hn : t = n + 1) (f : Fin t → ℂ),
              ∑ l : Fin t, f l = f ⟨0, by omega⟩ + ∑ m : Fin n, f ⟨m.val + 1, by omega⟩ := by
            rintro n rfl f; exact Fin.sum_univ_succ f
          exact hfin_eq (t - 1) (by omega) v₂
        simp_rw [Finset.sum_sub_distrib]
        linear_combination -hsum_eq + h3 - h1
      rw [hdiff]
      calc ‖(∑ l : Fin t, (w₁ l - u₁ l)) - ∑ m : Fin (t - 1), (w₂_tail m - v₂_tail m)‖
          ≤ ‖∑ l : Fin t, (w₁ l - u₁ l)‖ + ‖∑ m : Fin (t - 1), (w₂_tail m - v₂_tail m)‖ := norm_sub_le _ _
        _ ≤ (∑ l : Fin t, ‖w₁ l - u₁ l‖) + (∑ m : Fin (t - 1), ‖w₂_tail m - v₂_tail m‖) :=
            add_le_add (norm_sum_le _ _) (norm_sum_le _ _)
        _ < (∑ _l : Fin t, ε) + (∑ _m : Fin (t - 1), ε) := by
            have hlt1 : ∑ l : Fin t, ‖w₁ l - u₁ l‖ < ∑ _l : Fin t, ε :=
              Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun l _ => hw₁_near l)
            have hle2 : ∑ m : Fin (t - 1), ‖w₂_tail m - v₂_tail m‖ ≤ ∑ _m : Fin (t - 1), ε :=
              Finset.sum_le_sum fun m _ => (hw₂t_near m).le
            linarith
        _ = ((t : ℝ) + ((t - 1 : ℕ) : ℝ)) * ε := by simp [add_mul]
        _ ≤ (2 * (t : ℝ)) * ε := by
            apply mul_le_mul_of_nonneg_right _ hε.le
            have : ((t - 1 : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast (Nat.sub_le t 1)
            linarith
    · dsimp only [z]
      rw [if_neg hi0, if_pos (by omega)]
      have h := hw₂t_near (tailIdx i)
      have hv : v₂_tail ⟨i.val - 1, by omega⟩ = v₂ i := by
        dsimp only [v₂_tail]; congr 1; ext; simp; omega
      rw [hv] at h
      have h1 : (1 : ℝ) ≤ 2 * (t : ℝ) := by
        have : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
        linarith
      nlinarith
  -- Pass to the limit ε = 1 / (n + 1) → 0
  choose W₁ W₂ hW₁_near hW₂_near _ _ hWeq using fun n : ℕ =>
    happrox (1 / ((n : ℝ) + 1)) (by positivity)
  have htend_eps : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hW₁_lim : Filter.Tendsto W₁ Filter.atTop (nhds u₁) := by
    rw [tendsto_pi_nhds]; intro i
    rw [Metric.tendsto_nhds]; intro δ hδ
    filter_upwards [htend_eps.eventually (gt_mem_nhds hδ)] with n hn
    rw [dist_eq_norm]; exact (hW₁_near n i).trans hn
  have hW₂_lim : Filter.Tendsto W₂ Filter.atTop (nhds v₂) := by
    rw [tendsto_pi_nhds]; intro i
    rw [Metric.tendsto_nhds]; intro δ hδ
    have hδ' : 0 < δ / (2 * (t : ℝ)) := div_pos hδ (by positivity)
    filter_upwards [htend_eps.eventually (gt_mem_nhds hδ')] with n hn
    rw [dist_eq_norm]
    calc ‖W₂ n i - v₂ i‖ < (2 * (t : ℝ)) * (1 / ((n : ℝ) + 1)) := hW₂_near n i
      _ < (2 * (t : ℝ)) * (δ / (2 * (t : ℝ))) := mul_lt_mul_of_pos_left hn (by positivity)
      _ = δ := mul_div_cancel₀ δ (by positivity)
  have hA_cont : Continuous (A_func (Nat.lt_of_lt_of_le (by decide) ht2) τ) := continuous_A_func ht2 hτ
  have hB_cont : Continuous (B_func (t := t) τ) := continuous_B_func hτ
  have hlim₁ : Filter.Tendsto (fun n => A_func (by omega) τ (W₁ n) / B_func τ (W₁ n)) Filter.atTop
      (nhds (A_func (by omega) τ u₁ / B_func τ u₁)) :=
    (hA_cont.continuousAt.tendsto.comp hW₁_lim).div (hB_cont.continuousAt.tendsto.comp hW₁_lim) hb₁
  have hlim₂ : Filter.Tendsto (fun n => A_func (by omega) τ (W₂ n) / B_func τ (W₂ n)) Filter.atTop
      (nhds (A_func (by omega) τ v₂ / B_func τ v₂)) :=
    (hA_cont.continuousAt.tendsto.comp hW₂_lim).div (hB_cont.continuousAt.tendsto.comp hW₂_lim) hBv₂
  exact tendsto_nhds_unique hlim₁ (by simpa [hWeq] using hlim₂)

/-- `coreSum t τ = ∑'_c q^(coreQuadWt c)`. -/
noncomputable def coreSum (t : ℕ) (τ : ℂ) : ℂ :=
  ∑' c : BalVec t, e2pi ((coreQuadWt c.1 : ℂ) * τ)

/-- Coefficient bound: `|(∏_{k∈S} (1 - X^(k+1))).coeff d| ≤ (∏_{k∈S} geomSeries k).coeff d`. -/
lemma abs_coeff_prod_one_sub_le_geom (S : Finset ℕ) (d : ℕ) :
    |(∏ k ∈ S, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (k + 1))).coeff d| ≤
      (∏ k ∈ S, CoreGenFun.geomSeries k).coeff d := by
  have hnn_g : ∀ k e, 0 ≤ (CoreGenFun.geomSeries k).coeff e := fun k e => by
    rw [CoreGenFun.coeff_geomSeries]; split_ifs <;> norm_num
  have hmul : ∀ {f g F G : PowerSeries ℚ},
      (∀ e, |f.coeff e| ≤ F.coeff e) → (∀ e, |g.coeff e| ≤ G.coeff e) →
      ∀ e, |(f * g).coeff e| ≤ (F * G).coeff e := by
    intro f g F G hf hg e
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    calc |∑ x ∈ Finset.HasAntidiagonal.antidiagonal e, f.coeff x.1 * g.coeff x.2|
        ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal e, |f.coeff x.1 * g.coeff x.2| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal e, |f.coeff x.1| * |g.coeff x.2| := by
          apply Finset.sum_congr rfl; intro x _; exact abs_mul _ _
      _ ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal e, F.coeff x.1 * G.coeff x.2 :=
          Finset.sum_le_sum fun x _ => mul_le_mul (hf x.1) (hg x.2) (abs_nonneg _)
            ((abs_nonneg _).trans (hf x.1))
  induction S using Finset.induction_on generalizing d with
  | empty => simp [PowerSeries.coeff_one]; split_ifs <;> norm_num
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    refine hmul ?_ ih d
    intro e
    rw [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow, CoreGenFun.coeff_geomSeries]
    by_cases h0 : e = 0
    · subst h0; simp
    · by_cases hae : e = a + 1
      · subst hae; simp
      · simp [hae]; split_ifs <;> norm_num

/-- Nonnegativity of `(∏_{k∈S} geomSeries k).coeff d`. -/
lemma coeff_prod_geom_nonneg (S : Finset ℕ) (d : ℕ) :
    0 ≤ (∏ k ∈ S, CoreGenFun.geomSeries k).coeff d := by
  have := abs_coeff_prod_one_sub_le_geom S d
  exact (abs_nonneg _).trans this

/-- Monotonicity: adding a `geomSeries` factor does not decrease coefficients. -/
lemma coeff_mul_geom_ge (F : PowerSeries ℚ) (hF : ∀ e, 0 ≤ F.coeff e) (k d : ℕ) :
    F.coeff d ≤ (F * CoreGenFun.geomSeries k).coeff d := by
  rw [PowerSeries.coeff_mul]
  have hmem : (d, 0) ∈ Finset.HasAntidiagonal.antidiagonal d := Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero d)
  calc F.coeff d = F.coeff d * (CoreGenFun.geomSeries k).coeff 0 := by
          rw [CoreGenFun.coeff_geomSeries, if_pos (dvd_zero _), mul_one]
    _ ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal d, F.coeff x.1 * (CoreGenFun.geomSeries k).coeff x.2 :=
        Finset.single_le_sum (fun x _ => mul_nonneg (hF x.1) (by
          rw [CoreGenFun.coeff_geomSeries]; split_ifs <;> norm_num)) hmem

/-- Subset monotonicity: `(∏_{k∈S} geomSeries k).coeff d ≤ partGenFun.coeff d` for all `S, d`. -/
lemma coeff_prod_geom_le_partGenFun (S : Finset ℕ) (d : ℕ) :
    (∏ k ∈ S, CoreGenFun.geomSeries k).coeff d ≤ CoreGenFun.partGenFun.coeff d := by
  let M : ℕ := max d (S.sup id + 1)
  have hsub : S ⊆ Finset.range M := fun k hk =>
    Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)) (le_max_right _ _))
  have hdM : d ≤ M := le_max_left _ _
  rw [← CoreGenFun.coeff_prod_geomSeries_eq_partGenFun hdM]
  have hgrow : ∀ (U : Finset ℕ) (F : PowerSeries ℚ), (∀ e, 0 ≤ F.coeff e) →
      F.coeff d ≤ (F * ∏ k ∈ U, CoreGenFun.geomSeries k).coeff d := by
    intro U
    induction U using Finset.induction_on with
    | empty => intro F _; simp
    | @insert a U ha ih =>
      intro F hF
      rw [Finset.prod_insert ha, ← mul_assoc]
      have hFa : ∀ e, 0 ≤ (F * CoreGenFun.geomSeries a).coeff e := fun e => by
        rw [PowerSeries.coeff_mul]
        exact Finset.sum_nonneg fun x _ => mul_nonneg (hF x.1) (by
          rw [CoreGenFun.coeff_geomSeries]; split_ifs <;> norm_num)
      exact (coeff_mul_geom_ge F hF a d).trans (ih (F * CoreGenFun.geomSeries a) hFa)
  have hsplit : (∏ k ∈ Finset.range M, CoreGenFun.geomSeries k) =
      (∏ k ∈ S, CoreGenFun.geomSeries k) * (∏ k ∈ Finset.range M \ S, CoreGenFun.geomSeries k) := by
    rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hsub]
  rw [hsplit]
  exact hgrow (Finset.range M \ S) _ (coeff_prod_geom_nonneg S)

/-- `|(f^k).coeff d| ≤ (F^k).coeff d` when `|f.coeff| ≤ F.coeff`. -/
lemma abs_coeff_pow_le {f F : PowerSeries ℚ} (h : ∀ e, |f.coeff e| ≤ F.coeff e) (k d : ℕ) :
    |(f ^ k).coeff d| ≤ (F ^ k).coeff d := by
  have hmul : ∀ {a b A B : PowerSeries ℚ},
      (∀ e, |a.coeff e| ≤ A.coeff e) → (∀ e, |b.coeff e| ≤ B.coeff e) →
      ∀ e, |(a * b).coeff e| ≤ (A * B).coeff e := by
    intro a b A B ha hb e
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    calc |∑ x ∈ Finset.HasAntidiagonal.antidiagonal e, a.coeff x.1 * b.coeff x.2|
        ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal e, |a.coeff x.1 * b.coeff x.2| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal e, |a.coeff x.1| * |b.coeff x.2| := by
          apply Finset.sum_congr rfl; intro x _; exact abs_mul _ _
      _ ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal e, A.coeff x.1 * B.coeff x.2 :=
          Finset.sum_le_sum fun x _ => mul_le_mul (ha x.1) (hb x.2) (abs_nonneg _)
            ((abs_nonneg _).trans (ha x.1))
  induction k generalizing d with
  | zero => simp [PowerSeries.coeff_one]; split_ifs <;> norm_num
  | succ k ih => rw [pow_succ, pow_succ]; exact hmul ih h d

/-- Summability of `p(d) * r^d` for `0 ≤ r < 1`. -/
lemma summable_partGenFun {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun d : ℕ => (CoreGenFun.partGenFun.coeff d : ℝ) * r ^ d) := by
  have hnn : ∀ d, 0 ≤ (CoreGenFun.partGenFun.coeff d : ℝ) * r ^ d := fun d => by
    rw [CoreGenFun.coeff_partGenFun]; positivity
  refine summable_of_sum_range_le hnn (c := Real.exp (r / (1 - r) ^ 2)) fun N => ?_
  have hpoly_le : ∀ (S : Finset ℕ) (M : ℕ),
      ∑ d ∈ Finset.range M, ((∏ k ∈ S, CoreGenFun.geomSeries k).coeff d : ℝ) * r ^ d ≤
        ∏ k ∈ S, (1 - r ^ (k + 1))⁻¹ := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro M
      simp only [Finset.prod_empty, PowerSeries.coeff_one]
      cases M with
      | zero => simp
      | succ M => simp [Finset.sum_range_succ']
    | @insert a S ha ih =>
      intro M
      have hterm : ∀ d, ((CoreGenFun.geomSeries a * ∏ k ∈ S, CoreGenFun.geomSeries k).coeff d : ℝ) * r ^ d =
          ∑ x ∈ Finset.HasAntidiagonal.antidiagonal d,
            ((CoreGenFun.geomSeries a).coeff x.1 : ℝ) * r ^ x.1 *
            (((∏ k ∈ S, CoreGenFun.geomSeries k).coeff x.2 : ℝ) * r ^ x.2) := by
        intro d; rw [PowerSeries.coeff_mul, Rat.cast_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; rintro ⟨x₁, x₂⟩ hx
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        rw [Rat.cast_mul, ← hx, pow_add]; ring
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      simp_rw [hterm]
      have hsum_le : ∑ d ∈ Finset.range M,
          ∑ x ∈ Finset.HasAntidiagonal.antidiagonal d,
            ((CoreGenFun.geomSeries a).coeff x.1 : ℝ) * r ^ x.1 *
            (((∏ k ∈ S, CoreGenFun.geomSeries k).coeff x.2 : ℝ) * r ^ x.2) ≤
          (∑ x₁ ∈ Finset.range M, ((CoreGenFun.geomSeries a).coeff x₁ : ℝ) * r ^ x₁) *
          (∑ x₂ ∈ Finset.range M, ((∏ k ∈ S, CoreGenFun.geomSeries k).coeff x₂ : ℝ) * r ^ x₂) := by
        rw [Finset.sum_mul_sum]
        have hfilt_eq : ∑ d ∈ Finset.range M,
            ∑ x ∈ Finset.HasAntidiagonal.antidiagonal d,
              ((CoreGenFun.geomSeries a).coeff x.1 : ℝ) * r ^ x.1 *
              (((∏ k ∈ S, CoreGenFun.geomSeries k).coeff x.2 : ℝ) * r ^ x.2) =
            ∑ p ∈ (Finset.range M ×ˢ Finset.range M).filter (fun p => p.1 + p.2 < M),
              ((CoreGenFun.geomSeries a).coeff p.1 : ℝ) * r ^ p.1 *
              (((∏ k ∈ S, CoreGenFun.geomSeries k).coeff p.2 : ℝ) * r ^ p.2) := by
          rw [← Finset.sum_sigma (Finset.range M) (fun d => Finset.HasAntidiagonal.antidiagonal d)
            (fun x => ((CoreGenFun.geomSeries a).coeff x.2.1 : ℝ) * r ^ x.2.1 *
              (((∏ k ∈ S, CoreGenFun.geomSeries k).coeff x.2.2 : ℝ) * r ^ x.2.2))]
          refine Finset.sum_bij (fun x _ => x.2) ?_ ?_ ?_ ?_
          · rintro ⟨d, p₁, p₂⟩ hx
            simp only [Finset.mem_sigma, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal] at hx
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
          · rintro ⟨d₁, p₁, p₂⟩ h₁ ⟨d₂, q₁, q₂⟩ h₂ heq
            simp only [Finset.mem_sigma, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal] at h₁ h₂
            cases heq; congr 1; omega
          · rintro ⟨p₁, p₂⟩ hp
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
            exact ⟨⟨p₁ + p₂, (p₁, p₂)⟩, by simp [hp.2], rfl⟩
          · intro _ _; rfl
        rw [hfilt_eq, ← Finset.sum_product']
        refine Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun p : ℕ × ℕ => ((CoreGenFun.geomSeries a).coeff p.1 : ℝ) * r ^ p.1 *
            (((∏ k ∈ S, CoreGenFun.geomSeries k).coeff p.2 : ℝ) * r ^ p.2))
          (Finset.filter_subset (fun p : ℕ × ℕ => p.1 + p.2 < M) (Finset.range M ×ˢ Finset.range M)) fun p _ _ => ?_
        have h1 : 0 ≤ ((CoreGenFun.geomSeries a).coeff p.1 : ℝ) := by
          rw [CoreGenFun.coeff_geomSeries]; split_ifs <;> norm_num
        have h2 : 0 ≤ ((∏ k ∈ S, CoreGenFun.geomSeries k).coeff p.2 : ℝ) := by
          exact_mod_cast coeff_prod_geom_nonneg S p.2
        exact mul_nonneg (mul_nonneg h1 (pow_nonneg hr0 p.1)) (mul_nonneg h2 (pow_nonneg hr0 p.2))
      have hfac1 : ∑ x₁ ∈ Finset.range M, ((CoreGenFun.geomSeries a).coeff x₁ : ℝ) * r ^ x₁ ≤ (1 - r ^ (a + 1))⁻¹ := by
        have hg_s : Summable (fun j : ℕ => (r ^ (a + 1)) ^ j) :=
          summable_geometric_of_lt_one (pow_nonneg hr0 _) (pow_lt_one₀ hr0 hr1 (by omega))
        have hsub : ∑ x₁ ∈ Finset.range M, ((CoreGenFun.geomSeries a).coeff x₁ : ℝ) * r ^ x₁ ≤
            ∑ j ∈ Finset.range M, (r ^ (a + 1)) ^ j := by
          have h1 : ∑ x₁ ∈ Finset.range M, ((CoreGenFun.geomSeries a).coeff x₁ : ℝ) * r ^ x₁ =
              ∑ x₁ ∈ (Finset.range M).filter (fun x₁ => (a + 1) ∣ x₁), r ^ x₁ := by
            rw [Finset.sum_filter]
            apply Finset.sum_congr rfl; intro x₁ _
            rw [CoreGenFun.coeff_geomSeries]; split_ifs <;> simp
          have h2 : ∑ j ∈ Finset.range M, (r ^ (a + 1)) ^ j =
              ∑ x₁ ∈ (Finset.range M).image (fun j => (a + 1) * j), r ^ x₁ := by
            rw [Finset.sum_image (fun j₁ _ j₂ _ heq => Nat.eq_of_mul_eq_mul_left (by omega) heq)]
            apply Finset.sum_congr rfl; intro j _; rw [← pow_mul]
          rw [h1, h2]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => pow_nonneg hr0 _)
          intro x₁ hx₁
          simp only [Finset.mem_filter, Finset.mem_range] at hx₁
          obtain ⟨j, rfl⟩ := hx₁.2
          exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by nlinarith), rfl⟩
        exact hsub.trans ((hg_s.sum_le_tsum (Finset.range M) (fun _ _ => by positivity)).trans_eq
          (tsum_geometric_of_lt_one (pow_nonneg hr0 _) (pow_lt_one₀ hr0 hr1 (by omega))))
      exact hsum_le.trans (mul_le_mul hfac1 (ih M)
        (Finset.sum_nonneg fun _ _ => mul_nonneg (by exact_mod_cast coeff_prod_geom_nonneg S _) (pow_nonneg hr0 _))
        (inv_nonneg.mpr (sub_pos.mpr (pow_lt_one₀ hr0 hr1 (Nat.succ_ne_zero a))).le))
  have h1 : ∑ d ∈ Finset.range N, (CoreGenFun.partGenFun.coeff d : ℝ) * r ^ d ≤
      ∑ d ∈ Finset.range N, ((∏ k ∈ Finset.range N, CoreGenFun.geomSeries k).coeff d : ℝ) * r ^ d :=
    Finset.sum_le_sum fun d hd => by
      have hdN : d ≤ N := (Finset.mem_range.mp hd).le
      rw [CoreGenFun.coeff_prod_geomSeries_eq_partGenFun hdN]
  refine h1.trans ((hpoly_le (Finset.range N) N).trans ?_)
  have hfac_exp : ∀ k : ℕ, (1 - r ^ (k + 1))⁻¹ ≤ Real.exp (r ^ (k + 1) / (1 - r)) := fun k => by
    have hpos : 0 < 1 - r ^ (k + 1) := sub_pos.mpr (pow_lt_one₀ hr0 hr1 (Nat.succ_ne_zero k))
    have hle : r ^ (k + 1) / (1 - r ^ (k + 1)) ≤ r ^ (k + 1) / (1 - r) :=
      div_le_div_of_nonneg_left (pow_nonneg hr0 _) (sub_pos.mpr hr1)
        (sub_le_sub_left ((pow_le_pow_of_le_one hr0 hr1.le (Nat.succ_pos k)).trans_eq (pow_one r)) 1)
    have heq : (1 - r ^ (k + 1))⁻¹ = r ^ (k + 1) / (1 - r ^ (k + 1)) + 1 := by field_simp [hpos.ne']; ring
    rw [heq]; exact (Real.add_one_le_exp _).trans (Real.exp_le_exp.mpr hle)
  calc ∏ k ∈ Finset.range N, (1 - r ^ (k + 1))⁻¹
      ≤ ∏ k ∈ Finset.range N, Real.exp (r ^ (k + 1) / (1 - r)) :=
        Finset.prod_le_prod (fun k _ => inv_nonneg.mpr (sub_pos.mpr (pow_lt_one₀ hr0 hr1 (Nat.succ_ne_zero k))).le) fun k _ => hfac_exp k
    _ = Real.exp (∑ k ∈ Finset.range N, r ^ (k + 1) / (1 - r)) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (r / (1 - r) ^ 2) := by
        apply Real.exp_le_exp.mpr
        rw [← Finset.sum_div]
        have hs : ∑ k ∈ Finset.range N, r ^ (k + 1) ≤ r / (1 - r) := by
          have h1 : ∑ k ∈ Finset.range N, r ^ (k + 1) = r * ∑ k ∈ Finset.range N, r ^ k := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; rw [pow_succ']
          rw [h1, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left
            (((summable_geometric_of_lt_one hr0 hr1).sum_le_tsum (Finset.range N) (fun _ _ => pow_nonneg hr0 _)).trans_eq
              (tsum_geometric_of_lt_one hr0 hr1)) hr0
        rw [div_le_div_iff₀ (sub_pos.mpr hr1) (by positivity)]
        have : r / (1 - r) * (1 - r) = r := div_mul_cancel₀ r (sub_pos.mpr hr1).ne'
        nlinarith [sub_pos.mpr hr1]

/-- Finite product `∏_{k ∈ S} (1 - X^(k+1))` evaluated at `q` equals `∑_d coeff * q^d`. -/
lemma powerSeries_eval_prod_one_sub (S : Finset ℕ) (m : ℕ → ℕ) (q : ℂ) :
    ∏ k ∈ S, (1 - q ^ (m k)) =
      ∑' d : ℕ, (((∏ k ∈ S, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (m k))).coeff d : ℚ) : ℂ) * q ^ d := by
  let P : Polynomial ℂ := ∏ k ∈ S, (1 - (Polynomial.X : Polynomial ℂ) ^ (m k))
  have hcast : ∀ d : ℕ, (((∏ k ∈ S, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (m k))).coeff d : ℚ) : ℂ) = P.coeff d := by
    intro d
    let φ : PowerSeries ℚ →+* PowerSeries ℂ := PowerSeries.map (Rat.castHom ℂ)
    have h1 : (((∏ k ∈ S, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (m k))).coeff d : ℚ) : ℂ) =
        (φ (∏ k ∈ S, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (m k)))).coeff d := by
      rw [PowerSeries.coeff_map]; rfl
    rw [h1, map_prod]
    have h2 : (∏ k ∈ S, φ (1 - (PowerSeries.X : PowerSeries ℚ) ^ (m k))) = (P : PowerSeries ℂ) := by
      change _ = (Polynomial.coeToPowerSeries.ringHom : Polynomial ℂ →+* PowerSeries ℂ) P
      dsimp only [P]; rw [map_prod]
      apply Finset.prod_congr rfl; intro k _
      simp [φ, Polynomial.coeToPowerSeries.ringHom]
    rw [h2, Polynomial.coeff_coe]
  simp_rw [hcast]
  have hsum_fin : ∑' d : ℕ, P.coeff d * q ^ d = ∑ d ∈ Finset.range (P.natDegree + 1), P.coeff d * q ^ d :=
    tsum_eq_sum fun d hd => by
      have hgt : P.natDegree < d := by simp only [Finset.mem_range] at hd; omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
  rw [hsum_fin, ← Polynomial.eval_eq_sum_range]
  simp [P, Polynomial.eval_prod]

/-- Equivalence between `coreFinset t d` and the fiber `{c : BalVec t // (coreQuadWt c.1).toNat = d}`. -/
lemma tsum_balVec_fiber {t : ℕ} (ht : 0 < t) {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    (d : ℕ) (f : BalVec t → α) :
    ∑' c : ↑((fun c : BalVec t => (coreQuadWt c.1).toNat) ⁻¹' {d}), f c.1 =
      ∑ c ∈ (coreFinset t d).attach, f ⟨c.1, ((mem_coreFinset_iff ht c.1).mp c.2).1⟩ := by
  let e : (coreFinset t d).attach ≃ ↑((fun c : BalVec t => (coreQuadWt c.1).toNat) ⁻¹' {d}) :=
    { toFun := fun c => ⟨⟨c.1.1, ((mem_coreFinset_iff ht c.1.1).mp c.1.2).1⟩,
        by change (coreQuadWt c.1.1).toNat = d; rw [((mem_coreFinset_iff ht c.1.1).mp c.1.2).2]; simp⟩
      invFun := fun c => ⟨⟨c.1.1, (mem_coreFinset_iff ht c.1.1).mpr ⟨c.1.2, by
        have hnn := coreQuadWt_nonneg' ht c.1.2
        have hw : (coreQuadWt c.1.1).toNat = d := c.2
        omega⟩⟩, Finset.mem_attach _ _⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  rw [← e.tsum_eq, tsum_fintype, Finset.univ_eq_attach]
  exact Finset.sum_attach (coreFinset t d).attach (fun c => f ⟨c.1, ((mem_coreFinset_iff ht c.1).mp c.2).1⟩)

/-- Summability of `coreGenFun t.coeff d * r^d` for `t ≥ 2` and `0 < τ.im`. -/
lemma summable_coreGenFun_norm {t : ℕ} (ht2 : 2 ≤ t) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable (fun d : ℕ => ((CoreGenFun.coreGenFun t).coeff d : ℝ) * ‖e2pi τ‖ ^ d) := by
  have hm := summable_balVec_master ht2 hτ 0
  simp only [zero_mul, Real.exp_zero, mul_one] at hm
  have hfib := hm.hasSum.tsum_fiberwise (fun c : BalVec t => (coreQuadWt c.1).toNat)
  refine hfib.summable.congr fun d => ?_
  rw [tsum_balVec_fiber (by omega) d (fun c : BalVec t => ‖e2pi τ‖ ^ (coreQuadWt c.1).toNat)]
  have hval : ∀ c ∈ (coreFinset t d).attach,
      ‖e2pi τ‖ ^ (coreQuadWt c.1).toNat = ‖e2pi τ‖ ^ d := fun c _ => by
    rw [((mem_coreFinset_iff (by omega) c.1).mp c.2).2]; simp
  rw [Finset.sum_congr rfl hval, Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
  rw [CoreGenFun.coreGenFun, PowerSeries.coeff_mk, Rat.cast_natCast]

/-- `coreSum t τ = ∑' d, (coreGenFun t).coeff d * q^d`. -/
lemma coreSum_eq_tsum_nat {t : ℕ} (ht2 : 2 ≤ t) {τ : ℂ} (hτ : 0 < τ.im) :
    coreSum t τ = ∑' d : ℕ, (((CoreGenFun.coreGenFun t).coeff d : ℚ) : ℂ) * (e2pi τ) ^ d := by
  have hm := summable_balVec_master ht2 hτ 0
  simp only [zero_mul, Real.exp_zero, mul_one] at hm
  have hs : Summable (fun c : BalVec t => e2pi ((coreQuadWt c.1 : ℂ) * τ)) :=
    Summable.of_norm_bounded hm fun c => by
      have hnn := coreQuadWt_nonneg' (by omega) c.2
      rw [show (coreQuadWt c.1 : ℂ) = (((coreQuadWt c.1).toNat : ℕ) : ℂ) by
        exact_mod_cast (Int.toNat_of_nonneg hnn).symm, e2pi_nat_mul, norm_pow]
  have hfib := hs.hasSum.tsum_fiberwise (fun c : BalVec t => (coreQuadWt c.1).toNat)
  dsimp only [coreSum]
  rw [← hfib.tsum_eq]
  apply tsum_congr; intro d
  rw [tsum_balVec_fiber (by omega) d (fun c : BalVec t => e2pi ((coreQuadWt c.1 : ℂ) * τ))]
  have hval : ∀ c ∈ (coreFinset t d).attach,
      e2pi ((coreQuadWt c.1 : ℂ) * τ) = (e2pi τ) ^ d := fun c _ => by
    rw [((mem_coreFinset_iff (by omega) c.1).mp c.2).2, Int.cast_natCast, e2pi_nat_mul]
  rw [Finset.sum_congr rfl hval, Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
  rw [CoreGenFun.coreGenFun, PowerSeries.coeff_mk, Rat.cast_natCast]

/-- Analytic `t`-core generating function identity: `coreSum t τ * ∏' n, (1 - q^(n+1)) = ∏' n, (1 - q^(t*(n+1)))^t`. -/
lemma coreSum_mul_tprod_eq {t : ℕ} (ht2 : 2 ≤ t) {τ : ℂ} (hτ : 0 < τ.im) :
    coreSum t τ * (∏' n : ℕ, (1 - (e2pi τ) ^ (n + 1))) =
      ∏' n : ℕ, (1 - (e2pi τ) ^ (t * (n + 1))) ^ t := by
  let q := e2pi τ
  have hq : ‖q‖ < 1 := norm_e2pi_lt_one hτ
  have hr0 : 0 ≤ ‖q‖ := norm_nonneg q
  have hc_sum : Summable (fun d : ℕ => ((CoreGenFun.coreGenFun t).coeff d : ℝ) * ‖q‖ ^ d) :=
    summable_coreGenFun_norm ht2 hτ
  have hp_sum : Summable (fun d : ℕ => (CoreGenFun.partGenFun.coeff d : ℝ) * ‖q‖ ^ d) :=
    summable_partGenFun hr0 hq
  have hnn_c : ∀ d, 0 ≤ ((CoreGenFun.coreGenFun t).coeff d : ℝ) := fun d => by
    rw [CoreGenFun.coreGenFun, PowerSeries.coeff_mk]; positivity
  have hnn_p : ∀ d, 0 ≤ (CoreGenFun.partGenFun.coeff d : ℝ) := fun d => by
    rw [CoreGenFun.coeff_partGenFun]; positivity
  have hpow_sum : ∀ k : ℕ, Summable (fun d : ℕ => ((CoreGenFun.partGenFun ^ k).coeff d : ℝ) * ‖q‖ ^ d) := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, PowerSeries.coeff_one]
      exact (hasSum_single 0 fun d hd => by simp [hd]).summable
    | succ k ih =>
      have hcauchy := summable_norm_sum_mul_antidiagonal_of_summable_norm (R := ℝ)
        (f := fun d => ((CoreGenFun.partGenFun ^ k).coeff d : ℝ) * ‖q‖ ^ d)
        (g := fun d => (CoreGenFun.partGenFun.coeff d : ℝ) * ‖q‖ ^ d)
        (ih.abs) (hp_sum.abs)
      refine hcauchy.of_nonneg_of_le (fun d => ?_) (fun d => ?_)
      · rw [pow_succ, PowerSeries.coeff_mul, Rat.cast_sum]
        refine mul_nonneg (Finset.sum_nonneg fun x _ => ?_) (pow_nonneg hr0 _)
        rw [Rat.cast_mul]; have hpk : 0 ≤ ((CoreGenFun.partGenFun ^ k).coeff x.1 : ℝ) := by
          have := abs_coeff_pow_le (f := 0) (F := CoreGenFun.partGenFun) (fun e => by simp; exact_mod_cast hnn_p e) k x.1
          exact_mod_cast (abs_nonneg _).trans this
        exact mul_nonneg hpk (hnn_p x.2)
      · rw [pow_succ, PowerSeries.coeff_mul, Rat.cast_sum, Finset.sum_mul]
        have heq : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal d,
            (((CoreGenFun.partGenFun ^ k).coeff x.1 * CoreGenFun.partGenFun.coeff x.2 : ℚ) : ℝ) * ‖q‖ ^ d =
            ∑ x ∈ Finset.HasAntidiagonal.antidiagonal d,
              (((CoreGenFun.partGenFun ^ k).coeff x.1 : ℝ) * ‖q‖ ^ x.1) *
              ((CoreGenFun.partGenFun.coeff x.2 : ℝ) * ‖q‖ ^ x.2) := by
          apply Finset.sum_congr rfl; rintro ⟨a, b⟩ hab
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
          rw [Rat.cast_mul, ← hab, pow_add]; ring
        rw [heq]; rw [Real.norm_eq_abs]; exact le_abs_self _
  have hcp_sum : Summable (fun d : ℕ => ((CoreGenFun.coreGenFun t * CoreGenFun.partGenFun).coeff d : ℝ) * ‖q‖ ^ d) := by
    have hcauchy := summable_norm_sum_mul_antidiagonal_of_summable_norm (R := ℝ)
      (f := fun d => ((CoreGenFun.coreGenFun t).coeff d : ℝ) * ‖q‖ ^ d)
      (g := fun d => (CoreGenFun.partGenFun.coeff d : ℝ) * ‖q‖ ^ d)
      (hc_sum.abs) (hp_sum.abs)
    refine hcauchy.of_nonneg_of_le (fun d => ?_) (fun d => ?_)
    · rw [PowerSeries.coeff_mul, Rat.cast_sum]
      exact mul_nonneg (Finset.sum_nonneg fun x _ => by rw [Rat.cast_mul]; exact mul_nonneg (hnn_c x.1) (hnn_p x.2)) (pow_nonneg hr0 _)
    · rw [PowerSeries.coeff_mul, Rat.cast_sum, Finset.sum_mul]
      have heq : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal d,
          (((CoreGenFun.coreGenFun t).coeff x.1 * CoreGenFun.partGenFun.coeff x.2 : ℚ) : ℝ) * ‖q‖ ^ d =
          ∑ x ∈ Finset.HasAntidiagonal.antidiagonal d,
            (((CoreGenFun.coreGenFun t).coeff x.1 : ℝ) * ‖q‖ ^ x.1) *
            ((CoreGenFun.partGenFun.coeff x.2 : ℝ) * ‖q‖ ^ x.2) := by
        apply Finset.sum_congr rfl; rintro ⟨a, b⟩ hab
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
        rw [Rat.cast_mul, ← hab, pow_add]; ring
      rw [heq]; rw [Real.norm_eq_abs]; exact le_abs_self _
  let maj : ℕ → ℝ := fun d =>
    (((CoreGenFun.coreGenFun t * CoreGenFun.partGenFun).coeff d : ℝ) +
     ((CoreGenFun.partGenFun ^ t).coeff d : ℝ)) * ‖q‖ ^ d
  have hmaj_sum : Summable maj := (hcp_sum.add (hpow_sum t)).congr fun d => by dsimp only [maj]; ring
  let Q : ℕ → PowerSeries ℚ := fun N => ∏ k ∈ Finset.range N, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (k + 1))
  let R : ℕ → PowerSeries ℚ := fun N => ∏ k ∈ Finset.range N, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (t * (k + 1))) ^ t
  have hdiff_le : ∀ N : ℕ,
      ‖coreSum t τ * (∏ k ∈ Finset.range N, (1 - q ^ (k + 1))) -
       ∏ k ∈ Finset.range N, (1 - q ^ (t * (k + 1))) ^ t‖ ≤
      ∑' m : ℕ, maj (m + (N + 1)) := by
    intro N
    have hQ_eval := powerSeries_eval_prod_one_sub (Finset.range N) (fun k => k + 1) q
    have hR_eval : (∏ k ∈ Finset.range N, (1 - q ^ (t * (k + 1))) ^ t) =
        ∑' d : ℕ, (((R N).coeff d : ℚ) : ℂ) * q ^ d := by
      let P : Polynomial ℂ := ∏ k ∈ Finset.range N, (1 - (Polynomial.X : Polynomial ℂ) ^ (t * (k + 1))) ^ t
      have hcast : ∀ d : ℕ, (((R N).coeff d : ℚ) : ℂ) = P.coeff d := by
        intro d
        let φ : PowerSeries ℚ →+* PowerSeries ℂ := PowerSeries.map (Rat.castHom ℂ)
        have h1 : (((R N).coeff d : ℚ) : ℂ) = (φ (R N)).coeff d := by rw [PowerSeries.coeff_map]; rfl
        rw [h1, show φ (R N) = (P : PowerSeries ℂ) by
          change φ (R N) = (Polynomial.coeToPowerSeries.ringHom : Polynomial ℂ →+* PowerSeries ℂ) P
          dsimp only [R, P]; rw [map_prod, map_prod]
          apply Finset.prod_congr rfl; intro k _
          simp [φ, Polynomial.coeToPowerSeries.ringHom]]
        exact Polynomial.coeff_coe P d
      simp_rw [hcast]
      rw [tsum_eq_sum (s := Finset.range (P.natDegree + 1)) fun d hd => by
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simp only [Finset.mem_range, not_lt] at hd; omega), zero_mul],
        ← Polynomial.eval_eq_sum_range]
      simp [P, Polynomial.eval_prod]
    have hQ_norm : Summable (fun d : ℕ => ‖(((Q N).coeff d : ℚ) : ℂ) * q ^ d‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun d => ?_) hp_sum
      rw [norm_mul, norm_pow, Complex.norm_ratCast]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr0 _)
      exact_mod_cast (abs_coeff_prod_one_sub_le_geom (Finset.range N) d).trans
        (coeff_prod_geom_le_partGenFun (Finset.range N) d)
    have hc_norm : Summable (fun d : ℕ => ‖(((CoreGenFun.coreGenFun t).coeff d : ℚ) : ℂ) * q ^ d‖) :=
      hc_sum.congr fun d => by rw [norm_mul, norm_pow, Complex.norm_ratCast, abs_of_nonneg (hnn_c d)]
    have hcauchy := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hc_norm hQ_norm
    rw [coreSum_eq_tsum_nat ht2 hτ, hQ_eval, hcauchy, hR_eval]
    have hterm_eq : ∀ d : ℕ,
        ∑ x ∈ Finset.HasAntidiagonal.antidiagonal d,
          (((CoreGenFun.coreGenFun t).coeff x.1 : ℚ) : ℂ) * q ^ x.1 *
          ((((Q N).coeff x.2 : ℚ) : ℂ) * q ^ x.2) =
        (((CoreGenFun.coreGenFun t * Q N).coeff d : ℚ) : ℂ) * q ^ d := fun d => by
      rw [PowerSeries.coeff_mul, Rat.cast_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; rintro ⟨a, b⟩ hab
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
      rw [Rat.cast_mul, ← hab, pow_add]; ring
    simp_rw [hterm_eq]
    have hCQ_s : Summable (fun d : ℕ => (((CoreGenFun.coreGenFun t * Q N).coeff d : ℚ) : ℂ) * q ^ d) :=
      (summable_norm_sum_mul_antidiagonal_of_summable_norm hc_norm hQ_norm).of_norm_bounded fun d => by
        rw [← hterm_eq d]
    have hR_s : Summable (fun d : ℕ => (((R N).coeff d : ℚ) : ℂ) * q ^ d) := by
      refine Summable.of_norm_bounded (hpow_sum t) fun d => ?_
      rw [norm_mul, norm_pow, Complex.norm_ratCast]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr0 _)
      have hR_pow : R N = (∏ k ∈ Finset.range N, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (t * (k + 1)))) ^ t :=
        (Finset.prod_pow _ _ _)
      rw [hR_pow]
      have hbase : ∀ e, |(∏ k ∈ Finset.range N, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (t * (k + 1)))).coeff e| ≤
          CoreGenFun.partGenFun.coeff e := by
        intro e
        let S : Finset ℕ := (Finset.range N).image (fun k => t * (k + 1) - 1)
        have hS_eq : (∏ k ∈ Finset.range N, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (t * (k + 1)))) =
            ∏ j ∈ S, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (j + 1)) := by
          dsimp only [S]
          rw [Finset.prod_image (fun a _ b _ h => by
            have h1a : 1 ≤ t * (a + 1) := Nat.mul_pos (by omega) (Nat.succ_pos a)
            have h1b : 1 ≤ t * (b + 1) := Nat.mul_pos (by omega) (Nat.succ_pos b)
            have h1 : t * (a + 1) = t * (b + 1) := by omega
            have h2 : a + 1 = b + 1 := Nat.eq_of_mul_eq_mul_left (by omega) h1
            omega)]
          apply Finset.prod_congr rfl; intro k _
          exact congrArg (fun m => 1 - (PowerSeries.X : PowerSeries ℚ) ^ m)
            (Nat.sub_add_cancel (Nat.mul_pos (by omega) (Nat.succ_pos k))).symm
        rw [hS_eq]
        exact (abs_coeff_prod_one_sub_le_geom S e).trans (coeff_prod_geom_le_partGenFun S e)
      exact_mod_cast abs_coeff_pow_le hbase t d
    rw [← hCQ_s.tsum_sub hR_s]
    have hsplit := ((hCQ_s.sub hR_s).sum_add_tsum_nat_add (N + 1))
    rw [← hsplit]
    have hzero : ∑ d ∈ Finset.range (N + 1),
        ((((CoreGenFun.coreGenFun t * Q N).coeff d : ℚ) : ℂ) * q ^ d -
         (((R N).coeff d : ℚ) : ℂ) * q ^ d) = 0 := by
      apply Finset.sum_eq_zero; intro d hd
      have hdN : d ≤ N := by simp only [Finset.mem_range] at hd; omega
      rw [CoreGenFun.coreGenFun_mul_prod_coeff (by omega) hdN, sub_self]
    rw [hzero, zero_add]
    have hmaj_shift : Summable (fun m : ℕ => maj (m + (N + 1))) := (summable_nat_add_iff (N + 1)).mpr hmaj_sum
    have hterm_bd : ∀ m : ℕ,
        ‖(((CoreGenFun.coreGenFun t * Q N).coeff (m + (N + 1)) : ℚ) : ℂ) * q ^ (m + (N + 1)) -
         (((R N).coeff (m + (N + 1)) : ℚ) : ℂ) * q ^ (m + (N + 1))‖ ≤ maj (m + (N + 1)) := by
      intro m
      set d := m + (N + 1)
      have hCQ_bd : |(CoreGenFun.coreGenFun t * Q N).coeff d| ≤ (CoreGenFun.coreGenFun t * CoreGenFun.partGenFun).coeff d := by
        rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
        rw [abs_mul, abs_of_nonneg (by exact_mod_cast hnn_c x.1)]
        exact mul_le_mul_of_nonneg_left
          ((abs_coeff_prod_one_sub_le_geom (Finset.range N) x.2).trans
            (coeff_prod_geom_le_partGenFun (Finset.range N) x.2))
          (by exact_mod_cast hnn_c x.1)
      have hR_bd : |(R N).coeff d| ≤ (CoreGenFun.partGenFun ^ t).coeff d := by
        have hR_pow : R N = (∏ k ∈ Finset.range N, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (t * (k + 1)))) ^ t :=
          (Finset.prod_pow _ _ _)
        rw [hR_pow]
        have hbase : ∀ e, |(∏ k ∈ Finset.range N, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (t * (k + 1)))).coeff e| ≤
            CoreGenFun.partGenFun.coeff e := by
          intro e
          let S : Finset ℕ := (Finset.range N).image (fun k => t * (k + 1) - 1)
          have hS_eq : (∏ k ∈ Finset.range N, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (t * (k + 1)))) =
              ∏ j ∈ S, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (j + 1)) := by
            dsimp only [S]
            rw [Finset.prod_image (fun a _ b _ h => by
              have h1a : 1 ≤ t * (a + 1) := Nat.mul_pos (by omega) (Nat.succ_pos a)
              have h1b : 1 ≤ t * (b + 1) := Nat.mul_pos (by omega) (Nat.succ_pos b)
              have h1 : t * (a + 1) = t * (b + 1) := by omega
              have h2 : a + 1 = b + 1 := Nat.eq_of_mul_eq_mul_left (by omega) h1
              omega)]
            apply Finset.prod_congr rfl; intro k _
            exact congrArg (fun m => 1 - (PowerSeries.X : PowerSeries ℚ) ^ m)
              (Nat.sub_add_cancel (Nat.mul_pos (by omega) (Nat.succ_pos k))).symm
          rw [hS_eq]
          exact (abs_coeff_prod_one_sub_le_geom S e).trans (coeff_prod_geom_le_partGenFun S e)
        exact abs_coeff_pow_le hbase t d
      calc ‖(((CoreGenFun.coreGenFun t * Q N).coeff d : ℚ) : ℂ) * q ^ d -
            (((R N).coeff d : ℚ) : ℂ) * q ^ d‖
          ≤ ‖(((CoreGenFun.coreGenFun t * Q N).coeff d : ℚ) : ℂ) * q ^ d‖ +
            ‖(((R N).coeff d : ℚ) : ℂ) * q ^ d‖ := norm_sub_le _ _
        _ = (|(CoreGenFun.coreGenFun t * Q N).coeff d| : ℝ) * ‖q‖ ^ d +
            (|(R N).coeff d| : ℝ) * ‖q‖ ^ d := by
              simp [norm_pow, Complex.norm_ratCast]
        _ ≤ maj d := by
              dsimp only [maj]
              rw [add_mul]
              exact add_le_add
                (mul_le_mul_of_nonneg_right (by exact_mod_cast hCQ_bd) (pow_nonneg hr0 _))
                (mul_le_mul_of_nonneg_right (by exact_mod_cast hR_bd) (pow_nonneg hr0 _))
    exact (norm_tsum_le_tsum_norm (((summable_nat_add_iff (N + 1)).mpr (hCQ_s.sub hR_s)).norm)).trans
      (Summable.tsum_le_tsum hterm_bd (((summable_nat_add_iff (N + 1)).mpr (hCQ_s.sub hR_s)).norm) hmaj_shift)
  -- Limits as N → ∞
  have hQ_lim : Filter.Tendsto (fun N : ℕ => ∏ k ∈ Finset.range N, (1 - q ^ (k + 1)))
      Filter.atTop (nhds (∏' n : ℕ, (1 - q ^ (n + 1)))) := by
    have hm := multipliable_one_sub_q_mul (q := q) (c := 1) hq
    simpa using hm.hasProd.tendsto_prod_nat
  have hR_lim : Filter.Tendsto (fun N : ℕ => ∏ k ∈ Finset.range N, (1 - q ^ (t * (k + 1))) ^ t)
      Filter.atTop (nhds (∏' n : ℕ, (1 - q ^ (t * (n + 1))) ^ t)) := by
    have hqt : ‖q ^ t‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ hr0 hq (by omega)
    have hm1 := multipliable_one_sub_q_mul (q := q ^ t) (c := 1) hqt
    have hm : Multipliable (fun n : ℕ => (1 - q ^ (t * (n + 1))) ^ t) :=
      (hm1.pow t).congr fun n => by rw [mul_one, ← pow_mul]
    exact hm.hasProd.tendsto_prod_nat
  have hlhs_lim : Filter.Tendsto
      (fun N : ℕ => coreSum t τ * (∏ k ∈ Finset.range N, (1 - q ^ (k + 1))) -
        ∏ k ∈ Finset.range N, (1 - q ^ (t * (k + 1))) ^ t)
      Filter.atTop
      (nhds (coreSum t τ * (∏' n : ℕ, (1 - q ^ (n + 1))) -
        ∏' n : ℕ, (1 - q ^ (t * (n + 1))) ^ t)) :=
    (hQ_lim.const_mul _).sub hR_lim
  have htail_lim : Filter.Tendsto (fun N : ℕ => ∑' m : ℕ, maj (m + (N + 1))) Filter.atTop (nhds 0) := by
    have hpart : ∀ N : ℕ, ∑' m : ℕ, maj (m + (N + 1)) =
        (∑' d : ℕ, maj d) - ∑ d ∈ Finset.range (N + 1), maj d := fun N => by
      linarith [hmaj_sum.sum_add_tsum_nat_add (N + 1)]
    simp_rw [hpart]
    have hlim : Filter.Tendsto (fun N : ℕ => ∑ d ∈ Finset.range (N + 1), maj d) Filter.atTop (nhds (∑' d : ℕ, maj d)) :=
      hmaj_sum.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
    have hsub : Filter.Tendsto (fun N : ℕ => (∑' d : ℕ, maj d) - ∑ d ∈ Finset.range (N + 1), maj d)
        Filter.atTop (nhds ((∑' d : ℕ, maj d) - ∑' d : ℕ, maj d)) :=
      tendsto_const_nhds.sub hlim
    rwa [sub_self] at hsub
  have hnorm_lim : Filter.Tendsto
      (fun N : ℕ => ‖coreSum t τ * (∏ k ∈ Finset.range N, (1 - q ^ (k + 1))) -
        ∏ k ∈ Finset.range N, (1 - q ^ (t * (k + 1))) ^ t‖)
      Filter.atTop (nhds 0) :=
    squeeze_zero (fun _ => norm_nonneg _) hdiff_le htail_lim
  have heq0 : ‖coreSum t τ * (∏' n : ℕ, (1 - q ^ (n + 1))) -
      ∏' n : ℕ, (1 - q ^ (t * (n + 1))) ^ t‖ = 0 :=
    tendsto_nhds_unique hlhs_lim.norm hnorm_lim
  exact sub_eq_zero.mp (norm_eq_zero.mp heq0)

/-- Root-of-unity factorization: `∏_{k : Fin t} (1 - ω^k * x) = 1 - x^t` for `ω = e2pi (1 / t)`. -/
lemma prod_one_sub_roots {t : ℕ} (ht : 0 < t) (x : ℂ) :
    ∏ k : Fin t, (1 - (e2pi (1 / (t : ℂ))) ^ k.val * x) = 1 - x ^ t := by
  let ω : ℂ := e2pi (1 / (t : ℂ))
  have htne : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
  have hω_pow : ∀ k : ℕ, ω ^ k = e2pi ((k : ℂ) / (t : ℂ)) := fun k => by
    dsimp only [ω]; rw [← e2pi_nat_mul]; congr 1; ring
  have hω_t : ω ^ t = 1 := by rw [hω_pow, div_self htne]; simpa using e2pi_int 1
  have hω_inj : Function.Injective (fun k : Fin t => ω ^ k.val) := by
    intro a b heq
    dsimp only at heq; rw [hω_pow, hω_pow] at heq
    have hdiv : e2pi (((a.val : ℂ) - (b.val : ℂ)) / (t : ℂ)) = 1 := by
      rw [sub_div, e2pi_sub, heq, div_self (e2pi_ne_zero _)]
    obtain ⟨m, hm⟩ := (e2pi_eq_one_iff _).mp hdiv
    have hmul : (a.val : ℂ) - (b.val : ℂ) = (m : ℂ) * (t : ℂ) := by
      field_simp [htne] at hm; linear_combination hm
    have hint : (a.val : ℤ) - (b.val : ℤ) = m * (t : ℤ) := by exact_mod_cast hmul
    have hlt1 : (a.val : ℤ) - (b.val : ℤ) < (t : ℤ) := by omega
    have hgt1 : -(t : ℤ) < (a.val : ℤ) - (b.val : ℤ) := by omega
    have hm0 : m = 0 := by nlinarith
    rw [hm0, zero_mul] at hint; exact Fin.ext (by omega)
  have hpoly : (Polynomial.X : Polynomial ℂ) ^ t - 1 = ∏ k : Fin t, (Polynomial.X - Polynomial.C (ω ^ k.val)) := by
    let P : Polynomial ℂ := Polynomial.X ^ t - 1
    let Q : Polynomial ℂ := ∏ k : Fin t, (Polynomial.X - Polynomial.C (ω ^ k.val))
    have hP_monic : P.Monic := Polynomial.monic_X_pow_sub_C 1 ht.ne'
    have hQ_monic : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun k _ => Polynomial.monic_X_sub_C _
    have hP_ne : P ≠ 0 := hP_monic.ne_zero
    have hP_deg : P.natDegree = t := Polynomial.natDegree_X_pow_sub_C
    have hQ_deg : Q.natDegree = t := by
      rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ, Fintype.card_fin]
    have hdvd : Q ∣ P := by
      let s : Finset ℂ := Finset.univ.image (fun k : Fin t => ω ^ k.val)
      have hQ_eq : Q = s.prod fun a => Polynomial.X - Polynomial.C a := by
        dsimp only [Q, s]; rw [Finset.prod_image (fun a _ b _ h => hω_inj h)]
      rw [hQ_eq]
      apply (Multiset.prod_X_sub_C_dvd_iff_le_roots hP_ne s.val).mpr
      exact Multiset.le_iff_count.mpr fun a => by
        by_cases ha : a ∈ s
        · have hcnt1 : s.val.count a = 1 := by
            rw [Multiset.count_eq_one_of_mem s.nodup ha]
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha
          have hroot : P.IsRoot (ω ^ k.val) := by
            rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, ← pow_mul, mul_comm k.val t, pow_mul, hω_t, one_pow, sub_self]
          have hmem : ω ^ k.val ∈ P.roots := (Polynomial.mem_roots hP_ne).mpr hroot
          rw [hcnt1]; exact Multiset.count_pos.mpr hmem
        · rw [Multiset.count_eq_zero.mpr ha]; exact Nat.zero_le _
    obtain ⟨R, hR⟩ := hdvd
    have hR_deg : R.natDegree = 0 := by
      have hR_ne : R ≠ 0 := fun h => hP_ne (by rw [hR, h, mul_zero])
      have := Polynomial.natDegree_mul hQ_monic.ne_zero hR_ne
      rw [← hR, hP_deg, hQ_deg] at this; omega
    have hR_one : R = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hR_deg]
      have hlc := congrArg Polynomial.leadingCoeff hR
      rw [hP_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hQ_monic.leadingCoeff, one_mul,
          Polynomial.eq_C_of_natDegree_eq_zero hR_deg, Polynomial.leadingCoeff_C] at hlc
      rw [← hlc, map_one]
    change P = Q; rw [hR, hR_one, mul_one]
  by_cases hx : x = 0
  · subst hx; simp [zero_pow ht.ne']
  · have hev := congrArg (Polynomial.eval x⁻¹) hpoly
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_prod, Polynomial.eval_C] at hev
    have hmul := congrArg (fun z : ℂ => x ^ t * z) hev
    have hprod_mul : x ^ t * ∏ k : Fin t, (x⁻¹ - ω ^ k.val) = ∏ k : Fin t, (1 - ω ^ k.val * x) := by
      rw [show x ^ t = ∏ _k : Fin t, x by simp, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro k _; field_simp [hx]
    have hlhs : x ^ t * (x⁻¹ ^ t - 1) = 1 - x ^ t := by
      rw [mul_sub, mul_one, ← mul_pow, mul_inv_cancel₀ hx, one_pow]
    rw [hlhs, hprod_mul] at hmul
    exact hmul.symm

/-- Evaluation of the constant `C(q) = A / B = ∏' n, (1 - q^(n+1))^(t - 1)` at `u* j = j / t`. -/
theorem macdonald_C_eval {t : ℕ} (ht2 : 2 ≤ t) {τ : ℂ} (hτ : 0 < τ.im) :
    let uStar : Fin t → ℂ := fun j => (j.val : ℂ) / (t : ℂ)
    B_func τ uStar ≠ 0 ∧
      A_func (by omega) τ uStar / B_func τ uStar = ∏' n : ℕ, (1 - (e2pi τ) ^ (n + 1)) ^ (t - 1) := by
  intro uStar
  let q : ℂ := e2pi τ
  let ω : ℂ := e2pi (1 / (t : ℂ))
  have ht : 0 < t := by omega
  have htne : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
  have hq : ‖q‖ < 1 := norm_e2pi_lt_one hτ
  have hω_pow : ∀ k : ℕ, ω ^ k = e2pi ((k : ℂ) / (t : ℂ)) := fun k => by
    dsimp only [ω]; rw [← e2pi_nat_mul]; congr 1; ring
  have hω_t : ω ^ t = 1 := by rw [hω_pow, div_self htne]; simpa using e2pi_int 1
  have hω_ne : ∀ a b : Fin t, a.val < b.val → ω ^ b.val - ω ^ a.val ≠ 0 := by
    intro a b hab h0
    have heq := sub_eq_zero.mp h0
    rw [hω_pow, hω_pow] at heq
    have hdiv : e2pi (((b.val : ℂ) - (a.val : ℂ)) / (t : ℂ)) = 1 := by
      rw [sub_div, e2pi_sub, heq, div_self (e2pi_ne_zero _)]
    obtain ⟨m, hm⟩ := (e2pi_eq_one_iff _).mp hdiv
    have hint : (b.val : ℤ) - (a.val : ℤ) = m * (t : ℤ) := by
      have : (b.val : ℂ) - (a.val : ℂ) = (m : ℂ) * (t : ℂ) := by field_simp [htne] at hm; linear_combination hm
      exact_mod_cast this
    have h1 : 0 < (b.val : ℤ) - (a.val : ℤ) := by omega
    have h2 : (b.val : ℤ) - (a.val : ℤ) < (t : ℤ) := by omega
    have hpos : 0 < m * (t : ℤ) := by linarith
    have hm1 : 1 ≤ m := by nlinarith
    nlinarith
  let Δ : ℂ := ∏ p ∈ pairsLt t, (ω ^ p.2.val - ω ^ p.1.val)
  have hΔ_ne : Δ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => hω_ne p.1 p.2 (mem_pairsLt.mp hp)
  have hA_eq : A_func (by omega) τ uStar = coreSum t τ * Δ := by
    dsimp only [A_func, coreSum]
    have hsum_A := summable_A_summand ht2 hτ uStar
    rw [hsum_A.tsum_prod' (fun _ => (hasSum_fintype _).summable)]
    rw [← tsum_mul_right]
    apply tsum_congr; intro c
    rw [tsum_fintype]
    have hdet : ∑ σ : Equiv.Perm (Fin t), A_summand (by omega) τ uStar (c, σ) =
        e2pi ((coreQuadWt c.1 : ℂ) * τ) *
        ∑ σ : Equiv.Perm (Fin t), ((Equiv.Perm.sign σ : ℤˣ) : ℂ) * ∏ l : Fin t, (ω ^ l.val) ^ (σ l).val := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro σ _
      dsimp only [A_summand]
      rw [mul_assoc]; congr 2
      apply Finset.prod_congr rfl; intro l _
      dsimp only [uStar]
      rw [show (((t : ℤ) * c.1 l + (l.val : ℤ) : ℤ) : ℂ) * (((σ l).val : ℂ) / (t : ℂ)) =
          ((c.1 l * ((σ l).val : ℤ) : ℤ) : ℂ) + ((l.val * (σ l).val : ℕ) : ℂ) / (t : ℂ) by
        push_cast; field_simp [htne]]
      rw [e2pi_add, e2pi_int, one_mul, ← hω_pow, pow_mul]
    rw [hdet]
    congr 1
    have hvd := Matrix.det_vandermonde (fun l : Fin t => ω ^ l.val)
    rw [Matrix.det_apply] at hvd
    have hLHS : ∑ σ : Equiv.Perm (Fin t), ((Equiv.Perm.sign σ : ℤˣ) : ℂ) * ∏ l : Fin t, (ω ^ l.val) ^ (σ l).val =
        Matrix.det (Matrix.vandermonde (fun l : Fin t => ω ^ l.val)) := by
      rw [← Matrix.det_transpose (Matrix.vandermonde (fun l : Fin t => ω ^ l.val)), Matrix.det_apply]
      apply Finset.sum_congr rfl; intro σ _
      simp only [Units.smul_def, zsmul_eq_mul, Matrix.transpose_apply, Matrix.vandermonde_apply]
    rw [hLHS, Matrix.det_vandermonde]
    dsimp only [Δ, pairsLt]
    rw [Finset.prod_filter, Finset.prod_product]
    apply Finset.prod_congr rfl; intro r _
    rw [← Finset.prod_filter]; congr 1; ext s_; simp only [Finset.mem_Ioi, Finset.mem_filter, Finset.mem_univ, true_and]; rfl
  have hB_fac : B_func τ uStar = Δ * ∏' n : ℕ, ((1 - q ^ (t * (n + 1))) / (1 - q ^ (n + 1))) ^ t := by
    have hfac_pair : ∀ p ∈ pairsLt t,
        B_pair τ uStar p.1 p.2 =
          (ω ^ p.2.val - ω ^ p.1.val) *
          (∏' n : ℕ, (1 - q ^ (n + 1) * ω ^ (p.1.val + t - p.2.val))) *
          (∏' n : ℕ, (1 - q ^ (n + 1) * ω ^ (p.2.val - p.1.val))) := by
      intro p hp
      have hlt := mem_pairsLt.mp hp
      dsimp only [B_pair, uStar]
      rw [P_theta_eq_mul hq]
      have h1 : e2pi ((p.2.val : ℂ) / (t : ℂ)) = ω ^ p.2.val := (hω_pow _).symm
      have h2 : e2pi ((p.1.val : ℂ) / (t : ℂ) - (p.2.val : ℂ) / (t : ℂ)) = ω ^ (p.1.val + t - p.2.val) := by
        rw [hω_pow]
        have heq : (p.1.val : ℂ) / (t : ℂ) - (p.2.val : ℂ) / (t : ℂ) =
            ((p.1.val + t - p.2.val : ℕ) : ℂ) / (t : ℂ) + ((-1 : ℤ) : ℂ) := by
          rw [Nat.cast_sub (by omega)]; push_cast; field_simp [htne]; ring
        rw [heq, e2pi_add, e2pi_int, mul_one]
      have h3 : (ω ^ (p.1.val + t - p.2.val))⁻¹ = ω ^ (p.2.val - p.1.val) := by
        rw [← h2, ← e2pi_neg, show -((p.1.val : ℂ) / (t : ℂ) - (p.2.val : ℂ) / (t : ℂ)) =
            ((p.2.val - p.1.val : ℕ) : ℂ) / (t : ℂ) by rw [Nat.cast_sub hlt.le]; ring, ← hω_pow]
      have hlead : ω ^ p.2.val * (1 - ω ^ (p.1.val + t - p.2.val)) = ω ^ p.2.val - ω ^ p.1.val := by
        rw [mul_sub, mul_one, ← pow_add, show p.2.val + (p.1.val + t - p.2.val) = p.1.val + t by omega,
            pow_add, hω_t, mul_one]
      rw [h1, h2, h3]; linear_combination (norm := ring) hlead *
        (∏' n : ℕ, (1 - q ^ (n + 1) * ω ^ (p.1.val + t - p.2.val))) *
        (∏' n : ℕ, (1 - q ^ (n + 1) * ω ^ (p.2.val - p.1.val)))
    dsimp only [B_func]
    rw [Finset.prod_congr rfl hfac_pair]
    simp_rw [mul_assoc, Finset.prod_mul_distrib]
    congr 1
    -- Combine the two products of tprods into a single tprod over n
    have hm_pair : ∀ m : ℕ, Multipliable (fun n : ℕ => 1 - q ^ (n + 1) * ω ^ m) :=
      fun m => multipliable_one_sub_q_mul hq
    have hmult_finset : ∀ (s : Finset (Fin t × Fin t)) (F : (Fin t × Fin t) → ℕ → ℂ),
        (∀ i ∈ s, Multipliable (F i)) → Multipliable (fun n : ℕ => ∏ i ∈ s, F i n) := by
      intro s F
      induction s using Finset.induction_on with
      | empty => intro _; simp [multipliable_one]
      | @insert a s ha ih =>
        intro hF
        have h1 := hF a (Finset.mem_insert_self a s)
        have h2 := ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))
        exact (h1.mul h2).congr fun n => (Finset.prod_insert (f := fun i => F i n) ha).symm
    have htprod_finset : ∀ (s : Finset (Fin t × Fin t)) (F : (Fin t × Fin t) → ℕ → ℂ),
        (∀ i ∈ s, Multipliable (F i)) →
        (∏ i ∈ s, ∏' n : ℕ, F i n) = ∏' n : ℕ, ∏ i ∈ s, F i n := by
      intro s F
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert a s ha ih =>
        intro hF
        rw [Finset.prod_insert ha, ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))]
        have h1 := hF a (Finset.mem_insert_self a s)
        have h2 := hmult_finset s F (fun i hi => hF i (Finset.mem_insert_of_mem hi))
        rw [← h1.tprod_mul h2]
        exact tprod_congr fun n => (Finset.prod_insert (f := fun i => F i n) ha).symm
    rw [← Finset.prod_mul_distrib]
    have hprod_t : ∀ p ∈ pairsLt t,
        (∏' n : ℕ, (1 - q ^ (n + 1) * ω ^ (p.1.val + t - p.2.val))) *
        (∏' n : ℕ, (1 - q ^ (n + 1) * ω ^ (p.2.val - p.1.val))) =
        ∏' n : ℕ, ((1 - q ^ (n + 1) * ω ^ (p.1.val + t - p.2.val)) *
          (1 - q ^ (n + 1) * ω ^ (p.2.val - p.1.val))) :=
      fun p _ => ((hm_pair _).tprod_mul (hm_pair _)).symm
    rw [Finset.prod_congr rfl hprod_t]
    rw [htprod_finset (pairsLt t)
      (fun p n => (1 - q ^ (n + 1) * ω ^ (p.1.val + t - p.2.val)) *
        (1 - q ^ (n + 1) * ω ^ (p.2.val - p.1.val)))
      (fun p _ => (hm_pair _).mul (hm_pair _))]
    apply tprod_congr; intro n
    have h1_ne : 1 - q ^ (n + 1) ≠ 0 := by
      intro h0
      have : ‖q ^ (n + 1)‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
      rw [norm_pow] at this
      exact (pow_lt_one₀ (norm_nonneg q) hq (by omega)).ne this
    -- Rewrite ∏_{l<k} (1 - x ω^{l-k})(1 - x ω^{k-l}) = ∏_{r≠s} (1 - x ω^{r-s})
    let x := q ^ (n + 1)
    have hpair_prod : ∏ p ∈ pairsLt t,
        ((1 - x * ω ^ (p.1.val + t - p.2.val)) * (1 - x * ω ^ (p.2.val - p.1.val))) =
        ∏ r : Fin t, ∏ s ∈ Finset.univ.erase r, (1 - x * ω ^ ((s.val + t - r.val) % t)) := by
      have hω_mod : ∀ m : ℕ, ω ^ (m % t) = ω ^ m := fun m => by
        conv_rhs => rw [← Nat.div_add_mod m t, pow_add, pow_mul, hω_t, one_pow, one_mul]
      have hright : ∏ r : Fin t, ∏ s ∈ Finset.univ.erase r, (1 - x * ω ^ ((s.val + t - r.val) % t)) =
          ∏ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin t × Fin t => p.1 ≠ p.2),
            (1 - x * ω ^ ((p.2.val + t - p.1.val) % t)) := by
        rw [Finset.prod_filter, Finset.prod_product]
        apply Finset.prod_congr rfl; intro r _
        rw [← Finset.prod_filter]; congr 1; ext s; simp [eq_comm]
      rw [hright]
      have hsplit : (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin t × Fin t => p.1 ≠ p.2) =
          pairsLt t ∪ (pairsLt t).image Prod.swap := by
        ext ⟨r, s⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
          Finset.mem_union, Finset.mem_image, mem_pairsLt, Prod.exists, Prod.swap_prod_mk]
        constructor
        · intro hne
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
          · exact Or.inl h
          · exact Or.inr ⟨s, r, h, rfl⟩
        · rintro (h | ⟨a, b, h, heq⟩)
          · exact Fin.ne_of_lt h
          · cases heq; exact (Fin.ne_of_lt h).symm
      have hdisj : Disjoint (pairsLt t) ((pairsLt t).image Prod.swap) := by
        rw [Finset.disjoint_left]
        intro ⟨r, s⟩ h1 h2
        simp only [Finset.mem_image, mem_pairsLt, Prod.exists, Prod.swap_prod_mk] at h1 h2
        obtain ⟨a, b, hab, heq⟩ := h2; cases heq; omega
      rw [hsplit, Finset.prod_union hdisj,
          Finset.prod_image (fun _ _ _ _ h => Prod.swap_injective h), ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; rintro ⟨r, s⟩ hp
      have hlt := mem_pairsLt.mp hp
      simp only [Prod.swap_prod_mk, hω_mod]
      have hlt_rs : r.val < s.val := hlt
      have hm1 : ω ^ (s.val + t - r.val) = ω ^ (s.val - r.val) := by
        rw [show s.val + t - r.val = (s.val - r.val) + t by omega, pow_add, hω_t, mul_one]
      rw [hm1]; ring
    rw [hpair_prod]
    have hinner : ∀ r : Fin t,
        ∏ s ∈ Finset.univ.erase r, (1 - x * ω ^ ((s.val + t - r.val) % t)) =
        (1 - x ^ t) / (1 - x) := by
      intro r
      have hmod_sub : ∀ a b : ℕ, a < t → b < t → (a + t - b) % t = if b ≤ a then a - b else a + t - b := by
        intro a b ha hb
        split_ifs with h
        · rw [show a + t - b = (a - b) + t by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · exact Nat.mod_eq_of_lt (by omega)
      have hmod_add : ∀ a b : ℕ, a < t → b < t → (a + b) % t = if a + b < t then a + b else a + b - t := by
        intro a b ha hb
        split_ifs with h
        · exact Nat.mod_eq_of_lt h
        · conv_lhs => rw [show a + b = (a + b - t) + t by omega, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by omega)
      have hbij : ∏ s ∈ Finset.univ.erase r, (1 - x * ω ^ ((s.val + t - r.val) % t)) =
          ∏ k ∈ Finset.univ.erase (⟨0, ht⟩ : Fin t), (1 - ω ^ k.val * x) := by
        refine Finset.prod_bij (fun s _ => ⟨(s.val + t - r.val) % t, Nat.mod_lt _ ht⟩) ?_ ?_ ?_ ?_
        · intro s hs
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hs ⊢
          intro h0; have hv := congrArg Fin.val h0; dsimp only at hv
          rw [hmod_sub s.val r.val s.isLt r.isLt] at hv
          apply hs; apply Fin.ext; split_ifs at hv <;> omega
        · intro s₁ _ s₂ _ heq
          have hv := congrArg Fin.val heq; dsimp only at hv
          rw [hmod_sub s₁.val r.val s₁.isLt r.isLt, hmod_sub s₂.val r.val s₂.isLt r.isLt] at hv
          apply Fin.ext; split_ifs at hv <;> omega
        · intro k hk
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
          refine ⟨⟨(r.val + k.val) % t, Nat.mod_lt _ ht⟩, ?_, ?_⟩
          · simp only [Finset.mem_erase, Finset.mem_univ, and_true]
            intro h0; have hv := congrArg Fin.val h0; dsimp only at hv
            have hklt := k.isLt; have hrlt := r.isLt
            rw [hmod_add r.val k.val hrlt hklt] at hv
            apply hk; apply Fin.ext; split_ifs at hv <;> dsimp only <;> omega
          · apply Fin.ext; dsimp only
            rw [hmod_add r.val k.val r.isLt k.isLt, hmod_sub _ r.val (by split_ifs <;> omega) r.isLt]
            split_ifs <;> omega
        · intro s _; ring
      rw [hbij]
      have htot := prod_one_sub_roots ht x
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, ht⟩ : Fin t))] at htot
      simp only [pow_zero, one_mul] at htot
      rw [eq_div_iff h1_ne, mul_comm]; exact htot
    rw [Finset.prod_congr rfl (fun r _ => hinner r), Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1; dsimp only [x]; rw [← pow_mul, mul_comm (n + 1) t]
  have hm_one : Multipliable (fun n : ℕ => 1 - q ^ (n + 1)) := by
    simpa using multipliable_one_sub_q_mul (q := q) (c := 1) hq
  have hm_t : Multipliable (fun n : ℕ => (1 - q ^ (t * (n + 1))) ^ t) := by
    have hqt : ‖q ^ t‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    exact ((multipliable_one_sub_q_mul (q := q ^ t) (c := 1) hqt).pow t).congr fun n => by
      rw [mul_one, ← pow_mul]
  have hm_ratio : Multipliable (fun n : ℕ => ((1 - q ^ (t * (n + 1))) / (1 - q ^ (n + 1))) ^ t) := by
    have hne : ∀ n : ℕ, 1 - q ^ (n + 1) ≠ 0 := fun n h0 => by
      have : ‖q ^ (n + 1)‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
      rw [norm_pow] at this
      exact (pow_lt_one₀ (norm_nonneg q) hq (by omega)).ne this
    have hinv : Multipliable (fun n : ℕ => (1 - q ^ (n + 1))⁻¹) := by
      have hs : Summable (fun n : ℕ => q ^ (n + 1) / (1 - q ^ (n + 1))) := by
        have hg := ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg q) hq)).mul_right (1 - ‖q‖)⁻¹
        exact Summable.of_norm_bounded hg fun n => by
          rw [norm_div, norm_pow]
          have hlow : 1 - ‖q‖ ≤ ‖1 - q ^ (n + 1)‖ := by
            have := norm_sub_norm_le (1 : ℂ) (q ^ (n + 1))
            rw [norm_one, norm_pow] at this
            have hpow : ‖q‖ ^ (n + 1) ≤ ‖q‖ := (pow_le_pow_of_le_one (norm_nonneg q) hq.le (Nat.succ_pos n)).trans_eq (pow_one ‖q‖)
            linarith
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left (inv_anti₀ (sub_pos.mpr hq) hlow) (pow_nonneg (norm_nonneg q) _)
      exact (Complex.multipliable_one_add_of_summable hs).congr fun n => by
        have := hne n; field_simp [this]; ring
    exact (hm_t.mul (hinv.pow t)).congr fun n => by rw [div_eq_mul_inv, mul_pow]
  have hfac_tprod : (∏' n : ℕ, ((1 - q ^ (t * (n + 1))) / (1 - q ^ (n + 1))) ^ t) *
      (∏' n : ℕ, (1 - q ^ (n + 1)) ^ t) =
      ∏' n : ℕ, (1 - q ^ (t * (n + 1))) ^ t := by
    rw [← hm_ratio.tprod_mul (hm_one.pow t)]
    apply tprod_congr; intro n
    have hne : 1 - q ^ (n + 1) ≠ 0 := fun h0 => by
      have : ‖q ^ (n + 1)‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
      rw [norm_pow] at this
      exact (pow_lt_one₀ (norm_nonneg q) hq (by omega)).ne this
    rw [← mul_pow, div_mul_cancel₀ _ hne]
  have h1_tprod_ne : (∏' n : ℕ, (1 - q ^ (n + 1))) ≠ 0 := by
    rw [show (fun n : ℕ => 1 - q ^ (n + 1)) = fun n => 1 - q ^ (n + 1) * 1 by ext n; simp]
    rw [Ne, tprod_one_sub_eq_zero_iff hq]
    rintro ⟨n, hn⟩
    rw [mul_one] at hn
    have : ‖q ^ (n + 1)‖ = 1 := by rw [(sub_eq_zero.mp hn).symm, norm_one]
    rw [norm_pow] at this
    exact (pow_lt_one₀ (norm_nonneg q) hq (by omega)).ne this
  have hratio_ne : (∏' n : ℕ, ((1 - q ^ (t * (n + 1))) / (1 - q ^ (n + 1))) ^ t) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hfac_tprod
    have ht_ne : (∏' n : ℕ, (1 - q ^ (t * (n + 1))) ^ t) ≠ 0 := by
      have hqt : ‖q ^ t‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
      have hm1 := multipliable_one_sub_q_mul (q := q ^ t) (c := 1) hqt
      rw [show (∏' n : ℕ, (1 - q ^ (t * (n + 1))) ^ t) = (∏' n : ℕ, (1 - (q ^ t) ^ (n + 1) * 1)) ^ t by
        rw [← hm1.tprod_pow]; apply tprod_congr; intro n; rw [mul_one, ← pow_mul]]
      apply pow_ne_zero
      rw [Ne, tprod_one_sub_eq_zero_iff hqt]
      rintro ⟨n, hn⟩
      rw [mul_one] at hn
      have : ‖(q ^ t) ^ (n + 1)‖ = 1 := by rw [(sub_eq_zero.mp hn).symm, norm_one]
      rw [norm_pow] at this
      exact (pow_lt_one₀ (norm_nonneg _) hqt (by omega)).ne this
    exact ht_ne hfac_tprod.symm
  have hB_ne : B_func τ uStar ≠ 0 := by rw [hB_fac]; exact mul_ne_zero hΔ_ne hratio_ne
  refine ⟨hB_ne, ?_⟩
  rw [hA_eq, hB_fac, mul_comm Δ, mul_div_mul_right _ _ hΔ_ne]
  have hcore := coreSum_mul_tprod_eq ht2 hτ
  have hsplit_pow : (∏' n : ℕ, (1 - q ^ (n + 1)) ^ t) =
      (∏' n : ℕ, (1 - q ^ (n + 1))) * (∏' n : ℕ, (1 - q ^ (n + 1)) ^ (t - 1)) := by
    rw [← hm_one.tprod_mul (hm_one.pow (t - 1))]
    apply tprod_congr; intro n
    conv_lhs => rw [show t = 1 + (t - 1) by omega, pow_add, pow_one]
  rw [div_eq_iff hratio_ne]
  apply mul_right_cancel₀ h1_tprod_ne
  calc coreSum t τ * (∏' n : ℕ, (1 - q ^ (n + 1)))
      = ∏' n : ℕ, (1 - q ^ (t * (n + 1))) ^ t := hcore
    _ = (∏' n : ℕ, ((1 - q ^ (t * (n + 1))) / (1 - q ^ (n + 1))) ^ t) * (∏' n : ℕ, (1 - q ^ (n + 1)) ^ t) :=
        hfac_tprod.symm
    _ = (∏' n : ℕ, (1 - q ^ (n + 1)) ^ (t - 1)) *
        (∏' n : ℕ, ((1 - q ^ (t * (n + 1))) / (1 - q ^ (n + 1))) ^ t) *
        (∏' n : ℕ, (1 - q ^ (n + 1))) := by rw [hsplit_pow]; ring

/-- Principal specialization (`u_s j = j * s`, `s → 0⁺`):
`∑'_c q^{wt(c)} * coreVandermonde c = (∏' n, (1 - q^(n+1)))^(t^2 - 1)`. -/
theorem macdonald_principal_spec {t : ℕ} (ht2 : 2 ≤ t) {τ : ℂ} (hτ : 0 < τ.im) :
    ∑' c : BalVec t, e2pi ((coreQuadWt c.1 : ℂ) * τ) * (coreVandermonde c.1 : ℂ) =
      (∏' n : ℕ, (1 - (e2pi τ) ^ (n + 1))) ^ (t ^ 2 - 1) := by
  let q : ℂ := e2pi τ
  have hq : ‖q‖ < 1 := norm_e2pi_lt_one hτ
  have ht : 0 < t := by omega
  let uOf : ℝ → Fin t → ℂ := fun s j => (j.val : ℂ) * (s : ℂ)
  let Δ : ℝ → ℂ := fun s => ∏ p ∈ pairsLt t, (e2pi ((p.2.val : ℂ) * (s : ℂ)) - e2pi ((p.1.val : ℂ) * (s : ℂ)))
  let Θ : ℝ → ℂ := fun s =>
    ∏ p ∈ pairsLt t,
      ((∏' n : ℕ, (1 - q ^ (n + 1) * e2pi (((p.1.val : ℂ) - (p.2.val : ℂ)) * (s : ℂ)))) *
       (∏' n : ℕ, (1 - q ^ (n + 1) * e2pi (((p.2.val : ℂ) - (p.1.val : ℂ)) * (s : ℂ)))))
  have hB_eq : ∀ s : ℝ, B_func τ (uOf s) = Δ s * Θ s := by
    intro s; dsimp only [B_func, Δ, Θ]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl; rintro ⟨r, k⟩ _
    dsimp only [B_pair, uOf]
    rw [P_theta_eq_mul hq]
    have hlead : e2pi ((k.val : ℂ) * (s : ℂ)) * (1 - e2pi ((r.val : ℂ) * (s : ℂ) - (k.val : ℂ) * (s : ℂ))) =
        e2pi ((k.val : ℂ) * (s : ℂ)) - e2pi ((r.val : ℂ) * (s : ℂ)) := by
      rw [mul_sub, mul_one, ← e2pi_add]; congr 2; ring
    have hinv : (e2pi ((r.val : ℂ) * (s : ℂ) - (k.val : ℂ) * (s : ℂ)))⁻¹ =
        e2pi (((k.val : ℂ) - (r.val : ℂ)) * (s : ℂ)) := by
      rw [← e2pi_neg]; congr 1; ring
    rw [hinv, show (r.val : ℂ) * (s : ℂ) - (k.val : ℂ) * (s : ℂ) = ((r.val : ℂ) - (k.val : ℂ)) * (s : ℂ) by ring]
    rw [show e2pi ((k.val : ℂ) * (s : ℂ)) *
        ((1 - e2pi (((r.val : ℂ) - (k.val : ℂ)) * (s : ℂ))) *
         (∏' n : ℕ, (1 - q ^ (n + 1) * e2pi (((r.val : ℂ) - (k.val : ℂ)) * (s : ℂ)))) *
         (∏' n : ℕ, (1 - q ^ (n + 1) * e2pi (((k.val : ℂ) - (r.val : ℂ)) * (s : ℂ))))) =
        (e2pi ((k.val : ℂ) * (s : ℂ)) * (1 - e2pi (((r.val : ℂ) - (k.val : ℂ)) * (s : ℂ)))) *
        ((∏' n : ℕ, (1 - q ^ (n + 1) * e2pi (((r.val : ℂ) - (k.val : ℂ)) * (s : ℂ)))) *
         (∏' n : ℕ, (1 - q ^ (n + 1) * e2pi (((k.val : ℂ) - (r.val : ℂ)) * (s : ℂ))))) by ring]
    rw [show ((r.val : ℂ) - (k.val : ℂ)) * (s : ℂ) = (r.val : ℂ) * (s : ℂ) - (k.val : ℂ) * (s : ℂ) by ring, hlead]
  have hΔ_ne : ∀ s ∈ Set.Ioc (0 : ℝ) (1 / (2 * (t : ℝ))), Δ s ≠ 0 := by
    intro s ⟨hs0, hs1⟩
    apply Finset.prod_ne_zero_iff.mpr; rintro ⟨r, k⟩ hp h0
    have hlt := mem_pairsLt.mp hp
    have heq : e2pi (((k.val : ℂ) - (r.val : ℂ)) * (s : ℂ)) = 1 := by
      have h1 : e2pi ((k.val : ℂ) * (s : ℂ)) = e2pi ((r.val : ℂ) * (s : ℂ)) := sub_eq_zero.mp h0
      rw [sub_mul, e2pi_sub, h1, div_self (e2pi_ne_zero _)]
    obtain ⟨m, hm⟩ := (e2pi_eq_one_iff _).mp heq
    have hre := congrArg Complex.re hm
    simp only [Complex.mul_re, Complex.sub_re, Complex.natCast_re, Complex.ofReal_re,
      Complex.sub_im, Complex.natCast_im, Complex.ofReal_im, mul_zero, sub_zero, Complex.intCast_re] at hre
    have hpos : 0 < ((k.val : ℝ) - (r.val : ℝ)) * s :=
      mul_pos (sub_pos.mpr (by exact_mod_cast hlt)) hs0
    have hlt1 : ((k.val : ℝ) - (r.val : ℝ)) * s < 1 := by
      have hk : (k.val : ℝ) - (r.val : ℝ) < (t : ℝ) := by
        have : (k.val : ℝ) < (t : ℝ) := by exact_mod_cast k.isLt
        have : 0 ≤ (r.val : ℝ) := Nat.cast_nonneg _
        linarith
      calc ((k.val : ℝ) - (r.val : ℝ)) * s
          ≤ ((k.val : ℝ) - (r.val : ℝ)) * (1 / (2 * (t : ℝ))) := mul_le_mul_of_nonneg_left hs1 (sub_nonneg.mpr (by exact_mod_cast hlt.le))
        _ < (t : ℝ) * (1 / (2 * (t : ℝ))) := mul_lt_mul_of_pos_right hk (by positivity)
        _ = 1 / 2 := by field_simp [show (t : ℝ) ≠ 0 by positivity]
        _ < 1 := by norm_num
    have : (0 : ℝ) < (m : ℝ) := by linarith
    have : (m : ℝ) < 1 := by linarith
    have : 0 < m := by exact_mod_cast ‹(0 : ℝ) < (m : ℝ)›
    have : m < 1 := by exact_mod_cast ‹(m : ℝ) < 1›
    omega
  have hΘ_ne : ∀ s : ℝ, Θ s ≠ 0 := fun s =>
    Finset.prod_ne_zero_iff.mpr fun p _ => mul_ne_zero
      (by rw [Ne, tprod_one_sub_eq_zero_iff hq]; rintro ⟨n, hn⟩
          have h1 : q ^ (n + 1) * e2pi (((p.1.val : ℂ) - (p.2.val : ℂ)) * (s : ℂ)) = 1 := (sub_eq_zero.mp hn).symm
          have h2 : ‖q ^ (n + 1) * e2pi (((p.1.val : ℂ) - (p.2.val : ℂ)) * (s : ℂ))‖ = 1 := by rw [h1, norm_one]
          have h3 : ‖e2pi (((p.1.val : ℂ) - (p.2.val : ℂ)) * (s : ℂ))‖ = 1 := by
            rw [show ((p.1.val : ℂ) - (p.2.val : ℂ)) * (s : ℂ) = ((((p.1.val : ℝ) - (p.2.val : ℝ)) * s : ℝ) : ℂ) by push_cast; rfl,
                norm_e2pi, Complex.ofReal_im, mul_zero, Real.exp_zero]
          rw [norm_mul, norm_pow, h3, mul_one] at h2
          exact (pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero n)).ne h2)
      (by rw [Ne, tprod_one_sub_eq_zero_iff hq]; rintro ⟨n, hn⟩
          have h1 : q ^ (n + 1) * e2pi (((p.2.val : ℂ) - (p.1.val : ℂ)) * (s : ℂ)) = 1 := (sub_eq_zero.mp hn).symm
          have h2 : ‖q ^ (n + 1) * e2pi (((p.2.val : ℂ) - (p.1.val : ℂ)) * (s : ℂ))‖ = 1 := by rw [h1, norm_one]
          have h3 : ‖e2pi (((p.2.val : ℂ) - (p.1.val : ℂ)) * (s : ℂ))‖ = 1 := by
            rw [show ((p.2.val : ℂ) - (p.1.val : ℂ)) * (s : ℂ) = ((((p.2.val : ℝ) - (p.1.val : ℝ)) * s : ℝ) : ℂ) by push_cast; rfl,
                norm_e2pi, Complex.ofReal_im, mul_zero, Real.exp_zero]
          rw [norm_mul, norm_pow, h3, mul_one] at h2
          exact (pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero n)).ne h2)
  obtain ⟨hBstar_ne, hCstar⟩ := macdonald_C_eval ht2 hτ
  have hid : ∀ s ∈ Set.Ioc (0 : ℝ) (1 / (2 * (t : ℝ))),
      A_func (by omega) τ (uOf s) / Δ s = Θ s * ∏' n : ℕ, (1 - q ^ (n + 1)) ^ (t - 1) := by
    intro s hs
    have hBs : B_func τ (uOf s) ≠ 0 := by rw [hB_eq s]; exact mul_ne_zero (hΔ_ne s hs) (hΘ_ne s)
    have hrat := (macdonald_ratio_const ht2 hτ hBs hBstar_ne).trans hCstar
    rw [hB_eq s, div_mul_eq_div_div, div_eq_iff (hΘ_ne s)] at hrat
    rw [hrat, mul_comm]
  -- Rewrite A_func τ (uOf s) / Δ s as ∑'_c q^{wt(c)} * prod_ratio c s
  let pairRatio : BalVec t → Fin t × Fin t → ℝ → ℂ := fun c p s =>
    (e2pi (((t : ℤ) * c.1 p.2 + (p.2.val : ℤ) : ℤ) * (s : ℂ)) -
     e2pi (((t : ℤ) * c.1 p.1 + (p.1.val : ℤ) : ℤ) * (s : ℂ))) /
    (e2pi ((p.2.val : ℂ) * (s : ℂ)) - e2pi ((p.1.val : ℂ) * (s : ℂ)))
  let F : ℝ → BalVec t → ℂ := fun s c =>
    e2pi ((coreQuadWt c.1 : ℂ) * τ) * ∏ p ∈ pairsLt t, pairRatio c p s
  have hA_div_eq : ∀ s ∈ Set.Ioc (0 : ℝ) (1 / (2 * (t : ℝ))),
      A_func (by omega) τ (uOf s) / Δ s = ∑' c : BalVec t, F s c := by
    intro s hs
    dsimp only [A_func]
    rw [(summable_A_summand ht2 hτ (uOf s)).tsum_prod' (fun _ => (hasSum_fintype _).summable), ← tsum_div_const]
    apply tsum_congr; intro c
    rw [tsum_fintype]
    have hdet : ∑ σ : Equiv.Perm (Fin t), A_summand (by omega) τ (uOf s) (c, σ) =
        e2pi ((coreQuadWt c.1 : ℂ) * τ) *
        ∏ p ∈ pairsLt t,
          (e2pi (((t : ℤ) * c.1 p.2 + (p.2.val : ℤ) : ℤ) * (s : ℂ)) -
           e2pi (((t : ℤ) * c.1 p.1 + (p.1.val : ℤ) : ℤ) * (s : ℂ))) := by
      have hterm : ∀ σ : Equiv.Perm (Fin t),
          A_summand (by omega) τ (uOf s) (c, σ) =
          e2pi ((coreQuadWt c.1 : ℂ) * τ) *
          (((Equiv.Perm.sign σ : ℤˣ) : ℂ) *
            ∏ l : Fin t, (e2pi (((t : ℤ) * c.1 l + (l.val : ℤ) : ℤ) * (s : ℂ))) ^ (σ l).val) := by
        intro σ; dsimp only [A_summand, uOf]; rw [mul_assoc]; congr 2
        apply Finset.prod_congr rfl; intro l _
        rw [← e2pi_nat_mul]; congr 1; ring
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      have hLHS : ∑ σ : Equiv.Perm (Fin t), ((Equiv.Perm.sign σ : ℤˣ) : ℂ) *
            ∏ l : Fin t, (e2pi (((t : ℤ) * c.1 l + (l.val : ℤ) : ℤ) * (s : ℂ))) ^ (σ l).val =
          Matrix.det (Matrix.vandermonde (fun l : Fin t => e2pi (((t : ℤ) * c.1 l + (l.val : ℤ) : ℤ) * (s : ℂ)))) := by
        rw [← Matrix.det_transpose (Matrix.vandermonde (fun l : Fin t => e2pi (((t : ℤ) * c.1 l + (l.val : ℤ) : ℤ) * (s : ℂ)))), Matrix.det_apply]
        apply Finset.sum_congr rfl; intro σ _
        simp only [Units.smul_def, zsmul_eq_mul, Matrix.transpose_apply, Matrix.vandermonde_apply]
      rw [hLHS, Matrix.det_vandermonde]
      dsimp only [pairsLt]
      rw [Finset.prod_filter, Finset.prod_product]
      apply Finset.prod_congr rfl; intro r _
      rw [← Finset.prod_filter]; congr 1; ext s_; simp only [Finset.mem_Ioi, Finset.mem_filter, Finset.mem_univ, true_and]; rfl
    rw [hdet, mul_div_assoc]; congr 1
    dsimp only [Δ, pairRatio]; rw [← Finset.prod_div_distrib]
  -- Pointwise limit as s → 0⁺
  have hpair_lim : ∀ (c : BalVec t) (p : Fin t × Fin t), p ∈ pairsLt t →
      Filter.Tendsto (pairRatio c p) (nhdsWithin 0 (Set.Ioi 0))
        (nhds ((((t : ℤ) * (c.1 p.2 - c.1 p.1) + ((p.2.val : ℤ) - (p.1.val : ℤ)) : ℤ) : ℂ) /
          ((((p.2.val : ℤ) - (p.1.val : ℤ)) : ℤ) : ℂ))) := by
    intro c p hp
    have hlt := mem_pairsLt.mp hp
    let a : ℂ := ((t : ℤ) * c.1 p.2 + (p.2.val : ℤ) : ℤ)
    let b : ℂ := ((t : ℤ) * c.1 p.1 + (p.1.val : ℤ) : ℤ)
    let d : ℂ := ((p.2.val : ℤ) - (p.1.val : ℤ) : ℤ)
    have hd_ne : d ≠ 0 := by dsimp only [d]; exact Int.cast_ne_zero.mpr (by omega)
    have hslope : ∀ α : ℂ, Filter.Tendsto (fun s : ℝ => (e2pi (α * (s : ℂ)) - 1) / (s : ℂ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * Real.pi * Complex.I * α)) := fun α => by
      have hd : HasDerivAt (fun s : ℝ => e2pi (α * (s : ℂ))) (2 * Real.pi * Complex.I * α) 0 := by
        have heq_f : (fun s : ℝ => e2pi (α * (s : ℂ))) =
            fun s : ℝ => Complex.exp ((2 * (Real.pi : ℂ) * Complex.I * α) * (s : ℂ)) := by
          funext s; dsimp only [e2pi]; congr 1; ring
        rw [heq_f]
        have hlin : HasDerivAt (fun s : ℝ => (2 * (Real.pi : ℂ) * Complex.I * α) * (s : ℂ))
            (2 * (Real.pi : ℂ) * Complex.I * α) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_mul (2 * (Real.pi : ℂ) * Complex.I * α)
        simpa using hlin.cexp
      have hts := hd.tendsto_slope.mono_left (nhdsWithin_mono 0 fun x hx => ne_of_gt hx)
      refine hts.congr fun s => ?_
      rw [slope_def_module, sub_zero, Complex.real_smul]
      simp [e2pi, mul_comm, div_eq_inv_mul]
    have hnum := hslope (a - b)
    have hden := hslope d
    have h2pi_ne : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hquot : Filter.Tendsto (fun s : ℝ => ((e2pi ((a - b) * (s : ℂ)) - 1) / (s : ℂ)) / ((e2pi (d * (s : ℂ)) - 1) / (s : ℂ)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((a - b) / d)) := by
      have h := hnum.div hden (mul_ne_zero h2pi_ne hd_ne)
      rwa [mul_div_mul_left _ _ h2pi_ne] at h
    have hphase : Filter.Tendsto (fun s : ℝ => e2pi ((b - (p.1.val : ℂ)) * (s : ℂ)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have hc : Continuous (fun s : ℝ => e2pi ((b - (p.1.val : ℂ)) * (s : ℂ))) :=
        continuous_e2pi.comp (continuous_const.mul Complex.continuous_ofReal)
      have ht0 : Filter.Tendsto (fun s : ℝ => e2pi ((b - (p.1.val : ℂ)) * (s : ℂ))) (nhds 0) (nhds 1) := by
        simpa [e2pi] using hc.continuousAt (x := (0 : ℝ)) |>.tendsto
      exact ht0.mono_left nhdsWithin_le_nhds
    have hprod := hphase.mul hquot
    rw [one_mul] at hprod
    have hlim_eq : (a - b) / d =
        (((t : ℤ) * (c.1 p.2 - c.1 p.1) + ((p.2.val : ℤ) - (p.1.val : ℤ)) : ℤ) : ℂ) /
        ((((p.2.val : ℤ) - (p.1.val : ℤ)) : ℤ) : ℂ) := by
      dsimp only [a, b, d]; congr 1; push_cast; ring
    rw [hlim_eq] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs)
    dsimp only [pairRatio]
    rw [div_div_div_cancel_right₀ hs_ne]
    have hN : e2pi (a * (s : ℂ)) - e2pi (b * (s : ℂ)) = e2pi (b * (s : ℂ)) * (e2pi ((a - b) * (s : ℂ)) - 1) := by
      rw [mul_sub, mul_one, ← e2pi_add]; congr 2; ring
    have hD : e2pi ((p.2.val : ℂ) * (s : ℂ)) - e2pi ((p.1.val : ℂ) * (s : ℂ)) =
        e2pi ((p.1.val : ℂ) * (s : ℂ)) * (e2pi (d * (s : ℂ)) - 1) := by
      rw [mul_sub, mul_one, ← e2pi_add]; congr 2; dsimp only [d]; push_cast; ring
    have hph : e2pi ((b - (p.1.val : ℂ)) * (s : ℂ)) = e2pi (b * (s : ℂ)) / e2pi ((p.1.val : ℂ) * (s : ℂ)) := by
      rw [sub_mul, e2pi_sub]
    rw [show (((t : ℤ) * c.1 p.2 + (p.2.val : ℤ) : ℤ) : ℂ) = a from rfl,
        show (((t : ℤ) * c.1 p.1 + (p.1.val : ℤ) : ℤ) : ℂ) = b from rfl,
        hN, hD, hph, div_mul_div_comm]
  have hF_lim : ∀ c : BalVec t,
      Filter.Tendsto (fun s : ℝ => F s c) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (e2pi ((coreQuadWt c.1 : ℂ) * τ) * (coreVandermonde c.1 : ℂ))) := by
    intro c
    have hp := tendsto_finsetProd (pairsLt t) fun p hp => hpair_lim c p hp
    have hcv : (∏ p ∈ pairsLt t,
        (((t : ℤ) * (c.1 p.2 - c.1 p.1) + ((p.2.val : ℤ) - (p.1.val : ℤ)) : ℤ) : ℂ) /
        ((((p.2.val : ℤ) - (p.1.val : ℤ)) : ℤ) : ℂ)) = (coreVandermonde c.1 : ℂ) := by
      dsimp only [coreVandermonde, pairsLt]
      push_cast
      rw [Finset.prod_filter, Finset.prod_product]
      apply Finset.prod_congr rfl; intro r _
      rw [← Finset.prod_filter]
    rw [hcv] at hp; exact hp.const_mul _
  -- Uniform Gaussian-dominating bound on s ∈ (0, 1 / (2t)]
  let bound : BalVec t → ℝ := fun c =>
    (2 * (t : ℝ)) ^ (pairsLt t).card *
      (‖q‖ ^ (coreQuadWt c.1).toNat * Real.exp ((t : ℝ) * ∑ l : Fin t, |(c.1 l : ℝ)|))
  have hbound_sum : Summable bound :=
    (summable_balVec_master ht2 hτ (t : ℝ)).mul_left _
  have hF_bd : ∀ᶠ s : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ c : BalVec t, ‖F s c‖ ≤ bound c := by
    have hmem : Set.Ioc (0 : ℝ) (1 / (2 * (t : ℝ))) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      Ioc_mem_nhdsGT (by positivity)
    filter_upwards [hmem] with s ⟨hs0, hs1⟩ c
    dsimp only [F, bound]
    rw [norm_mul, norm_prod]
    have hnn := coreQuadWt_nonneg' ht c.2
    have hq_eq : ‖e2pi ((coreQuadWt c.1 : ℂ) * τ)‖ = ‖q‖ ^ (coreQuadWt c.1).toNat := by
      rw [show (coreQuadWt c.1 : ℂ) = (((coreQuadWt c.1).toNat : ℕ) : ℂ) by
        exact_mod_cast (Int.toNat_of_nonneg hnn).symm, e2pi_nat_mul, norm_pow]
    rw [hq_eq]
    have hpair_bd : ∀ p ∈ pairsLt t,
        ‖pairRatio c p s‖ ≤ (2 * (t : ℝ)) * Real.exp (|(c.1 p.1 : ℝ)| + |(c.1 p.2 : ℝ)|) := by
      intro p hp
      have hlt := mem_pairsLt.mp hp
      let a : ℝ := (((t : ℤ) * c.1 p.2 + (p.2.val : ℤ) : ℤ) : ℝ)
      let b : ℝ := (((t : ℤ) * c.1 p.1 + (p.1.val : ℤ) : ℤ) : ℝ)
      let d : ℝ := (p.2.val : ℝ) - (p.1.val : ℝ)
      have hd1 : 1 ≤ d := by
        dsimp only [d]; have : (p.1.val : ℝ) + 1 ≤ (p.2.val : ℝ) := by exact_mod_cast hlt
        linarith
      have hdt : d ≤ (t : ℝ) := by
        dsimp only [d]; have : (p.2.val : ℝ) ≤ (t : ℝ) := by exact_mod_cast p.2.isLt.le
        have : 0 ≤ (p.1.val : ℝ) := Nat.cast_nonneg _; linarith
      have hnum_le : ‖e2pi ((a : ℂ) * (s : ℂ)) - e2pi ((b : ℂ) * (s : ℂ))‖ ≤ 2 * Real.pi * |a - b| * s := by
        have hfac : e2pi ((a : ℂ) * (s : ℂ)) - e2pi ((b : ℂ) * (s : ℂ)) =
            e2pi ((b : ℂ) * (s : ℂ)) * (Complex.exp (Complex.I * ((2 * Real.pi * (a - b) * s : ℝ) : ℂ)) - 1) := by
          rw [mul_sub, mul_one]; congr 1
          dsimp only [e2pi]; rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [hfac, norm_mul, show ‖e2pi ((b : ℂ) * (s : ℂ))‖ = 1 by
          rw [show (b : ℂ) * (s : ℂ) = ((b * s : ℝ) : ℂ) by push_cast; rfl, norm_e2pi, Complex.ofReal_im, mul_zero, Real.exp_zero],
          one_mul]
        exact (Real.norm_exp_I_mul_ofReal_sub_one_le).trans_eq (by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi), abs_of_pos hs0])
      have hden_ge : 4 * d * s ≤ ‖e2pi ((p.2.val : ℂ) * (s : ℂ)) - e2pi ((p.1.val : ℂ) * (s : ℂ))‖ := by
        have hfac : e2pi ((p.2.val : ℂ) * (s : ℂ)) - e2pi ((p.1.val : ℂ) * (s : ℂ)) =
            e2pi ((p.1.val : ℂ) * (s : ℂ)) * (Complex.exp (Complex.I * ((2 * Real.pi * d * s : ℝ) : ℂ)) - 1) := by
          rw [mul_sub, mul_one]; congr 1
          dsimp only [e2pi]; rw [← Complex.exp_add]; congr 1; dsimp only [d]; push_cast; ring
        rw [hfac, norm_mul, show ‖e2pi ((p.1.val : ℂ) * (s : ℂ))‖ = 1 by
          rw [show (p.1.val : ℂ) * (s : ℂ) = (((p.1.val : ℝ) * s : ℝ) : ℂ) by push_cast; rfl, norm_e2pi, Complex.ofReal_im, mul_zero, Real.exp_zero],
          one_mul, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]
        have hθ0 : 0 ≤ Real.pi * d * s := by positivity
        have hθ1 : Real.pi * d * s ≤ Real.pi / 2 := by
          calc Real.pi * d * s ≤ Real.pi * (t : ℝ) * (1 / (2 * (t : ℝ))) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hdt Real.pi_pos.le) hs1 hs0.le (by positivity)
            _ = Real.pi / 2 := by field_simp [show (t : ℝ) ≠ 0 by positivity]
        have hsin := Real.mul_le_sin hθ0 hθ1
        rw [show 2 * Real.pi * d * s / 2 = Real.pi * d * s by ring,
            abs_of_nonneg (by linarith [show 0 ≤ 2 / Real.pi * (Real.pi * d * s) by positivity])]
        have : 2 / Real.pi * (Real.pi * d * s) = 2 * d * s := by field_simp [Real.pi_ne_zero]
        linarith
      have hrat : ‖pairRatio c p s‖ ≤ (Real.pi / 2) * |a - b| := by
        dsimp only [pairRatio]
        rw [show (((t : ℤ) * c.1 p.2 + (p.2.val : ℤ) : ℤ) : ℂ) = (a : ℂ) by dsimp only [a]; push_cast; rfl,
            show (((t : ℤ) * c.1 p.1 + (p.1.val : ℤ) : ℤ) : ℂ) = (b : ℂ) by dsimp only [b]; push_cast; rfl,
            norm_div]
        have hden_pos : 0 < 4 * d * s := by positivity
        calc ‖e2pi ((a : ℂ) * (s : ℂ)) - e2pi ((b : ℂ) * (s : ℂ))‖ /
              ‖e2pi ((p.2.val : ℂ) * (s : ℂ)) - e2pi ((p.1.val : ℂ) * (s : ℂ))‖
            ≤ (2 * Real.pi * |a - b| * s) / (4 * d * s) :=
              div_le_div₀ (by positivity) hnum_le hden_pos hden_ge
          _ = (Real.pi / 2) * |a - b| / d := by field_simp [hs0.ne', (by linarith : d ≠ 0)]; ring
          _ ≤ (Real.pi / 2) * |a - b| := div_le_self (by positivity) hd1
      have hab_le : |a - b| ≤ (t : ℝ) * (|(c.1 p.1 : ℝ)| + |(c.1 p.2 : ℝ)| + 1) := by
        have hsub : a - b = (t : ℝ) * ((c.1 p.2 : ℝ) - (c.1 p.1 : ℝ)) + d := by
          dsimp only [a, b, d]; push_cast; ring
        rw [hsub]
        calc |(t : ℝ) * ((c.1 p.2 : ℝ) - (c.1 p.1 : ℝ)) + d|
            ≤ |(t : ℝ) * ((c.1 p.2 : ℝ) - (c.1 p.1 : ℝ))| + |d| := abs_add_le _ _
          _ = (t : ℝ) * |(c.1 p.2 : ℝ) - (c.1 p.1 : ℝ)| + d := by
              rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg t), abs_of_pos (by linarith : 0 < d)]
          _ ≤ (t : ℝ) * (|(c.1 p.2 : ℝ)| + |(c.1 p.1 : ℝ)|) + (t : ℝ) :=
              add_le_add (mul_le_mul_of_nonneg_left (abs_sub _ _) (Nat.cast_nonneg t)) hdt
          _ = (t : ℝ) * (|(c.1 p.1 : ℝ)| + |(c.1 p.2 : ℝ)| + 1) := by ring
      have hpi2 : Real.pi / 2 ≤ 2 := by linarith [Real.pi_lt_four]
      have hexp : |(c.1 p.1 : ℝ)| + |(c.1 p.2 : ℝ)| + 1 ≤ Real.exp (|(c.1 p.1 : ℝ)| + |(c.1 p.2 : ℝ)|) :=
        Real.add_one_le_exp _
      calc ‖pairRatio c p s‖
          ≤ (Real.pi / 2) * |a - b| := hrat
        _ ≤ 2 * ((t : ℝ) * (|(c.1 p.1 : ℝ)| + |(c.1 p.2 : ℝ)| + 1)) :=
            mul_le_mul hpi2 hab_le (abs_nonneg _) (by norm_num)
        _ ≤ (2 * (t : ℝ)) * Real.exp (|(c.1 p.1 : ℝ)| + |(c.1 p.2 : ℝ)|) := by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hexp (by positivity)
    have hprod_bd : ∏ p ∈ pairsLt t, ‖pairRatio c p s‖ ≤
        (2 * (t : ℝ)) ^ (pairsLt t).card * Real.exp ((t : ℝ) * ∑ l : Fin t, |(c.1 l : ℝ)|) := by
      calc ∏ p ∈ pairsLt t, ‖pairRatio c p s‖
          ≤ ∏ p ∈ pairsLt t, (2 * (t : ℝ)) * Real.exp (|(c.1 p.1 : ℝ)| + |(c.1 p.2 : ℝ)|) :=
            Finset.prod_le_prod (fun _ _ => norm_nonneg _) hpair_bd
        _ = (2 * (t : ℝ)) ^ (pairsLt t).card * Real.exp (∑ p ∈ pairsLt t, (|(c.1 p.1 : ℝ)| + |(c.1 p.2 : ℝ)|)) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_sum]
        _ ≤ (2 * (t : ℝ)) ^ (pairsLt t).card * Real.exp ((t : ℝ) * ∑ l : Fin t, |(c.1 l : ℝ)|) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply Real.exp_le_exp.mpr
            have hsum_le : ∑ p ∈ pairsLt t, (|(c.1 p.1 : ℝ)| + |(c.1 p.2 : ℝ)|) ≤
                ∑ p : Fin t × Fin t, |(c.1 p.1 : ℝ)| := by
              have hswap : ∑ p ∈ pairsLt t, |(c.1 p.2 : ℝ)| =
                  ∑ p ∈ (pairsLt t).image Prod.swap, |(c.1 p.1 : ℝ)| := by
                rw [Finset.sum_image (fun _ _ _ _ h => Prod.swap_injective h)]; rfl
              rw [Finset.sum_add_distrib, hswap]
              have hdisj : Disjoint (pairsLt t) ((pairsLt t).image Prod.swap) := by
                rw [Finset.disjoint_left]; intro ⟨r, k⟩ h1 h2
                simp only [Finset.mem_image, mem_pairsLt, Prod.exists, Prod.swap_prod_mk] at h1 h2
                obtain ⟨a, b, hab, heq⟩ := h2; cases heq; omega
              rw [← Finset.sum_union hdisj]
              exact Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _
            calc ∑ p ∈ pairsLt t, (|(c.1 p.1 : ℝ)| + |(c.1 p.2 : ℝ)|)
                ≤ ∑ p : Fin t × Fin t, |(c.1 p.1 : ℝ)| := hsum_le
              _ = ∑ r : Fin t, ∑ _k : Fin t, |(c.1 r : ℝ)| := Fintype.sum_prod_type _
              _ = (t : ℝ) * ∑ r : Fin t, |(c.1 r : ℝ)| := by
                  simp [Finset.mul_sum]
    calc ‖q‖ ^ (coreQuadWt c.1).toNat * ∏ p ∈ pairsLt t, ‖pairRatio c p s‖
        ≤ ‖q‖ ^ (coreQuadWt c.1).toNat *
          ((2 * (t : ℝ)) ^ (pairsLt t).card * Real.exp ((t : ℝ) * ∑ l : Fin t, |(c.1 l : ℝ)|)) :=
          mul_le_mul_of_nonneg_left hprod_bd (pow_nonneg (norm_nonneg q) _)
      _ = (2 * (t : ℝ)) ^ (pairsLt t).card *
          (‖q‖ ^ (coreQuadWt c.1).toNat * Real.exp ((t : ℝ) * ∑ l : Fin t, |(c.1 l : ℝ)|)) := by ring
  have hlhs_lim : Filter.Tendsto (fun s : ℝ => ∑' c : BalVec t, F s c) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∑' c : BalVec t, e2pi ((coreQuadWt c.1 : ℂ) * τ) * (coreVandermonde c.1 : ℂ))) :=
    tendsto_tsum_of_dominated_convergence hbound_sum hF_lim hF_bd
  have hrhs_lim : Filter.Tendsto (fun s : ℝ => Θ s * ∏' n : ℕ, (1 - q ^ (n + 1)) ^ (t - 1))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((∏' n : ℕ, (1 - q ^ (n + 1))) ^ (t ^ 2 - 1))) := by
    have hΘ_cont : Continuous Θ := by
      change Continuous (fun s : ℝ => ∏ p ∈ pairsLt t,
        ((∏' n : ℕ, (1 - q ^ (n + 1) * e2pi (((p.1.val : ℂ) - (p.2.val : ℂ)) * (s : ℂ)))) *
         (∏' n : ℕ, (1 - q ^ (n + 1) * e2pi (((p.2.val : ℂ) - (p.1.val : ℂ)) * (s : ℂ))))))
      refine continuous_finsetProd (pairsLt t) fun p _ => Continuous.mul ?_ ?_
      · exact (continuous_tprod_one_sub hq).comp (continuous_e2pi.comp (continuous_const.mul Complex.continuous_ofReal))
      · exact (continuous_tprod_one_sub hq).comp (continuous_e2pi.comp (continuous_const.mul Complex.continuous_ofReal))
    have hΘ0 : Θ 0 = (∏' n : ℕ, (1 - q ^ (n + 1))) ^ (t * (t - 1)) := by
      dsimp only [Θ]; simp only [Complex.ofReal_zero, mul_zero, e2pi_zero, mul_one]
      rw [Finset.prod_const, ← sq, ← pow_mul, card_pairsLt t]
    have hlim := ((hΘ_cont.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi 0))).mul_const (∏' n : ℕ, (1 - q ^ (n + 1)) ^ (t - 1))
    rw [hΘ0] at hlim
    have hm1 : Multipliable (fun n : ℕ => 1 - q ^ (n + 1)) := by
      simpa using multipliable_one_sub_q_mul (q := q) (c := 1) hq
    rw [hm1.tprod_pow, ← pow_add, show t * (t - 1) + (t - 1) = t ^ 2 - 1 by
      have : t * (t - 1) + (t - 1) = (t + 1) * (t - 1) := by ring
      rw [this]; zify [show 1 ≤ t by omega, show 1 ≤ t ^ 2 by nlinarith]; ring] at hlim
    exact hlim.congr fun s => congrArg (Θ s * ·) (hm1.tprod_pow (t - 1)).symm
  have hev : (fun s : ℝ => A_func (by omega) τ (uOf s) / Δ s) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      (fun s : ℝ => ∑' c : BalVec t, F s c) :=
    Filter.eventually_of_mem (Ioc_mem_nhdsGT (by positivity)) hA_div_eq
  have hev2 : (fun s : ℝ => A_func (by omega) τ (uOf s) / Δ s) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      (fun s : ℝ => Θ s * ∏' n : ℕ, (1 - q ^ (n + 1)) ^ (t - 1)) :=
    Filter.eventually_of_mem (Ioc_mem_nhdsGT (by positivity)) hid
  exact tendsto_nhds_unique (hlhs_lim.congr' (hev.symm.trans hev2)) hrhs_lim

/-- Polynomial coefficient matching at `β = t^2` (`t ≥ 2`) for all `n : ℕ`. -/
theorem macdonald_coeff_eq {t : ℕ} (ht2 : 2 ≤ t) (n : ℕ) :
    (∏ k ∈ Finset.Icc 1 n, (1 - (Polynomial.X : Polynomial ℚ) ^ k) ^ (t ^ 2 - 1)).coeff n =
      OMA.S_mo_200951_c2.hookSum ((t ^ 2 : ℕ) : ℚ) n := by
  let K : ℕ := t ^ 2 - 1
  let P : Polynomial ℚ := ∏ k ∈ Finset.Icc 1 n, (1 - (Polynomial.X : Polynomial ℚ) ^ k) ^ K
  obtain ⟨hS, hhS_eq⟩ : ∃ hS : ℕ → ℝ, ∀ j : ℕ, hS j = (OMA.S_mo_200951_c2.hookSum ((t ^ 2 : ℕ) : ℚ) j : ℝ) := ⟨_, fun _ => rfl⟩
  -- Helper: real identity for all r ∈ (0, 1/2]
  have hreal_id : ∀ r : ℝ, 0 < r → r ≤ 1 / 2 →
      ∑' d : ℕ, (OMA.S_mo_200951_c2.hookSum ((t ^ 2 : ℕ) : ℚ) d : ℝ) * r ^ d =
        (∏' k : ℕ, (1 - r ^ (k + 1))) ^ K := by
    intro r hr0 hr1
    let τ : ℂ := Complex.I * ((-Real.log r / (2 * Real.pi) : ℝ) : ℂ)
    have hlog_neg : Real.log r < 0 := Real.log_neg hr0 (by linarith)
    have hτ : 0 < τ.im := by
      dsimp only [τ]; rw [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      simp; exact div_pos (neg_pos.mpr hlog_neg) (by positivity)
    have he2 : e2pi τ = (r : ℂ) := by
      dsimp only [e2pi, τ]
      have : 2 * (Real.pi : ℂ) * Complex.I * (Complex.I * ((-Real.log r / (2 * Real.pi) : ℝ) : ℂ)) =
          ((Real.log r : ℝ) : ℂ) := by
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        calc 2 * (Real.pi : ℂ) * Complex.I * (Complex.I * ((-Real.log r / (2 * Real.pi) : ℝ) : ℂ))
            = (2 * (Real.pi : ℂ)) * (Complex.I * Complex.I) * ((-Real.log r / (2 * Real.pi) : ℝ) : ℂ) := by ring
          _ = -(2 * (Real.pi : ℂ)) * ((-(Real.log r : ℂ)) / (2 * (Real.pi : ℂ))) := by
              rw [Complex.I_mul_I]; push_cast; ring
          _ = ((Real.log r : ℝ) : ℂ) := by field_simp [hpi]
      rw [this, ← Complex.ofReal_exp, Real.exp_log hr0]
    have hm := macdonald_principal_spec ht2 hτ
    rw [he2] at hm
    have hs_abs : Summable (fun c : BalVec t => r ^ (coreQuadWt c.1).toNat * |(coreVandermonde c.1 : ℝ)|) := by
      have hm_r := summable_balVec_master ht2 hτ (t : ℝ)
      have hbd : ∀ c : BalVec t,
          r ^ (coreQuadWt c.1).toNat * |(coreVandermonde c.1 : ℝ)| ≤
            (t : ℝ) ^ (pairsLt t).card *
              (‖e2pi τ‖ ^ (coreQuadWt c.1).toNat * Real.exp ((t : ℝ) * ∑ l : Fin t, |(c.1 l : ℝ)|)) := by
        intro c
        rw [he2, Complex.norm_real, Real.norm_of_nonneg hr0.le]
        have hcv_bd : |(coreVandermonde c.1 : ℝ)| ≤
            (t : ℝ) ^ (pairsLt t).card * Real.exp ((t : ℝ) * ∑ l : Fin t, |(c.1 l : ℝ)|) := by
          have hcv_eq : (coreVandermonde c.1 : ℝ) =
              ∏ p ∈ pairsLt t, ((t : ℝ) * ((c.1 p.2 : ℝ) - (c.1 p.1 : ℝ)) + ((p.2.val : ℝ) - (p.1.val : ℝ))) /
                ((p.2.val : ℝ) - (p.1.val : ℝ)) := by
            dsimp only [coreVandermonde, pairsLt]
            push_cast; rw [Finset.prod_filter, Finset.prod_product]
            apply Finset.prod_congr rfl; intro x _
            rw [← Finset.prod_filter]
          rw [hcv_eq, Finset.abs_prod]
          calc ∏ p ∈ pairsLt t, |((t : ℝ) * ((c.1 p.2 : ℝ) - (c.1 p.1 : ℝ)) + ((p.2.val : ℝ) - (p.1.val : ℝ))) /
                ((p.2.val : ℝ) - (p.1.val : ℝ))|
              ≤ ∏ p ∈ pairsLt t, (t : ℝ) * Real.exp (|(c.1 p.1 : ℝ)| + |(c.1 p.2 : ℝ)|) := by
                refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun p hp => ?_
                have hlt := mem_pairsLt.mp hp
                have hd1 : 1 ≤ (p.2.val : ℝ) - (p.1.val : ℝ) := by
                  have : (p.1.val : ℝ) + 1 ≤ (p.2.val : ℝ) := by exact_mod_cast hlt
                  linarith
                have hdt : (p.2.val : ℝ) - (p.1.val : ℝ) ≤ (t : ℝ) := by
                  have : (p.2.val : ℝ) ≤ (t : ℝ) := by exact_mod_cast p.2.isLt.le
                  have : 0 ≤ (p.1.val : ℝ) := Nat.cast_nonneg p.1.val; linarith
                rw [abs_div, abs_of_pos (by linarith : 0 < (p.2.val : ℝ) - (p.1.val : ℝ))]
                refine (div_le_self (abs_nonneg _) hd1).trans ?_
                calc |(t : ℝ) * ((c.1 p.2 : ℝ) - (c.1 p.1 : ℝ)) + ((p.2.val : ℝ) - (p.1.val : ℝ))|
                    ≤ (t : ℝ) * (|(c.1 p.2 : ℝ)| + |(c.1 p.1 : ℝ)|) + (t : ℝ) := by
                      have h1 := abs_add_le ((t : ℝ) * ((c.1 p.2 : ℝ) - (c.1 p.1 : ℝ))) ((p.2.val : ℝ) - (p.1.val : ℝ))
                      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg t : (0 : ℝ) ≤ (t : ℝ)), abs_of_pos (by linarith : 0 < (p.2.val : ℝ) - (p.1.val : ℝ))] at h1
                      linarith [mul_le_mul_of_nonneg_left (abs_sub (c.1 p.2 : ℝ) (c.1 p.1 : ℝ)) (Nat.cast_nonneg t)]
                  _ = (t : ℝ) * (|(c.1 p.1 : ℝ)| + |(c.1 p.2 : ℝ)| + 1) := by ring
                  _ ≤ (t : ℝ) * Real.exp (|(c.1 p.1 : ℝ)| + |(c.1 p.2 : ℝ)|) :=
                      mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Nat.cast_nonneg t)
            _ = (t : ℝ) ^ (pairsLt t).card * Real.exp (∑ p ∈ pairsLt t, (|(c.1 p.1 : ℝ)| + |(c.1 p.2 : ℝ)|)) := by
                rw [Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_sum]
            _ ≤ (t : ℝ) ^ (pairsLt t).card * Real.exp ((t : ℝ) * ∑ l : Fin t, |(c.1 l : ℝ)|) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                apply Real.exp_le_exp.mpr
                have hswap : ∑ p ∈ pairsLt t, |(c.1 p.2 : ℝ)| =
                    ∑ p ∈ (pairsLt t).image Prod.swap, |(c.1 p.1 : ℝ)| := by
                  rw [Finset.sum_image (fun _ _ _ _ h => Prod.swap_injective h)]; rfl
                rw [Finset.sum_add_distrib, hswap]
                have hdisj : Disjoint (pairsLt t) ((pairsLt t).image Prod.swap) := by
                  rw [Finset.disjoint_left]; intro ⟨x, y⟩ h1 h2
                  simp only [Finset.mem_image, mem_pairsLt, Prod.exists, Prod.swap_prod_mk] at h1 h2
                  obtain ⟨a, b, hab, heq⟩ := h2; cases heq; omega
                rw [← Finset.sum_union hdisj]
                calc ∑ p ∈ pairsLt t ∪ (pairsLt t).image Prod.swap, |(c.1 p.1 : ℝ)|
                    ≤ ∑ p : Fin t × Fin t, |(c.1 p.1 : ℝ)| := Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _
                  _ = (t : ℝ) * ∑ l : Fin t, |(c.1 l : ℝ)| := by rw [Fintype.sum_prod_type]; simp [Finset.mul_sum]
        calc r ^ (coreQuadWt c.1).toNat * |(coreVandermonde c.1 : ℝ)|
            ≤ r ^ (coreQuadWt c.1).toNat * ((t : ℝ) ^ (pairsLt t).card * Real.exp ((t : ℝ) * ∑ l : Fin t, |(c.1 l : ℝ)|)) :=
              mul_le_mul_of_nonneg_left hcv_bd (pow_nonneg hr0.le _)
          _ = (t : ℝ) ^ (pairsLt t).card * (r ^ (coreQuadWt c.1).toNat * Real.exp ((t : ℝ) * ∑ l : Fin t, |(c.1 l : ℝ)|)) := by ring
      exact (hm_r.mul_left _).of_nonneg_of_le (fun _ => mul_nonneg (pow_nonneg hr0.le _) (abs_nonneg _)) hbd
    have hs_real : Summable (fun c : BalVec t => r ^ (coreQuadWt c.1).toNat * (coreVandermonde c.1 : ℝ)) :=
      Summable.of_norm_bounded hs_abs fun c => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hr0.le _)]
    have hLHS_cast : (∑' c : BalVec t, e2pi ((coreQuadWt c.1 : ℂ) * τ) * (coreVandermonde c.1 : ℂ)) =
        (((∑' c : BalVec t, r ^ (coreQuadWt c.1).toNat * (coreVandermonde c.1 : ℝ)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      apply tsum_congr; intro c
      have hnn := coreQuadWt_nonneg' (by omega) c.2
      rw [show (coreQuadWt c.1 : ℂ) = (((coreQuadWt c.1).toNat : ℕ) : ℂ) by
        exact_mod_cast (Int.toNat_of_nonneg hnn).symm, e2pi_nat_mul, he2]
      push_cast; rfl
    have hRHS_cast : (∏' k : ℕ, (1 - (r : ℂ) ^ (k + 1))) ^ K = (((∏' k : ℕ, (1 - r ^ (k + 1))) ^ K : ℝ) : ℂ) := by
      have hm_r : Multipliable (fun k : ℕ => 1 - r ^ (k + 1)) := by
        have hs : Summable (fun k : ℕ => -(r ^ (k + 1))) :=
          ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hr0.le (by linarith))).neg
        exact (Real.multipliable_one_add_of_summable hs).congr fun k => by ring
      have := hm_r.hasProd.map Complex.ofRealHom Complex.continuous_ofReal
      rw [show (∏' k : ℕ, (1 - (r : ℂ) ^ (k + 1))) = ((∏' k : ℕ, (1 - r ^ (k + 1)) : ℝ) : ℂ) by
        have := this.tprod_eq; simpa [sub_eq_add_neg] using this]
      push_cast; rfl
    rw [hLHS_cast, hRHS_cast] at hm
    have hre_eq : ∑' c : BalVec t, r ^ (coreQuadWt c.1).toNat * (coreVandermonde c.1 : ℝ) =
        (∏' k : ℕ, (1 - r ^ (k + 1))) ^ K := by exact_mod_cast hm
    rw [← hre_eq]
    have hfib := hs_real.hasSum.tsum_fiberwise (fun c : BalVec t => (coreQuadWt c.1).toNat)
    rw [← hfib.tsum_eq]
    apply tsum_congr; intro d
    rw [show ((t ^ 2 : ℕ) : ℚ) = (t : ℚ) ^ 2 by push_cast; rfl, hookSum_t_sq_eq_core_sum (by omega) d,
        tsum_balVec_fiber (by omega) d (fun c : BalVec t => r ^ (coreQuadWt c.1).toNat * (coreVandermonde c.1 : ℝ))]
    have hval : ∀ c ∈ (coreFinset t d).attach,
        r ^ (coreQuadWt c.1).toNat * (coreVandermonde c.1 : ℝ) = (coreVandermonde c.1 : ℝ) * r ^ d := fun c _ => by
      rw [((mem_coreFinset_iff (by omega) c.1).mp c.2).2]; simp [mul_comm]
    rw [Finset.sum_congr rfl hval, ← Finset.sum_mul, Finset.sum_attach (coreFinset t d) (fun c => (coreVandermonde c : ℝ))]
    push_cast; rfl
  -- Summability of |hookSum (t^2) d| * (1/2)^d
  have hhs_sum : Summable (fun d : ℕ => |(OMA.S_mo_200951_c2.hookSum ((t ^ 2 : ℕ) : ℚ) d : ℝ)| * (1 / 2 : ℝ) ^ d) := by
    let τ2 : ℂ := Complex.I * ((-Real.log (1 / 2) / (2 * Real.pi) : ℝ) : ℂ)
    have hτ2 : 0 < τ2.im := by
      dsimp only [τ2]; rw [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      simp only [zero_mul, one_mul, zero_add]
      exact div_pos (neg_pos.mpr (Real.log_neg (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1))) (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos)
    have he2 : e2pi τ2 = ((1 / 2 : ℝ) : ℂ) := by
      dsimp only [e2pi, τ2]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (Complex.I * ((-Real.log (1 / 2) / (2 * Real.pi) : ℝ) : ℂ)) =
          ((Real.log (1 / 2) : ℝ) : ℂ) by
        calc _ = -(2 * (Real.pi : ℂ)) * ((-(Real.log (1 / 2) : ℂ)) / (2 * (Real.pi : ℂ))) := by
              rw [show 2 * (Real.pi : ℂ) * Complex.I * (Complex.I * ((-Real.log (1 / 2) / (2 * Real.pi) : ℝ) : ℂ)) =
                (2 * (Real.pi : ℂ)) * (Complex.I * Complex.I) * ((-Real.log (1 / 2) / (2 * Real.pi) : ℝ) : ℂ) by ring,
                Complex.I_mul_I]; push_cast; ring
          _ = ((Real.log (1 / 2) : ℝ) : ℂ) := by field_simp [hpi]]
      rw [← Complex.ofReal_exp, Real.exp_log (by norm_num)]
    have hm2 := (summable_balVec_master ht2 hτ2 (t : ℝ)).mul_left ((t : ℝ) ^ (pairsLt t).card)
    have hfib := hm2.hasSum.tsum_fiberwise (fun c : BalVec t => (coreQuadWt c.1).toNat)
    refine hfib.summable.of_nonneg_of_le (fun _ => by positivity) fun d => ?_
    rw [show ((t ^ 2 : ℕ) : ℚ) = (t : ℚ) ^ 2 by push_cast; rfl, hookSum_t_sq_eq_core_sum (by omega) d, Rat.cast_sum]
    refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
    rw [Finset.sum_mul, tsum_balVec_fiber (by omega) d (fun c : BalVec t => (t : ℝ) ^ (pairsLt t).card * (‖e2pi τ2‖ ^ (coreQuadWt c.1).toNat * Real.exp ((t : ℝ) * ∑ l : Fin t, |(c.1 l : ℝ)|))), ← Finset.sum_attach (coreFinset t d)]
    refine Finset.sum_le_sum fun c _ => ?_
    have hcw : (coreQuadWt c.1).toNat = d := by rw [((mem_coreFinset_iff (by omega) c.1).mp c.2).2]; simp
    rw [hcw, he2, Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hcv_bd : |(coreVandermonde c.1 : ℝ)| ≤
        (t : ℝ) ^ (pairsLt t).card * Real.exp ((t : ℝ) * ∑ l : Fin t, |(c.1 l : ℝ)|) := by
      have hcv_eq : (coreVandermonde c.1 : ℝ) =
          ∏ p ∈ pairsLt t, ((t : ℝ) * ((c.1 p.2 : ℝ) - (c.1 p.1 : ℝ)) + ((p.2.val : ℝ) - (p.1.val : ℝ))) /
            ((p.2.val : ℝ) - (p.1.val : ℝ)) := by
        dsimp only [coreVandermonde, pairsLt]
        push_cast; rw [Finset.prod_filter, Finset.prod_product]
        apply Finset.prod_congr rfl; intro x _
        rw [← Finset.prod_filter]
      rw [hcv_eq, Finset.abs_prod]
      calc ∏ p ∈ pairsLt t, |((t : ℝ) * ((c.1 p.2 : ℝ) - (c.1 p.1 : ℝ)) + ((p.2.val : ℝ) - (p.1.val : ℝ))) /
            ((p.2.val : ℝ) - (p.1.val : ℝ))|
          ≤ ∏ p ∈ pairsLt t, (t : ℝ) * Real.exp (|(c.1 p.1 : ℝ)| + |(c.1 p.2 : ℝ)|) := by
            refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun p hp => ?_
            have hlt := mem_pairsLt.mp hp
            have hd1 : 1 ≤ (p.2.val : ℝ) - (p.1.val : ℝ) := by
              have : (p.1.val : ℝ) + 1 ≤ (p.2.val : ℝ) := by exact_mod_cast hlt
              linarith
            have hdt : (p.2.val : ℝ) - (p.1.val : ℝ) ≤ (t : ℝ) := by
              have : (p.2.val : ℝ) ≤ (t : ℝ) := by exact_mod_cast p.2.isLt.le
              have : 0 ≤ (p.1.val : ℝ) := Nat.cast_nonneg _; linarith
            rw [abs_div, abs_of_pos (by linarith : 0 < (p.2.val : ℝ) - (p.1.val : ℝ))]
            refine (div_le_self (abs_nonneg _) hd1).trans ?_
            calc |(t : ℝ) * ((c.1 p.2 : ℝ) - (c.1 p.1 : ℝ)) + ((p.2.val : ℝ) - (p.1.val : ℝ))|
                ≤ (t : ℝ) * (|(c.1 p.2 : ℝ)| + |(c.1 p.1 : ℝ)|) + (t : ℝ) := by
                  have h1 := abs_add_le ((t : ℝ) * ((c.1 p.2 : ℝ) - (c.1 p.1 : ℝ))) ((p.2.val : ℝ) - (p.1.val : ℝ))
                  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg t : (0 : ℝ) ≤ (t : ℝ)), abs_of_pos (by linarith : 0 < (p.2.val : ℝ) - (p.1.val : ℝ))] at h1
                  linarith [mul_le_mul_of_nonneg_left (abs_sub (c.1 p.2 : ℝ) (c.1 p.1 : ℝ)) (Nat.cast_nonneg t)]
              _ = (t : ℝ) * (|(c.1 p.1 : ℝ)| + |(c.1 p.2 : ℝ)| + 1) := by ring
              _ ≤ (t : ℝ) * Real.exp (|(c.1 p.1 : ℝ)| + |(c.1 p.2 : ℝ)|) :=
                  mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Nat.cast_nonneg t)
        _ = (t : ℝ) ^ (pairsLt t).card * Real.exp (∑ p ∈ pairsLt t, (|(c.1 p.1 : ℝ)| + |(c.1 p.2 : ℝ)|)) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_sum]
        _ ≤ (t : ℝ) ^ (pairsLt t).card * Real.exp ((t : ℝ) * ∑ l : Fin t, |(c.1 l : ℝ)|) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply Real.exp_le_exp.mpr
            have hswap : ∑ p ∈ pairsLt t, |(c.1 p.2 : ℝ)| =
                ∑ p ∈ (pairsLt t).image Prod.swap, |(c.1 p.1 : ℝ)| := by
              rw [Finset.sum_image (fun _ _ _ _ h => Prod.swap_injective h)]; rfl
            rw [Finset.sum_add_distrib, hswap]
            have hdisj : Disjoint (pairsLt t) ((pairsLt t).image Prod.swap) := by
              rw [Finset.disjoint_left]; intro ⟨x, y⟩ h1 h2
              simp only [Finset.mem_image, mem_pairsLt, Prod.exists, Prod.swap_prod_mk] at h1 h2
              obtain ⟨a, b, hab, heq⟩ := h2; cases heq; omega
            rw [← Finset.sum_union hdisj]
            calc ∑ p ∈ pairsLt t ∪ (pairsLt t).image Prod.swap, |(c.1 p.1 : ℝ)|
                ≤ ∑ p : Fin t × Fin t, |(c.1 p.1 : ℝ)| := Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _
              _ = (t : ℝ) * ∑ l : Fin t, |(c.1 l : ℝ)| := by rw [Fintype.sum_prod_type]; simp [Finset.mul_sum]
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) d]
  -- Helper: Bernoulli (1 - x)^m ≥ 1 - m * x for 0 ≤ x ≤ 1
  have hbern : ∀ (m : ℕ) (x : ℝ), 0 ≤ x → x ≤ 1 → 1 - (m : ℝ) * x ≤ (1 - x) ^ m := by
    intro m x hx0 hx1
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ]
      have h1 : (1 - (m : ℝ) * x) * (1 - x) ≤ (1 - x) ^ m * (1 - x) :=
        mul_le_mul_of_nonneg_right ih (by linarith)
      push_cast; nlinarith [sq_nonneg x]
  -- Helper: finite product 1 - ∑ a_k ≤ ∏ (1 - a_k) ≤ 1 for 0 ≤ a_k ≤ 1
  have hprod_lb : ∀ (M : ℕ) (a : ℕ → ℝ), (∀ k, 0 ≤ a k ∧ a k ≤ 1) →
      1 - ∑ k ∈ Finset.range M, a k ≤ ∏ k ∈ Finset.range M, (1 - a k) ∧
      ∏ k ∈ Finset.range M, (1 - a k) ≤ 1 := by
    intro M a ha
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, Finset.prod_range_succ]
      have hM0 : 0 ≤ a M := (ha M).1
      have hM1 : a M ≤ 1 := (ha M).2
      refine ⟨?_, ?_⟩
      · have hmul := mul_le_mul_of_nonneg_right ih.1 (by linarith : 0 ≤ 1 - a M)
        have hsum_nn : 0 ≤ ∑ k ∈ Finset.range M, a k := Finset.sum_nonneg fun k _ => (ha k).1
        nlinarith
      · exact (mul_le_mul ih.2 (by linarith : 1 - a M ≤ 1)
          (by linarith) zero_le_one).trans_eq (one_mul 1)
  -- Strong induction: ∀ d ≤ n, P.coeff d = hookSum (t^2) d
  have hind : ∀ d : ℕ, d ≤ n → P.coeff d = OMA.S_mo_200951_c2.hookSum ((t ^ 2 : ℕ) : ℚ) d := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro hdn
      let C_P : ℝ := ∑ j ∈ Finset.range (P.natDegree + 1), |(P.coeff j : ℝ)|
      let C_L : ℝ := 2 ^ (d + 1) * ∑' m : ℕ, |hS (m + (d + 1))| * (1 / 2 : ℝ) ^ (m + (d + 1))
      let C : ℝ := 2 * (K : ℝ) + C_P + C_L
      have hbd : ∀ r : ℝ, 0 < r → r ≤ 1 / 2 →
          |(OMA.S_mo_200951_c2.hookSum ((t ^ 2 : ℕ) : ℚ) d : ℝ) - (P.coeff d : ℝ)| ≤ C * r := by
        intro r hr0 hr1
        have hid := hreal_id r hr0 hr1
        -- Split RHS product at n
        have hm_r : Multipliable (fun k : ℕ => 1 - r ^ (k + 1)) := by
          have hs : Summable (fun k : ℕ => -(r ^ (k + 1))) :=
            ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hr0.le (by linarith))).neg
          exact (Real.multipliable_one_add_of_summable hs).congr fun k => by ring
        have htail_m : Multipliable (fun k : ℕ => 1 - r ^ (k + n + 1)) := by
          have hs0 : Summable (fun k : ℕ => r ^ (k + (n + 1))) :=
            (summable_nat_add_iff (f := fun j : ℕ => r ^ j) (n + 1)).mpr (summable_geometric_of_lt_one hr0.le (by linarith))
          have hs : Summable (fun k : ℕ => -(r ^ (k + n + 1))) :=
            (hs0.congr fun k => by rw [add_assoc]).neg
          exact (Real.multipliable_one_add_of_summable hs).congr fun k => by ring
        have hprod_split : (∏' k : ℕ, (1 - r ^ (k + 1))) =
            (∏ k ∈ Finset.range n, (1 - r ^ (k + 1))) * ∏' k : ℕ, (1 - r ^ (k + n + 1)) := by
          have hlim_tot : Filter.Tendsto (fun M : ℕ => ∏ k ∈ Finset.range (M + n), (1 - r ^ (k + 1)))
              Filter.atTop (nhds (∏' k : ℕ, (1 - r ^ (k + 1)))) :=
            hm_r.hasProd.tendsto_prod_nat.comp (Filter.tendsto_add_atTop_nat n)
          have hlim_rhs : Filter.Tendsto (fun M : ℕ =>
              (∏ k ∈ Finset.range n, (1 - r ^ (k + 1))) * ∏ k ∈ Finset.range M, (1 - r ^ (k + n + 1)))
              Filter.atTop
              (nhds ((∏ k ∈ Finset.range n, (1 - r ^ (k + 1))) * ∏' k : ℕ, (1 - r ^ (k + n + 1)))) :=
            htail_m.hasProd.tendsto_prod_nat.const_mul _
          have heq_seq : ∀ M : ℕ, ∏ k ∈ Finset.range (M + n), (1 - r ^ (k + 1)) =
              (∏ k ∈ Finset.range n, (1 - r ^ (k + 1))) * ∏ k ∈ Finset.range M, (1 - r ^ (k + n + 1)) := fun M => by
            rw [add_comm M n, Finset.prod_range_add]; congr 1
            apply Finset.prod_congr rfl; intro k _; congr 2; omega
          exact tendsto_nhds_unique (hlim_tot.congr heq_seq) hlim_rhs
        have hPeval_eq : (∏ k ∈ Finset.range n, (1 - r ^ (k + 1))) ^ K =
            ∑ j ∈ Finset.range (P.natDegree + 1), (P.coeff j : ℝ) * r ^ j := by
          have h1 : (∏ k ∈ Finset.range n, (1 - r ^ (k + 1))) ^ K =
              Polynomial.eval r (P.map (Rat.castHom ℝ)) := by
            dsimp only [P]
            rw [Polynomial.map_prod, Polynomial.eval_prod, ← Finset.prod_pow]
            refine Finset.prod_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
            · intro k hk; simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega
            · intro a _ b _ h; omega
            · intro k hk; simp only [Finset.mem_Icc] at hk
              exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
            · intro k _; simp
          rw [h1, Polynomial.eval_eq_sum_range' (lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self _))]
          apply Finset.sum_congr rfl; intro j _; simp [Polynomial.coeff_map]
        have htail_bd : 1 - 2 * r ^ (n + 1) ≤ ∏' k : ℕ, (1 - r ^ (k + n + 1)) ∧
            ∏' k : ℕ, (1 - r ^ (k + n + 1)) ≤ 1 := by
          have hfin : ∀ M : ℕ, 1 - 2 * r ^ (n + 1) ≤ ∏ k ∈ Finset.range M, (1 - r ^ (k + n + 1)) ∧
              ∏ k ∈ Finset.range M, (1 - r ^ (k + n + 1)) ≤ 1 := fun M => by
            have hpl := hprod_lb M (fun k => r ^ (k + n + 1))
              (fun k => ⟨pow_nonneg hr0.le _, pow_le_one₀ hr0.le (by linarith)⟩)
            refine ⟨?_, hpl.2⟩
            have hsum_bd : ∑ k ∈ Finset.range M, r ^ (k + n + 1) ≤ 2 * r ^ (n + 1) := by
              have hfac : ∑ k ∈ Finset.range M, r ^ (k + n + 1) = r ^ (n + 1) * ∑ k ∈ Finset.range M, r ^ k := by
                rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; rw [← pow_add, show n + 1 + k = k + n + 1 by omega]
              rw [hfac]
              have hg : ∑ k ∈ Finset.range M, r ^ k ≤ 2 := by
                have h1 := ((summable_geometric_of_lt_one hr0.le (by linarith : r < 1)).sum_le_tsum (Finset.range M)
                  (fun _ _ => pow_nonneg hr0.le _)).trans_eq (tsum_geometric_of_lt_one hr0.le (by linarith : r < 1))
                have : (1 - r)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
                linarith
              nlinarith [pow_nonneg hr0.le (n + 1)]
            linarith [hpl.1]
          have hlim : Filter.Tendsto (fun M : ℕ => ∏ k ∈ Finset.range M, (1 - r ^ (k + n + 1)))
              Filter.atTop (nhds (∏' k : ℕ, (1 - r ^ (k + n + 1)))) :=
            htail_m.hasProd.tendsto_prod_nat
          exact ⟨ge_of_tendsto hlim (Filter.Eventually.of_forall fun M => (hfin M).1),
                 le_of_tendsto hlim (Filter.Eventually.of_forall fun M => (hfin M).2)⟩
        have hPeval_bd : 0 ≤ (∏ k ∈ Finset.range n, (1 - r ^ (k + 1))) ^ K ∧
            (∏ k ∈ Finset.range n, (1 - r ^ (k + 1))) ^ K ≤ 1 := by
          refine ⟨pow_nonneg (Finset.prod_nonneg fun k _ => sub_nonneg.mpr (pow_le_one₀ hr0.le (by linarith))) K,
            pow_le_one₀ (Finset.prod_nonneg fun k _ => sub_nonneg.mpr (pow_le_one₀ hr0.le (by linarith)))
              ((hprod_lb n (fun k => r ^ (k + 1)) (fun k => ⟨pow_nonneg hr0.le _, pow_le_one₀ hr0.le (by linarith)⟩)).2)⟩
        have htailK_bd : 1 - 2 * (K : ℝ) * r ^ (n + 1) ≤ (∏' k : ℕ, (1 - r ^ (k + n + 1))) ^ K ∧
            (∏' k : ℕ, (1 - r ^ (k + n + 1))) ^ K ≤ 1 := by
          refine ⟨?_, pow_le_one₀ ((by have := htail_bd.1; have : r ^ (n + 1) ≤ 1 / 2 :=
              (pow_le_pow_of_le_one hr0.le (by linarith) (Nat.succ_pos n)).trans ((pow_one r).le.trans hr1); linarith)) htail_bd.2⟩
          have hb := hbern K (2 * r ^ (n + 1)) (by positivity) (by
            have : r ^ (n + 1) ≤ 1 / 2 := (pow_le_pow_of_le_one hr0.le (by linarith) (Nat.succ_pos n)).trans ((pow_one r).le.trans hr1)
            linarith)
          have hpow_le : (1 - 2 * r ^ (n + 1)) ^ K ≤ (∏' k : ℕ, (1 - r ^ (k + n + 1))) ^ K :=
            pow_le_pow_left₀ (by have : r ^ (n + 1) ≤ 1 / 2 :=
              (pow_le_pow_of_le_one hr0.le (by linarith) (Nat.succ_pos n)).trans ((pow_one r).le.trans hr1); linarith) htail_bd.1 K
          linarith
        have hRHS_err1 : |(∏' k : ℕ, (1 - r ^ (k + 1))) ^ K - (∏ k ∈ Finset.range n, (1 - r ^ (k + 1))) ^ K| ≤
            2 * (K : ℝ) * r ^ (d + 1) := by
          rw [hprod_split, mul_pow]
          have hsub : (∏ k ∈ Finset.range n, (1 - r ^ (k + 1))) ^ K * (∏' k : ℕ, (1 - r ^ (k + n + 1))) ^ K -
              (∏ k ∈ Finset.range n, (1 - r ^ (k + 1))) ^ K =
              -((∏ k ∈ Finset.range n, (1 - r ^ (k + 1))) ^ K * (1 - (∏' k : ℕ, (1 - r ^ (k + n + 1))) ^ K)) := by ring
          rw [hsub, abs_neg, abs_mul, abs_of_nonneg hPeval_bd.1, abs_of_nonneg (sub_nonneg.mpr htailK_bd.2)]
          have hr_pow : r ^ (n + 1) ≤ r ^ (d + 1) := pow_le_pow_of_le_one hr0.le (by linarith) (by omega)
          nlinarith [hPeval_bd.2, htailK_bd.1]
        have hRHS_err2 : |(∏ k ∈ Finset.range n, (1 - r ^ (k + 1))) ^ K -
            ∑ j ∈ Finset.range (d + 1), (P.coeff j : ℝ) * r ^ j| ≤ C_P * r ^ (d + 1) := by
          rw [hPeval_eq]
          let Ndeg := max (P.natDegree + 1) (d + 1)
          have h1 : ∑ j ∈ Finset.range (P.natDegree + 1), (P.coeff j : ℝ) * r ^ j =
              ∑ j ∈ Finset.range Ndeg, (P.coeff j : ℝ) * r ^ j :=
            Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun j hj hnot => by
              have : P.natDegree < j := by simp only [Finset.mem_range] at hnot; omega
              rw [Polynomial.coeff_eq_zero_of_natDegree_lt this]; simp
          have h2 : ∑ j ∈ Finset.range Ndeg, (P.coeff j : ℝ) * r ^ j -
              ∑ j ∈ Finset.range (d + 1), (P.coeff j : ℝ) * r ^ j =
              ∑ j ∈ Finset.range Ndeg \ Finset.range (d + 1), (P.coeff j : ℝ) * r ^ j := by
            rw [← Finset.sum_sdiff (Finset.range_mono (le_max_right _ _))]; ring
          rw [h1, h2]
          calc |∑ j ∈ Finset.range Ndeg \ Finset.range (d + 1), (P.coeff j : ℝ) * r ^ j|
              ≤ ∑ j ∈ Finset.range Ndeg \ Finset.range (d + 1), |(P.coeff j : ℝ) * r ^ j| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ j ∈ Finset.range Ndeg \ Finset.range (d + 1), |(P.coeff j : ℝ)| * r ^ (d + 1) := by
                refine Finset.sum_le_sum fun j hj => ?_
                have hge : d + 1 ≤ j := by
                  have := (Finset.mem_sdiff.mp hj).2; simp only [Finset.mem_range] at this; omega
                rw [abs_mul, abs_of_nonneg (pow_nonneg hr0.le _)]
                exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0.le (by linarith) hge) (abs_nonneg _)
            _ ≤ ∑ j ∈ Finset.range (P.natDegree + 1), |(P.coeff j : ℝ)| * r ^ (d + 1) := by
                refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset) (fun _ _ _ => by positivity)).trans_eq ?_
                symm; exact Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun j _ hnot => by
                  have : P.natDegree < j := by simp only [Finset.mem_range] at hnot; omega
                  rw [Polynomial.coeff_eq_zero_of_natDegree_lt this]; simp
            _ = C_P * r ^ (d + 1) := (Finset.sum_mul _ _ _).symm
        have hLHS_s : Summable (fun j : ℕ => (OMA.S_mo_200951_c2.hookSum ((t ^ 2 : ℕ) : ℚ) j : ℝ) * r ^ j) :=
          hhs_sum.of_norm_bounded fun j => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hr0.le _)]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0.le hr1 j) (abs_nonneg _)
        have hLHS_err : |(∑' j : ℕ, (OMA.S_mo_200951_c2.hookSum ((t ^ 2 : ℕ) : ℚ) j : ℝ) * r ^ j) -
            ∑ j ∈ Finset.range (d + 1), (OMA.S_mo_200951_c2.hookSum ((t ^ 2 : ℕ) : ℚ) j : ℝ) * r ^ j| ≤
            C_L * r ^ (d + 1) := by
          have hLHS_s' : Summable (fun j : ℕ => hS j * r ^ j) := hLHS_s.congr fun j => by rw [hhS_eq j]
          have hsp := hLHS_s'.sum_add_tsum_nat_add (d + 1)
          have heq_sub : (∑' j : ℕ, (OMA.S_mo_200951_c2.hookSum ((t ^ 2 : ℕ) : ℚ) j : ℝ) * r ^ j) -
              ∑ j ∈ Finset.range (d + 1), (OMA.S_mo_200951_c2.hookSum ((t ^ 2 : ℕ) : ℚ) j : ℝ) * r ^ j =
              ∑' m : ℕ, hS (m + (d + 1)) * r ^ (m + (d + 1)) := by
            simp_rw [← hhS_eq]; linarith [hsp]
          rw [heq_sub]
          have hhs_sum' : Summable (fun j : ℕ => |hS j| * (1 / 2 : ℝ) ^ j) := hhs_sum.congr fun j => by rw [hhS_eq j]
          have hsh_abs : Summable (fun m : ℕ => |hS (m + (d + 1))| * (1 / 2 : ℝ) ^ (m + (d + 1))) :=
            (summable_nat_add_iff (f := fun j : ℕ => |hS j| * (1 / 2 : ℝ) ^ j) (d + 1)).mpr hhs_sum'
          have hsh_n : Summable (fun m : ℕ => ‖hS (m + (d + 1)) * r ^ (m + (d + 1))‖) :=
            ((summable_nat_add_iff (f := fun j : ℕ => hS j * r ^ j) (d + 1)).mpr hLHS_s').norm
          have hbd_m : ∀ m : ℕ,
              ‖hS (m + (d + 1)) * r ^ (m + (d + 1))‖ ≤
                (2 * r) ^ (d + 1) * (|hS (m + (d + 1))| * (1 / 2 : ℝ) ^ (m + (d + 1))) := by
            intro m
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hr0.le _)]
            have hpow_bd : r ^ (m + (d + 1)) ≤ (2 * r) ^ (d + 1) * (1 / 2 : ℝ) ^ (m + (d + 1)) := by
              rw [pow_add r m (d + 1), pow_add (1 / 2 : ℝ) m (d + 1)]
              have hcancel : (2 * r) ^ (d + 1) * (1 / 2 : ℝ) ^ (d + 1) = r ^ (d + 1) := by
                rw [← mul_pow]; congr 1; ring
              rw [show (2 * r) ^ (d + 1) * ((1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ (d + 1)) =
                (1 / 2 : ℝ) ^ m * ((2 * r) ^ (d + 1) * (1 / 2 : ℝ) ^ (d + 1)) by ring, hcancel]
              exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr0.le hr1 m) (pow_nonneg hr0.le _)
            calc |hS (m + (d + 1))| * r ^ (m + (d + 1))
                ≤ |hS (m + (d + 1))| * ((2 * r) ^ (d + 1) * (1 / 2 : ℝ) ^ (m + (d + 1))) :=
                  mul_le_mul_of_nonneg_left hpow_bd (abs_nonneg _)
              _ = (2 * r) ^ (d + 1) * (|hS (m + (d + 1))| * (1 / 2 : ℝ) ^ (m + (d + 1))) := by ring
          calc |∑' m : ℕ, hS (m + (d + 1)) * r ^ (m + (d + 1))|
              ≤ ∑' m : ℕ, ‖hS (m + (d + 1)) * r ^ (m + (d + 1))‖ :=
                norm_tsum_le_tsum_norm hsh_n
            _ ≤ ∑' m : ℕ, (2 * r) ^ (d + 1) * (|hS (m + (d + 1))| * (1 / 2 : ℝ) ^ (m + (d + 1))) :=
                Summable.tsum_le_tsum hbd_m hsh_n (hsh_abs.mul_left _)
            _ = C_L * r ^ (d + 1) := by rw [tsum_mul_left, mul_pow]; dsimp only [C_L]; ring
        have hprev : ∑ j ∈ Finset.range (d + 1), (OMA.S_mo_200951_c2.hookSum ((t ^ 2 : ℕ) : ℚ) j : ℝ) * r ^ j -
            ∑ j ∈ Finset.range (d + 1), (P.coeff j : ℝ) * r ^ j =
            ((OMA.S_mo_200951_c2.hookSum ((t ^ 2 : ℕ) : ℚ) d : ℝ) - (P.coeff d : ℝ)) * r ^ d := by
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
          have hmatch : ∑ j ∈ Finset.range d, (OMA.S_mo_200951_c2.hookSum ((t ^ 2 : ℕ) : ℚ) j : ℝ) * r ^ j =
              ∑ j ∈ Finset.range d, (P.coeff j : ℝ) * r ^ j :=
            Finset.sum_congr rfl fun j hj => by
              have hjd : j < d := Finset.mem_range.mp hj
              rw [ih j hjd (by omega)]
          rw [hmatch]; ring
        have hcomb : |((OMA.S_mo_200951_c2.hookSum ((t ^ 2 : ℕ) : ℚ) d : ℝ) - (P.coeff d : ℝ)) * r ^ d| ≤ C * r ^ (d + 1) := by
          rw [← hprev]
          have htri : ∑ j ∈ Finset.range (d + 1), (OMA.S_mo_200951_c2.hookSum ((t ^ 2 : ℕ) : ℚ) j : ℝ) * r ^ j -
              ∑ j ∈ Finset.range (d + 1), (P.coeff j : ℝ) * r ^ j =
              ((∑ j ∈ Finset.range (d + 1), (OMA.S_mo_200951_c2.hookSum ((t ^ 2 : ℕ) : ℚ) j : ℝ) * r ^ j) -
               (∑' j : ℕ, (OMA.S_mo_200951_c2.hookSum ((t ^ 2 : ℕ) : ℚ) j : ℝ) * r ^ j)) +
              ((∏' k : ℕ, (1 - r ^ (k + 1))) ^ K - (∏ k ∈ Finset.range n, (1 - r ^ (k + 1))) ^ K) +
              ((∏ k ∈ Finset.range n, (1 - r ^ (k + 1))) ^ K - ∑ j ∈ Finset.range (d + 1), (P.coeff j : ℝ) * r ^ j) := by
            rw [hid]; ring
          rw [htri]
          have ha1 := abs_add_le
            (((∑ j ∈ Finset.range (d + 1), (OMA.S_mo_200951_c2.hookSum ((t ^ 2 : ℕ) : ℚ) j : ℝ) * r ^ j) -
              (∑' j : ℕ, (OMA.S_mo_200951_c2.hookSum ((t ^ 2 : ℕ) : ℚ) j : ℝ) * r ^ j)) +
             ((∏' k : ℕ, (1 - r ^ (k + 1))) ^ K - (∏ k ∈ Finset.range n, (1 - r ^ (k + 1))) ^ K))
            ((∏ k ∈ Finset.range n, (1 - r ^ (k + 1))) ^ K - ∑ j ∈ Finset.range (d + 1), (P.coeff j : ℝ) * r ^ j)
          have ha2 := abs_add_le
            ((∑ j ∈ Finset.range (d + 1), (OMA.S_mo_200951_c2.hookSum ((t ^ 2 : ℕ) : ℚ) j : ℝ) * r ^ j) -
              (∑' j : ℕ, (OMA.S_mo_200951_c2.hookSum ((t ^ 2 : ℕ) : ℚ) j : ℝ) * r ^ j))
            ((∏' k : ℕ, (1 - r ^ (k + 1))) ^ K - (∏ k ∈ Finset.range n, (1 - r ^ (k + 1))) ^ K)
          rw [abs_sub_comm] at hLHS_err
          calc _ ≤ _ := ha1
            _ ≤ _ := add_le_add ha2 le_rfl
            _ ≤ (C_L * r ^ (d + 1) + 2 * (K : ℝ) * r ^ (d + 1)) + C_P * r ^ (d + 1) :=
                add_le_add (add_le_add hLHS_err hRHS_err1) hRHS_err2
            _ = C * r ^ (d + 1) := by dsimp only [C]; ring
        rw [abs_mul, abs_of_nonneg (pow_nonneg hr0.le _), pow_succ r d] at hcomb
        exact le_of_mul_le_mul_right (by linarith [hcomb] :
          |(OMA.S_mo_200951_c2.hookSum ((t ^ 2 : ℕ) : ℚ) d : ℝ) - (P.coeff d : ℝ)| * r ^ d ≤ (C * r) * r ^ d)
          (pow_pos hr0 d)
      -- Deduce equality from |diff| ≤ C * r for all r ∈ (0, 1/2]
      have hdiff0 : (OMA.S_mo_200951_c2.hookSum ((t ^ 2 : ℕ) : ℚ) d : ℝ) - (P.coeff d : ℝ) = 0 := by
        by_contra hne
        have hpos : 0 < |(OMA.S_mo_200951_c2.hookSum ((t ^ 2 : ℕ) : ℚ) d : ℝ) - (P.coeff d : ℝ)| := abs_pos.mpr hne
        have hC_nn : 0 ≤ C := by
          dsimp only [C, C_P, C_L]
          exact add_nonneg (add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
            (mul_nonneg (by positivity) (tsum_nonneg fun _ => by positivity))
        let r : ℝ := min (1 / 2) (|(OMA.S_mo_200951_c2.hookSum ((t ^ 2 : ℕ) : ℚ) d : ℝ) - (P.coeff d : ℝ)| / (2 * (C + 1)))
        have hr0 : 0 < r := lt_min (by norm_num) (div_pos hpos (by linarith))
        have hr1 : r ≤ 1 / 2 := min_le_left _ _
        have hr2 : r ≤ |(OMA.S_mo_200951_c2.hookSum ((t ^ 2 : ℕ) : ℚ) d : ℝ) - (P.coeff d : ℝ)| / (2 * (C + 1)) := min_le_right _ _
        have h1 := hbd r hr0 hr1
        have h2 : C * r < |(OMA.S_mo_200951_c2.hookSum ((t ^ 2 : ℕ) : ℚ) d : ℝ) - (P.coeff d : ℝ)| := by
          calc C * r ≤ (C + 1) * r := mul_le_mul_of_nonneg_right (by linarith) hr0.le
            _ ≤ (C + 1) * (|(OMA.S_mo_200951_c2.hookSum ((t ^ 2 : ℕ) : ℚ) d : ℝ) - (P.coeff d : ℝ)| / (2 * (C + 1))) :=
                mul_le_mul_of_nonneg_left hr2 (by linarith)
            _ = |(OMA.S_mo_200951_c2.hookSum ((t ^ 2 : ℕ) : ℚ) d : ℝ) - (P.coeff d : ℝ)| / 2 := by
                field_simp [show C + 1 ≠ 0 by linarith]
            _ < |(OMA.S_mo_200951_c2.hookSum ((t ^ 2 : ℕ) : ℚ) d : ℝ) - (P.coeff d : ℝ)| := by linarith
        linarith
      have : (P.coeff d : ℝ) = (OMA.S_mo_200951_c2.hookSum ((t ^ 2 : ℕ) : ℚ) d : ℝ) := by linarith
      exact_mod_cast this
  exact hind n le_rfl

end Macdonald


namespace PolyInterp

open Polynomial
open scoped BigOperators

/-- `genBinom (m : ℚ) j = (m.choose j : ℚ)` for natural `m`. -/
lemma genBinom_natCast (m j : ℕ) :
    OMA.S_mo_200951_c2.genBinom (m : ℚ) j = (m.choose j : ℚ) := by
  dsimp only [OMA.S_mo_200951_c2.genBinom]
  have hprod : ∏ r ∈ Finset.range j, ((m : ℚ) - (r : ℚ)) = (m.descFactorial j : ℚ) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    by_cases hjm : j ≤ m
    · apply Finset.prod_congr rfl; intro r hr
      rw [Nat.cast_sub (by have := Finset.mem_range.mp hr; omega)]
    · have hmem : m ∈ Finset.range j := Finset.mem_range.mpr (by omega)
      rw [Finset.prod_eq_zero hmem (by simp), Finset.prod_eq_zero hmem (by simp)]
  have hdiv : (m.descFactorial j : ℚ) / (j.factorial : ℚ) = (m.choose j : ℚ) := by
    have hch := Nat.choose_eq_descFactorial_div_factorial m j
    have hdvd : j.factorial ∣ m.descFactorial j := Nat.factorial_dvd_descFactorial m j
    have hne : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    rw [div_eq_iff hne]
    have hmul : m.choose j * j.factorial = m.descFactorial j := by rw [hch, Nat.div_mul_cancel hdvd]
    exact_mod_cast hmul.symm
  rw [hprod, hdiv]

/-- For natural `β ≥ 1`, `eulerPowTrunc (β : ℚ) n` agrees with `∏_{k=1}^n (1 - X^k)^(β - 1)` on coeffs `≤ n`. -/
lemma eulerPowTrunc_natCast_coeff_eq {β n d : ℕ} (hβ : 1 ≤ β) (hd : d ≤ n) :
    (OMA.S_mo_200951_c2.eulerPowTrunc (β : ℚ) n).coeff d =
      (∏ k ∈ Finset.Icc 1 n, (1 - (X : ℚ[X]) ^ k) ^ (β - 1)).coeff d := by
  dsimp only [OMA.S_mo_200951_c2.eulerPowTrunc]
  have hcast : (β : ℚ) - 1 = ((β - 1 : ℕ) : ℚ) := by rw [Nat.cast_sub hβ]; norm_num
  have hcongr : ∀ {f₁ f₂ g₁ g₂ : ℚ[X]},
      (∀ e ≤ n, f₁.coeff e = f₂.coeff e) → (∀ e ≤ n, g₁.coeff e = g₂.coeff e) →
      ∀ e ≤ n, (f₁ * g₁).coeff e = (f₂ * g₂).coeff e := by
    intro f₁ f₂ g₁ g₂ hf hg e he
    rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
    apply Finset.sum_congr rfl; rintro ⟨a, b⟩ hab
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    rw [hf a (by omega), hg b (by omega)]
  have hprod_congr : ∀ (s : Finset ℕ) (F G : ℕ → ℚ[X]),
      (∀ k ∈ s, ∀ e ≤ n, (F k).coeff e = (G k).coeff e) →
      ∀ e ≤ n, (∏ k ∈ s, F k).coeff e = (∏ k ∈ s, G k).coeff e := by
    intro s F G hFG
    induction s using Finset.induction_on with
    | empty => intro e _; rfl
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact hcongr (hFG a (Finset.mem_insert_self a s))
        (ih (fun k hk => hFG k (Finset.mem_insert_of_mem hk)))
  refine hprod_congr (Finset.Icc 1 n) _ _ ?_ d hd
  intro k hk e he
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  rw [show (1 - (X : ℚ[X]) ^ k) ^ (β - 1) = ((-(X : ℚ[X]) ^ k) + 1) ^ (β - 1) by ring, add_pow]
  simp only [one_pow, mul_one, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow]
  have hsum_rhs : ∑ j ∈ Finset.range (β - 1 + 1),
      ((-(X : ℚ[X]) ^ k) ^ j * C ((β - 1).choose j : ℚ)).coeff e =
      ∑ j ∈ Finset.range (β - 1 + 1),
        (-1 : ℚ) ^ j * ((β - 1).choose j : ℚ) * (if e = k * j then 1 else 0) := by
    apply Finset.sum_congr rfl; intro j _
    rw [neg_pow, show ((X : ℚ[X]) ^ k) ^ j = X ^ (k * j) by rw [← pow_mul],
        show (-1 : ℚ[X]) ^ j * X ^ (k * j) * C ((β - 1).choose j : ℚ) =
          C ((-1 : ℚ) ^ j * ((β - 1).choose j : ℚ)) * X ^ (k * j) by simp [map_mul, map_pow]; ring,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  simp_rw [← Polynomial.C_eq_natCast]; rw [hsum_rhs]
  have hterm : ∀ j : ℕ,
      (-1 : ℚ) ^ j * OMA.S_mo_200951_c2.genBinom ((β : ℚ) - 1) j * (if e = k * j then (1 : ℚ) else 0) =
      (-1 : ℚ) ^ j * ((β - 1).choose j : ℚ) * (if e = k * j then (1 : ℚ) else 0) := by
    intro j; rw [hcast, genBinom_natCast]
  simp_rw [hterm]
  have hL : ∑ x ∈ Finset.range (n + 1), (-1 : ℚ) ^ x * ((β - 1).choose x : ℚ) * (if e = k * x then 1 else 0) =
      ∑ x ∈ Finset.range (min (n + 1) (β - 1 + 1)), (-1 : ℚ) ^ x * ((β - 1).choose x : ℚ) * (if e = k * x then 1 else 0) :=
    (Finset.sum_subset (Finset.range_mono (min_le_left _ _)) fun j hj hnot => by
      simp only [Finset.mem_range] at hj hnot
      have hj_gt : β - 1 < j := by omega
      rw [Nat.choose_eq_zero_of_lt hj_gt]; simp).symm
  have hR : ∑ x ∈ Finset.range (β - 1 + 1), (-1 : ℚ) ^ x * ((β - 1).choose x : ℚ) * (if e = k * x then 1 else 0) =
      ∑ x ∈ Finset.range (min (n + 1) (β - 1 + 1)), (-1 : ℚ) ^ x * ((β - 1).choose x : ℚ) * (if e = k * x then 1 else 0) :=
    (Finset.sum_subset (Finset.range_mono (min_le_right _ _)) fun j hj hnot => by
      simp only [Finset.mem_range] at hj hnot
      have hj_gt : n < j := by omega
      rw [if_neg (by nlinarith), mul_zero]).symm
  exact hL.trans hR.symm

/-- Generalized binomial polynomial in `β`: `∏_{r=0}^{j-1} (X - 1 - r) / j!`. -/
noncomputable def genBinomPoly (j : ℕ) : ℚ[X] :=
  C ((j.factorial : ℚ)⁻¹) * ∏ r ∈ Finset.range j, (X - 1 - C (r : ℚ))

lemma eval_genBinomPoly (β : ℚ) (j : ℕ) :
    (genBinomPoly j).eval β = OMA.S_mo_200951_c2.genBinom (β - 1) j := by
  dsimp only [genBinomPoly, OMA.S_mo_200951_c2.genBinom]
  rw [eval_mul, eval_C, eval_prod, div_eq_inv_mul]
  congr 1; apply Finset.prod_congr rfl; intro r _; simp

/-- Polynomial in `β` whose evaluation at `β` is `(eulerPowTrunc β n).coeff n`. -/
noncomputable def lhsPoly (n : ℕ) : ℚ[X] :=
  (∏ k ∈ Finset.Icc 1 n,
    ∑ j ∈ Finset.range (n + 1),
      C (C ((-1 : ℚ) ^ j) * genBinomPoly j) * (X : ℚ[X][X]) ^ (k * j)).coeff n

lemma eval_lhsPoly (β : ℚ) (n : ℕ) :
    (lhsPoly n).eval β = (OMA.S_mo_200951_c2.eulerPowTrunc β n).coeff n := by
  dsimp only [lhsPoly, OMA.S_mo_200951_c2.eulerPowTrunc]
  change (Polynomial.evalRingHom β) _ = _
  rw [← Polynomial.coeff_map]
  congr 1
  rw [Polynomial.map_prod]
  apply Finset.prod_congr rfl; intro k _
  rw [Polynomial.map_sum]
  apply Finset.sum_congr rfl; intro j _
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
  congr 2
  change ((C ((-1 : ℚ) ^ j) * genBinomPoly j)).eval β = _
  rw [eval_mul, eval_C, eval_genBinomPoly]

/-- Polynomial in `β` whose evaluation at `β` is `hookSum β n`. -/
noncomputable def rhsPoly (n : ℕ) : ℚ[X] :=
  ∑ p : Nat.Partition n,
    let l := p.parts.sort (fun a b => b ≤ a)
    ∏ i ∈ Finset.range l.length, ∏ j ∈ Finset.range (l.getD i 0),
      (1 - X * C (((OMA.S_mo_200951_c2.hook l i j : ℚ) ^ 2)⁻¹))

lemma eval_rhsPoly (β : ℚ) (n : ℕ) :
    (rhsPoly n).eval β = OMA.S_mo_200951_c2.hookSum β n := by
  dsimp only [rhsPoly, OMA.S_mo_200951_c2.hookSum, OMA.S_mo_200951_c2.cellProd]
  rw [eval_finsetSum]
  apply Finset.sum_congr rfl; intro p _
  rw [eval_prod]
  apply Finset.prod_congr rfl; intro i _
  rw [eval_prod]
  apply Finset.prod_congr rfl; intro j _
  simp only [eval_sub, eval_one, eval_mul, eval_X, eval_C, div_eq_mul_inv]

/-- `hookSum 1 n = if n = 0 then 1 else 0` (every nonempty partition has a corner cell of hook length `1`). -/
lemma hookSum_one (n : ℕ) :
    OMA.S_mo_200951_c2.hookSum 1 n = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst hn
    let p0 : Nat.Partition 0 := ⟨0, fun h => absurd h (Multiset.notMem_zero _), rfl⟩
    have huniq : ∀ p : Nat.Partition 0, p = p0 := fun p => by
      apply Nat.Partition.ext
      change p.parts = 0
      by_contra hne
      obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
      have hpos := p.parts_pos hx
      have hle := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) x hx
      rw [p.parts_sum] at hle; omega
    rw [if_pos rfl]; dsimp only [OMA.S_mo_200951_c2.hookSum]
    rw [Finset.sum_eq_single p0]
    · simp [p0, OMA.S_mo_200951_c2.cellProd]
    · intro p _ hp; exact absurd (huniq p) hp
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hn]; dsimp only [OMA.S_mo_200951_c2.hookSum]
    apply Finset.sum_eq_zero; intro p _
    have htc : ¬ OMA.S_mo_200951_c2_proof.IsTCore 1 (OMA.S_mo_200951_c2_proof.beta (OMA.S_mo_200951_c2_proof.partList p)) := by
      intro h1
      have hM := OMA.S_mo_200951_c2_proof.isBetaBounded_beta (OMA.S_mo_200951_c2_proof.isPartList_partList p)
      have hB := (OMA.S_mo_200951_c2_proof.tCore_iff_coreBeta Nat.one_pos (OMA.S_mo_200951_c2_proof.isBetaBounded_mono hM (by rw [one_mul]))).mp h1
      let c : Fin 1 → ℤ := fun r => OMA.S_mo_200951_c2_proof.chargeOf (OMA.S_mo_200951_c2_proof.runner (OMA.S_mo_200951_c2_proof.beta (OMA.S_mo_200951_c2_proof.partList p)) r)
      have hc0 : c 0 = 0 := by
        have hsum := OMA.S_mo_200951_c2_proof.sum_chargeOf_runner Nat.one_pos (OMA.S_mo_200951_c2_proof.isBetaBounded_mono hM (by rw [one_mul]))
        rw [OMA.S_mo_200951_c2_proof.chargeOf_beta (OMA.S_mo_200951_c2_proof.isPartList_partList p)] at hsum
        simpa [c] using hsum
      have hpl := OMA.S_mo_200951_c2_proof.isPartList_partList p
      have h0_eq : ∀ x : ℤ, OMA.S_mo_200951_c2_proof.beta (OMA.S_mo_200951_c2_proof.partList p) x ↔ OMA.S_mo_200951_c2_proof.beta [] x := by
        intro x
        rw [hB x]; dsimp only [OMA.S_mo_200951_c2_proof.coreBeta]
        have hmod1 : (x % (1 : ℕ)).toNat < 1 := by simp
        have hc0'' : OMA.S_mo_200951_c2_proof.chargeOf (OMA.S_mo_200951_c2_proof.runner (OMA.S_mo_200951_c2_proof.beta (OMA.S_mo_200951_c2_proof.partList p)) ⟨(x % (1 : ℕ)).toNat, hmod1⟩) = 0 := by
          have h0f : (⟨(x % (1 : ℕ)).toNat, hmod1⟩ : Fin 1) = 0 := Fin.eq_zero _
          rw [h0f]; exact hc0
        rw [hc0'']; simp [OMA.S_mo_200951_c2_proof.beta, OMA.S_mo_200951_c2_proof.betaSeq]
        constructor
        · intro hx; exact ⟨(-x - 1).toNat, by omega⟩
        · rintro ⟨i, hi⟩; omega
      obtain ⟨_, _, huniq⟩ := OMA.S_mo_200951_c2_proof.exists_unique_partList_of_beta ⟨_, hM⟩
        (OMA.S_mo_200951_c2_proof.chargeOf_beta hpl)
      have hl_nil : OMA.S_mo_200951_c2_proof.partList p = [] :=
        (huniq _ ⟨hpl, fun _ => Iff.rfl⟩).trans (huniq [] ⟨⟨List.Pairwise.nil, by simp⟩, fun x => (h0_eq x).symm⟩).symm
      have := OMA.S_mo_200951_c2_proof.partList_sum p
      rw [hl_nil, List.sum_nil] at this; exact hn this.symm
    have hz := (OMA.S_mo_200951_c2_proof.cellProd_t_sq_eq_zero_iff Nat.one_pos (OMA.S_mo_200951_c2_proof.isPartList_partList p)).mpr htc
    simpa [OMA.S_mo_200951_c2_proof.partList] using hz

/-- Clause 1: Full Nekrasov-Okounkov formula for all `β : ℚ` and `n : ℕ`. -/
theorem nekrasov_okounkov_rat (β : ℚ) (n : ℕ) :
    (OMA.S_mo_200951_c2.eulerPowTrunc β n).coeff n = OMA.S_mo_200951_c2.hookSum β n := by
  have hpoly : lhsPoly n = rhsPoly n := by
    apply sub_eq_zero.mp
    apply Polynomial.eq_zero_of_infinite_isRoot
    have hsub : Set.range (fun t : ℕ => ((t + 1 : ℕ) : ℚ) ^ 2) ⊆
        {x : ℚ | Polynomial.IsRoot (lhsPoly n - rhsPoly n) x} := by
      rintro _ ⟨t, rfl⟩
      simp only [Set.mem_ofPred_eq, Polynomial.IsRoot.def, eval_sub, sub_eq_zero,
        eval_lhsPoly, eval_rhsPoly]
      have ht1 : 1 ≤ (t + 1) ^ 2 := Nat.one_le_pow 2 (t + 1) (Nat.succ_pos t)
      rw [show (((t + 1 : ℕ) : ℚ) ^ 2) = ((((t + 1) ^ 2 : ℕ) : ℚ)) by push_cast; rfl,
          eulerPowTrunc_natCast_coeff_eq ht1 le_rfl]
      by_cases ht0 : t = 0
      · subst ht0; simp [hookSum_one, Polynomial.coeff_one]
      · have h2 : 2 ≤ t + 1 := by omega
        exact Macdonald.macdonald_coeff_eq h2 n
    exact (Set.infinite_range_of_injective (fun a b (h : ((a + 1 : ℕ) : ℚ) ^ 2 = ((b + 1 : ℕ) : ℚ) ^ 2) => by
      have hsq : (a + 1) ^ 2 = (b + 1) ^ 2 := by exact_mod_cast h
      nlinarith)).mono hsub
  rw [← eval_lhsPoly, ← eval_rhsPoly, hpoly]

/-- Clause 2: Polynomial specialization for all natural `β ≥ 1` and `n : ℕ`. -/
theorem nekrasov_okounkov_nat (β n : ℕ) (hβ : 1 ≤ β) :
    (∏ k ∈ Finset.Icc 1 n, (1 - (X : ℚ[X]) ^ k) ^ (β - 1)).coeff n =
      OMA.S_mo_200951_c2.hookSum (β : ℚ) n := by
  rw [← eulerPowTrunc_natCast_coeff_eq hβ le_rfl, nekrasov_okounkov_rat]

end PolyInterp

namespace FinalClauses

/-- Clause 3: Euler pentagonal number theorem (`β = 2`). -/
theorem clause3 (n : ℕ) :
    OMA.S_mo_200951_c2.hookSum 2 n = (PowerSeries.pentagonalSeries ℚ).coeff n := by
  have h2 := PolyInterp.nekrasov_okounkov_nat 2 n (by decide)
  norm_num at h2
  rw [← h2]
  have hev := PowerSeries.coeff_prod_one_sub_X_pow_eventually_eq ℚ n
  obtain ⟨s, hs_eq, hs_sub⟩ := (hev.and (Filter.eventually_ge_atTop (Finset.range n))).exists
  have hdrop : ∀ (u : Finset ℕ), (∀ k ∈ u, n ≤ k) → ∀ f : PowerSeries ℚ,
      (f * ∏ k ∈ u, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (k + 1))).coeff n = f.coeff n := by
    intro u
    induction u using Finset.induction_on with
    | empty => intro _ f; simp
    | @insert a u ha ih =>
      intro hu f
      rw [Finset.prod_insert ha, ← mul_assoc, ih (fun k hk => hu k (Finset.mem_insert_of_mem hk))]
      exact CoreGenFun.coeff_mul_one_sub_X_pow_of_ge (hu a (Finset.mem_insert_self a u)) le_rfl
  have hps : (∏ k ∈ Finset.range n, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (k + 1))).coeff n =
      (PowerSeries.pentagonalSeries ℚ).coeff n := by
    rw [← hs_eq]
    have hsplit : (∏ k ∈ s, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (k + 1))) =
        (∏ k ∈ Finset.range n, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (k + 1))) *
        (∏ k ∈ s \ Finset.range n, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (k + 1))) := by
      rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hs_sub]
    rw [hsplit, hdrop (s \ Finset.range n) (fun k hk => by
      have := (Finset.mem_sdiff.mp hk).2; simp only [Finset.mem_range] at this; omega)]
  rw [← hps]
  have hcast : ((∏ k ∈ Finset.Icc 1 n, (1 - (Polynomial.X : Polynomial ℚ) ^ k) : Polynomial ℚ) : PowerSeries ℚ) =
      ∏ k ∈ Finset.range n, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (k + 1)) := by
    change (Polynomial.coeToPowerSeries.ringHom : Polynomial ℚ →+* PowerSeries ℚ) (∏ k ∈ Finset.Icc 1 n, (1 - (Polynomial.X : Polynomial ℚ) ^ k)) = _
    rw [map_prod]
    refine Finset.prod_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
    · intro k₁ h₁ k₂ h₂ heq; simp only [Finset.mem_Icc] at h₁ h₂; omega
    · intro j hj; simp only [Finset.mem_range] at hj
      exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk; simp only [Finset.mem_Icc] at hk
      rw [show k - 1 + 1 = k by omega]; simp
  rw [← Polynomial.coeff_coe, hcast]

/-- Clause 4: Jacobi cube identity (`β = 4`), via `t = 2` `coreFinset` bijection. -/
theorem clause4 (n : ℕ) :
    OMA.S_mo_200951_c2.hookSum 4 n =
      ∑ k ∈ Finset.range (n + 1),
        if k * (k + 1) / 2 = n then (-1 : ℚ) ^ k * (2 * (k : ℚ) + 1) else 0 := by
  have h := hookSum_t_sq_eq_core_sum (t := 2) (by decide) n
  norm_num at h; rw [h]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  refine Finset.sum_bij (fun c _ => if 0 ≤ c 1 then (2 * c 1).toNat else (2 * (-c 1) - 1).toNat) ?_ ?_ ?_ ?_
  · intro c hc
    obtain ⟨hsum, hw⟩ := (mem_coreFinset_iff (by decide : 0 < 2) c).mp hc
    have hc0 : c 0 = -c 1 := by
      have : c 0 + c 1 = 0 := by simpa [Fin.sum_univ_two] using hsum
      omega
    have hw_eq : coreQuadWt c = c 1 * (2 * c 1 + 1) := by
      have h2 := coreQuadWt_eq_sum c hsum
      simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, hc0] at h2
      have hd1 : (2 : ℤ) ∣ c 1 * (c 1 - 1) := by
        have : c 1 % 2 = 0 ∨ c 1 % 2 = 1 := by omega
        rcases this with hr | hr <;> exact Int.dvd_of_emod_eq_zero (by
          have hd : c 1 = 2 * (c 1 / 2) + c 1 % 2 := (Int.mul_ediv_add_emod (c 1) 2).symm
          rw [hd, hr]; ring_nf; omega)
      have hd2 : (2 : ℤ) ∣ (-c 1) * (-c 1 - 1) := by
        have : (-c 1) % 2 = 0 ∨ (-c 1) % 2 = 1 := by omega
        rcases this with hr | hr <;> exact Int.dvd_of_emod_eq_zero (by
          have hd : (-c 1) = 2 * ((-c 1) / 2) + (-c 1) % 2 := (Int.mul_ediv_add_emod (-c 1) 2).symm
          rw [hd, hr]; ring_nf; omega)
      rw [h2]
      have hmul2 : 2 * (2 * ((-c 1) * (-c 1 - 1)) / 2 + 0 * -c 1 + (2 * (c 1 * (c 1 - 1)) / 2 + 1 * c 1)) =
          2 * (c 1 * (2 * c 1 + 1)) := by
        rw [Int.mul_ediv_assoc 2 hd2, Int.mul_ediv_assoc 2 hd1,
            Int.mul_ediv_cancel' hd2, Int.mul_ediv_cancel' hd1]; ring
      push_cast; linarith
    simp only [Finset.mem_filter, Finset.mem_range]
    split_ifs with hge
    · set k := (2 * c 1).toNat
      have hk : (k : ℤ) = 2 * c 1 := Int.toNat_of_nonneg (by omega)
      have htri : k * (k + 1) / 2 = n := by
        have hZ : (k : ℤ) * ((k : ℤ) + 1) = 2 * (n : ℤ) := by nlinarith
        have hN : k * (k + 1) = 2 * n := by exact_mod_cast hZ
        omega
      exact ⟨by nlinarith, htri⟩
    · set k := (2 * (-c 1) - 1).toNat
      have hk : (k : ℤ) = 2 * (-c 1) - 1 := Int.toNat_of_nonneg (by omega)
      have htri : k * (k + 1) / 2 = n := by
        have hZ : (k : ℤ) * ((k : ℤ) + 1) = 2 * (n : ℤ) := by nlinarith
        have hN : k * (k + 1) = 2 * n := by exact_mod_cast hZ
        omega
      exact ⟨by nlinarith, htri⟩
  · intro c₁ h₁ c₂ h₂ heq
    have hs1 : c₁ 0 = -c₁ 1 := by
      have := (mem_coreFinset_iff (by decide : 0 < 2) c₁).mp h₁ |>.1
      simp [Fin.sum_univ_two] at this; omega
    have hs2 : c₂ 0 = -c₂ 1 := by
      have := (mem_coreFinset_iff (by decide : 0 < 2) c₂).mp h₂ |>.1
      simp [Fin.sum_univ_two] at this; omega
    have hc1 : c₁ 1 = c₂ 1 := by
      split_ifs at heq <;> omega
    ext i; fin_cases i
    · simp [hs1, hs2, hc1]
    · exact hc1
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    let m : ℤ := if Even k then ((k / 2 : ℕ) : ℤ) else -((k / 2 + 1 : ℕ) : ℤ)
    let c : Fin 2 → ℤ := fun i => if i = 0 then -m else m
    refine ⟨c, ?_, ?_⟩
    · apply (mem_coreFinset_iff (by decide : 0 < 2) c).mpr
      refine ⟨by simp [Fin.sum_univ_two, c], ?_⟩
      have h2 := coreQuadWt_eq_sum c (by simp [Fin.sum_univ_two, c])
      simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, c, if_true, if_neg (by decide : (1 : Fin 2) ≠ 0)] at h2
      have hd1 : (2 : ℤ) ∣ m * (m - 1) := by
        have : m % 2 = 0 ∨ m % 2 = 1 := by omega
        rcases this with hr | hr <;> exact Int.dvd_of_emod_eq_zero (by
          have hd : m = 2 * (m / 2) + m % 2 := (Int.mul_ediv_add_emod m 2).symm
          rw [hd, hr]; ring_nf; omega)
      have hd2 : (2 : ℤ) ∣ (-m) * (-m - 1) := by
        have : (-m) % 2 = 0 ∨ (-m) % 2 = 1 := by omega
        rcases this with hr | hr <;> exact Int.dvd_of_emod_eq_zero (by
          have hd : (-m) = 2 * ((-m) / 2) + (-m) % 2 := (Int.mul_ediv_add_emod (-m) 2).symm
          rw [hd, hr]; ring_nf; omega)
      have hm_eq : m * (2 * m + 1) = (n : ℤ) := by
        have htri := hk.2
        have heven_tri : 2 ∣ k * (k + 1) := by
          rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
          · exact ⟨j * (2 * j + 1), by subst hj; ring⟩
          · exact ⟨(2 * j + 1) * (j + 1), by subst hj; ring⟩
        have h2tri : k * (k + 1) = 2 * n := by
          rw [← htri]; exact (Nat.mul_div_cancel' heven_tri).symm
        rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
        · have : Even k := ⟨j, hj⟩
          simp only [m, if_pos this, show k / 2 = j by omega]
          have : 2 * j * (2 * j + 1) = 2 * n := by subst hj; linarith
          exact_mod_cast (by nlinarith : (j : ℤ) * (2 * (j : ℤ) + 1) = (n : ℤ))
        · have : ¬ Even k := by intro ⟨j', hj'⟩; omega
          simp only [m, if_neg this, show k / 2 = j by omega]
          have : (2 * j + 1) * (2 * j + 2) = 2 * n := by subst hj; linarith
          have hZ : ((2 * j + 1 : ℕ) : ℤ) * ((2 * j + 2 : ℕ) : ℤ) = 2 * (n : ℤ) := by exact_mod_cast this
          have hZ' : ((2 * j + 1 : ℤ)) * (2 * j + 2 : ℤ) = 2 * (n : ℤ) := by exact_mod_cast this
          push_cast; nlinarith
      rw [h2, ← hm_eq]
      have hmul2 : 2 * (2 * ((-m) * (-m - 1)) / 2 + 0 * -m + (2 * (m * (m - 1)) / 2 + 1 * m)) =
          2 * (m * (2 * m + 1)) := by
        rw [Int.mul_ediv_assoc 2 hd2, Int.mul_ediv_assoc 2 hd1,
            Int.mul_ediv_cancel' hd2, Int.mul_ediv_cancel' hd1]; ring
      push_cast; linarith
    · simp only [c, if_neg (by decide : (1 : Fin 2) ≠ 0)]
      rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
      · have he : Even k := ⟨j, hj⟩
        simp only [m, if_pos he, show k / 2 = j by omega]; split_ifs <;> omega
      · have ho : ¬ Even k := by intro ⟨j', hj'⟩; omega
        simp only [m, if_neg ho, show k / 2 = j by omega]; split_ifs <;> omega
  · intro c hc
    obtain ⟨hsum, _⟩ := (mem_coreFinset_iff (by decide : 0 < 2) c).mp hc
    have hc0 : c 0 = -c 1 := by
      have : c 0 + c 1 = 0 := by simpa [Fin.sum_univ_two] using hsum
      omega
    dsimp only [coreVandermonde]
    simp only [Fin.prod_univ_two, Fin.val_zero, Fin.val_one, Finset.prod_filter,
      if_neg (by decide : ¬ (0 : ℕ) < 0), if_pos (by decide : (0 : ℕ) < 1),
      if_neg (by decide : ¬ (1 : ℕ) < 0), if_neg (by decide : ¬ (1 : ℕ) < 1),
      mul_one, one_mul, hc0]
    split_ifs with hge
    · set k := (2 * c 1).toNat
      have hk : (k : ℤ) = 2 * c 1 := Int.toNat_of_nonneg (by omega)
      have hev : Even k := ⟨(c 1).toNat, by omega⟩
      rw [hev.neg_one_pow, one_mul]
      have hC : (k : ℚ) = 2 * (c 1 : ℚ) := by exact_mod_cast hk
      rw [hC]; push_cast; ring
    · set k := (2 * (-c 1) - 1).toNat
      have hk : (k : ℤ) = 2 * (-c 1) - 1 := Int.toNat_of_nonneg (by omega)
      have hod : Odd k := ⟨(-c 1 - 1).toNat, by omega⟩
      rw [hod.neg_one_pow, neg_one_mul]
      have hC : (k : ℚ) = 2 * (-(c 1 : ℚ)) - 1 := by exact_mod_cast hk
      rw [hC]; push_cast; ring

/-- Clause 6: Refutation of the misprinted parent `cellSum` identity (at `β = 1, n = 0`). -/
theorem clause6 :
    ¬ (∀ β n : ℕ, 1 ≤ β →
      (∏ k ∈ Finset.Icc 1 n, (1 - (Polynomial.X : Polynomial ℚ) ^ k) ^ (β - 1)).coeff n =
        ∑ p : Nat.Partition n, OMA.S_mo_200951_c2.cellSum (β : ℚ) (p.parts.sort (fun a b => b ≤ a))) := by
  intro h
  have h0 := h 1 0 le_rfl
  simp only [Finset.Icc_eq_empty_of_lt (by decide : 0 < 1), Finset.prod_empty,
    Polynomial.coeff_one_zero] at h0
  have hrhs : ∑ p : Nat.Partition 0, OMA.S_mo_200951_c2.cellSum 1 (p.parts.sort (fun a b => b ≤ a)) = 0 := by
    apply Finset.sum_eq_zero; intro p _
    have hnil : p.parts = 0 := by
      by_contra hne
      obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
      have hpos := p.parts_pos hx
      have hle := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) x hx
      rw [p.parts_sum] at hle; omega
    simp [OMA.S_mo_200951_c2.cellSum]
  push_cast at h0
  linarith

end FinalClauses

/-- Clause 5: Ramanujan tau hook-length formula (`β = 25`). -/
theorem clause5 (n : ℕ) (_hn : 1 ≤ n) :
    (∏ k ∈ Finset.Icc 1 (n - 1), (1 - (Polynomial.X : Polynomial ℚ) ^ k) ^ 24).coeff (n - 1) =
      OMA.S_mo_200951_c2.hookSum 25 (n - 1) :=
  PolyInterp.nekrasov_okounkov_nat 25 (n - 1) (by decide)

end OMA.S_mo_200951_c2_proof

theorem OMA.solution : type_of% @OMA.S_mo_200951_c2.main :=
  ⟨OMA.S_mo_200951_c2_proof.PolyInterp.nekrasov_okounkov_rat,
   OMA.S_mo_200951_c2_proof.PolyInterp.nekrasov_okounkov_nat,
   OMA.S_mo_200951_c2_proof.FinalClauses.clause3,
   OMA.S_mo_200951_c2_proof.FinalClauses.clause4,
   OMA.S_mo_200951_c2_proof.clause5,
   OMA.S_mo_200951_c2_proof.FinalClauses.clause6⟩
