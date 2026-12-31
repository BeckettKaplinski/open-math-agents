import OMAReductions.R_opg_uniquely_hamiltonian_graphs_R1_H4_R2
import Mathlib

/-!
# Regular graphs of degree at least 17 are not uniquely Hamiltonian

Theorem of H. Liu, X. Liu and B. Ning, Every r-regular Hamiltonian graph with r at least 17 contains
a second Hamilton cycle, arXiv 2611.06985 (November 2026). No priority is claimed.

Odd degrees follow from the parity argument of A. G. Thomason. For even degrees a set of vertices is
constructed that is independent in the given cycle and dominates the graph by edges outside the
cycle; by a lemma of C. Thomassen this gives a second Hamilton cycle. The set is built as in the
article: independent random bits on every second vertex of the cycle, with probability 13/40. The
article then uses a theorem of D. G. Harris on the Moser-Tardos algorithm. Here the classical lopsided
local lemma is used in its place, with the same numerical parameters.

Credit: the parity argument and the lemma of Thomassen are adapted from the merged proofs of the
steps R1.H1 and R1.H2 of the same problem (credits there: lzvxck, 27mgz45t8z-svg, drobison00,
bradenchurch, luciusacarr). The rest was written by GPT-6.3 Astra; plan and assembly by
Claude Opus 5.6.
-/

section
namespace UniHam

open Finset

/-- The assignment `ω` is false on `Z` and true on `R`. -/
def Occurs {B : Type} (Z R : Finset B) (ω : B → Bool) : Prop :=
  (∀ b ∈ Z, ω b = false) ∧ ∀ b ∈ R, ω b = true

/-- Two demands disagree at some variable. -/
def Conflict {B : Type} (Z R Z' R' : Finset B) : Prop :=
  (∃ b ∈ Z, b ∈ R') ∨ ∃ b ∈ R, b ∈ Z'

open Classical in
/-- Lopsided local lemma for demands on independent bits, with a bound for further demands. -/
def LocalLaw : Prop :=
  ∀ (B ι : Type) [Fintype B] [Fintype ι] (Z R : ι → Finset B) (μ : ι → ℝ) (p q : ℝ),
    0 < p → 0 < q → p + q = 1 → (∀ i, Disjoint (Z i) (R i)) → (∀ i, 0 ≤ μ i) →
    (∀ i, q ^ (Z i).card * p ^ (R i).card * (1 + μ i) *
      ∏ j ∈ univ.filter (fun j => Conflict (Z i) (R i) (Z j) (R j)), (1 + μ j) ≤ μ i) →
    ∃ w : (B → Bool) → ℝ, (∀ ω, 0 ≤ w ω) ∧ ∑ ω, w ω = 1 ∧
      (∀ ω, w ω ≠ 0 → ∀ i, ¬ Occurs (Z i) (R i) ω) ∧
      ∀ Z' R' : Finset B, Disjoint Z' R' →
        ∑ ω ∈ univ.filter (fun ω => Occurs Z' R' ω), w ω ≤ q ^ Z'.card * p ^ R'.card *
          ∏ j ∈ univ.filter (fun j => Conflict Z' R' (Z j) (R j)), (1 + μ j)

/-- `R` meets each pair `{j, j+1}`, `j ∈ J`, and contains `u` if `s` holds. -/
def Cover (J : Finset ℕ) (s : Prop) (u : ℕ) (R : Finset ℕ) : Prop :=
  (∀ j ∈ J, j ∈ R ∨ j + 1 ∈ R) ∧ (s → u ∈ R)

/-- Minimal covers. -/
def MinCover (J : Finset ℕ) (s : Prop) (u : ℕ) (R : Finset ℕ) : Prop :=
  Cover J s u R ∧ ∀ T ⊆ R, Cover J s u T → T = R

open Classical in
/-- Weights of minimal covers; `u` is an end of the path. The set `U` is any finite set. -/
def CoverLaw : Prop :=
  ∀ (J : Finset ℕ) (s : Prop) (u : ℕ), (∀ j ∈ J, j + 1 ≤ u) → ∀ U : Finset (Finset ℕ),
    (∀ R ∈ U, MinCover J s u R) →
    (∑ R ∈ U, (7/20 : ℝ) ^ R.card ≤ (29/40 : ℝ) ^ (J.card + if s then 1 else 0)) ∧
    ∀ b : ℕ, (∑ R ∈ U.filter (fun R => b ∈ R), (7/20 : ℝ) ^ R.card) * (29/40) ≤
      (((J.filter (fun j => b = j ∨ b = j + 1)).card + if s ∧ b = u then 1 else 0 : ℕ) : ℝ) *
        (7/20) * (29/40 : ℝ) ^ (J.card + if s then 1 else 0)

/-- A family of `k`-sets on a cycle, at most `k` through each point, has a transversal that
contains no two consecutive points. -/
def TransversalLaw : Prop :=
  ∀ (n k : ℕ), 3 ≤ n → 17 ≤ k → ∀ D : Finset (Finset ℕ),
    (∀ A ∈ D, A ⊆ range n ∧ A.card = k) → (∀ x, (D.filter (fun A => x ∈ A)).card ≤ k) →
    ∃ S ⊆ range n, (∀ x ∈ S, x + 1 ∉ S) ∧ ¬ (0 ∈ S ∧ n - 1 ∈ S) ∧
      ∀ A ∈ D, ∃ x ∈ A, x ∈ S

end UniHam
end

section
namespace UniHam.Local

open Finset Classical

noncomputable section

variable {B ι : Type} [Fintype B] {p q : ℝ}

private def bit (p q : ℝ) (d : Bool) : ℝ := if d then p else q

private def wt (p q : ℝ) (ω : B → Bool) : ℝ := ∏ b, bit p q (ω b)

private lemma wt_nonneg (hp : 0 < p) (hq : 0 < q) (ω : B → Bool) :
    0 ≤ wt p q ω := by
  apply prod_nonneg
  intro b _
  unfold bit
  split
  · exact hp.le
  · exact hq.le

private lemma total (B : Type) [Fintype B] (hs : p + q = 1) :
    ∑ ω : B → Bool, wt p q ω = 1 := by
  unfold wt
  rw [← Fintype.prod_sum (fun (_ : B) (d : Bool) => bit p q d)]
  simp only [Fintype.sum_bool, bit, if_true, Bool.false_eq_true, if_false, hs, prod_const_one]

private lemma cylinder (hs : p + q = 1) (X Y : Finset B) (hd : Disjoint X Y) :
    ∑ ω ∈ univ.filter (Occurs X Y), wt p q ω = q ^ X.card * p ^ Y.card := by
  let ok := fun b (d : Bool) => (b ∈ X → d = false) ∧ (b ∈ Y → d = true)
  let f := fun b d => if ok b d then bit p q d else 0
  have hω (ω : B → Bool) : Occurs X Y ω ↔ ∀ b, ok b (ω b) :=
    ⟨fun h b => ⟨h.1 b, h.2 b⟩, fun h => ⟨fun b => (h b).1, fun b => (h b).2⟩⟩
  have hb (b : B) : ∑ d, f b d =
      (if b ∈ X then q else 1) * (if b ∈ Y then p else 1) := by
    rw [Fintype.sum_bool]
    by_cases hx : b ∈ X
    · have hy := disjoint_left.mp hd hx
      simp [f, ok, hx, hy, bit]
    · by_cases hy : b ∈ Y <;> simp [f, ok, hx, hy, bit, hs]
  calc
    _ = ∑ ω : B → Bool, ∏ b, f b (ω b) := by
      rw [sum_filter]
      refine sum_congr rfl fun ω _ => ?_
      unfold f wt
      rw [Fintype.prod_ite_zero, if_congr (hω ω) rfl rfl]
    _ = ∏ b, ∑ d, f b d := (Fintype.prod_sum f).symm
    _ = _ := by
      simp only [hb, prod_mul_distrib]
      rw [← prod_filter (fun b => b ∈ X) (fun _ => q),
        ← prod_filter (fun b => b ∈ Y) (fun _ => p),
        filter_mem_eq_of_subset (subset_univ X), filter_mem_eq_of_subset (subset_univ Y),
        prod_const, prod_const]

variable (Z R : ι → Finset B)

private def free (T : Finset ι) : Finset (B → Bool) :=
  univ.filter fun ω => ∀ j ∈ T, ¬ Occurs (Z j) (R j) ω

private lemma mem_free {T : Finset ι} {ω : B → Bool} :
    ω ∈ free Z R T ↔ ∀ j ∈ T, ¬ Occurs (Z j) (R j) ω := by
  rw [free, mem_filter, and_iff_right (mem_univ _)]

private def g (p q : ℝ) (T : Finset ι) := ∑ ω ∈ free Z R T, wt p q ω

private def hit (p q : ℝ) (T : Finset ι) (X Y : Finset B) :=
  ∑ ω ∈ (free Z R T).filter (Occurs X Y), wt p q ω

private def exchange (U : Finset B) (a : (B → Bool) × (B → Bool)) :=
  (fun b => if b ∈ U then a.2 b else a.1 b,
   fun b => if b ∈ U then a.1 b else a.2 b)

omit [Fintype B] in
private lemma twice (U : Finset B) : Function.Involutive (exchange U) := by
  intro a
  apply Prod.ext <;> funext b <;> by_cases h : b ∈ U <;> simp only [exchange, h, if_true, if_false]

private lemma preserve (U : Finset B) (a : (B → Bool) × (B → Bool)) :
    wt p q (exchange U a).1 * wt p q (exchange U a).2 = wt p q a.1 * wt p q a.2 := by
  unfold wt
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun b _ => ?_
  by_cases h : b ∈ U
  · simp only [exchange, if_pos h, mul_comm]
  · simp only [exchange, if_neg h]

private lemma exchange_mem (X Y : Finset B) (T : Finset ι)
    (hc : ∀ j ∈ T, ¬ Conflict X Y (Z j) (R j))
    (a : (B → Bool) × (B → Bool)) (ha : a.1 ∈ free Z R T) (ho : Occurs X Y a.1) :
    (exchange (X ∪ Y) a).1 ∈ free Z R T ∧ Occurs X Y (exchange (X ∪ Y) a).2 := by
  constructor
  · rw [mem_free]
    intro j hj hj'
    apply (mem_free Z R).mp ha j hj
    constructor
    · intro b hb
      by_cases h : b ∈ X ∪ Y
      · rcases mem_union.mp h with hx | hy
        · exact ho.1 b hx
        · exact (hc j hj (.inr ⟨b, hy, hb⟩)).elim
      · simpa only [exchange, if_neg h] using hj'.1 b hb
    · intro b hb
      by_cases h : b ∈ X ∪ Y
      · rcases mem_union.mp h with hx | hy
        · exact (hc j hj (.inl ⟨b, hx, hb⟩)).elim
        · exact ho.2 b hy
      · simpa only [exchange, if_neg h] using hj'.2 b hb
  · constructor
    · intro b hb
      simpa only [exchange, if_pos (show b ∈ X ∪ Y from mem_union_left _ hb)] using ho.1 b hb
    · intro b hb
      simpa only [exchange, if_pos (show b ∈ X ∪ Y from mem_union_right _ hb)] using ho.2 b hb

-- Swap the demanded coordinates with those of an unrestricted second sample.
-- The first sample stays free and the second inherits the demand.
private lemma compatible (hp : 0 < p) (hq : 0 < q) (hs : p + q = 1)
    (X Y : Finset B) (hd : Disjoint X Y) (T : Finset ι)
    (hc : ∀ j ∈ T, ¬ Conflict X Y (Z j) (R j)) :
    hit Z R p q T X Y ≤ q ^ X.card * p ^ Y.card * g Z R p q T := by
  let S := ((free Z R T).filter (Occurs X Y)) ×ˢ (univ : Finset (B → Bool))
  let D := (free Z R T) ×ˢ (univ.filter (Occurs X Y))
  let m := fun a : (B → Bool) × (B → Bool) => wt p q a.1 * wt p q a.2
  have sub : S.image (exchange (X ∪ Y)) ⊆ D := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨hf, ho⟩ := mem_filter.mp (mem_product.mp ha).1
    have h := exchange_mem Z R X Y T hc a hf ho
    exact mem_product.mpr ⟨h.1, mem_filter.mpr ⟨mem_univ _, h.2⟩⟩
  calc
    _ = ∑ a ∈ S, m a := by
      unfold S m hit
      rw [sum_product, ← sum_mul_sum, total B hs, mul_one]
    _ = ∑ a ∈ S.image (exchange (X ∪ Y)), m a := by
      rw [sum_image (twice _).injective.injOn]
      exact sum_congr rfl fun a _ => (preserve _ a).symm
    _ ≤ ∑ a ∈ D, m a := sum_le_sum_of_subset_of_nonneg sub fun a _ _ =>
      mul_nonneg (wt_nonneg hp hq _) (wt_nonneg hp hq _)
    _ = _ := by
      unfold D m g
      rw [sum_product, ← sum_mul_sum, cylinder hs X Y hd, mul_comm]

private lemma extend (μ : ι → ℝ) (hm : ∀ i, 0 ≤ μ i)
    (N S : Finset ι) (hd : Disjoint N S)
    (step : ∀ U ⊂ N ∪ S, ∀ i ∉ U, g Z R p q U ≤ (1 + μ i) * g Z R p q (insert i U)) :
    g Z R p q S ≤ (∏ i ∈ N, (1 + μ i)) * g Z R p q (N ∪ S) := by
  induction N using Finset.induction_on with
  | empty => rw [empty_union, prod_empty, one_mul]
  | @insert i N hi ih =>
    rw [insert_union] at step ⊢
    obtain ⟨his, hd'⟩ := disjoint_insert_left.mp hd
    have hn : i ∉ N ∪ S := fun h => (mem_union.mp h).elim hi his
    have hlt := ssubset_insert hn
    refine (ih hd' (fun U hU => step U (Finset.ssubset_of_subset_of_ssubset hU.1 hlt))).trans ?_
    rw [prod_insert hi, mul_comm (1 + μ i), mul_assoc]
    exact mul_le_mul_of_nonneg_left (step _ hlt i hn)
      (prod_nonneg fun j _ => add_nonneg zero_le_one (hm j))

variable [Fintype ι]

-- Only the growth estimates on proper subsets of T are needed here.
private lemma bound (hp : 0 < p) (hq : 0 < q) (hs : p + q = 1)
    (μ : ι → ℝ) (hm : ∀ i, 0 ≤ μ i)
    (T : Finset ι)
    (step : ∀ U ⊂ T, ∀ i ∉ U, g Z R p q U ≤ (1 + μ i) * g Z R p q (insert i U))
    (X Y : Finset B) (hd : Disjoint X Y) :
    hit Z R p q T X Y ≤ (q ^ X.card * p ^ Y.card *
      ∏ j ∈ univ.filter (fun j => Conflict X Y (Z j) (R j)), (1 + μ j)) * g Z R p q T := by
  let C := fun j => Conflict X Y (Z j) (R j)
  let N := T.filter C
  let S := T.filter (fun j => ¬ C j)
  have he : N ∪ S = T := filter_union_filter_not_eq _ _
  have hdis : Disjoint N S := disjoint_filter_filter_not _ _ _
  have hsub : S ⊆ T := filter_subset _ _
  have hle : hit Z R p q T X Y ≤ hit Z R p q S X Y := by
    apply sum_le_sum_of_subset_of_nonneg _ (fun ω _ _ => wt_nonneg hp hq ω)
    intro ω hω
    obtain ⟨hf, ho⟩ := mem_filter.mp hω
    exact mem_filter.mpr ⟨(mem_free Z R).mpr fun j hj =>
      (mem_free Z R).mp hf j (hsub hj), ho⟩
  have hext := extend (p := p) (q := q) Z R μ hm N S hdis (by rw [he]; exact step)
  rw [he] at hext
  have hprod : (∏ j ∈ N, (1 + μ j)) ≤ ∏ j ∈ univ.filter C, (1 + μ j) :=
    prod_le_prod_of_subset_of_one_le (filter_subset_filter _ (subset_univ T))
      (fun j _ => add_nonneg zero_le_one (hm j)) (fun j _ _ => le_add_of_nonneg_right (hm j))
  refine (hle.trans (compatible Z R hp hq hs X Y hd S
    (fun j hj => (mem_filter.mp hj).2))).trans ?_
  rw [mul_assoc (q ^ X.card * p ^ Y.card)]
  exact mul_le_mul_of_nonneg_left (hext.trans (mul_le_mul_of_nonneg_right hprod
    (sum_nonneg fun ω _ => wt_nonneg hp hq ω)))
    (mul_nonneg (pow_nonneg hq.le _) (pow_nonneg hp.le _))

omit [Fintype ι] in
private lemma split_mass (T : Finset ι) (i : ι) :
    hit Z R p q T (Z i) (R i) + g Z R p q (insert i T) = g Z R p q T := by
  have he : free Z R (insert i T) =
      (free Z R T).filter (fun ω => ¬ Occurs (Z i) (R i) ω) := by
    ext ω
    rw [mem_filter, mem_free, mem_free, forall_mem_insert, and_comm]
  unfold hit g
  rw [he, sum_filter_add_sum_filter_not]

private lemma grow (hp : 0 < p) (hq : 0 < q) (hs : p + q = 1)
    (hd : ∀ i, Disjoint (Z i) (R i)) (μ : ι → ℝ) (hm : ∀ i, 0 ≤ μ i)
    (hh : ∀ i, q ^ (Z i).card * p ^ (R i).card * (1 + μ i) *
      ∏ j ∈ univ.filter (fun j => Conflict (Z i) (R i) (Z j) (R j)), (1 + μ j) ≤ μ i)
    (T : Finset ι) :
    ∀ i ∉ T, g Z R p q T ≤ (1 + μ i) * g Z R p q (insert i T) := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro i _
    have hb := bound Z R hp hq hs μ hm T ih (Z i) (R i) (hd i)
    have hn : 0 ≤ g Z R p q T := sum_nonneg fun ω _ => wt_nonneg hp hq ω
    have hmul := mul_le_mul_of_nonneg_left hb (add_nonneg zero_le_one (hm i))
    rw [← mul_assoc, ← mul_assoc, mul_comm (1 + μ i)
      (q ^ (Z i).card * p ^ (R i).card)] at hmul
    have ha := hmul.trans (mul_le_mul_of_nonneg_right (hh i) hn)
    have he := split_mass (p := p) (q := q) Z R T i
    rw [← he, mul_add, add_mul, one_mul, add_comm] at ha
    have hb' := le_of_add_le_add_left ha
    rw [← he, add_mul, one_mul, add_comm]
    exact add_le_add_right hb' _

theorem localLaw : LocalLaw := by
  intro B ι _ _ Z R μ p q hp hq hs hd hm hh
  have step := grow Z R hp hq hs hd μ hm hh
  have h0 : g Z R p q ∅ = 1 := by
    have he : free Z R ∅ = univ := by
      ext ω
      simp [mem_free]
    rw [g, he, total B hs]
  have hall := extend (p := p) (q := q) Z R μ hm univ ∅ (disjoint_empty_right _)
    (fun U _ => step U)
  rw [h0, union_empty] at hall
  have hg : 0 < g Z R p q univ := by
    by_contra! h
    exact (not_lt_of_ge (hall.trans (mul_nonpos_of_nonneg_of_nonpos
      (prod_nonneg fun j _ => add_nonneg zero_le_one (hm j)) h))) zero_lt_one
  let F := free Z R univ
  let w := fun ω => (if ω ∈ F then wt p q ω else 0) / g Z R p q univ
  have mass (A : Finset (B → Bool)) :
      ∑ ω ∈ A, w ω = (∑ ω ∈ A ∩ F, wt p q ω) / g Z R p q univ := by
    unfold w
    rw [← sum_div, ← sum_filter, filter_mem_eq_inter]
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · intro ω
    apply div_nonneg _ hg.le
    split
    · exact wt_nonneg hp hq ω
    · exact le_rfl
  · rw [mass, univ_inter]
    exact div_self hg.ne'
  · intro ω hw i
    have hf : ω ∈ F := by
      by_contra h
      exact hw (by simp only [w, if_neg h, zero_div])
    exact (mem_free Z R).mp hf i (mem_univ _)
  · intro X Y hxy
    have he : univ.filter (Occurs X Y) ∩ F = F.filter (Occurs X Y) := by
      ext ω
      simp only [mem_inter, mem_filter, mem_univ, true_and, and_comm]
    rw [mass, he, div_le_iff₀ hg]
    exact bound Z R hp hq hs μ hm univ (fun U _ => step U) X Y hxy

end

end UniHam.Local
end

section
namespace UniHam.Covers

open Finset
open scoped Classical

private noncomputable def α : ℝ := 29 / 40
private noncomputable def β : ℝ := 7 / 20

private theorem apos : 0 < α := by norm_num [α]
private theorem bnonneg : 0 ≤ β := by norm_num [β]

private noncomputable def mass (U : Finset (Finset ℕ)) : ℝ := ∑ R ∈ U, β ^ R.card

private def remPairs (J : Finset ℕ) (b : ℕ) :=
  J.filter fun j => ¬ (b = j ∨ b = j + 1)

private def hits (J : Finset ℕ) (b : ℕ) :=
  (J.filter fun j => b = j ∨ b = j + 1).card

private theorem counts (J : Finset ℕ) (b : ℕ) :
    hits J b + (remPairs J b).card = J.card :=
  card_filter_add_card_filter_not (s := J) (fun j => b = j ∨ b = j + 1)

private theorem hits_two (J : Finset ℕ) (b : ℕ) : hits J b ≤ 2 := by
  unfold hits
  refine le_trans (card_le_card (t := {b, b - 1}) ?_) card_le_two
  intro j hj
  have h := (mem_filter.mp hj).2
  simp only [mem_insert, mem_singleton]
  omega

private theorem hits_one {J : Finset ℕ} {b : ℕ}
    (h : ∀ j ∈ J, j + 1 ≤ b) : hits J b ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨hi, ei⟩ := mem_filter.mp hi
  obtain ⟨hj, ej⟩ := mem_filter.mp hj
  have := h i hi
  have := h j hj
  omega

variable {J R : Finset ℕ} {s : Prop} {u b : ℕ} {U : Finset (Finset ℕ)}

private theorem erase_min (h : MinCover J s u R) (hb : b ∈ R) :
    MinCover (remPairs J b) (s ∧ b ≠ u) u (R.erase b) := by
  constructor
  · constructor
    · intro j hj
      obtain ⟨hj, hn⟩ := mem_filter.mp hj
      rcases h.1.1 j hj with hj | hj
      · exact Or.inl (mem_erase.mpr ⟨fun e => hn (.inl e.symm), hj⟩)
      · exact Or.inr (mem_erase.mpr ⟨fun e => hn (.inr e.symm), hj⟩)
    · exact fun hs => mem_erase.mpr ⟨Ne.symm hs.2, h.1.2 hs.1⟩
  · intro T ht hc
    have he : insert b T = R := by
      apply h.2 _ (insert_subset hb (ht.trans (erase_subset _ _)))
      constructor
      · intro j hj
        by_cases e : b = j ∨ b = j + 1
        · rcases e with e | e
          · exact Or.inl (mem_insert.mpr (.inl e.symm))
          · exact Or.inr (mem_insert.mpr (.inl e.symm))
        exact (hc.1 j (mem_filter.mpr ⟨hj, e⟩)).imp
          (mem_insert_of_mem) (mem_insert_of_mem)
      · intro hs
        by_cases e : b = u
        · exact mem_insert.mpr (.inl e.symm)
        exact mem_insert_of_mem (hc.2 ⟨hs, e⟩)
    refine Subset.antisymm ht ?_
    intro x hx
    obtain ⟨hne, hx⟩ := mem_erase.mp hx
    rw [← he] at hx
    exact (mem_insert.mp hx).resolve_left hne

private theorem peel (h : ∀ R ∈ U, MinCover J s u R) (hb : ∀ R ∈ U, b ∈ R) :
    ∃ V : Finset (Finset ℕ), (∀ T ∈ V, MinCover (remPairs J b) (s ∧ b ≠ u) u T) ∧
      mass U = β * mass V ∧ ∀ T ∈ V, ∃ R ∈ U, T = R.erase b := by
  refine ⟨U.image (fun R => R.erase b), ?_, ?_, ?_⟩
  · intro T ht
    obtain ⟨R, hr, rfl⟩ := mem_image.mp ht
    exact erase_min (h R hr) (hb R hr)
  · have hinj : Set.InjOn (fun R : Finset ℕ => R.erase b) ↑U := by
      intro R hr T ht e
      exact (insert_erase (hb R hr)).symm.trans
        ((congrArg (insert b) e).trans (insert_erase (hb T ht)))
    unfold mass
    rw [sum_image hinj, mul_sum]
    refine sum_congr rfl fun R hr => ?_
    exact (congrArg (fun n => β ^ n) (card_erase_add_one (hb R hr)).symm).trans
      (pow_succ' _ _)
  · intro T ht
    obtain ⟨R, hr, e⟩ := mem_image.mp ht
    exact ⟨R, hr, e.symm⟩

private theorem scale {n m k : ℕ} {c : ℝ} (hc : 0 ≤ c) (h : n ≤ m + k) :
    c * α ^ m ≤ c / α ^ k * α ^ n := by
  calc
    _ = c / α ^ k * α ^ (m + k) := by
      rw [pow_add, mul_left_comm, div_mul_cancel₀ _ (pow_ne_zero _ apos.ne'),
        mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one apos.le (by norm_num [α]) h)
      (div_nonneg hc (pow_nonneg apos.le _))

private def Smaller (J : Finset ℕ) (u : ℕ) : Prop :=
  ∀ K ⊂ J, ∀ V : Finset (Finset ℕ), (∀ T ∈ V, MinCover K False u T) → mass V ≤ α ^ K.card

private theorem one_step {k : ℕ} (ih : Smaller J u)
    (h : ∀ R ∈ U, MinCover J False u R) (hb : ∀ R ∈ U, b ∈ R)
    (hsub : remPairs J b ⊂ J) (hk : hits J b ≤ k) :
    mass U ≤ β / α ^ k * α ^ J.card := by
  obtain ⟨V, hv, he, _⟩ := peel h hb
  simp only [false_and] at hv
  rw [he]
  refine (mul_le_mul_of_nonneg_left (ih _ hsub V hv) bnonneg).trans (scale bnonneg ?_)
  have := counts J b
  omega

private theorem two_steps {j i : ℕ} (ih : Smaller J u)
    (h : ∀ R ∈ U, MinCover J False u R) (hb : ∀ R ∈ U, j + 1 ∈ R)
    (hi : ∀ R ∈ U, i ∈ R) (hij : i + 1 = j)
    (hsub : remPairs J (j + 1) ⊂ J) (hk : hits J (j + 1) ≤ 1) :
    mass U ≤ (β * β) / α ^ 3 * α ^ J.card := by
  obtain ⟨V, hv, he, hV⟩ := peel h hb
  have hiv : ∀ T ∈ V, i ∈ T := by
    intro T ht
    obtain ⟨R, hr, rfl⟩ := hV T ht
    exact mem_erase.mpr ⟨by omega, hi R hr⟩
  obtain ⟨W, hw, he', _⟩ := peel hv hiv
  simp only [false_and] at hw
  have sub : remPairs (remPairs J (j + 1)) i ⊂ J :=
    ⟨(filter_subset _ _).trans hsub.1, fun e => hsub.2 (e.trans (filter_subset _ _))⟩
  rw [he, he', ← mul_assoc]
  have hbb := mul_nonneg bnonneg bnonneg
  refine (mul_le_mul_of_nonneg_left (ih _ sub W hw) hbb).trans (scale hbb ?_)
  have := counts J (j + 1)
  have := counts (remPairs J (j + 1)) i
  have := hits_two (remPairs J (j + 1)) i
  omega

private theorem combine {x y a c z : ℝ} (hx : x ≤ a * z) (hy : y ≤ c * z)
    (hac : a + c ≤ 1) (hz : 0 ≤ z) : x + y ≤ z := by
  refine (add_le_add hx hy).trans ?_
  rw [← add_mul]
  exact mul_le_of_le_one_left hz hac

private theorem pair_bound (J : Finset ℕ) (u : ℕ) (U : Finset (Finset ℕ))
    (h : ∀ R ∈ U, MinCover J False u R) : mass U ≤ α ^ J.card := by
  induction J using Finset.strongInductionOn generalizing U with
  | _ J ih =>
    change Smaller J u at ih
    by_cases hn : J.Nonempty
    · let j := J.max' hn
      have hj : j ∈ J := max'_mem J hn
      have hmax : ∀ i ∈ J, i + 1 ≤ j + 1 := fun i hi => Nat.succ_le_succ (le_max' J i hi)
      have subl : remPairs J j ⊂ J :=
        ⟨filter_subset _ _, fun e => (mem_filter.mp (e hj)).2 (.inl rfl)⟩
      have subr : remPairs J (j + 1) ⊂ J :=
        ⟨filter_subset _ _, fun e => (mem_filter.mp (e hj)).2 (.inr rfl)⟩
      let L := U.filter fun R => j ∈ R
      let D := U.filter fun R => j ∉ R
      have split : mass L + mass D = mass U :=
        sum_filter_add_sum_filter_not U (fun R => j ∈ R) (fun R => β ^ R.card)
      have hl : ∀ R ∈ L, MinCover J False u R := fun R hr => h R (mem_filter.mp hr).1
      have hd : ∀ R ∈ D, MinCover J False u R := fun R hr => h R (mem_filter.mp hr).1
      have jl : ∀ R ∈ L, j ∈ R := fun _ hr => (mem_filter.mp hr).2
      have jd : ∀ R ∈ D, j + 1 ∈ R :=
        fun R hr => ((hd R hr).1.1 j hj).resolve_left (mem_filter.mp hr).2
      rw [← split]
      by_cases prev : ∃ i ∈ J, i + 1 = j
      · obtain ⟨i, hi, hij⟩ := prev
        have hid : ∀ R ∈ D, i ∈ R := by
          intro R hr
          have e := (hd R hr).1.1 i hi
          rw [hij] at e
          exact e.resolve_right (mem_filter.mp hr).2
        exact combine (one_step ih hl jl subl (hits_two J j))
          (two_steps ih hd jd hid hij subr (hits_one hmax))
          (by norm_num [α, β]) (pow_nonneg apos.le _)
      · have small : hits J j ≤ 1 := by
          have eq : ∀ i ∈ J, j = i ∨ j = i + 1 → j = i :=
            fun i hi e => e.resolve_right (fun ei => prev ⟨i, hi, ei.symm⟩)
          apply card_le_one.mpr
          intro x hx y hy
          obtain ⟨hx, ex⟩ := mem_filter.mp hx
          obtain ⟨hy, ey⟩ := mem_filter.mp hy
          exact (eq x hx ex).symm.trans (eq y hy ey)
        exact combine (one_step ih hl jl subl small)
          (one_step ih hd jd subr (hits_one hmax))
          (by norm_num [α, β]) (pow_nonneg apos.le _)
    · have hJ := not_nonempty_iff_eq_empty.mp hn
      subst J
      have hu : U ⊆ {∅} := by
        intro R hr
        exact mem_singleton.mpr ((h R hr).2 ∅ (empty_subset _) (by simp [Cover])).symm
      calc
        mass U ≤ mass {∅} := sum_le_sum_of_subset_of_nonneg hu
          (fun _ _ _ => pow_nonneg bnonneg _)
        _ = _ := by simp [mass]

private theorem total (hu : ∀ j ∈ J, j + 1 ≤ u) (h : ∀ R ∈ U, MinCover J s u R) :
    mass U ≤ α ^ (J.card + if s then 1 else 0) := by
  by_cases hs : s
  · obtain ⟨V, hv, e, _⟩ := peel h (b := u) (fun R hr => (h R hr).1.2 hs)
    simp only [ne_eq, not_true_eq_false, and_false] at hv
    rw [if_pos hs, e]
    have hcard : J.card + 1 ≤ (remPairs J u).card + 2 := by
      have := counts J u
      have := hits_one hu
      omega
    refine (mul_le_mul_of_nonneg_left (pair_bound _ _ V hv) bnonneg).trans ?_
    exact (scale bnonneg hcard).trans
      (mul_le_of_le_one_left (pow_nonneg apos.le _) (by norm_num [β, α]))
  · simp only [hs, if_false, Nat.add_zero] at h ⊢
    exact pair_bound J u U h

private theorem touched (h : MinCover J s u R) (hb : b ∈ R) :
    0 < hits J b + (if s ∧ b = u then 1 else 0 : ℕ) := by
  by_cases hs : s ∧ b = u
  · rw [if_pos hs]
    exact Nat.succ_pos _
  rw [if_neg hs, Nat.add_zero]
  by_contra hn
  have he : R.erase b = R := by
    apply h.2 _ (erase_subset _ _)
    constructor
    · intro j hj
      have no : ¬ (b = j ∨ b = j + 1) := fun e =>
        hn (card_pos.mpr ⟨j, mem_filter.mpr ⟨hj, e⟩⟩)
      exact (erase_min h hb).1.1 j (mem_filter.mpr ⟨hj, no⟩)
    · exact fun t => mem_erase.mpr ⟨fun e => hs ⟨t, e.symm⟩, h.1.2 t⟩
  exact (notMem_erase b R) (he.symm ▸ hb)

private theorem point_scale {n m d : ℕ} (hn : n = m + d) (hd : 0 < d) (hd' : d ≤ 2) :
    β * α ^ m * α ≤ (d : ℝ) * β * α ^ n := by
  rw [hn, pow_add]
  have he : α ≤ (d : ℝ) * α ^ d := by
    rcases (show d = 1 ∨ d = 2 by omega) with rfl | rfl <;> norm_num [α]
  calc
    _ ≤ β * α ^ m * ((d : ℝ) * α ^ d) :=
      mul_le_mul_of_nonneg_left he (mul_nonneg bnonneg (pow_nonneg apos.le _))
    _ = _ := by ring

private theorem point (hu : ∀ j ∈ J, j + 1 ≤ u) (h : ∀ R ∈ U, MinCover J s u R)
    (hb : ∀ R ∈ U, b ∈ R) :
    mass U * α ≤ ((hits J b + if s ∧ b = u then 1 else 0 : ℕ) : ℝ) *
      β * α ^ (J.card + if s then 1 else 0) := by
  by_cases hn : U.Nonempty
  · obtain ⟨R, hr⟩ := hn
    obtain ⟨V, hv, he, _⟩ := peel h hb
    have hv' := total (J := remPairs J b) (s := s ∧ b ≠ u)
      (fun j hj => hu j (mem_filter.mp hj).1) hv
    rw [he]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv' bnonneg)
      apos.le).trans (point_scale ?_ (touched (h R hr) (hb R hr)) ?_)
    · have add_counts : ∀ a c d e f g : ℕ, a + c = d → e = f + g → d + e = c + f + (a + g) := by
        intros
        omega
      refine add_counts _ _ _ _ _ _ (counts J b) ?_
      by_cases hs : s <;> by_cases e : b = u <;> simp [hs, e]
    · by_cases e : s ∧ b = u
      · rw [if_pos e, e.2]
        exact Nat.succ_le_succ (hits_one hu)
      rw [if_neg e, Nat.add_zero]
      exact hits_two _ _
  · rw [not_nonempty_iff_eq_empty.mp hn, mass, sum_empty, zero_mul]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) bnonneg) (pow_nonneg apos.le _)

theorem coverLaw : CoverLaw := by
  intro J s u hu U h
  refine ⟨total hu h, ?_⟩
  intro b
  exact point (U := U.filter (fun R => b ∈ R)) (b := b) hu
    (fun R hr => h R (mem_filter.mp hr).1) (fun _ hr => (mem_filter.mp hr).2)

end UniHam.Covers
end

section
namespace UniHam.Trans
open Finset

noncomputable def a : ℝ := 29/40
noncomputable def d : ℝ := 7/20
noncomputable def c : ℝ := 99795/100000

theorem a_pos : 0 < a := by norm_num [a]
theorem d_pos : 0 < d := by norm_num [d]
theorem c_pos : 0 < c := by norm_num [c]

theorem expR : (13/40 : ℝ) * Real.exp (719/10000) ≤ c * d := by
  have h := Real.exp_bound' (x := 719/10000) (by norm_num) (by norm_num) (n := 4) (by decide)
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 13/40)).trans ?_
  norm_num [sum_range_succ, Nat.factorial, c, d]

theorem expZ : (27/40 : ℝ) * Real.exp (694/10000) ≤ c * a := by
  have h := Real.exp_bound' (x := 694/10000) (by norm_num) (by norm_num) (n := 4) (by decide)
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 27/40)).trans ?_
  norm_num [sum_range_succ, Nat.factorial, c, a]

theorem decay {k : ℕ} (hk : 17 ≤ k) :
    (k : ℝ) * a ^ (k-1) ≤ 17 * a ^ 16 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k h ih =>
    refine le_trans ?_ ih
    rw [Nat.succ_sub_one, Nat.cast_succ, show a^k = a^(k-1)*a by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]]
    have hk : (17:ℝ) ≤ k := by exact_mod_cast h
    rw [mul_left_comm, mul_comm (a ^ (k-1))]
    exact mul_le_mul_of_nonneg_right (by unfold a; linarith) (pow_nonneg a_pos.le _)

theorem bounds {k : ℕ} (hk : 17 ≤ k) :
    (k:ℝ) * a^k ≤ 719/10000 ∧
    (2 * (k:ℝ)) * (d * a^(k-1)) ≤ 694/10000 ∧ (k:ℝ) * a^(k-1) < 1 := by
  have h := decay hk
  refine ⟨?_, ?_, h.trans_lt (by norm_num [a])⟩
  · rw [show a^k = a^(k-1)*a by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)], ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right h a_pos.le).trans (by norm_num [a])
  · rw [show 2 * (k:ℝ) * (d * a^(k-1)) = (k * a^(k-1)) * (2*d) by ring]
    exact (mul_le_mul_of_nonneg_right h (by norm_num [d])).trans (by norm_num [a,d])

noncomputable def mass (z r : ℕ) : ℝ := a^z * d^r

theorem mass_nn (z r : ℕ) : 0 ≤ mass z r :=
  mul_nonneg (pow_nonneg a_pos.le _) (pow_nonneg d_pos.le _)

theorem margin {z r : ℕ} (h : 17 ≤ z + 2*r) :
    c^(z+r) * (1 + mass z r) ≤ 1 := by
  have hm : mass z r ≤ a^17 := by
    refine le_trans ?_ (pow_le_pow_of_le_one a_pos.le (by norm_num [a]) h)
    rw [pow_add, pow_mul]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ d_pos.le (by norm_num [a,d]) _) (pow_nonneg a_pos.le _)
  have hc := pow_le_pow_of_le_one c_pos.le (by norm_num [c]) (by omega : 9 ≤ z+r)
  exact (mul_le_mul hc (add_le_add_right hm 1) (by linarith [mass_nn z r])
    (pow_nonneg c_pos.le _)).trans (by norm_num [a,c])

end UniHam.Trans
end

section
namespace UniHam.Trans
open Finset

def oddBits (n : ℕ) (A : Finset ℕ) := (range n).filter fun j => 2*j+1 ∈ A
def edges (n : ℕ) (A : Finset ℕ) := (range n).filter fun j => 2*j+2 ∈ A
def lastBit (n : ℕ) := n/2-1

variable {n k : ℕ} {A R : Finset ℕ}

theorem edge_le (ha : A ⊆ range n) {j : ℕ} (hj : j ∈ edges n A) :
    j ≤ lastBit n := by
  have := mem_range.mp (ha (mem_filter.mp hj).2)
  unfold lastBit
  omega

theorem countBits (ha : A ⊆ range n) :
    (oddBits n A).card + (edges n A).card = (A.erase 0).card := by
  let o := fun j : ℕ => 2*j+1
  let e := fun j : ℕ => 2*j+2
  have he : A.erase 0 = (oddBits n A).image o ∪ (edges n A).image e := by
    ext x
    rw [mem_erase, mem_union, mem_image, mem_image]
    constructor
    · rintro ⟨h0,hx⟩
      have := mem_range.mp (ha hx)
      by_cases h : x%2 = 1
      · left
        have eq : o (x/2) = x := by unfold o; omega
        exact ⟨x/2, mem_filter.mpr ⟨mem_range.mpr (by omega), by change o (x/2) ∈ A; rwa [eq]⟩, eq⟩
      · right
        have eq : e (x/2-1) = x := by unfold e; omega
        exact ⟨x/2-1, mem_filter.mpr ⟨mem_range.mpr (by omega), by change e (x/2-1) ∈ A; rwa [eq]⟩, eq⟩
    · rintro (⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩)
      · exact ⟨by unfold o; omega, (mem_filter.mp hj).2⟩
      · exact ⟨by unfold e; omega, (mem_filter.mp hj).2⟩
  have hd : Disjoint ((oddBits n A).image o) ((edges n A).image e) := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨j,_,hj⟩ := mem_image.mp hx
    obtain ⟨i,_,hi⟩ := mem_image.mp hy
    unfold o at hj
    unfold e at hi
    omega
  rw [he, card_union_of_disjoint hd, card_image_of_injective _ (show Function.Injective o by
    unfold o; intro i j h; dsimp only at h; omega), card_image_of_injective _ (show Function.Injective e by
    unfold e; intro i j h; dsimp only at h; omega)]

noncomputable def choices (n : ℕ) (A : Finset ℕ) : Finset (Finset ℕ) := by
  classical
  exact (range n).powerset.filter fun R => Disjoint (oddBits n A) R ∧
    MinCover ((edges n A).erase (lastBit n)) (lastBit n ∈ edges n A) (lastBit n) R

theorem choice_spec (hr : R ∈ choices n A) :
    R ⊆ range n ∧ Disjoint (oddBits n A) R ∧
    MinCover ((edges n A).erase (lastBit n)) (lastBit n ∈ edges n A) (lastBit n) R := by
  classical
  exact ⟨mem_powerset.mp (mem_filter.mp hr).1, (mem_filter.mp hr).2⟩

theorem size_choice (hr : R ∈ choices n A) : (edges n A).card ≤ 2*R.card := by
  have h := (choice_spec hr).2.2.1
  have hs : edges n A ⊆ R ∪ R.image (fun i => i-1) := by
    intro j hj
    rw [mem_union]
    by_cases he : j = lastBit n
    · subst j
      exact Or.inl (h.2 hj)
    rcases h.1 j (mem_erase.mpr ⟨he,hj⟩) with hm | hm
    · exact Or.inl hm
    · exact Or.inr (mem_image.mpr ⟨j+1,hm,rfl⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (by rw [two_mul]; exact Nat.add_le_add_left card_image_le _))

def bits (n : ℕ) (X : Finset ℕ) : Finset (Fin n) := univ.filter fun b => b.val ∈ X

theorem mem_bits {b : Fin n} {X : Finset ℕ} : b ∈ bits n X ↔ b.val ∈ X := by
  simp only [bits, mem_filter, mem_univ, true_and]

theorem card_bits {X : Finset ℕ} (hx : X ⊆ range n) : (bits n X).card = X.card := by
  have h : bits n X = X.attachFin (fun j hj => mem_range.mp (hx hj)) := by
    ext b
    rw [mem_bits, mem_attachFin]
  rw [h, card_attachFin]

theorem choice_disj (hr : R ∈ choices n A) :
    Disjoint (bits n (oddBits n A)) (bits n R) :=
  disjoint_left.mpr fun _ h g => disjoint_left.mp (choice_spec hr).2.1 (mem_bits.mp h) (mem_bits.mp g)

def truth (w : Fin n → Bool) : Finset ℕ :=
  (univ.filter fun b : Fin n => 2*b.val+1 < n ∧ w b = true).image Fin.val

theorem mem_truth {w : Fin n → Bool} {b : Fin n} :
    b.val ∈ truth w ↔ 2*b.val+1 < n ∧ w b = true := by
  constructor
  · intro h
    obtain ⟨i,hi,he⟩ := mem_image.mp h
    exact Fin.ext he ▸ (mem_filter.mp hi).2
  · intro h
    exact mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

def selected (n : ℕ) (T : Finset ℕ) : Finset ℕ := (range n).filter fun x =>
  (x%2 = 1 ∧ x/2 ∈ T) ∨ (x%2 = 0 ∧ x ≠ 0 ∧ x/2-1 ∉ T ∧ x/2 ∉ T)

theorem free (n : ℕ) (T : Finset ℕ) :
    (∀ x ∈ selected n T, x+1 ∉ selected n T) ∧ ¬ (0 ∈ selected n T ∧ n-1 ∈ selected n T) := by
  constructor
  · intro x hx hy
    rcases (mem_filter.mp hx).2 with ⟨h,t⟩ | ⟨h,_,_,t⟩ <;>
      rcases (mem_filter.mp hy).2 with ⟨g,s⟩ | ⟨g,_,s,_⟩
    · omega
    · exact s (by rwa [show (x+1)/2-1 = x/2 by omega])
    · exact t (by rwa [show (x+1)/2 = x/2 by omega] at s)
    · omega
  · intro h
    rcases (mem_filter.mp h.1).2 with ⟨g,_⟩ | ⟨_,g,_⟩ <;> omega

theorem missed (ha : A ⊆ range n) (w : Fin n → Bool)
    (hm : ¬ ∃ x ∈ A, x ∈ selected n (truth w)) :
    ∃ R ∈ choices n A, Occurs (bits n (oddBits n A)) (bits n R) w := by
  classical
  have ht : ∀ j ∈ truth w, 2*j+1 < n := by
    intro j hj
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
    exact (mem_filter.mp hb).2.1
  have hd : Disjoint (oddBits n A) (truth w) := by
    refine disjoint_left.mpr fun j hj g => hm ⟨2*j+1, (mem_filter.mp hj).2,
      mem_filter.mpr ⟨ha (mem_filter.mp hj).2, Or.inl ⟨by omega, ?_⟩⟩⟩
    rwa [show (2*j+1)/2 = j by omega]
  have he : ∀ j ∈ edges n A, j ∈ truth w ∨ j+1 ∈ truth w := by
    intro j hj
    by_contra! h
    refine hm ⟨2*j+2, (mem_filter.mp hj).2, mem_filter.mpr ⟨ha (mem_filter.mp hj).2,
      Or.inr ⟨by omega, by omega, ?_⟩⟩⟩
    rw [show (2*j+2)/2 = j+1 by omega, Nat.add_sub_cancel]
    exact h
  let C := Cover ((edges n A).erase (lastBit n)) (lastBit n ∈ edges n A) (lastBit n)
  have hc : C (truth w) := by
    refine ⟨fun j hj => he j (mem_of_mem_erase hj), fun h => (he _ h).resolve_right ?_⟩
    intro g
    have := ht _ g
    unfold lastBit at this
    omega
  obtain ⟨R,hr,hmin⟩ := ((truth w).powerset.filter C).exists_min_image card
    ⟨truth w, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hc⟩⟩
  have hs := mem_powerset.mp (mem_filter.mp hr).1
  refine ⟨R, mem_filter.mpr ⟨mem_powerset.mpr (fun j hj => mem_range.mpr (by
    have := ht j (hs hj); omega)), hd.mono_right hs, (mem_filter.mp hr).2, ?_⟩, ?_, ?_⟩
  · intro X hx hX
    exact eq_of_subset_of_card_le hx (hmin X (mem_filter.mpr
      ⟨mem_powerset.mpr (hx.trans hs),hX⟩))
  · intro b hb
    have g := mem_bits.mp hb
    have hh : w b ≠ true := fun e => disjoint_left.mp hd g (mem_truth.mpr
      ⟨mem_range.mp (ha (mem_filter.mp g).2),e⟩)
    exact Bool.eq_false_iff.mpr hh
  · intro b hb
    exact (mem_truth.mp (hs (mem_bits.mp hb))).2

end UniHam.Trans
end

section
namespace UniHam.Trans
open Finset

variable {n k : ℕ} {A : Finset ℕ}

def inc (E : Finset ℕ) (b : ℕ) := (E.filter fun j => b = j ∨ b = j+1).card

theorem erase_count (E : Finset ℕ) (u : ℕ) :
    (E.erase u).card + (if u ∈ E then 1 else 0) = E.card := by
  split
  next h => exact card_erase_add_one h
  next h => rw [erase_eq_of_notMem h, Nat.add_zero]

theorem erase_inc (E : Finset ℕ) (u b : ℕ) (h : b ≤ u) :
    ((E.erase u).filter fun j => b = j ∨ b = j+1).card +
      (if u ∈ E ∧ b = u then 1 else 0) = inc E b := by
  unfold inc
  have he : (u ∈ E ∧ b = u) ↔ u ∈ E.filter (fun j => b = j ∨ b = j+1) := by
    rw [mem_filter, or_iff_left (by omega : b ≠ u+1)]
  rw [if_congr he rfl rfl, filter_erase, erase_count]

theorem inc_le (b : ℕ) :
    inc (edges n A) b ≤ (if 2*b ∈ A then 1 else 0) + (if 2*b+2 ∈ A then 1 else 0) := by
  let T := fun (x j : ℕ) => if x ∈ A then ({j} : Finset ℕ) else ∅
  have ht (x j : ℕ) : (T x j).card = if x ∈ A then 1 else 0 := by
    unfold T
    split <;> simp only [card_empty, card_singleton]
  have hs : ((edges n A).filter fun j => b = j ∨ b = j+1) ⊆
      T (2*b) (b-1) ∪ T (2*b+2) b := by
    intro j hj
    obtain ⟨g, h⟩ := mem_filter.mp hj
    have ha := (mem_filter.mp g).2
    unfold T
    rw [mem_union]
    rcases h with h | h
    · subst b
      right
      rw [if_pos ha, mem_singleton]
    · left
      rw [if_pos (show 2*b ∈ A by rwa [show 2*b = 2*j+2 by omega]), mem_singleton]
      omega
  exact (card_le_card hs).trans ((card_union_le _ _).trans (by rw [ht,ht]))

noncomputable def wt (n : ℕ) (A R : Finset ℕ) : ℝ := mass (oddBits n A).card R.card

theorem cover_bounds (hc : CoverLaw) (ha : A ⊆ range n) :
    (∑ R ∈ choices n A, wt n A R) ≤ a^(A.erase 0).card ∧
    ∀ b : ℕ, (∑ R ∈ (choices n A).filter (fun R => b ∈ R), wt n A R) * a ≤
      (inc (edges n A) b : ℝ) * d * a^(A.erase 0).card := by
  classical
  let E := edges n A
  let u := lastBit n
  have he : ∀ j ∈ E.erase u, j+1 ≤ u := by
    intro j hj
    have h : j ≤ u := edge_le ha (mem_of_mem_erase hj)
    exact Nat.lt_of_le_of_ne h (mem_erase.mp hj).1
  obtain ⟨h0,h1⟩ := hc (E.erase u) (u ∈ E) u he (choices n A)
    (fun _ hr => (choice_spec hr).2.2)
  have ee : (E.erase u).card + (if u ∈ E then 1 else 0) = E.card := erase_count E u
  have hp : Classical.propDecidable (u ∈ E) = (inferInstance : Decidable (u ∈ E)) := Subsingleton.elim _ _
  rw [hp, ee] at h0 h1
  rw [← countBits ha, pow_add]
  constructor
  · unfold wt mass
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left h0 (pow_nonneg a_pos.le _)
  · intro b
    have hi := h1 b
    have hinc : ((E.erase u).filter fun j => b = j ∨ b = j+1).card +
        (if u ∈ E ∧ b = u then 1 else 0) ≤ inc E b := by
      by_cases h : b ≤ u
      · exact (erase_inc E u b h).le
      · rw [if_neg (by omega : ¬ (u ∈ E ∧ b = u)), Nat.add_zero]
        exact card_le_card (filter_subset_filter _ (erase_subset _ _))
    unfold wt mass
    rw [← mul_sum, mul_assoc, mul_left_comm ((inc (edges n A) b : ℝ) * d)]
    refine mul_le_mul_of_nonneg_left (hi.trans ?_) (pow_nonneg a_pos.le _)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hinc) d_pos.le) (pow_nonneg a_pos.le _)

def mainSets (D : Finset (Finset ℕ)) := D.filter fun A => 0 ∉ A

noncomputable def pairs (n : ℕ) (D : Finset (Finset ℕ)) :
    Finset (Σ _ : Finset ℕ, Finset ℕ) := (mainSets D).sigma (choices n)

variable {D : Finset (Finset ℕ)}

theorem total_inc (hd : ∀ x, (D.filter (fun A => x ∈ A)).card ≤ k) (b : ℕ) :
    (∑ A ∈ mainSets D, (inc (edges n A) b : ℝ)) ≤ 2*(k:ℝ) := by
  have h (x : ℕ) : (∑ A ∈ mainSets D, if x ∈ A then (1:ℝ) else 0) ≤ k := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    exact Nat.cast_le.mpr ((card_le_card
      (filter_subset_filter _ (filter_subset _ _))).trans (hd x))
  rw [two_mul]
  refine le_trans ?_ (add_le_add (h (2*b)) (h (2*b+2)))
  rw [← sum_add_distrib]
  refine sum_le_sum fun A _ => ?_
  have g := Nat.cast_le (α := ℝ) |>.mpr (inc_le (n := n) (A := A) b)
  simpa only [Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using g

theorem loadZ (hc : CoverLaw) (hk : 17 ≤ k)
    (ha : ∀ A ∈ D, A ⊆ range n ∧ A.card = k)
    (hd : ∀ x, (D.filter (fun A => x ∈ A)).card ≤ k) (b : Fin n) :
    (∑ i ∈ pairs n D, if b ∈ bits n (oddBits n i.1) then wt n i.1 i.2 else 0) ≤ 719/10000 := by
  unfold pairs
  rw [sum_sigma]
  refine le_trans ?_ (bounds hk).1
  let F := (mainSets D).filter (fun A => 2*b.val+1 ∈ A)
  have hF : F.card ≤ k := (card_le_card
    (filter_subset_filter _ (filter_subset _ _))).trans (hd _)
  calc
    _ ≤ ∑ _A ∈ F, a^k := by
      unfold F
      rw [sum_filter]
      refine sum_le_sum fun A hA => ?_
      obtain ⟨hD,h0⟩ := mem_filter.mp hA
      obtain ⟨hsub,hkA⟩ := ha A hD
      have g := (cover_bounds hc hsub).1
      rw [erase_eq_of_notMem h0, hkA] at g
      simp only [mem_bits, oddBits, mem_filter, mem_range, b.isLt, true_and]
      split
      next h => simpa only [if_pos h] using g
      next h => simp only [sum_const_zero, le_refl]
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hF) (pow_nonneg a_pos.le _)

theorem loadR (hc : CoverLaw) (hk : 17 ≤ k)
    (ha : ∀ A ∈ D, A ⊆ range n ∧ A.card = k)
    (hd : ∀ x, (D.filter (fun A => x ∈ A)).card ≤ k) (b : Fin n) :
    (∑ i ∈ pairs n D, if b ∈ bits n i.2 then wt n i.1 i.2 else 0) ≤ 694/10000 := by
  unfold pairs
  rw [sum_sigma]
  refine le_trans ?_ (bounds hk).2.1
  calc
    _ ≤ ∑ A ∈ mainSets D, (inc (edges n A) b.val : ℝ) * (d * a^(k-1)) := by
      refine sum_le_sum fun A hA => ?_
      obtain ⟨hD,h0⟩ := mem_filter.mp hA
      obtain ⟨hsub,hkA⟩ := ha A hD
      have g := (cover_bounds hc hsub).2 b.val
      rw [erase_eq_of_notMem h0, hkA] at g
      simp only [mem_bits]
      rw [← sum_filter, ← mul_le_mul_iff_left₀ a_pos, mul_assoc, mul_assoc,
        ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k), ← mul_assoc]
      exact g
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (total_inc hd _) (mul_nonneg d_pos.le (pow_nonneg a_pos.le _))

end UniHam.Trans
end

section
namespace UniHam.Trans
open Finset Classical

theorem union_le {X Y : Type} (s : Finset X) (t : Finset Y) (w : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (P : X → Prop) (Q : Y → X → Prop)
    [DecidablePred P] [∀ y, DecidablePred (Q y)]
    (h : ∀ x, P x → ∃ y ∈ t, Q y x) :
    ∑ x ∈ s.filter P, w x ≤ ∑ y ∈ t, ∑ x ∈ s.filter (Q y), w x := by
  simp only [sum_filter]
  rw [sum_comm (s := t)]
  refine sum_le_sum fun x _ => ?_
  have hn : ∀ y ∈ t, 0 ≤ if Q y x then w x else 0 :=
    fun y _ => by split <;> first | exact hw x | exact le_rfl
  split
  next hx =>
    obtain ⟨y,hy,hq⟩ := h x hx
    exact (if_pos hq : (if Q y x then w x else 0) = w x).symm.le.trans
      (single_le_sum hn hy)
  next => exact sum_nonneg hn

variable {B I : Type} [Fintype I] [DecidableEq B]
    (Z R : I → Finset B) (m : I → ℝ)

theorem load_le (hm : ∀ i, 0 ≤ m i) (F : I → Finset B) (S : Finset B)
    (v : ℝ) (hv : ∀ b, (∑ i, if b ∈ F i then m i else 0) ≤ v) :
    (∑ i ∈ univ.filter (fun i => ∃ b ∈ S, b ∈ F i), m i) ≤ S.card * v := by
  refine (union_le univ S m hm _ (fun b i => b ∈ F i) (fun _ h => h)).trans ?_
  calc
    _ ≤ ∑ _b ∈ S, v := sum_le_sum fun b _ => by
      simp only [sum_filter]
      exact hv b
    _ = _ := by rw [sum_const, nsmul_eq_mul]

theorem conflict_le (hm : ∀ i, 0 ≤ m i)
    (hz : ∀ b, (∑ i, if b ∈ Z i then m i else 0) ≤ 719/10000)
    (hr : ∀ b, (∑ i, if b ∈ R i then m i else 0) ≤ 694/10000)
    (X Y : Finset B) :
    (27/40 : ℝ)^X.card * (13/40 : ℝ)^Y.card *
      (∏ i ∈ univ.filter (fun i => Conflict X Y (Z i) (R i)), (1+m i)) ≤
      c^(X.card+Y.card) * mass X.card Y.card := by
  let L := univ.filter fun i => ∃ b ∈ X, b ∈ R i
  let H := univ.filter fun i => ∃ b ∈ Y, b ∈ Z i
  have he : (univ.filter fun i => Conflict X Y (Z i) (R i)) = L ∪ H := by
    ext i
    rw [mem_filter, mem_union, mem_filter, mem_filter]
    simp only [Conflict,mem_univ,true_and]
  rw [he]
  have hs : ∑ i ∈ L ∪ H, m i ≤ X.card * (694/10000) + Y.card * (719/10000) := by
    have hu := sum_union_inter (s₁ := L) (s₂ := H) (f := m)
    exact (le_trans (le_add_of_nonneg_right (sum_nonneg (s := L ∩ H) (fun i _ => hm i)))
      hu.le).trans (add_le_add (load_le m hm R X _ hr) (load_le m hm Z Y _ hz))
  have hp : (∏ i ∈ L ∪ H, (1+m i)) ≤
      Real.exp (694/10000)^X.card * Real.exp (719/10000)^Y.card := by
    have g := Real.exp_le_exp.mpr hs
    rw [Real.exp_sum, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul] at g
    exact le_trans (prod_le_prod (fun i _ => add_nonneg zero_le_one (hm i))
      (fun i _ => by rw [add_comm]; exact Real.add_one_le_exp (m i))) g
  refine (mul_le_mul_of_nonneg_left hp (by positivity :
    (0:ℝ) ≤ (27/40 : ℝ)^X.card * (13/40 : ℝ)^Y.card)).trans ?_
  rw [mul_mul_mul_comm, ← mul_pow, ← mul_pow]
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) expZ X.card)
    (pow_le_pow_left₀ (by positivity) expR Y.card) (by positivity)
    (pow_nonneg (mul_nonneg c_pos.le a_pos.le) _)).trans ?_
  rw [mul_pow, mul_pow, pow_add, mass, mul_mul_mul_comm (c ^ X.card)]
  
theorem apply_local [Fintype B] (hl : LocalLaw)
    (hd : ∀ i, Disjoint (Z i) (R i))
    (hm : ∀ i, m i = mass (Z i).card (R i).card)
    (hk : ∀ i, 17 ≤ (Z i).card + 2*(R i).card)
    (hz : ∀ b, (∑ i, if b ∈ Z i then m i else 0) ≤ 719/10000)
    (hr : ∀ b, (∑ i, if b ∈ R i then m i else 0) ≤ 694/10000) :
    ∃ w : (B → Bool) → ℝ, (∀ ω, 0 ≤ w ω) ∧ ∑ ω, w ω = 1 ∧
      (∀ ω, w ω ≠ 0 → ∀ i, ¬ Occurs (Z i) (R i) ω) ∧
      ∀ X Y : Finset B, Disjoint X Y →
        ∑ ω ∈ univ.filter (fun ω => Occurs X Y ω), w ω ≤ mass X.card Y.card := by
  have hn : ∀ i, 0 ≤ m i := fun i => (hm i).symm ▸ mass_nn _ _
  have hb := conflict_le Z R m hn hz hr
  suffices h : ∀ i, (27/40 : ℝ)^(Z i).card * (13/40 : ℝ)^(R i).card * (1+m i) *
      (∏ j ∈ univ.filter (fun j => Conflict (Z i) (R i) (Z j) (R j)), (1+m j)) ≤ m i by
    obtain ⟨w,hw,hs,ho,he⟩ := hl B I Z R m (13/40) (27/40) (by norm_num)
      (by norm_num) (by norm_num) hd hn h
    have hB : (fun x y : B => Classical.propDecidable (x = y)) = (inferInstance : DecidableEq B) := Subsingleton.elim _ _
    rw [hB] at hs he
    refine ⟨w,hw,hs,ho,fun X Y g => (he X Y g).trans ((hb X Y).trans ?_)⟩
    exact mul_le_of_le_one_left (mass_nn _ _)
      (pow_le_one₀ c_pos.le (by norm_num [c]))
  intro i
  rw [mul_right_comm]
  refine (mul_le_mul_of_nonneg_right (hb (Z i) (R i)) (add_nonneg zero_le_one (hn i))).trans ?_
  rw [hm i, mul_right_comm]
  exact mul_le_of_le_one_left (mass_nn _ _) (margin (hk i))

end UniHam.Trans
end

section
namespace UniHam.Trans
open Finset Classical

variable {n k : ℕ} {D : Finset (Finset ℕ)}

theorem get_weights (hl : LocalLaw) (hc : CoverLaw) (hk : 17 ≤ k)
    (ha : ∀ A ∈ D, A ⊆ range n ∧ A.card = k)
    (hd : ∀ x, (D.filter (fun A => x ∈ A)).card ≤ k) :
    ∃ w : (Fin n → Bool) → ℝ, (∀ ω, 0 ≤ w ω) ∧ ∑ ω, w ω = 1 ∧
      (∀ ω, w ω ≠ 0 → ∀ A ∈ mainSets D, ∃ x ∈ A, x ∈ selected n (truth ω)) ∧
      ∀ X Y : Finset (Fin n), Disjoint X Y →
        ∑ ω ∈ univ.filter (fun ω => Occurs X Y ω), w ω ≤ mass X.card Y.card := by
  let Z := fun i : ↥(pairs n D) => bits n (oddBits n i.val.1)
  let R := fun i : ↥(pairs n D) => bits n i.val.2
  let m := fun i : ↥(pairs n D) => wt n i.val.1 i.val.2
  have hs (i : ↥(pairs n D)) : i.val.1 ∈ mainSets D ∧ i.val.2 ∈ choices n i.val.1 :=
    mem_sigma.mp i.property
  have hz (i : ↥(pairs n D)) : (Z i).card = (oddBits n i.val.1).card :=
    card_bits (filter_subset _ _)
  have hr (i : ↥(pairs n D)) : (R i).card = i.val.2.card :=
    card_bits (choice_spec (hs i).2).1
  have hm (i : ↥(pairs n D)) : m i = mass (Z i).card (R i).card := by
    rw [hz,hr]
    rfl
  have hsize (i : ↥(pairs n D)) : 17 ≤ (Z i).card + 2*(R i).card := by
    obtain ⟨hD,h0⟩ := mem_filter.mp (hs i).1
    obtain ⟨hsub,he⟩ := ha _ hD
    have h := countBits hsub
    rw [erase_eq_of_notMem h0, he] at h
    rw [hz,hr]
    exact (hk.trans h.symm.le).trans (Nat.add_le_add_left (size_choice (hs i).2) _)
  have hZ (b : Fin n) : (∑ i, if b ∈ Z i then m i else 0) ≤ 719/10000 := by
    have h := loadZ hc hk ha hd b
    rw [← sum_attach] at h
    exact h
  have hR (b : Fin n) : (∑ i, if b ∈ R i then m i else 0) ≤ 694/10000 := by
    have h := loadR hc hk ha hd b
    rw [← sum_attach] at h
    exact h
  obtain ⟨w,hw,ht,ho,hb⟩ := apply_local Z R m hl
    (fun i => choice_disj (hs i).2) hm hsize hZ hR
  refine ⟨w,hw,ht,?_,hb⟩
  intro ω hω A hA
  by_contra g
  obtain ⟨Y,hY,hy⟩ := missed (ha A (mem_filter.mp hA).1).1 ω g
  exact ho ω hω ⟨⟨A,Y⟩,mem_sigma.mpr ⟨hA,hY⟩⟩ hy

theorem escape {X : Type} [Fintype X] (P : X → Prop) [DecidablePred P]
    (w : X → ℝ) (ht : ∑ x, w x = 1)
    (h : ∑ x ∈ univ.filter P, w x < 1) : ∃ x, w x ≠ 0 ∧ ¬ P x := by
  by_contra g
  have he : ∑ x ∈ univ.filter P, w x = ∑ x, w x := by
    refine sum_subset (filter_subset _ _) ?_
    intro x hx hn
    by_contra hw
    exact g ⟨x,hw,fun hp => hn (mem_filter.mpr ⟨hx,hp⟩)⟩
  exact h.ne (he.trans ht)

theorem transversalLaw (hl : LocalLaw) (hc : CoverLaw) : TransversalLaw := by
  intro n k _hn hk D ha hd
  obtain ⟨w,hw,ht,ho,hb⟩ := get_weights hl hc hk ha hd
  let F := D.filter fun A => 0 ∈ A
  let miss := fun (A : Finset ℕ) (ω : Fin n → Bool) =>
    ¬ ∃ x ∈ A, x ∈ selected n (truth ω)
  have hs (A : Finset ℕ) (hA : A ∈ F) :
      ∑ ω ∈ univ.filter (miss A), w ω ≤ a^(k-1) := by
    obtain ⟨hD,h0⟩ := mem_filter.mp hA
    obtain ⟨hsub,he⟩ := ha _ hD
    refine (union_le univ (choices n A) w hw (miss A)
      (fun Y ω => Occurs (bits n (oddBits n A)) (bits n Y) ω) (missed hsub)).trans ?_
    have g := (cover_bounds hc hsub).1
    rw [card_erase_of_mem h0,he] at g
    refine le_trans (sum_le_sum fun Y hY => ?_) g
    have h := hb _ _ (choice_disj hY)
    rw [card_bits (X := oddBits n A) (filter_subset _ _),card_bits (choice_spec hY).1] at h
    exact h
  let P := fun ω => ∃ A ∈ F, miss A ω
  have hP : ∑ ω ∈ univ.filter P, w ω < 1 := by
    refine lt_of_le_of_lt (union_le univ F w hw P miss (fun _ h => h)) ?_
    refine lt_of_le_of_lt (sum_le_sum hs) ?_
    rw [sum_const,nsmul_eq_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (hd 0)) (pow_nonneg a_pos.le _)) (bounds hk).2.2
  obtain ⟨ω,hω,hgood⟩ := escape P w ht hP
  obtain ⟨hf,hend⟩ := free n (truth ω)
  refine ⟨selected n (truth ω),filter_subset _ _,hf,hend,?_⟩
  intro A hA
  by_cases h0 : 0 ∈ A
  · by_contra hm
    exact hgood ⟨A,mem_filter.mpr ⟨hA,h0⟩,hm⟩
  · exact ho ω hω A (mem_filter.mpr ⟨hA,h0⟩)

end UniHam.Trans
end

section
/- Adapted from the merged site proofs.
R1.H1 by @lzvxck and 27mgz45t8z-svg, using rotation code by @luciusacarr.
R1.H2 by @drobison00, @bradenchurch and @luciusacarr.
The two arguments share the indexing, rotation and walk constructions. -/

namespace OMA.SheehanR1

def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (c : G.Walk v v), OMA.S_opg_uniquely_hamiltonian_graphs.IsHamiltonCycle G c →
    ∀ I : Finset V,
      (∀ x ∈ I, ∀ y ∈ I, s(x, y) ∉ c.edges) →
      (∀ u : V, u ∉ I → ∃ w ∈ I, G.Adj u w ∧ s(u, w) ∉ c.edges) →
      ∃ (w : V) (c' : G.Walk w w), OMA.S_opg_uniquely_hamiltonian_graphs.IsHamiltonCycle G c' ∧
        c'.edges.toFinset ≠ c.edges.toFinset

end OMA.SheehanR1

namespace UniHam.Site

open SimpleGraph Finset

lemma cycle_indexing {V : Type} [Fintype V] [DecidableEq V] [NeZero (Fintype.card V)]
    (G : SimpleGraph V) (v : V) (c : G.Walk v v)
    (hc : OMA.S_opg_uniquely_hamiltonian_graphs.IsHamiltonCycle G c) :
    3 ≤ Fintype.card V ∧
    ∃ (e : Fin (Fintype.card V) ≃ V),
      (∀ i : Fin (Fintype.card V), G.Adj (e i) (e (i + 1))) ∧
      (∀ x y : V, s(x, y) ∈ c.edges ↔
        ∃ i : Fin (Fintype.card V), s(x, y) = s(e i, e (i + 1))) := by
  have hcyc : c.IsCycle := hc.1
  have hham : ∀ w, w ∈ c.support := hc.2
  have h3 : 3 ≤ c.length := hcyc.three_le_length
  have hnodup : c.support.dropLast.Nodup := hcyc.nodup_dropLast_support
  have hlen_sup : c.support.length = c.length + 1 := Walk.length_support c
  have hlen_dl : c.support.dropLast.length = c.length := by
    rw [List.length_dropLast, hlen_sup]; omega
  have hmem_dl : ∀ w : V, w ∈ c.support.dropLast := by
    intro w
    have hw := hham w
    have hne : c.support ≠ [] := Walk.support_ne_nil c
    have hsplit : c.support = c.support.dropLast ++ [c.support.getLast hne] :=
      (List.dropLast_append_getLast hne).symm
    rw [hsplit, List.mem_append, List.mem_singleton] at hw
    rcases hw with hw | rfl
    · exact hw
    · have hlast : c.support.getLast hne = v := Walk.getLast_support c
      have hpos : 0 < c.support.dropLast.length := by rw [hlen_dl]; omega
      have h0 : c.support.dropLast[0] = v := by
        rw [List.getElem_dropLast (by omega), ← List.head_eq_getElem_zero hne, Walk.head_support c]
      have hmem : v ∈ c.support.dropLast :=
        Eq.subst (motive := fun x => x ∈ c.support.dropLast) h0 (List.getElem_mem hpos)
      rw [hlast]
      exact hmem
  have hcard : c.length = Fintype.card V := by
    have h1 : c.support.dropLast.toFinset = Finset.univ := by
      ext w; simp [hmem_dl w]
    have h2 := congrArg Finset.card h1
    rw [List.toFinset_card_of_nodup hnodup, Finset.card_univ, hlen_dl] at h2
    exact h2
  have hn3 : 3 ≤ Fintype.card V := hcard ▸ h3
  have hbij : Function.Bijective (fun i : Fin (Fintype.card V) =>
      c.support.dropLast[i.val]'(by rw [hlen_dl, hcard]; exact i.isLt)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun i j hij => ?_, by simp⟩
    exact Fin.ext (hnodup.getElem_inj_iff.mp hij)
  let e : Fin (Fintype.card V) ≃ V := Equiv.ofBijective _ hbij
  have he_def : ∀ i : Fin (Fintype.card V),
      e i = c.support.dropLast[i.val]'(by rw [hlen_dl, hcard]; exact i.isLt) :=
    fun _ => rfl
  have hgetVert_eq : ∀ i : ℕ, (hi : i < Fintype.card V) →
      c.getVert i = e ⟨i, hi⟩ := by
    intro i hi
    rw [he_def, Walk.getVert_eq_support_getElem c (by rw [hcard]; omega),
      List.getElem_dropLast]
  have hlast_eq : c.getVert (Fintype.card V) = e ⟨0, by omega⟩ := by
    calc
      c.getVert (Fintype.card V) = c.getVert c.length := by rw [hcard]
      _ = v := Walk.getVert_length c
      _ = c.support.head (Walk.support_ne_nil c) := (Walk.head_support c).symm
      _ = c.support[0]'(by rw [hlen_sup]; omega) := List.head_eq_getElem_zero _
      _ = c.support.dropLast[0]'(by rw [hlen_dl]; omega) := (List.getElem_dropLast _).symm
      _ = e ⟨0, by omega⟩ := (he_def ⟨0, by omega⟩).symm
  have hfin_last : ∀ i : Fin (Fintype.card V), i.val + 1 = Fintype.card V →
      i + 1 = ⟨0, by omega⟩ := fun i h => by
    ext
    simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < Fintype.card V), h]
  have hfin_lt : ∀ (i : Fin (Fintype.card V)) (hlt : i.val + 1 < Fintype.card V),
      i + 1 = ⟨i.val + 1, hlt⟩ := fun i hlt => by
    ext
    simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < Fintype.card V),
      Nat.mod_eq_of_lt hlt]
  have hadj : ∀ i : Fin (Fintype.card V), G.Adj (e i) (e (i + 1)) := by
    intro i
    have hi_len : i.val < c.length := by rw [hcard]; exact i.isLt
    have hadj_i := c.adj_getVert_succ hi_len
    rw [hgetVert_eq i.val i.isLt] at hadj_i
    by_cases hlast : i.val + 1 = Fintype.card V
    · have hi1 := hfin_last i hlast
      have hgv : c.getVert (i.val + 1) = e (i + 1) := by
        rw [hlast, hi1]; exact hlast_eq
      rwa [hgv] at hadj_i
    · have hi_lt : i.val + 1 < Fintype.card V := by omega
      have hi1 := hfin_lt i hi_lt
      have hgv : c.getVert (i.val + 1) = e (i + 1) := by
        rw [hi1]; exact hgetVert_eq (i.val + 1) hi_lt
      rwa [hgv] at hadj_i
  have hedges : ∀ x y : V, s(x, y) ∈ c.edges ↔
      ∃ i : Fin (Fintype.card V), s(x, y) = s(e i, e (i + 1)) := by
    intro x y
    rw [Walk.mk_mem_edges_iff_exists]
    constructor
    · rintro ⟨i, hi, hs⟩
      have hiV : i < Fintype.card V := hcard ▸ hi
      refine ⟨⟨i, hiV⟩, ?_⟩
      rw [← hs, hgetVert_eq i hiV]
      by_cases hlast : i + 1 = Fintype.card V
      · have hi1 := hfin_last ⟨i, hiV⟩ hlast
        rw [hlast, hi1, hlast_eq]
      · have hi_lt : i + 1 < Fintype.card V := by omega
        have hi1 := hfin_lt ⟨i, hiV⟩ hi_lt
        rw [hi1, hgetVert_eq (i + 1) hi_lt]
    · rintro ⟨i, hs⟩
      refine ⟨i.val, by rw [hcard]; exact i.isLt, ?_⟩
      rw [hs, hgetVert_eq i.val i.isLt]
      by_cases hlast : i.val + 1 = Fintype.card V
      · have hi1 := hfin_last i hlast
        rw [hlast, hi1, hlast_eq]
      · have hi_lt : i.val + 1 < Fintype.card V := by omega
        have hi1 := hfin_lt i hi_lt
        rw [hi1, hgetVert_eq (i.val + 1) hi_lt]
  exact ⟨hn3, e, hadj, hedges⟩

private def rotIdx (n k j : ℕ) : ℕ :=
  if j ≤ k then j else n + k - j

private lemma rotIdx_lt {n k j : ℕ} (_hk : k + 2 < n) (hj : j < n) : rotIdx n k j < n := by
  unfold rotIdx
  split_ifs <;> omega

private lemma rotIdx_invol {n k j : ℕ} (_hk : k + 2 < n) (hj : j < n) :
    rotIdx n k (rotIdx n k j) = j := by
  unfold rotIdx
  split_ifs <;> omega

private lemma rotIdx_eq_iff {n k j₁ j₂ : ℕ} (hk : k + 2 < n) (h1 : j₁ < n) (h2 : j₂ < n) :
    rotIdx n k j₁ = rotIdx n k j₂ ↔ j₁ = j₂ := by
  constructor
  · intro h
    have := congrArg (rotIdx n k) h
    rwa [rotIdx_invol hk h1, rotIdx_invol hk h2] at this
  · rintro rfl; rfl

private def rotFin {n : ℕ} (P : Fin n → Fin n) (k : ℕ) (hk : k + 2 < n) : Fin n → Fin n :=
  fun j => P ⟨rotIdx n k j.val, rotIdx_lt hk j.isLt⟩

private lemma rotFin_invol {n : ℕ} (P : Fin n → Fin n) (k : ℕ) (hk : k + 2 < n) :
    rotFin (rotFin P k hk) k hk = P := by
  ext ⟨j, hj⟩
  simp only [rotFin, rotIdx_invol hk hj]

private lemma rotFin_inj {n : ℕ} {P : Fin n → Fin n} (hP : Function.Injective P)
    {k : ℕ} (hk : k + 2 < n) : Function.Injective (rotFin P k hk) := by
  intro ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ h
  have h1 := hP h
  simp only [Fin.mk.injEq, rotIdx_eq_iff hk hj₁ hj₂] at h1
  exact Fin.ext h1

private lemma walkOfChain_exists {V : Type*} (G : SimpleGraph V) (l : List V) (hl : l ≠ [])
    (hadj : ∀ i : ℕ, (hi : i + 1 < l.length) → G.Adj l[i] l[i + 1]) :
    ∃ p : G.Walk (l.head hl) (l.getLast hl),
      p.support = l ∧ p.length + 1 = l.length ∧
      ∀ e, e ∈ p.edges ↔ ∃ i : ℕ, ∃ (hi : i + 1 < l.length), e = s(l[i], l[i + 1]) := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a t ih =>
    cases t with
    | nil =>
      refine ⟨Walk.nil, by simp, by simp, ?_⟩
      intro e
      simp
    | cons b t' =>
      have ht_ne : b :: t' ≠ [] := List.cons_ne_nil _ _
      have hadj_t : ∀ i : ℕ, (hi : i + 1 < (b :: t').length) →
          G.Adj (b :: t')[i] (b :: t')[i + 1] := by
        intro i hi
        have h1 := hadj (i + 1) (by simp only [List.length_cons] at hi ⊢; omega)
        simpa only [List.getElem_cons_succ] using h1
      obtain ⟨q, hq_sup, hq_len, hq_edges⟩ := ih ht_ne hadj_t
      have hab : G.Adj a ((b :: t').head ht_ne) := hadj 0 (by simp)
      refine ⟨(Walk.cons hab q).copy (List.head_cons (a := a) (l := b :: t') (h := hl)).symm
          (List.getLast_cons ht_ne).symm, ?_, ?_, ?_⟩
      · simp only [Walk.support_copy, Walk.support_cons, hq_sup]
      · rw [Walk.length_copy, Walk.length_cons, hq_len]
        rfl
      · intro e
        simp only [Walk.edges_copy, Walk.edges_cons, List.mem_cons, hq_edges]
        constructor
        · rintro (rfl | ⟨i, hi, rfl⟩)
          · exact ⟨0, by simp, rfl⟩
          · exact ⟨i + 1, by simp only [List.length_cons] at hi ⊢; omega, by simp⟩
        · rintro ⟨i, hi, rfl⟩
          cases i with
          | zero => left; rfl
          | succ i' =>
            right
            exact ⟨i', by simp only [List.length_cons] at hi ⊢; omega, by simp⟩

private lemma q9 (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hc : ∀ i : Fin n, G.Adj i (i + 1))
    (z22 : ∀ z : Fin n, z ≠ 0 → z ≠ 1 → G.degree z % 2 = 1) :
    ∃ (p : Fin n → Fin n), Function.Injective p ∧
      p ⟨0, by omega⟩ = 0 ∧ p ⟨1, by omega⟩ = 1 ∧
      (∀ i : ℕ, (hi : i + 1 < n) → G.Adj (p ⟨i, by omega⟩) (p ⟨i + 1, hi⟩)) ∧
      G.Adj (p ⟨n - 1, by omega⟩) 0 ∧
      ∃ i : ℕ, ∃ (hi : i < n), p ⟨i, hi⟩ ≠ ⟨i, hi⟩ := by
  classical
  let IsGood (P : Fin n → Fin n) : Prop :=
    Function.Injective P ∧
    P ⟨0, by omega⟩ = 0 ∧
    P ⟨1, by omega⟩ = 1 ∧
    (∀ i : ℕ, (hi : i + 1 < n) → G.Adj (P ⟨i, by omega⟩) (P ⟨i + 1, hi⟩))
  let LVert := { P : Fin n → Fin n // IsGood P }
  let LAdj : LVert → LVert → Prop := fun P Q =>
    ∃ k : ℕ, ∃ hk : k + 2 < n, 1 ≤ k ∧
      G.Adj (P.1 ⟨n - 1, by omega⟩) (P.1 ⟨k, by omega⟩) ∧
      Q.1 = rotFin P.1 k hk
  have z58 : ∀ P Q, LAdj P Q → LAdj Q P := by
    rintro ⟨P, hP⟩ ⟨Q, hQ⟩ ⟨k, hk, z29, z4, z14⟩
    dsimp only at z4 z14
    refine ⟨k, hk, z29, ?_, ?_⟩
    · have z88 : Q ⟨n - 1, by omega⟩ = P ⟨k + 1, by omega⟩ := by
        rw [z14]
        dsimp only [rotFin]
        have z9 : (⟨rotIdx n k (n - 1), rotIdx_lt hk (by omega : n - 1 < n)⟩ : Fin n) =
            ⟨k + 1, by omega⟩ := by
          ext; simp only [rotIdx, show ¬ (n - 1 ≤ k) by omega, ↓reduceIte]; omega
        rw [z9]
      have z97 : Q ⟨k, by omega⟩ = P ⟨k, by omega⟩ := by
        rw [z14]
        dsimp only [rotFin]
        have z9 : (⟨rotIdx n k k, rotIdx_lt hk (by omega : k < n)⟩ : Fin n) =
            ⟨k, by omega⟩ := by
          ext; simp only [rotIdx, le_refl, ↓reduceIte]
        rw [z9]
      change G.Adj (Q ⟨n - 1, by omega⟩) (Q ⟨k, by omega⟩)
      rw [z88, z97]
      exact (hP.2.2.2 k (by omega)).symm
    · exact (rotFin_invol P k hk).symm.trans (congrArg (fun f => rotFin f k hk) z14.symm)
  have z35 : ∀ P, ¬ LAdj P P := by
    rintro ⟨P, hP⟩ ⟨k, hk, _, _, z53⟩
    dsimp only at z53
    have hv := congrArg (fun f => f ⟨k + 1, by omega⟩) z53
    have z9 : (⟨rotIdx n k (k + 1), rotIdx_lt hk (by omega : k + 1 < n)⟩ : Fin n) =
        ⟨n - 1, by omega⟩ := by
      ext; simp only [rotIdx, show ¬ (k + 1 ≤ k) by omega, ↓reduceIte]; omega
    have z106 : rotFin P k hk ⟨k + 1, by omega⟩ = P ⟨n - 1, by omega⟩ := by
      dsimp only [rotFin]; rw [z9]
    rw [z106] at hv
    have z18 := congrArg Fin.val (hP.1 hv)
    simp only at z18
    omega
  let L : SimpleGraph LVert := ⟨LAdj, ⟨fun _ _ => z58 _ _⟩, ⟨z35⟩⟩
  have z41 : ∀ (P : LVert) (k : ℕ) (hk : k + 2 < n), 1 ≤ k →
      G.Adj (P.1 ⟨n - 1, by omega⟩) (P.1 ⟨k, by omega⟩) →
      IsGood (rotFin P.1 k hk) := by
    intro ⟨P, hP⟩ k hk z29 z4
    dsimp only at z4
    refine ⟨rotFin_inj hP.1 hk, ?_, ?_, ?_⟩
    · dsimp only [rotFin]
      have z9 : (⟨rotIdx n k 0, rotIdx_lt hk (by omega : 0 < n)⟩ : Fin n) = ⟨0, by omega⟩ := by
        ext; simp [rotIdx]
      rw [z9]; exact hP.2.1
    · dsimp only [rotFin]
      have z9 : (⟨rotIdx n k 1, rotIdx_lt hk (by omega : 1 < n)⟩ : Fin n) = ⟨1, by omega⟩ := by
        ext; simp [rotIdx, z29]
      rw [z9]; exact hP.2.2.1
    · intro i hi
      dsimp only [rotFin]
      by_cases hik : i + 1 ≤ k
      · have z10 : (⟨rotIdx n k i, rotIdx_lt hk (by omega : i < n)⟩ : Fin n) = ⟨i, by omega⟩ := by
          ext; simp [rotIdx, show i ≤ k by omega]
        have z11 : (⟨rotIdx n k (i + 1), rotIdx_lt hk hi⟩ : Fin n) = ⟨i + 1, hi⟩ := by
          ext; simp [rotIdx, hik]
        rw [z10, z11]
        exact hP.2.2.2 i hi
      · by_cases hik0 : i ≤ k
        · have z111 : i = k := by omega
          subst i
          have z10 : (⟨rotIdx n k k, rotIdx_lt hk (by omega : k < n)⟩ : Fin n) = ⟨k, by omega⟩ := by
            ext; simp [rotIdx]
          have z11 : (⟨rotIdx n k (k + 1), rotIdx_lt hk hi⟩ : Fin n) = ⟨n - 1, by omega⟩ := by
            ext; simp only [rotIdx, show ¬ (k + 1 ≤ k) by omega, ↓reduceIte]; omega
          rw [z10, z11]
          exact z4.symm
        · have z10 : (⟨rotIdx n k i, rotIdx_lt hk (by omega : i < n)⟩ : Fin n) =
              ⟨n + k - i, by omega⟩ := by
            ext; simp [rotIdx, hik0]
          have z11 : (⟨rotIdx n k (i + 1), rotIdx_lt hk hi⟩ : Fin n) =
              ⟨n + k - (i + 1), by omega⟩ := by
            ext; simp [rotIdx, hik]
          rw [z10, z11]
          have z92 : n + k - (i + 1) + 1 < n := by omega
          have z71 := (hP.2.2.2 (n + k - (i + 1)) z92).symm
          convert z71 using 2; ext; dsimp only; omega
  have z43 : IsGood (fun i : Fin n => i) := by
    refine ⟨Function.injective_id, rfl, by ext; simp [Nat.mod_eq_of_lt (by omega : 1 < n)], ?_⟩
    intro i hi
    have z93 : (⟨i, by omega⟩ : Fin n) + 1 = ⟨i + 1, hi⟩ := by
      ext
      simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt hi]
    exact z93 ▸ hc ⟨i, by omega⟩
  let P0 : LVert := ⟨fun i : Fin n => i, z43⟩
  have z63 : ∀ P : LVert, L.degree P =
      (Finset.univ.filter fun k : Fin n =>
        1 ≤ k.val ∧ k.val < n - 2 ∧ G.Adj (P.1 ⟨n - 1, by omega⟩) (P.1 k)).card := by
    intro P
    rw [SimpleGraph.degree, SimpleGraph.neighborFinset_def]
    have z103 :
        (Finset.univ.filter fun k : Fin n =>
          1 ≤ k.val ∧ k.val < n - 2 ∧ G.Adj (P.1 ⟨n - 1, by omega⟩) (P.1 k)).card =
        (L.neighborSet P).toFinset.card := by
      have z42 : ∀ (a b : Fin n), 1 ≤ a.val → ∀ (hlt : a.val < b.val) (z28 : b.val + 2 < n),
          rotFin P.1 a.val (lt_trans (Nat.add_lt_add_right hlt 2) z28) ≠
            rotFin P.1 b.val z28 := by
        intro a b _ hlt z28 z2
        have z95 : a.val + 2 < n := lt_trans (Nat.add_lt_add_right hlt 2) z28
        have hv := congrArg (fun f => f ⟨a.val + 1, by omega⟩) z2
        have z10 : (⟨rotIdx n a.val (a.val + 1), rotIdx_lt z95
            (by omega : a.val + 1 < n)⟩ : Fin n) = ⟨n - 1, by omega⟩ := by
          ext; simp only [rotIdx, show ¬ (a.val + 1 ≤ a.val) by omega, ↓reduceIte]; omega
        have z11 : (⟨rotIdx n b.val (a.val + 1), rotIdx_lt z28
            (by omega : a.val + 1 < n)⟩ : Fin n) = ⟨a.val + 1, by omega⟩ := by
          ext; simp only [rotIdx, show a.val + 1 ≤ b.val by omega, ↓reduceIte]
        have h1 : rotFin P.1 a.val z95 ⟨a.val + 1, by omega⟩ = P.1 ⟨n - 1, by omega⟩ := by
          dsimp only [rotFin]; rw [z10]
        have h2 : rotFin P.1 b.val z28 ⟨a.val + 1, by omega⟩ = P.1 ⟨a.val + 1, by omega⟩ := by
          dsimp only [rotFin]; rw [z11]
        rw [h1, h2] at hv
        have z18 := congrArg Fin.val (P.2.1 hv)
        simp only at z18; omega
      refine Finset.card_bij
        (fun k hk =>
          have z39 := (mem_filter.mp hk).2
          have z96 : k.val + 2 < n := by omega
          ⟨rotFin P.1 k.val z96, z41 P k.val z96 z39.1 z39.2.2⟩)
        ?_ ?_ ?_
      · intro k hk
        have z39 := (mem_filter.mp hk).2
        rw [Set.mem_toFinset, mem_neighborSet]
        exact ⟨k.val, by omega, z39.1, z39.2.2, rfl⟩
      · intro k₁ z116 k₂ z117 z2
        have z65 := (mem_filter.mp z116).2
        have z66 := (mem_filter.mp z117).2
        have z76 : rotFin P.1 k₁.val (by omega) = rotFin P.1 k₂.val (by omega) :=
          congrArg Subtype.val z2
        rcases lt_trichotomy k₁.val k₂.val with hlt | z100 | z109
        · exact absurd z76 (z42 k₁ k₂ z65.1 hlt (by omega))
        · exact Fin.ext z100
        · exact absurd z76.symm (z42 k₂ k₁ z66.1 z109 (by omega))
      · rintro ⟨Q, hQ⟩ z17
        rw [Set.mem_toFinset, mem_neighborSet] at z17
        rcases z17 with ⟨k, hk, z29, z4, z14⟩
        refine ⟨⟨k, by omega⟩, mem_filter.mpr ⟨mem_univ _, z29, by simp only; omega, z4⟩, ?_⟩
        exact Subtype.ext z14.symm
    exact z103.symm.trans (by simp)
  have z23 : ∀ P : LVert,
      (Odd (L.degree P) ↔ G.Adj (P.1 ⟨n - 1, by omega⟩) 0) := by
    intro P
    rw [z63 P]
    set z := P.1 ⟨n - 1, by omega⟩
    have z118 : G.degree z % 2 = 1 := by
      apply z22
      · intro h
        have z2 := P.2.1 (h.trans P.2.2.1.symm)
        have hv := congrArg Fin.val z2
        dsimp only at hv
        omega
      · intro h
        have z2 := P.2.1 (h.trans P.2.2.2.1.symm)
        have hv := congrArg Fin.val z2
        dsimp only at hv
        omega
    have z69 : Function.Bijective P.1 := (Fintype.bijective_iff_injective_and_card _).mpr ⟨P.2.1, rfl⟩
    let S_idx : Finset (Fin n) := (Finset.univ.filter fun i : Fin n => G.Adj z (P.1 i))
    have z60 : S_idx.card = G.degree z := by
      have : S_idx.card = (G.neighborFinset z).card := by
        refine Finset.card_bij (fun i _ => P.1 i) ?_ ?_ ?_
        · intro i hi; rw [mem_neighborFinset]; exact (mem_filter.mp hi).2
        · intro i₁ _ i₂ _ h; exact P.2.1 h
        · intro w hw
          rw [mem_neighborFinset] at hw
          obtain ⟨i, rfl⟩ := z69.2 w
          exact ⟨i, mem_filter.mpr ⟨mem_univ _, hw⟩, rfl⟩
      exact this
    let z24 : Fin n := ⟨n - 2, by omega⟩
    have z48 : z24 ∈ S_idx := by
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      have z68 : (⟨n - 2 + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := by
        ext; simp only; omega
      have z44 := (P.2.2.2.2 (n - 2) (by omega)).symm
      rwa [z68] at z44
    have z36 : ∀ i ∈ S_idx, i = z24 ∨ i = ⟨0, by omega⟩ ∨ (1 ≤ i.val ∧ i.val < n - 2) := by
      intro i hi
      by_cases h1 : i = z24
      · left; exact h1
      · by_cases h0 : i = ⟨0, by omega⟩
        · right; left; exact h0
        · right; right
          have z47 : i ≠ ⟨n - 1, by omega⟩ := by
            intro z2
            exact G.loopless.irrefl z (by simpa [z, z2] using (mem_filter.mp hi).2)
          have z119 : i.val ≠ 0 := fun h => h0 (Fin.ext h)
          have z121 : i.val ≠ n - 2 := fun h => h1 (Fin.ext h)
          have z120 : i.val ≠ n - 1 := fun h => z47 (Fin.ext h)
          omega
    let K_idx : Finset (Fin n) := Finset.univ.filter fun i : Fin n =>
      1 ≤ i.val ∧ i.val < n - 2 ∧ G.Adj z (P.1 i)
    change Odd K_idx.card ↔ G.Adj z 0
    have z20 : (S_idx.erase z24).card = G.degree z - 1 := by
      rw [Finset.card_erase_of_mem z48, z60]
    by_cases hadj0 : G.Adj z 0
    · have z34 : (⟨0, by omega⟩ : Fin n) ∈ S_idx.erase z24 := by
        rw [mem_erase, mem_filter]
        refine ⟨?_, mem_univ _, by rw [P.2.2.1]; exact hadj0⟩
        intro z2
        have z18 := congrArg Fin.val z2
        dsimp only [z24] at z18
        omega
      have z7 : K_idx = (S_idx.erase z24).erase ⟨0, by omega⟩ := by
        ext i
        simp only [K_idx, S_idx, mem_filter, mem_erase, mem_univ, true_and]
        constructor
        · rintro ⟨h1, h2, z15⟩
          refine ⟨fun h => by have hv : i.val = 0 := congrArg Fin.val h; omega,
            fun h => by have hv : i.val = n - 2 := congrArg Fin.val h; omega, z15⟩
        · rintro ⟨h0, h2, z15⟩
          have z78 : i ∈ S_idx := mem_filter.mpr ⟨mem_univ _, z15⟩
          rcases z36 i z78 with rfl | rfl | hk
          · exact absurd rfl h2
          · exact absurd rfl h0
          · exact ⟨hk.1, hk.2, z15⟩
      rw [z7, Finset.card_erase_of_mem z34, z20]
      have z51 := Finset.card_pos.mpr ⟨_, z34⟩
      rw [z20] at z51
      simp only [hadj0, iff_true, Nat.odd_iff]
      omega
    · have z7 : K_idx = S_idx.erase z24 := by
        ext i
        simp only [K_idx, S_idx, mem_filter, mem_erase, mem_univ, true_and]
        constructor
        · rintro ⟨_, h2, z15⟩
          exact ⟨fun h => by have hv : i.val = n - 2 := congrArg Fin.val h; omega, z15⟩
        · rintro ⟨h2, z15⟩
          have z78 : i ∈ S_idx := mem_filter.mpr ⟨mem_univ _, z15⟩
          rcases z36 i z78 with rfl | rfl | hk
          · exact absurd rfl h2
          · exfalso
            apply hadj0
            rwa [P.2.2.1] at z15
          · exact ⟨hk.1, hk.2, z15⟩
      rw [z7, z20]
      simp only [hadj0, iff_false, Nat.odd_iff]
      omega
  have z59 : Odd (L.degree P0) := by
    rw [z23 P0]
    change G.Adj ⟨n - 1, by omega⟩ 0
    have z107 : (⟨n - 1, by omega⟩ : Fin n) + 1 = 0 := by
      ext
      simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n)]
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.mod_self]
    exact z107 ▸ hc ⟨n - 1, by omega⟩
  obtain ⟨P1, hP1_ne, hP1_odd⟩ := L.exists_ne_odd_degree_of_exists_odd_degree P0 z59
  have z30 : G.Adj (P1.1 ⟨n - 1, by omega⟩) 0 := (z23 P1).mp hP1_odd
  have z31 : P1.1 ≠ fun i : Fin n => i := by
    intro z2
    exact hP1_ne (Subtype.ext z2)
  have z89 : ∃ i : Fin n, P1.1 i ≠ i := by
    by_contra h
    push Not at h
    exact z31 (funext h)
  rcases z89 with ⟨i_diff, hi_diff⟩
  exact ⟨P1.1, P1.2.1, P1.2.2.1, P1.2.2.2.1, P1.2.2.2.2, z30,
    i_diff.val, i_diff.isLt, hi_diff⟩

private lemma q10 {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) (c : G.Walk v v)
    (hc : OMA.S_opg_uniquely_hamiltonian_graphs.IsHamiltonCycle G c)
    (edge : Sym2 V) (onCycle : edge ∈ c.edges)
    (exceptional : ∀ u, G.degree u % 2 ≠ 1 → u ∈ edge) :
    ∃ (w : V) (c' : G.Walk w w), OMA.S_opg_uniquely_hamiltonian_graphs.IsHamiltonCycle G c' ∧
      c'.edges.toFinset ≠ c.edges.toFinset := by
  have : Nonempty V := ⟨v⟩
  obtain ⟨z82, e₀, hadj₀, hedges₀⟩ := cycle_indexing G v c hc
  let n := Fintype.card V
  have hn : 3 ≤ n := z82
  have z52 : ∀ f ∈ c.edges, ∃ i : Fin n, f = s(e₀ i, e₀ (i + 1)) := by
    intro f
    induction f using Sym2.inductionOn with
    | _ x y => exact (hedges₀ x y).mp
  obtain ⟨i₀, hedge⟩ := z52 edge onCycle
  let z5 : Fin n ≃ Fin n :=
    ⟨fun i => i + i₀, fun i => i - i₀, fun i => add_sub_cancel_right i i₀, fun i => sub_add_cancel i i₀⟩
  let e : Fin n ≃ V := z5.trans e₀
  have z75 : edge = s(e 0, e 1) := by
    simpa [e, z5, add_comm] using hedge
  have z73 : ∀ i : Fin n, G.Adj (e i) (e (i + 1)) := by
    intro i
    dsimp only [e, Equiv.trans_apply, z5, Equiv.coe_fn_mk]
    have z98 : i + 1 + i₀ = (i + i₀) + 1 := by abel
    rw [z98]
    exact hadj₀ (i + i₀)
  have z45 : ∀ x y : V, s(x, y) ∈ c.edges ↔ ∃ i : Fin n, s(x, y) = s(e i, e (i + 1)) := by
    intro x y
    rw [hedges₀ x y]
    constructor
    · rintro ⟨j, hj⟩
      refine ⟨j - i₀, ?_⟩
      dsimp only [e, Equiv.trans_apply, z5, Equiv.coe_fn_mk]
      have h1 : j - i₀ + i₀ = j := sub_add_cancel j i₀
      have h2 : j - i₀ + 1 + i₀ = j + 1 := by abel
      rw [h1, h2, hj]
    · rintro ⟨i, hi⟩
      refine ⟨i + i₀, ?_⟩
      dsimp only [e, Equiv.trans_apply, z5, Equiv.coe_fn_mk] at hi
      have h2 : i + 1 + i₀ = i + i₀ + 1 := by abel
      rwa [h2] at hi
  let G' : SimpleGraph (Fin n) := SimpleGraph.comap e G
  let ge : G' ≃g G := ⟨e, Iff.rfl⟩
  have z22 (z : Fin n) (hz0 : z ≠ 0) (hz1 : z ≠ 1) : G'.degree z % 2 = 1 := by
    have z64 : G.degree (e z) = G'.degree z := ge.degree_eq z
    by_contra h
    have hz := exceptional (e z) (by rwa [z64])
    rw [z75, Sym2.mem_iff] at hz
    exact hz.elim (fun h0 => hz0 (e.injective h0)) (fun h1 => hz1 (e.injective h1))
  obtain ⟨p, hp_inj, hp0, hp1, hp_adj, hp_last, i_diff, hi_diff_lt, hi_diff⟩ :=
    q9 n hn G' z73 z22
  let l : List V := List.ofFn fun i : Fin n => e (p i)
  have z3 : l ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [l] at this
    omega
  have z19 : l.length = n := by simp [l]
  have z46 : l.Nodup := by
    rw [List.nodup_ofFn]
    exact e.injective.comp hp_inj
  have z80 : ∀ i : ℕ, (hi : i + 1 < l.length) → G.Adj l[i] l[i + 1] := by
    intro i hi
    rw [z19] at hi
    simp only [l, List.getElem_ofFn]
    exact hp_adj i hi
  obtain ⟨q, hq_sup, hq_len, hq_edges⟩ := walkOfChain_exists G l z3 z80
  have z54 : l.head z3 = e ⟨0, by omega⟩ := by
    rw [List.head_eq_getElem_zero]
    simp only [l, List.getElem_ofFn, hp0]
    rfl
  have z1 : l.getLast z3 = e (p ⟨n - 1, by omega⟩) := by
    rw [List.getLast_eq_getElem]
    simp only [l, z19, List.getElem_ofFn]
  have z32 : G.Adj (l.head z3) (l.getLast z3) := by
    rw [z54, z1]
    exact hp_last.symm
  let c' : G.Walk (l.head z3) (l.head z3) := Walk.cons z32 q.reverse
  have z26 : s(l.head z3, l.getLast z3) ∉ q.reverse.edges := by
    rw [Walk.edges_reverse, List.mem_reverse, hq_edges]
    rintro ⟨i, hi, z2⟩
    rw [z19] at hi
    simp only [l, List.getElem_ofFn] at z2
    rw [z54, z1] at z2
    rw [Sym2.eq_iff] at z2
    rcases z2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have z49 : p ⟨0, by omega⟩ = p ⟨i, by omega⟩ := hp0.symm ▸ e.injective h1
      have z85 := congrArg Fin.val (hp_inj z49)
      simp only at z85
      have z86 := congrArg Fin.val (hp_inj (e.injective h2))
      simp only at z86
      omega
    · have z49 : p ⟨0, by omega⟩ = p ⟨i + 1, hi⟩ := hp0.symm ▸ e.injective h1
      have z85 := congrArg Fin.val (hp_inj z49)
      simp only at z85
      have z86 := congrArg Fin.val (hp_inj (e.injective h2))
      simp only at z86
      omega
  have z61 : c'.IsCycle := by
    rw [Walk.cons_isCycle_iff]
    refine ⟨?_, z26⟩
    rw [Walk.isPath_def, Walk.support_reverse, hq_sup]
    exact List.nodup_reverse.mpr z46
  have z62 : ∀ w : V, w ∈ c'.support := by
    intro w
    simp only [c', Walk.support_cons, List.mem_cons, Walk.support_reverse, List.mem_reverse, hq_sup]
    right
    have z83 : Function.Bijective p := (Fintype.bijective_iff_injective_and_card _).mpr ⟨hp_inj, rfl⟩
    obtain ⟨i, hi⟩ := (e.bijective.comp z83).2 w
    rw [← hi]
    exact List.mem_ofFn.mpr ⟨i, rfl⟩
  refine ⟨l.head z3, c', ⟨z61, z62⟩, ?_⟩
  intro z101
  have z38 : ∀ i : ℕ, (hi : i + 1 < n) →
      ∃ j : Fin n, s(e (p ⟨i, by omega⟩), e (p ⟨i + 1, hi⟩)) = s(e j, e (j + 1)) := by
    intro i hi
    have z17 : s(e (p ⟨i, by omega⟩), e (p ⟨i + 1, hi⟩)) ∈ c'.edges.toFinset := by
      rw [List.mem_toFinset]
      simp only [c', Walk.edges_cons, List.mem_cons, Walk.edges_reverse, List.mem_reverse, hq_edges]
      right
      refine ⟨i, by rw [z19]; exact hi, ?_⟩
      simp [l]
    rw [z101, List.mem_toFinset] at z17
    exact (z45 _ _).mp z17
  have z50 : ∀ k : ℕ, (hk : k < n) → p ⟨k, hk⟩ = ⟨k, hk⟩ := by
    intro k hk
    induction k using Nat.strong_induction_on with
    | h k ih =>
      rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | z114
      · exact hp0
      · rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt z114)) with rfl | z29
        · exact hp1.trans (by ext; simp [Nat.mod_eq_of_lt hk])
        · have z90 : k - 1 < k := by omega
          have z91 : k - 2 < k := by omega
          have z104 := ih (k - 1) z90 (by omega)
          have z105 := ih (k - 2) z91 (by omega)
          obtain ⟨j, hj⟩ := z38 (k - 1) (by omega)
          rw [Sym2.eq_iff] at hj
          have z57 : p ⟨k, hk⟩ = p ⟨k - 1, by omega⟩ + 1 ∨
              p ⟨k - 1, by omega⟩ = p ⟨k, hk⟩ + 1 := by
            rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · left
              have ha := e.injective h1
              have hb := e.injective h2
              have hc : (⟨k - 1 + 1, by omega⟩ : Fin n) = ⟨k, hk⟩ := by ext; simp only; omega
              rw [hc] at hb
              rw [ha, hb]
            · right
              have ha := e.injective h1
              have hb := e.injective h2
              have hc : (⟨k - 1 + 1, by omega⟩ : Fin n) = ⟨k, hk⟩ := by ext; simp only; omega
              rw [hc] at hb
              rw [ha, hb]
          rw [z104] at z57
          rcases z57 with z94 | z81
          · have z87 : (1 : Fin n).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < n)
            rw [z94, Fin.ext_iff, Fin.val_add, z87]
            change (k - 1 + 1) % n = k
            rw [Nat.sub_add_cancel (by omega : 1 ≤ k), Nat.mod_eq_of_lt hk]
          · exfalso
            have z115 : p ⟨k, hk⟩ = ⟨k - 2, by omega⟩ := by
              have h1 := congrArg (· - 1) z81
              have h2 : p ⟨k, hk⟩ = (⟨k - 1, by omega⟩ : Fin n) - 1 := by
                simpa using h1.symm
              rw [h2]
              ext
              have hv : ((⟨k - 1, by omega⟩ : Fin n) - 1).val = k - 2 := by
                rw [Fin.val_sub_one_of_ne_zero (by intro h; have := congrArg Fin.val h; simp only [Fin.val_zero] at this; omega)]
                simp only; omega
              exact hv
            have z2 := hp_inj (z115.trans z105.symm)
            have z18 := congrArg Fin.val z2
            simp only at z18; omega
  exact hi_diff (z50 i_diff hi_diff_lt)

theorem h1 : OMA.R_opg_uniquely_hamiltonian_graphs_R1.H1 := by
  intro V _ _ G _ v c hc z2 z1 z0
  exact q10 G v c hc z2 z1 z0

private lemma h2_on_fin (n : ℕ) [NeZero n] (hn4 : 4 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hc : ∀ i : Fin n, G.Adj i (i + 1))
    (I : Finset (Fin n)) (h0I : (0 : Fin n) ∈ I)
    (hI_ind : ∀ x ∈ I, ∀ y ∈ I, y ≠ x + 1 ∧ x ≠ y + 1)
    (hI_dom : ∀ u : Fin n, u ∉ I → ∃ w ∈ I, G.Adj u w ∧ w ≠ u + 1 ∧ u ≠ w + 1) :
    ∃ (p : Fin n → Fin n), Function.Injective p ∧
      p ⟨0, by omega⟩ = 0 ∧ p ⟨1, by omega⟩ = 1 ∧
      (∀ i : ℕ, (hi : i + 1 < n) → G.Adj (p ⟨i, by omega⟩) (p ⟨i + 1, hi⟩)) ∧
      G.Adj (p ⟨n - 1, by omega⟩) 0 ∧
      ∃ i : ℕ, ∃ (hi : i < n), p ⟨i, hi⟩ ≠ ⟨i, hi⟩ := by
  classical
  have h2ne0 : (2 : Fin n) ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (by omega : 2 < n)] at hv
  have hprev_ne_next : ∀ u : Fin n, u - 1 ≠ u + 1 := by
    intro u h
    apply h2ne0
    have h1 := congrArg (fun x => x - (u - 1)) h
    have h2 : u + 1 - (u - 1) = (2 : Fin n) := by
      have htwo : (2 : Fin n) = (1 : Fin n) + 1 := by
        ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n),
          Nat.mod_eq_of_lt (by omega : 2 < n)]
      rw [htwo]
      abel
    simpa [sub_self, h2] using h1.symm
  let B : Finset (Fin n) := Finset.univ.filter fun u => u ∉ I ∧ (u - 1 ∈ I ∨ u + 1 ∈ I)
  have hg_exists : ∀ u : Fin n, u ∈ B → ∃ w ∈ I, G.Adj u w ∧ w ≠ u + 1 ∧ u ≠ w + 1 := by
    intro u hu
    rw [mem_filter] at hu
    exact hI_dom u hu.2.1
  let g : Fin n → Fin n := fun u =>
    if hu : u ∈ B then Classical.choose (hg_exists u hu) else 0
  have hg_spec : ∀ u ∈ B, g u ∈ I ∧ G.Adj u (g u) ∧ g u ≠ u + 1 ∧ u ≠ g u + 1 := by
    intro u hu
    simp only [g, dif_pos hu]
    exact Classical.choose_spec (hg_exists u hu)
  let CAdj : Fin n → Fin n → Prop := fun u w => w = u + 1 ∨ u = w + 1
  let HAdj : Fin n → Fin n → Prop := fun u w =>
    CAdj u w ∨ (u ∈ B ∧ w = g u) ∨ (w ∈ B ∧ u = g w)
  have hH_symm : ∀ u w, HAdj u w → HAdj w u := by
    rintro u w (h | h | h)
    · exact Or.inl (Or.symm h)
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  have hH_irrefl : ∀ u, ¬ HAdj u u := by
    rintro u (⟨h | h⟩ | ⟨hu, hgu⟩ | ⟨hu, hgu⟩)
    · have : (1 : Fin n) = 0 := by
        have := congrArg (· - u) h
        simpa using this.symm
      have hv := congrArg Fin.val this
      simp [Nat.mod_eq_of_lt (by omega : 1 < n)] at hv
    · have : (1 : Fin n) = 0 := by
        have := congrArg (· - u) h
        simpa using this
      have hv := congrArg Fin.val this
      simp [Nat.mod_eq_of_lt (by omega : 1 < n)] at hv
    · have huB := (mem_filter.mp hu).2.1
      have hgI := (hg_spec u hu).1
      exact huB (hgu ▸ hgI)
    · have huB := (mem_filter.mp hu).2.1
      have hgI := (hg_spec u hu).1
      exact huB (hgu ▸ hgI)
  let H : SimpleGraph (Fin n) := ⟨HAdj, ⟨fun _ _ => hH_symm _ _⟩, ⟨hH_irrefl⟩⟩
  have hH_le_G : H ≤ G := by
    rintro u w (⟨rfl | rfl⟩ | ⟨hu, rfl⟩ | ⟨hw, rfl⟩)
    · exact hc u
    · exact (hc w).symm
    · exact (hg_spec u hu).2.1
    · exact (hg_spec w hw).2.1.symm
  have hH_ind : ∀ u w : Fin n, H.Adj u w → u ∉ I ∨ w ∉ I := by
    intro u w hadj
    by_contra h
    push Not at h
    rcases hadj with (⟨rfl | rfl⟩ | ⟨hu, _⟩ | ⟨hw, _⟩)
    · exact (hI_ind u h.1 (u + 1) h.2).1 rfl
    · exact (hI_ind (w + 1) h.1 w h.2).2 rfl
    · exact (mem_filter.mp hu).2.1 h.1
    · exact (mem_filter.mp hw).2.1 h.2
  have hH_nbr_B : ∀ u ∈ B, ∀ w : Fin n, H.Adj u w ↔ w = u - 1 ∨ w = u + 1 ∨ w = g u := by
    intro u hu w
    constructor
    · rintro (⟨rfl | rfl⟩ | ⟨_, rfl⟩ | ⟨hw, hgw⟩)
      · right; left; rfl
      · left; abel
      · right; right; rfl
      · exfalso
        exact (mem_filter.mp hu).2.1 (hgw ▸ (hg_spec w hw).1)
    · rintro (rfl | rfl | rfl)
      · left; right; abel
      · left; left; rfl
      · right; left; exact ⟨hu, rfl⟩
  have hH_nbr_nonB : ∀ u : Fin n, u ∉ I → u ∉ B → ∀ w : Fin n,
      H.Adj u w ↔ w = u - 1 ∨ w = u + 1 := by
    intro u huI huB w
    constructor
    · rintro (⟨rfl | rfl⟩ | ⟨hu, _⟩ | ⟨hw, hgw⟩)
      · right; rfl
      · left; abel
      · exact absurd hu huB
      · exact absurd (hgw ▸ (hg_spec w hw).1) huI
    · rintro (rfl | rfl)
      · left; right; abel
      · left; left; rfl
  let IsGood (P : Fin n → Fin n) : Prop :=
    Function.Injective P ∧
    P ⟨0, by omega⟩ = 0 ∧
    P ⟨1, by omega⟩ = 1 ∧
    (∀ i : ℕ, (hi : i + 1 < n) → H.Adj (P ⟨i, by omega⟩) (P ⟨i + 1, hi⟩)) ∧
    (∀ u : Fin n, u ∉ I → u + 1 ∉ I →
      ∃ i : ℕ, ∃ (hi : i + 1 < n),
        ((P ⟨i, by omega⟩ = u ∧ P ⟨i + 1, hi⟩ = u + 1) ∨
          (P ⟨i, by omega⟩ = u + 1 ∧ P ⟨i + 1, hi⟩ = u))) ∧
    P ⟨n - 1, by omega⟩ ∉ I
  let LVert := { P : Fin n → Fin n // IsGood P }
  have hgood_end_B : ∀ P : LVert, P.1 ⟨n - 1, by omega⟩ ∈ B := by
    intro ⟨P, hP⟩
    set z := P ⟨n - 1, by omega⟩
    have hzI : z ∉ I := hP.2.2.2.2.2
    by_contra hzB
    have hzm1 : z - 1 ∉ I := fun h => hzB (mem_filter.mpr ⟨mem_univ _, hzI, Or.inl h⟩)
    have hzp1 : z + 1 ∉ I := fun h => hzB (mem_filter.mpr ⟨mem_univ _, hzI, Or.inr h⟩)
    have hp1 := hP.2.2.2.2.1 z hzI hzp1
    have hzm1p1 : (z - 1) + 1 = z := by abel
    have hm1 := hP.2.2.2.2.1 (z - 1) hzm1 (by rwa [hzm1p1])
    rw [hzm1p1] at hm1
    have extract_prev : ∀ w : Fin n,
        (∃ i : ℕ, ∃ (hi : i + 1 < n),
          ((P ⟨i, by omega⟩ = z ∧ P ⟨i + 1, hi⟩ = w) ∨
            (P ⟨i, by omega⟩ = w ∧ P ⟨i + 1, hi⟩ = z))) →
        w = P ⟨n - 2, by omega⟩ := by
      intro w ⟨i, hi, hpair⟩
      rcases hpair with ⟨hi_z, _⟩ | ⟨hi_w, hi1_z⟩
      · have heq := hP.1 hi_z
        have hval := congrArg Fin.val heq
        simp only at hval
        omega
      · have heq := hP.1 hi1_z
        have hval := congrArg Fin.val heq
        simp only at hval
        have hi2 : i = n - 2 := by omega
        subst hi2
        exact hi_w.symm
    have hm1' : ∃ i : ℕ, ∃ (hi : i + 1 < n),
        (P ⟨i, by omega⟩ = z ∧ P ⟨i + 1, hi⟩ = z - 1) ∨
          (P ⟨i, by omega⟩ = z - 1 ∧ P ⟨i + 1, hi⟩ = z) :=
      let ⟨i, hi, hp⟩ := hm1; ⟨i, hi, hp.symm⟩
    exact hprev_ne_next z ((extract_prev (z - 1) hm1').trans (extract_prev (z + 1) hp1).symm)
  have hgood_nbr_I : ∀ P : LVert, ∀ w : Fin n,
      H.Adj (P.1 ⟨n - 1, by omega⟩) w → w ≠ P.1 ⟨n - 2, by omega⟩ → w ∈ I := by
    intro ⟨P, hP⟩ w hw hne
    set z := P ⟨n - 1, by omega⟩
    have hzB : z ∈ B := hgood_end_B ⟨P, hP⟩
    have hzI : z ∉ I := hP.2.2.2.2.2
    rw [hH_nbr_B z hzB] at hw
    rcases hw with rfl | rfl | rfl
    · by_contra hzmI
      have hzm1p1 : (z - 1) + 1 = z := by abel
      obtain ⟨i, hi, hpair⟩ := hP.2.2.2.2.1 (z - 1) hzmI (by rwa [hzm1p1])
      rw [hzm1p1] at hpair
      apply hne
      rcases hpair with ⟨hi_w, hi1_z⟩ | ⟨hi_z, _⟩
      · have hval := congrArg Fin.val (hP.1 hi1_z)
        simp only at hval
        have : i = n - 2 := by omega
        subst this; exact hi_w.symm
      · have hval := congrArg Fin.val (hP.1 hi_z)
        simp only at hval; omega
    · by_contra hzpI
      obtain ⟨i, hi, hpair⟩ := hP.2.2.2.2.1 z hzI hzpI
      apply hne
      rcases hpair with ⟨hi_z, hi1_w⟩ | ⟨hi_w, hi1_z⟩
      · have hval := congrArg Fin.val (hP.1 hi_z)
        simp only at hval; omega
      · have hval := congrArg Fin.val (hP.1 hi1_z)
        simp only at hval
        have : i = n - 2 := by omega
        subst this; exact hi_w.symm
    · exact (hg_spec z hzB).1
  let LAdj : LVert → LVert → Prop := fun P Q =>
    ∃ k : ℕ, ∃ hk : k + 2 < n, 1 ≤ k ∧
      H.Adj (P.1 ⟨n - 1, by omega⟩) (P.1 ⟨k, by omega⟩) ∧
      Q.1 = rotFin P.1 k hk
  have hL_symm : ∀ P Q, LAdj P Q → LAdj Q P := by
    rintro ⟨P, hP⟩ ⟨Q, hQ⟩ ⟨k, hk, hk1, hadj, hQ_eq⟩
    dsimp only at hadj hQ_eq
    refine ⟨k, hk, hk1, ?_, ?_⟩
    · have hQ_n1 : Q ⟨n - 1, by omega⟩ = P ⟨k + 1, by omega⟩ := by
        rw [hQ_eq]
        dsimp only [rotFin]
        have hidx : (⟨rotIdx n k (n - 1), rotIdx_lt hk (by omega : n - 1 < n)⟩ : Fin n) =
            ⟨k + 1, by omega⟩ := by
          ext; simp only [rotIdx, show ¬ (n - 1 ≤ k) by omega, ↓reduceIte]; omega
        rw [hidx]
      have hQ_k : Q ⟨k, by omega⟩ = P ⟨k, by omega⟩ := by
        rw [hQ_eq]
        dsimp only [rotFin]
        have hidx : (⟨rotIdx n k k, rotIdx_lt hk (by omega : k < n)⟩ : Fin n) =
            ⟨k, by omega⟩ := by
          ext; simp only [rotIdx, le_refl, ↓reduceIte]
        rw [hidx]
      change H.Adj (Q ⟨n - 1, by omega⟩) (Q ⟨k, by omega⟩)
      rw [hQ_n1, hQ_k]
      exact (hP.2.2.2.1 k (by omega)).symm
    · exact (rotFin_invol P k hk).symm.trans (congrArg (fun f => rotFin f k hk) hQ_eq.symm)
  have hL_irrefl : ∀ P, ¬ LAdj P P := by
    rintro ⟨P, hP⟩ ⟨k, hk, _, _, hP_eq⟩
    dsimp only at hP_eq
    have hv := congrArg (fun f => f ⟨k + 1, by omega⟩) hP_eq
    have hidx : (⟨rotIdx n k (k + 1), rotIdx_lt hk (by omega : k + 1 < n)⟩ : Fin n) =
        ⟨n - 1, by omega⟩ := by
      ext; simp only [rotIdx, show ¬ (k + 1 ≤ k) by omega, ↓reduceIte]; omega
    have hrot : rotFin P k hk ⟨k + 1, by omega⟩ = P ⟨n - 1, by omega⟩ := by
      dsimp only [rotFin]; rw [hidx]
    rw [hrot] at hv
    have hval := congrArg Fin.val (hP.1 hv)
    simp only at hval
    omega
  let L : SimpleGraph LVert := ⟨LAdj, ⟨fun _ _ => hL_symm _ _⟩, ⟨hL_irrefl⟩⟩
  have hrot_good : ∀ (P : LVert) (k : ℕ) (hk : k + 2 < n), 1 ≤ k →
      H.Adj (P.1 ⟨n - 1, by omega⟩) (P.1 ⟨k, by omega⟩) →
      IsGood (rotFin P.1 k hk) := by
    intro ⟨P, hP⟩ k hk hk1 hadj
    dsimp only at hadj
    have hPkI : P ⟨k, by omega⟩ ∈ I := by
      apply hgood_nbr_I ⟨P, hP⟩ _ hadj
      intro heq
      have hval := congrArg Fin.val (hP.1 heq)
      simp only at hval
      omega
    have hPk1_notI : P ⟨k + 1, by omega⟩ ∉ I := by
      rcases hH_ind _ _ (hP.2.2.2.1 k (by omega)) with h | h
      · exact absurd hPkI h
      · exact h
    refine ⟨rotFin_inj hP.1 hk, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [rotFin]
      have hidx : (⟨rotIdx n k 0, rotIdx_lt hk (by omega : 0 < n)⟩ : Fin n) = ⟨0, by omega⟩ := by
        ext; simp [rotIdx]
      rw [hidx]; exact hP.2.1
    · dsimp only [rotFin]
      have hidx : (⟨rotIdx n k 1, rotIdx_lt hk (by omega : 1 < n)⟩ : Fin n) = ⟨1, by omega⟩ := by
        ext; simp [rotIdx, hk1]
      rw [hidx]; exact hP.2.2.1
    · intro i hi
      dsimp only [rotFin]
      by_cases hik : i + 1 ≤ k
      · have hidx1 : (⟨rotIdx n k i, rotIdx_lt hk (by omega : i < n)⟩ : Fin n) = ⟨i, by omega⟩ := by
          ext; simp [rotIdx, show i ≤ k by omega]
        have hidx2 : (⟨rotIdx n k (i + 1), rotIdx_lt hk hi⟩ : Fin n) = ⟨i + 1, hi⟩ := by
          ext; simp [rotIdx, hik]
        rw [hidx1, hidx2]
        exact hP.2.2.2.1 i hi
      · by_cases hik0 : i ≤ k
        · have hik_eq : i = k := by omega
          subst i
          have hidx1 : (⟨rotIdx n k k, rotIdx_lt hk (by omega : k < n)⟩ : Fin n) = ⟨k, by omega⟩ := by
            ext; simp [rotIdx]
          have hidx2 : (⟨rotIdx n k (k + 1), rotIdx_lt hk hi⟩ : Fin n) = ⟨n - 1, by omega⟩ := by
            ext; simp only [rotIdx, show ¬ (k + 1 ≤ k) by omega, ↓reduceIte]; omega
          rw [hidx1, hidx2]
          exact hadj.symm
        · have hidx1 : (⟨rotIdx n k i, rotIdx_lt hk (by omega : i < n)⟩ : Fin n) =
              ⟨n + k - i, by omega⟩ := by
            ext; simp [rotIdx, hik0]
          have hidx2 : (⟨rotIdx n k (i + 1), rotIdx_lt hk hi⟩ : Fin n) =
              ⟨n + k - (i + 1), by omega⟩ := by
            ext; simp [rotIdx, hik]
          rw [hidx1, hidx2]
          have hm_lt : n + k - (i + 1) + 1 < n := by omega
          have hchain := (hP.2.2.2.1 (n + k - (i + 1)) hm_lt).symm
          convert hchain using 2; ext; dsimp only; omega
    · intro u huI hu1I
      obtain ⟨i, hi, hpair⟩ := hP.2.2.2.2.1 u huI hu1I
      have hineq : i ≠ k := by
        rintro rfl
        rcases hpair with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact huI (h1 ▸ hPkI)
        · exact hu1I (h2 ▸ hPkI)
      by_cases hik : i + 1 ≤ k
      · refine ⟨i, hi, ?_⟩
        dsimp only [rotFin]
        have hidx1 : (⟨rotIdx n k i, rotIdx_lt hk (by omega : i < n)⟩ : Fin n) = ⟨i, by omega⟩ := by
          ext; simp [rotIdx, show i ≤ k by omega]
        have hidx2 : (⟨rotIdx n k (i + 1), rotIdx_lt hk hi⟩ : Fin n) = ⟨i + 1, hi⟩ := by
          ext; simp [rotIdx, hik]
        rw [hidx1, hidx2]
        exact hpair
      · have ik_gt : k < i := by omega
        let j := n + k - 1 - i
        have hj_lt : j + 1 < n := by omega
        have hj_gt : ¬ (j ≤ k) := by omega
        have hj1_gt : ¬ (j + 1 ≤ k) := by omega
        refine ⟨j, hj_lt, ?_⟩
        have hidx1 : (⟨rotIdx n k j, rotIdx_lt hk (by omega : j < n)⟩ : Fin n) = ⟨i + 1, hi⟩ := by
          ext; simp only [rotIdx, hj_gt, ↓reduceIte, j]; omega
        have hidx2 : (⟨rotIdx n k (j + 1), rotIdx_lt hk hj_lt⟩ : Fin n) = ⟨i, by omega⟩ := by
          ext; simp only [rotIdx, hj1_gt, ↓reduceIte, j]; omega
        dsimp only [rotFin]
        rw [hidx1, hidx2]
        rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Or.inr ⟨hb, ha⟩
        · exact Or.inl ⟨hb, ha⟩
    · dsimp only [rotFin]
      have hidx : (⟨rotIdx n k (n - 1), rotIdx_lt hk (by omega : n - 1 < n)⟩ : Fin n) =
          ⟨k + 1, by omega⟩ := by
        ext; simp only [rotIdx, show ¬ (n - 1 ≤ k) by omega, ↓reduceIte]; omega
      rw [hidx]
      exact hPk1_notI
  have hP0_good : IsGood (fun i : Fin n => i) := by
    refine ⟨Function.injective_id, rfl, by ext; simp [Nat.mod_eq_of_lt (by omega : 1 < n)],
      fun i hi => ?_, fun u _ _ => ?_, ?_⟩
    · left; left; ext
      simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt hi]
    · by_cases hu : u.val + 1 < n
      · refine ⟨u.val, hu, Or.inl ⟨rfl, ?_⟩⟩
        ext
        simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt hu]
      · exfalso
        have hu_lt := u.isLt
        have huv : u = ⟨n - 1, by omega⟩ := Fin.ext (by change u.val = n - 1; omega)
        have hu1 : u + 1 = 0 := by
          rw [huv]
          ext
          simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n)]
          rw [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.mod_self]
        exact absurd h0I (hu1 ▸ ‹u + 1 ∉ I›)
    · intro hnm1
      have h0_eq : (0 : Fin n) = (⟨n - 1, by omega⟩ : Fin n) + 1 := by
        ext
        simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n)]
        rw [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.mod_self]
      exact (hI_ind ⟨n - 1, by omega⟩ hnm1 0 h0I).1 h0_eq
  let P0 : LVert := ⟨fun i : Fin n => i, hP0_good⟩
  have hdeg_eq : ∀ P : LVert, L.degree P =
      (Finset.univ.filter fun k : Fin n =>
        1 ≤ k.val ∧ k.val < n - 2 ∧ H.Adj (P.1 ⟨n - 1, by omega⟩) (P.1 k)).card := by
    intro P
    rw [SimpleGraph.degree, SimpleGraph.neighborFinset_def]
    have hmap :
        (Finset.univ.filter fun k : Fin n =>
          1 ≤ k.val ∧ k.val < n - 2 ∧ H.Adj (P.1 ⟨n - 1, by omega⟩) (P.1 k)).card =
        (L.neighborSet P).toFinset.card := by
      have inj_lt : ∀ (a b : Fin n), 1 ≤ a.val → ∀ (hlt : a.val < b.val) (hb2 : b.val + 2 < n),
          rotFin P.1 a.val (lt_trans (Nat.add_lt_add_right hlt 2) hb2) ≠
            rotFin P.1 b.val hb2 := by
        intro a b _ hlt hb2 heq
        have ha2 : a.val + 2 < n := lt_trans (Nat.add_lt_add_right hlt 2) hb2
        have hv := congrArg (fun f => f ⟨a.val + 1, by omega⟩) heq
        have hidx1 : (⟨rotIdx n a.val (a.val + 1), rotIdx_lt ha2
            (by omega : a.val + 1 < n)⟩ : Fin n) = ⟨n - 1, by omega⟩ := by
          ext; simp only [rotIdx, show ¬ (a.val + 1 ≤ a.val) by omega, ↓reduceIte]; omega
        have hidx2 : (⟨rotIdx n b.val (a.val + 1), rotIdx_lt hb2
            (by omega : a.val + 1 < n)⟩ : Fin n) = ⟨a.val + 1, by omega⟩ := by
          ext; simp only [rotIdx, show a.val + 1 ≤ b.val by omega, ↓reduceIte]
        have h1 : rotFin P.1 a.val ha2 ⟨a.val + 1, by omega⟩ = P.1 ⟨n - 1, by omega⟩ := by
          dsimp only [rotFin]; rw [hidx1]
        have h2 : rotFin P.1 b.val hb2 ⟨a.val + 1, by omega⟩ = P.1 ⟨a.val + 1, by omega⟩ := by
          dsimp only [rotFin]; rw [hidx2]
        rw [h1, h2] at hv
        have hval := congrArg Fin.val (P.2.1 hv)
        simp only at hval; omega
      refine Finset.card_bij
        (fun k hk =>
          have hkm := (mem_filter.mp hk).2
          have hk2 : k.val + 2 < n := by omega
          ⟨rotFin P.1 k.val hk2, hrot_good P k.val hk2 hkm.1 hkm.2.2⟩)
        ?_ ?_ ?_
      · intro k hk
        have hkm := (mem_filter.mp hk).2
        rw [Set.mem_toFinset, mem_neighborSet]
        exact ⟨k.val, by omega, hkm.1, hkm.2.2, rfl⟩
      · intro k₁ hk₁ k₂ hk₂ heq
        have hk1_mem := (mem_filter.mp hk₁).2
        have hk2_mem := (mem_filter.mp hk₂).2
        have hfun : rotFin P.1 k₁.val (by omega) = rotFin P.1 k₂.val (by omega) :=
          congrArg Subtype.val heq
        rcases lt_trichotomy k₁.val k₂.val with hlt | heqv | hgt
        · exact absurd hfun (inj_lt k₁ k₂ hk1_mem.1 hlt (by omega))
        · exact Fin.ext heqv
        · exact absurd hfun.symm (inj_lt k₂ k₁ hk2_mem.1 hgt (by omega))
      · rintro ⟨Q, hQ⟩ hmem
        rw [Set.mem_toFinset, mem_neighborSet] at hmem
        rcases hmem with ⟨k, hk, hk1, hadj, hQ_eq⟩
        refine ⟨⟨k, by omega⟩, mem_filter.mpr ⟨mem_univ _, hk1, by simp only; omega, hadj⟩, ?_⟩
        exact Subtype.ext hQ_eq.symm
    exact hmap.symm.trans (by simp)
  have hdeg_char : ∀ P : LVert,
      (Odd (L.degree P) ↔ H.Adj (P.1 ⟨n - 1, by omega⟩) 0) := by
    intro P
    rw [hdeg_eq P]
    set z := P.1 ⟨n - 1, by omega⟩
    have hzB : z ∈ B := hgood_end_B P
    have hz_nbrs : H.neighborFinset z = {z - 1, z + 1, g z} := by
      ext w
      rw [mem_neighborFinset, hH_nbr_B z hzB]
      simp
    have hcard_z : (H.neighborFinset z).card = 3 := by
      rw [hz_nbrs]
      have h12 : z - 1 ≠ z + 1 := hprev_ne_next z
      have h13 : z - 1 ≠ g z := by
        intro h
        have hg := (hg_spec z hzB).2.2.2
        apply hg
        calc
          z = z - 1 + 1 := by abel
          _ = g z + 1 := by rw [h]
      have h23 : z + 1 ≠ g z := (hg_spec z hzB).2.2.1.symm
      rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
        Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
    have hP_bij : Function.Bijective P.1 := (Fintype.bijective_iff_injective_and_card _).mpr ⟨P.2.1, rfl⟩
    let S_idx : Finset (Fin n) := (Finset.univ.filter fun i : Fin n => H.Adj z (P.1 i))
    have hS_card : S_idx.card = 3 := by
      have : S_idx.card = (H.neighborFinset z).card := by
        refine Finset.card_bij (fun i _ => P.1 i) ?_ ?_ ?_
        · intro i hi; rw [mem_neighborFinset]; exact (mem_filter.mp hi).2
        · intro i₁ _ i₂ _ h; exact P.2.1 h
        · intro w hw
          rw [mem_neighborFinset] at hw
          obtain ⟨i, rfl⟩ := hP_bij.2 w
          exact ⟨i, mem_filter.mpr ⟨mem_univ _, hw⟩, rfl⟩
      rw [this, hcard_z]
    let nm2 : Fin n := ⟨n - 2, by omega⟩
    have hnm2_mem : nm2 ∈ S_idx := by
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      have hnm1_eq : (⟨n - 2 + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := by
        ext; simp only; omega
      have hadj_nm2 := (P.2.2.2.2.1 (n - 2) (by omega)).symm
      rwa [hnm1_eq] at hadj_nm2
    have hS_sub : ∀ i ∈ S_idx, i = nm2 ∨ i = ⟨0, by omega⟩ ∨ (1 ≤ i.val ∧ i.val < n - 2) := by
      intro i hi
      by_cases h1 : i = nm2
      · left; exact h1
      · by_cases h0 : i = ⟨0, by omega⟩
        · right; left; exact h0
        · right; right
          have hne_last : i ≠ ⟨n - 1, by omega⟩ := by
            intro heq
            exact H.loopless.irrefl z (by simpa [z, heq] using (mem_filter.mp hi).2)
          have hiv0 : i.val ≠ 0 := fun h => h0 (Fin.ext h)
          have hiv2 : i.val ≠ n - 2 := fun h => h1 (Fin.ext h)
          have hiv1 : i.val ≠ n - 1 := fun h => hne_last (Fin.ext h)
          omega
    let K_idx : Finset (Fin n) := Finset.univ.filter fun i : Fin n =>
      1 ≤ i.val ∧ i.val < n - 2 ∧ H.Adj z (P.1 i)
    change Odd K_idx.card ↔ H.Adj z 0
    have hS_part : (S_idx.erase nm2).card = 2 := by
      rw [Finset.card_erase_of_mem hnm2_mem, hS_card]
    by_cases hadj0 : H.Adj z 0
    · have h0_mem : (⟨0, by omega⟩ : Fin n) ∈ S_idx.erase nm2 := by
        rw [mem_erase, mem_filter]
        refine ⟨?_, mem_univ _, by rw [P.2.2.1]; exact hadj0⟩
        intro heq
        have hval := congrArg Fin.val heq
        dsimp only [nm2] at hval
        omega
      have hK_eq_erase : K_idx = (S_idx.erase nm2).erase ⟨0, by omega⟩ := by
        ext i
        simp only [K_idx, S_idx, mem_filter, mem_erase, mem_univ, true_and]
        constructor
        · rintro ⟨h1, h2, hiH⟩
          refine ⟨fun h => by have hv : i.val = 0 := congrArg Fin.val h; omega,
            fun h => by have hv : i.val = n - 2 := congrArg Fin.val h; omega, hiH⟩
        · rintro ⟨h0, h2, hiH⟩
          have hiS : i ∈ S_idx := mem_filter.mpr ⟨mem_univ _, hiH⟩
          rcases hS_sub i hiS with rfl | rfl | hk
          · exact absurd rfl h2
          · exact absurd rfl h0
          · exact ⟨hk.1, hk.2, hiH⟩
      rw [hK_eq_erase, Finset.card_erase_of_mem h0_mem, hS_part]
      simp [hadj0]
    · have hK_eq_erase : K_idx = S_idx.erase nm2 := by
        ext i
        simp only [K_idx, S_idx, mem_filter, mem_erase, mem_univ, true_and]
        constructor
        · rintro ⟨_, h2, hiH⟩
          exact ⟨fun h => by have hv : i.val = n - 2 := congrArg Fin.val h; omega, hiH⟩
        · rintro ⟨h2, hiH⟩
          have hiS : i ∈ S_idx := mem_filter.mpr ⟨mem_univ _, hiH⟩
          rcases hS_sub i hiS with rfl | rfl | hk
          · exact absurd rfl h2
          · exfalso
            apply hadj0
            rwa [P.2.2.1] at hiH
          · exact ⟨hk.1, hk.2, hiH⟩
      rw [hK_eq_erase, hS_part]
      simp [hadj0]
  have hP0_odd : Odd (L.degree P0) := by
    rw [hdeg_char P0]
    refine Or.inl (Or.inl ?_)
    ext
    dsimp [P0]
    simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n)]
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.mod_self]
  obtain ⟨P1, hP1_ne, hP1_odd⟩ := L.exists_ne_odd_degree_of_exists_odd_degree P0 hP0_odd
  have hP1_closes : H.Adj (P1.1 ⟨n - 1, by omega⟩) 0 := (hdeg_char P1).mp hP1_odd
  have hP1_ne_fun : P1.1 ≠ fun i : Fin n => i := by
    intro heq
    exact hP1_ne (Subtype.ext heq)
  have hdiff : ∃ i : Fin n, P1.1 i ≠ i := by
    by_contra h
    push Not at h
    exact hP1_ne_fun (funext h)
  rcases hdiff with ⟨i_diff, hi_diff⟩
  refine ⟨P1.1, P1.2.1, P1.2.2.1, P1.2.2.2.1, ?_, ?_, i_diff.val, i_diff.isLt, hi_diff⟩
  · intro i hi
    exact hH_le_G (P1.2.2.2.2.1 i hi)
  · exact hH_le_G hP1_closes

private lemma h2_main {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) (c : G.Walk v v)
    (hc : OMA.S_opg_uniquely_hamiltonian_graphs.IsHamiltonCycle G c) (I : Finset V)
    (hI_ind : ∀ x ∈ I, ∀ y ∈ I, s(x, y) ∉ c.edges)
    (hI_dom : ∀ u : V, u ∉ I → ∃ w ∈ I, G.Adj u w ∧ s(u, w) ∉ c.edges) :
    ∃ (w : V) (c' : G.Walk w w), OMA.S_opg_uniquely_hamiltonian_graphs.IsHamiltonCycle G c' ∧
      c'.edges.toFinset ≠ c.edges.toFinset := by
  have : Nonempty V := ⟨v⟩
  obtain ⟨hn3, e₀, hadj₀, hedges₀⟩ := cycle_indexing G v c hc
  let n := Fintype.card V
  have hI_ne : I.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h
    obtain ⟨w, hw, _⟩ := hI_dom v (by simp)
    simp at hw
  obtain ⟨s₀, hs₀⟩ := hI_ne
  let i₀ : Fin n := e₀.symm s₀
  let rotEquiv : Fin n ≃ Fin n :=
    ⟨fun i => i + i₀, fun i => i - i₀, fun i => add_sub_cancel_right i i₀, fun i => sub_add_cancel i i₀⟩
  let e : Fin n ≃ V := rotEquiv.trans e₀
  have he0 : e ⟨0, by omega⟩ = s₀ := by
    simp [e, rotEquiv, i₀]
  have he_adj : ∀ i : Fin n, G.Adj (e i) (e (i + 1)) := by
    intro i
    dsimp only [e, Equiv.trans_apply, rotEquiv, Equiv.coe_fn_mk]
    have hadd : i + 1 + i₀ = (i + i₀) + 1 := by abel
    rw [hadd]
    exact hadj₀ (i + i₀)
  have he_edges : ∀ x y : V, s(x, y) ∈ c.edges ↔ ∃ i : Fin n, s(x, y) = s(e i, e (i + 1)) := by
    intro x y
    rw [hedges₀ x y]
    constructor
    · rintro ⟨j, hj⟩
      refine ⟨j - i₀, ?_⟩
      dsimp only [e, Equiv.trans_apply, rotEquiv, Equiv.coe_fn_mk]
      have h1 : j - i₀ + i₀ = j := sub_add_cancel j i₀
      have h2 : j - i₀ + 1 + i₀ = j + 1 := by abel
      rw [h1, h2, hj]
    · rintro ⟨i, hi⟩
      refine ⟨i + i₀, ?_⟩
      dsimp only [e, Equiv.trans_apply, rotEquiv, Equiv.coe_fn_mk] at hi
      have h2 : i + 1 + i₀ = i + i₀ + 1 := by abel
      rwa [h2] at hi
  let G' : SimpleGraph (Fin n) := SimpleGraph.comap e G
  let I' : Finset (Fin n) := Finset.univ.filter fun i => e i ∈ I
  have h0I' : (⟨0, by omega⟩ : Fin n) ∈ I' := by
    rw [mem_filter]
    exact ⟨mem_univ _, by rw [he0]; exact hs₀⟩
  have hI'_ind : ∀ x ∈ I', ∀ y ∈ I', y ≠ x + 1 ∧ x ≠ y + 1 := by
    intro x hx y hy
    rw [mem_filter] at hx hy
    constructor
    · rintro rfl
      exact hI_ind (e x) hx.2 (e (x + 1)) hy.2 ((he_edges _ _).mpr ⟨x, rfl⟩)
    · rintro rfl
      exact hI_ind (e (y + 1)) hx.2 (e y) hy.2 ((he_edges _ _).mpr ⟨y, Sym2.eq_swap⟩)
  have hn4 : 4 ≤ n := by
    by_contra h
    have hn_eq : n = 3 := by omega
    have h1nI' : (⟨1, by omega⟩ : Fin n) ∉ I' := by
      intro h1
      apply (hI'_ind ⟨0, by omega⟩ h0I' ⟨1, by omega⟩ h1).1
      ext
      simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
    have hu : e ⟨1, by omega⟩ ∉ I := fun h => h1nI' (mem_filter.mpr ⟨mem_univ _, h⟩)
    obtain ⟨w, hwI, _, hnotc⟩ := hI_dom (e ⟨1, by omega⟩) hu
    let j := e.symm w
    have hj_mem : j ∈ I' := mem_filter.mpr ⟨mem_univ _, by simpa [j] using hwI⟩
    have hj_ne0 : j ≠ ⟨0, by omega⟩ := by
      intro hj0
      apply hnotc
      rw [← show e j = w by simp [j], hj0]
      refine (he_edges _ _).mpr ⟨⟨0, by omega⟩, ?_⟩
      have h01 : (⟨0, by omega⟩ : Fin n) + 1 = ⟨1, by omega⟩ := by
        ext; simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
      rw [h01, Sym2.eq_swap]
    have hj_ne1 : j ≠ ⟨1, by omega⟩ := fun h => h1nI' (h ▸ hj_mem)
    have hj_eq2 : j = ⟨2, by omega⟩ := by
      ext
      have hjv : (e.symm w).val < n := (e.symm w).isLt
      have hj0 : (e.symm w).val ≠ 0 := fun h => hj_ne0 (Fin.ext h)
      have hj1 : (e.symm w).val ≠ 1 := fun h => hj_ne1 (Fin.ext h)
      change (e.symm w).val = 2
      omega
    apply hnotc
    rw [← show e j = w by simp [j], hj_eq2]
    refine (he_edges _ _).mpr ⟨⟨1, by omega⟩, ?_⟩
    have h12 : (⟨1, by omega⟩ : Fin n) + 1 = ⟨2, by omega⟩ := by
      ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n),
        Nat.mod_eq_of_lt (by omega : 2 < n)]
    rw [h12]
  have hI'_dom : ∀ u : Fin n, u ∉ I' → ∃ w ∈ I', G'.Adj u w ∧ w ≠ u + 1 ∧ u ≠ w + 1 := by
    intro u hu
    have huI : e u ∉ I := fun h => hu (mem_filter.mpr ⟨mem_univ _, h⟩)
    obtain ⟨w, hwI, hadj_w, hnotc⟩ := hI_dom (e u) huI
    refine ⟨e.symm w, mem_filter.mpr ⟨mem_univ _, by simpa using hwI⟩, ?_, ?_, ?_⟩
    · simpa [G'] using hadj_w
    · intro h
      apply hnotc
      have hwu : w = e (u + 1) := by rw [← h]; simp
      rw [hwu]
      exact (he_edges _ _).mpr ⟨u, rfl⟩
    · intro h
      apply hnotc
      have huw : e u = e (e.symm w + 1) := congrArg e h
      rw [huw]
      refine (he_edges _ _).mpr ⟨e.symm w, ?_⟩
      simp [Sym2.eq_swap]
  obtain ⟨p, hp_inj, hp0, hp1, hp_adj, hp_last, i_diff, hi_diff_lt, hi_diff⟩ :=
    h2_on_fin n hn4 G' (fun i => by simpa [G'] using he_adj i) I' h0I' hI'_ind hI'_dom
  let l : List V := List.ofFn fun i : Fin n => e (p i)
  have hl_ne : l ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [l] at this
    omega
  have hl_len : l.length = n := by simp [l]
  have hl_nodup : l.Nodup := by
    rw [List.nodup_ofFn]
    exact e.injective.comp hp_inj
  have hl_adj : ∀ i : ℕ, (hi : i + 1 < l.length) → G.Adj l[i] l[i + 1] := by
    intro i hi
    rw [hl_len] at hi
    simp only [l, List.getElem_ofFn]
    exact hp_adj i hi
  obtain ⟨q, hq_sup, hq_len, hq_edges⟩ := walkOfChain_exists G l hl_ne hl_adj
  have hhead : l.head hl_ne = e ⟨0, by omega⟩ := by
    rw [List.head_eq_getElem_zero]
    simp only [l, List.getElem_ofFn, hp0]
    rfl
  have hlast : l.getLast hl_ne = e (p ⟨n - 1, by omega⟩) := by
    rw [List.getLast_eq_getElem]
    simp only [l, hl_len, List.getElem_ofFn]
  have hadj_close : G.Adj (l.head hl_ne) (l.getLast hl_ne) := by
    rw [hhead, hlast]
    exact hp_last.symm
  let c' : G.Walk (l.head hl_ne) (l.head hl_ne) := Walk.cons hadj_close q.reverse
  have hc'_edge_not : s(l.head hl_ne, l.getLast hl_ne) ∉ q.reverse.edges := by
    rw [Walk.edges_reverse, List.mem_reverse, hq_edges]
    rintro ⟨i, hi, heq⟩
    rw [hl_len] at hi
    simp only [l, List.getElem_ofFn] at heq
    rw [hhead, hlast] at heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hp1' : p ⟨0, by omega⟩ = p ⟨i, by omega⟩ := hp0.symm ▸ e.injective h1
      have hv1 := congrArg Fin.val (hp_inj hp1')
      simp only at hv1
      have hv2 := congrArg Fin.val (hp_inj (e.injective h2))
      simp only at hv2
      omega
    · have hp1' : p ⟨0, by omega⟩ = p ⟨i + 1, hi⟩ := hp0.symm ▸ e.injective h1
      have hv1 := congrArg Fin.val (hp_inj hp1')
      simp only at hv1
      have hv2 := congrArg Fin.val (hp_inj (e.injective h2))
      simp only at hv2
      omega
  have hc'_cyc : c'.IsCycle := by
    rw [Walk.cons_isCycle_iff]
    refine ⟨?_, hc'_edge_not⟩
    rw [Walk.isPath_def, Walk.support_reverse, hq_sup]
    exact List.nodup_reverse.mpr hl_nodup
  have hc'_ham : ∀ w : V, w ∈ c'.support := by
    intro w
    simp only [c', Walk.support_cons, List.mem_cons, Walk.support_reverse, List.mem_reverse, hq_sup]
    right
    have hp_bij : Function.Bijective p := (Fintype.bijective_iff_injective_and_card _).mpr ⟨hp_inj, rfl⟩
    obtain ⟨i, hi⟩ := (e.bijective.comp hp_bij).2 w
    rw [← hi]
    exact List.mem_ofFn.mpr ⟨i, rfl⟩
  refine ⟨l.head hl_ne, c', ⟨hc'_cyc, hc'_ham⟩, ?_⟩
  intro hfin
  have hedge_sub : ∀ i : ℕ, (hi : i + 1 < n) →
      ∃ j : Fin n, s(e (p ⟨i, by omega⟩), e (p ⟨i + 1, hi⟩)) = s(e j, e (j + 1)) := by
    intro i hi
    have hmem : s(e (p ⟨i, by omega⟩), e (p ⟨i + 1, hi⟩)) ∈ c'.edges.toFinset := by
      rw [List.mem_toFinset]
      simp only [c', Walk.edges_cons, List.mem_cons, Walk.edges_reverse, List.mem_reverse, hq_edges]
      right
      refine ⟨i, by rw [hl_len]; exact hi, ?_⟩
      simp [l]
    rw [hfin, List.mem_toFinset] at hmem
    exact (he_edges _ _).mp hmem
  have hp_eq_id : ∀ k : ℕ, (hk : k < n) → p ⟨k, hk⟩ = ⟨k, hk⟩ := by
    intro k hk
    induction k using Nat.strong_induction_on with
    | h k ih =>
      rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk0
      · exact hp0
      · rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hk0)) with rfl | hk1
        · exact hp1.trans (by ext; simp [Nat.mod_eq_of_lt hk])
        · have hk_m1 : k - 1 < k := by omega
          have hk_m2 : k - 2 < k := by omega
          have hpm1 := ih (k - 1) hk_m1 (by omega)
          have hpm2 := ih (k - 2) hk_m2 (by omega)
          obtain ⟨j, hj⟩ := hedge_sub (k - 1) (by omega)
          rw [Sym2.eq_iff] at hj
          have hstep : p ⟨k, hk⟩ = p ⟨k - 1, by omega⟩ + 1 ∨
              p ⟨k - 1, by omega⟩ = p ⟨k, hk⟩ + 1 := by
            rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · left
              have ha := e.injective h1
              have hb := e.injective h2
              have hc : (⟨k - 1 + 1, by omega⟩ : Fin n) = ⟨k, hk⟩ := by ext; simp only; omega
              rw [hc] at hb
              rw [ha, hb]
            · right
              have ha := e.injective h1
              have hb := e.injective h2
              have hc : (⟨k - 1 + 1, by omega⟩ : Fin n) = ⟨k, hk⟩ := by ext; simp only; omega
              rw [hc] at hb
              rw [ha, hb]
          rw [hpm1] at hstep
          rcases hstep with hplus | hminus
          · have h1val : (1 : Fin n).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < n)
            rw [hplus, Fin.ext_iff, Fin.val_add, h1val]
            change (k - 1 + 1) % n = k
            rw [Nat.sub_add_cancel (by omega : 1 ≤ k), Nat.mod_eq_of_lt hk]
          · exfalso
            have hkp : p ⟨k, hk⟩ = ⟨k - 2, by omega⟩ := by
              have h1 := congrArg (· - 1) hminus
              have h2 : p ⟨k, hk⟩ = (⟨k - 1, by omega⟩ : Fin n) - 1 := by
                simpa using h1.symm
              rw [h2]
              ext
              have hv : ((⟨k - 1, by omega⟩ : Fin n) - 1).val = k - 2 := by
                rw [Fin.val_sub_one_of_ne_zero (by intro h; have := congrArg Fin.val h; simp only [Fin.val_zero] at this; omega)]
                simp only; omega
              exact hv
            have heq := hp_inj (hkp.trans hpm2.symm)
            have hval := congrArg Fin.val heq
            simp only at hval; omega
  exact hi_diff (hp_eq_id i_diff hi_diff_lt)

theorem h2_proof : OMA.SheehanR1.H2 :=
  fun G _ v c hc I hI_ind hI_dom => h2_main G v c hc I hI_ind hI_dom

end UniHam.Site
end

section
namespace UniHam.Final

open Finset SimpleGraph

/-- Pass from symmetric neighborhoods to a family of sets of positions.
Repeated neighborhoods contribute only once to the incidence count. -/
private lemma selectVertices (ht : TransversalLaw) {V : Type} [Fintype V] [DecidableEq V]
    {n k : ℕ} [NeZero n] (hn : 3 ≤ n) (hk : 17 ≤ k) (e : Fin n ≃ V)
    (B : V → Finset V) (hcard : ∀ u, (B u).card = k)
    (hsymm : ∀ u w, w ∈ B u → u ∈ B w) :
    ∃ I : Finset V, (∀ i, e i ∈ I → e (i + 1) ∉ I) ∧ ∀ u, ∃ w ∈ B u, w ∈ I := by
  let pos : V → ℕ := fun w => (e.symm w).val
  have hinj : Function.Injective pos := fun _ _ h => e.symm.injective (Fin.ext h)
  let A : V → Finset ℕ := fun u => (B u).image pos
  let D := univ.image A
  have hsets : ∀ a ∈ D, a ⊆ range n ∧ a.card = k := by
    intro a ha
    obtain ⟨u, _, rfl⟩ := mem_image.mp ha
    refine ⟨?_, (card_image_of_injective _ hinj).trans (hcard u)⟩
    intro x hx
    obtain ⟨w, _, rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (e.symm w).isLt
  have hcount : ∀ x, (D.filter (fun a => x ∈ a)).card ≤ k := by
    intro x
    by_cases hx : x < n
    · let w := e ⟨x, hx⟩
      have hw : pos w = x := by simp only [pos, w, Equiv.symm_apply_apply]
      have hsub : D.filter (fun a => x ∈ a) ⊆ (B w).image A := by
        intro a ha
        obtain ⟨haD, hxa⟩ := mem_filter.mp ha
        obtain ⟨u, _, rfl⟩ := mem_image.mp haD
        obtain ⟨z, hz, heq⟩ := mem_image.mp hxa
        have hzw : z = w := hinj (heq.trans hw.symm)
        exact mem_image.mpr ⟨u, hsymm u w (hzw ▸ hz), rfl⟩
      exact (card_le_card hsub).trans (card_image_le.trans (hcard w).le)
    · have hemp : D.filter (fun a => x ∈ a) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro a ha
        obtain ⟨haD, hxa⟩ := mem_filter.mp ha
        exact hx (mem_range.mp ((hsets a haD).1 hxa))
      rw [hemp, card_empty]
      exact Nat.zero_le _
  obtain ⟨S, _, hstep, hwrap, hhit⟩ := ht n k hn hk D hsets hcount
  let I := univ.filter (fun w => pos w ∈ S)
  have hI (i : Fin n) : e i ∈ I ↔ i.val ∈ S := by
    simp only [I, mem_filter, mem_univ, true_and, pos, Equiv.symm_apply_apply]
  refine ⟨I, ?_, ?_⟩
  · intro i hi hj
    rw [hI] at hi hj
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n)] at hj
    by_cases h : i.val + 1 < n
    · rw [Nat.mod_eq_of_lt h] at hj
      exact hstep _ hi hj
    · have heq : i.val + 1 = n := by omega
      rw [heq, Nat.mod_self] at hj
      exact hwrap ⟨hj, (show i.val = n - 1 by omega) ▸ hi⟩
  · intro u
    obtain ⟨x, hx, hxS⟩ := hhit (A u) (mem_image.mpr ⟨u, mem_univ _, rfl⟩)
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
    exact ⟨w, hw, mem_filter.mpr ⟨mem_univ _, hxS⟩⟩

/-- The cycle accounts for exactly two neighbors at every vertex. -/
private lemma cycleDegree {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v : V} (c : G.Walk v v)
    {n : ℕ} [NeZero n] (hn : 3 ≤ n) (e : Fin n ≃ V)
    (hadj : ∀ i, G.Adj (e i) (e (i + 1)))
    (hedges : ∀ x y, s(x, y) ∈ c.edges ↔ ∃ i, s(x, y) = s(e i, e (i + 1))) (u : V) :
    ((G.neighborFinset u).filter (fun w => s(u, w) ∈ c.edges)).card = 2 := by
  obtain ⟨i, rfl⟩ := e.surjective u
  have hne : i + 1 ≠ i - 1 := by
    intro h
    have heq : i + (1 + 1) = i + 0 := by
      rw [← add_assoc, h, sub_add_cancel, add_zero]
    have hv := congrArg Fin.val (add_left_cancel heq)
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n),
      Nat.mod_eq_of_lt (by omega : 1 + 1 < n), Fin.val_zero] at hv
    omega
  have hpair : (G.neighborFinset (e i)).filter (fun w => s(e i, w) ∈ c.edges) =
      {e (i + 1), e (i - 1)} := by
    ext w
    rw [mem_filter, mem_neighborFinset, hedges, mem_insert, mem_singleton]
    constructor
    · rintro ⟨_, j, hj⟩
      rcases Sym2.eq_iff.mp hj with ⟨h, hw⟩ | ⟨h, hw⟩
      · rw [e.injective h]
        exact Or.inl hw
      · rw [e.injective h, add_sub_cancel_right]
        exact Or.inr hw
    · rintro (rfl | rfl)
      · exact ⟨hadj i, i, rfl⟩
      · have h := (hadj (i - 1)).symm
        rw [sub_add_cancel] at h
        exact ⟨h, i - 1, by rw [sub_add_cancel, Sym2.eq_swap]⟩
  rw [hpair, card_pair (e.injective.ne hne)]

theorem main (ht : TransversalLaw) : OMA.R_opg_uniquely_hamiltonian_graphs_R1_H4_R2.H1 := by
  intro V _ _ G _ r hr hreg v c hc
  by_cases hodd : r % 2 = 1
  · have hlen : 3 ≤ c.edges.length := by
      rw [Walk.length_edges]
      exact hc.1.three_le_length
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil c.edges (by
      intro h
      rw [h, List.length_nil] at hlen
      omega)
    apply Site.h1 V G v c hc a ha
    intro u hu
    exact absurd ((congrArg (· % 2) (hreg u)).trans hodd) hu
  have hk : 17 ≤ r - 1 := by omega
  have : Nonempty V := ⟨v⟩
  obtain ⟨hn, e, hadj, hedges⟩ := Site.cycle_indexing G v c hc
  let B (u : V) := insert u ((G.neighborFinset u).filter (fun w => s(u, w) ∉ c.edges))
  have hmem (u w : V) : w ∈ B u ↔ w = u ∨ G.Adj u w ∧ s(u, w) ∉ c.edges := by
    simp only [B, mem_insert, mem_filter, mem_neighborFinset]
  have hsymm : ∀ u w, w ∈ B u → u ∈ B w := by
    intro u w hw
    rw [hmem] at hw ⊢
    rcases hw with h | ⟨ha, he⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨ha.symm, by rwa [Sym2.eq_swap]⟩
  have hcard (u : V) : (B u).card = r - 1 := by
    have hpart := card_filter_add_card_filter_not (s := G.neighborFinset u)
      (fun w => s(u, w) ∈ c.edges)
    rw [cycleDegree G c hn e hadj hedges u, card_neighborFinset_eq_degree, hreg u] at hpart
    unfold B
    rw [card_insert_of_notMem]
    · omega
    · intro h
      exact (mem_neighborFinset _ _ _ |>.mp (mem_filter.mp h).1).ne rfl
  obtain ⟨I, hind, hhit⟩ := selectVertices ht hn hk e B hcard hsymm
  apply Site.h2_proof G v c hc I
  · intro x hx y hy hxy
    obtain ⟨i, hi⟩ := (hedges x y).mp hxy
    rcases Sym2.eq_iff.mp hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hind i hx hy
    · exact hind i hy hx
  · intro u hu
    obtain ⟨w, hw, hwI⟩ := hhit u
    exact ⟨w, hwI, (hmem u w |>.mp hw).resolve_left (fun h => hu (h ▸ hwI))⟩

end UniHam.Final
end

theorem OMA.solution : OMA.R_opg_uniquely_hamiltonian_graphs_R1_H4_R2.H1 :=
  UniHam.Final.main (UniHam.Trans.transversalLaw UniHam.Local.localLaw UniHam.Covers.coverLaw)
