import OMAReductions.R_oeis_a319018_R2_H2_R1
import Mathlib

/-!
# Backward tracing in the axis region of A319018

Proof of oeis-a319018.R2.H2.R1.H1. The other two hypotheses of this
reduction, R2.H2 itself, R2.H3, and the original conjecture do not
follow from this file alone.

* B is the birth set, H the origin and neighbors of earlier births.
  Time zero is the initial singleton. AxisLink identifies this with
  the registered onCells recursion, including t=0.
* AxisLink.translated proves (2d,0) translation on the outer sector
  at all dyadic d, throughout the time interval 0 through d. Near
  the physical axis two reflected windows interact. All eight signed
  knight directions are still counted separately.
* Middle.primary moves the comparison to the secondary source born
  at time 6L. Middle.middle_silent proves that the middle triangle
  is permanently quiet from time 7L if the octant inclusion holds
  at L. The two endpoints of the barrier require checking the
  birth bit as well as the old contact bit at the time of closure.
* CoreZone.center_quiet seals a smaller central region from time
  6L under the inclusion at 2L. CoreZone.trace and CoreZone.ancestry
  now locate a possible earlier birth on the shallow exterior,
  with both the componentwise and the total displacement bounds.

OEIS A319018 by Rémy Sigrist, conjecture of Bradley Klee, statement
by @Cameron-Lyons, parent R2 by @ksepehr (#287958). The translation
was proposed by @ksepehr (#2562153) and the sector split and earlier
numerical evidence by @mfa272 (#2739939, #2740736, #2741574).
The formalization builds on #422203 and on the A322049-c2 toolkit
adapted under Apache-2.0 from #421790 by @Zihanbubu, #414198 by
@Magicalliuning, #406273 by @Valdemar1703 and #399975 by
@GuillaumeBAUD-coder. New arguments and Lean code by OpenAI Codex
for @planet-poler-egion, GPT-6.3 Astra Persistent Standard.
-/

/-!
Shared knight automaton toolkit, adapted under Apache-2.0.
The independent A319018 recursion will be linked to this finite board explicitly.
The board, its step rule and the initial lemmas are taken from #399975
(@GuillaumeBAUD-coder) and #406273 (@Valdemar1703).
The bit certificates, local comparison, exterior and two ray seals below
are adapted from #421790 (@Zihanbubu), building on #414198
(@Magicalliuning), with the source credits retained.
-/

namespace KBoard
/-- The 8 knight-move offsets. -/
def knight : Finset (ℤ × ℤ) :=
  {(1, 2), (2, 1), (-1, 2), (-2, 1), (1, -2), (2, -1), (-1, -2), (-2, -1)}

/-- The knight-move neighbors of a cell. -/
def nbrs (c : ℤ × ℤ) : Finset (ℤ × ℤ) := knight.image (fun d => c + d)

/-- `gen m`: the ON cells at generation m + 1 of the knight-move Ulam-Warburton automaton (A319018). -/
def gen : ℕ → Finset (ℤ × ℤ)
  | 0 => {(0, 0)}
  | m + 1 =>
    gen m ∪ ((gen m).biUnion nbrs).filter
      (fun c => c ∉ gen m ∧ ((nbrs c).filter (fun d => d ∈ gen m)).card = 1)

lemma mem_nbrs (a c : ℤ × ℤ) : c ∈ nbrs a ↔ c - a ∈ knight := by
  simp only [nbrs, Finset.mem_image]
  constructor
  · rintro ⟨d, hd, rfl⟩; simpa using hd
  · intro h; exact ⟨c - a, h, by abel⟩

lemma mem_gen_succ (m : ℕ) (c : ℤ × ℤ) : c ∈ gen (m+1) ↔ c ∈ gen m ∨
    ((∃ a ∈ gen m, c ∈ nbrs a) ∧ c ∉ gen m ∧ ((nbrs c).filter (fun d => d ∈ gen m)).card = 1) := by
  simp [gen]

/-- invariance of gen under an additive involution preserving knight -/
lemma gen_inv (f : ℤ × ℤ → ℤ × ℤ) (hadd : ∀ a b, f (a + b) = f a + f b)
    (hinv : ∀ c, f (f c) = c) (keep : ∀ d ∈ knight, f d ∈ knight) :
    ∀ m c, f c ∈ gen m ↔ c ∈ gen m := by
  have hk (d) : f d ∈ knight ↔ d ∈ knight := ⟨fun h => hinv d ▸ keep (f d) h,keep d⟩
  have hsub : ∀ a b, f (a - b) = f a - f b := by
    intro a b
    have := hadd (a - b) b
    rw [sub_add_cancel] at this
    rw [this]; abel
  have hn : ∀ a c, f c ∈ nbrs (f a) ↔ c ∈ nbrs a := by
    intro a c; rw [mem_nbrs, mem_nbrs, ← hsub, hk]
  have hz : f 0 = 0 := by
    have := hadd 0 0; simp at this; exact this
  have hz' : f (0, 0) = (0, 0) := hz
  have hfil : ∀ (P : ℤ × ℤ → Prop) [DecidablePred P], (∀ x, P (f x) ↔ P x) → ∀ c,
      ((nbrs (f c)).filter P).card = ((nbrs c).filter P).card := by
    intro P _ hP c
    apply Finset.card_bij (fun x _ => f x)
    · intro x hx
      simp only [Finset.mem_filter] at hx ⊢
      have h1 := hx.1
      rw [← hinv x] at h1
      exact ⟨(hn c (f x)).1 h1, (hP x).2 hx.2⟩
    · intro a _ b _ h; rw [← hinv a, ← hinv b, h]
    · intro y hy
      simp only [Finset.mem_filter] at hy
      refine ⟨f y, ?_, hinv y⟩
      simp only [Finset.mem_filter]
      exact ⟨(hn c y).2 hy.1, (hP y).2 hy.2⟩
  intro m
  induction m with
  | zero =>
    intro c; simp only [gen, Finset.mem_singleton]
    constructor
    · intro h; rw [← hinv c, h, hz']
    · rintro rfl; exact hz'
  | succ m ih =>
    intro c
    rw [mem_gen_succ, mem_gen_succ, ih, hfil _ ih]
    have hex : (∃ a ∈ gen m, f c ∈ nbrs a) ↔ (∃ a ∈ gen m, c ∈ nbrs a) := by
      constructor
      · rintro ⟨a, ha, hc⟩
        rw [← hinv a] at hc ha
        exact ⟨f a, (ih _).1 ha, (hn _ c).1 hc⟩
      · rintro ⟨a, ha, hc⟩
        exact ⟨f a, (ih a).2 ha, (hn a c).2 hc⟩
    rw [hex]

lemma knight_mem (d : ℤ × ℤ) : d ∈ knight ↔ d = (1, 2) ∨ d = (2, 1) ∨ d = (-1, 2) ∨ d = (-2, 1) ∨
    d = (1, -2) ∨ d = (2, -1) ∨ d = (-1, -2) ∨ d = (-2, -1) := by
  simp [knight]

lemma gen_sw : ∀ m (x y : ℤ), (y, x) ∈ gen m ↔ (x, y) ∈ gen m := by
  intro m x y
  refine gen_inv (fun c => (c.2, c.1)) (by intro a b; rfl) (by intro c; rfl) ?_ m (x, y)
  intro d hd
  rcases (knight_mem d).mp hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

lemma gen_nx : ∀ m (x y : ℤ), (-x, y) ∈ gen m ↔ (x, y) ∈ gen m := by
  intro m x y
  refine gen_inv (fun c => (-c.1, c.2)) (by intro a b; simp; abel) (by intro c; simp) ?_ m (x, y)
  intro d hd
  rcases (knight_mem d).mp hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

lemma gen_ny : ∀ m (x y : ℤ), (x, -y) ∈ gen m ↔ (x, y) ∈ gen m := by
  intro m x y
  refine gen_inv (fun c => (c.1, -c.2)) (by intro a b; simp; abel) (by intro c; simp) ?_ m (x, y)
  intro d hd
  rcases (knight_mem d).mp hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

lemma halves {α : Type*} [DecidableEq α] (N : Finset α) (f : α → α) (hinv : ∀ c, f (f c) = c)
    (hN : ∀ c ∈ N, f c ∈ N) (P : α → Prop) [DecidablePred P]
    (hP : ∀ c ∈ N, (P (f c) ↔ ¬ P c)) : N.card = 2 * (N.filter P).card := by
  rw [← Finset.card_filter_add_card_filter_not (s := N) P, two_mul]
  congr 1
  symm
  apply Finset.card_bij (fun x _ => f x)
  · intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hN x hx.1, fun h => (hP x hx.1).1 h hx.2⟩
  · intro a _ b _ h; rw [← hinv a, ← hinv b, h]
  · intro y hy
    simp only [Finset.mem_filter] at hy
    refine ⟨f y, ?_, hinv y⟩
    simp only [Finset.mem_filter]
    exact ⟨hN y hy.1, (hP y hy.1).2 hy.2⟩

lemma mem_nbrs' (p c : ℤ × ℤ) : p ∈ nbrs c ↔
    (p.1 - c.1 = 1 ∧ p.2 - c.2 = 2) ∨ (p.1 - c.1 = 2 ∧ p.2 - c.2 = 1) ∨
    (p.1 - c.1 = -1 ∧ p.2 - c.2 = 2) ∨ (p.1 - c.1 = -2 ∧ p.2 - c.2 = 1) ∨
    (p.1 - c.1 = 1 ∧ p.2 - c.2 = -2) ∨ (p.1 - c.1 = 2 ∧ p.2 - c.2 = -1) ∨
    (p.1 - c.1 = -1 ∧ p.2 - c.2 = -2) ∨ (p.1 - c.1 = -2 ∧ p.2 - c.2 = -1) := by
  rw [mem_nbrs, knight_mem]
  obtain ⟨a, b⟩ := p; obtain ⟨x, y⟩ := c
  simp only [Prod.mk_sub_mk, Prod.mk.injEq]

lemma one_nbr {t : ℕ} {c : ℤ × ℤ} (h : c ∈ gen (t+1) \ gen t) :
    ((nbrs c).filter (fun d => d ∈ gen t)).card = 1 := by
  rw [Finset.mem_sdiff, mem_gen_succ] at h
  rcases h with ⟨h | h, h'⟩
  · exact absurd h h'
  · exact h.2.2

lemma off_lines {t : ℕ} {c : ℤ × ℤ} (h : c ∈ gen (t+1) \ gen t) :
    c.2 ≠ 0 ∧ c.1 ≠ 0 ∧ c.1 ≠ c.2 := by
  have h1 := one_nbr h
  obtain ⟨x, y⟩ := c
  refine ⟨?_, ?_, ?_⟩
  · intro hy; simp only at hy; subst hy
    have := halves ((nbrs (x, 0)).filter (fun d => d ∈ gen t))
      (fun p : ℤ × ℤ => (p.1, -p.2)) (by intro p; simp) ?_ (fun p => 0 < p.2) ?_
    · omega
    · rintro ⟨a, b⟩ hp
      simp only [Finset.mem_filter, mem_nbrs'] at hp ⊢
      obtain ⟨hp1, hp2⟩ := hp
      refine ⟨?_, (gen_ny t a b).2 hp2⟩
      clear h h1 hp2
      rcases hp1 with h|h|h|h|h|h|h|h <;> omega
    · rintro ⟨a, b⟩ hp
      simp only [Finset.mem_filter, mem_nbrs'] at hp
      obtain ⟨hp1, hp2⟩ := hp
      clear h h1 hp2
      simp only
      rcases hp1 with h|h|h|h|h|h|h|h <;> omega
  · intro hx; simp only at hx; subst hx
    have := halves ((nbrs (0, y)).filter (fun d => d ∈ gen t))
      (fun p : ℤ × ℤ => (-p.1, p.2)) (by intro p; simp) ?_ (fun p => 0 < p.1) ?_
    · omega
    · rintro ⟨a, b⟩ hp
      simp only [Finset.mem_filter, mem_nbrs'] at hp ⊢
      obtain ⟨hp1, hp2⟩ := hp
      refine ⟨?_, (gen_nx t a b).2 hp2⟩
      clear h h1 hp2
      rcases hp1 with h|h|h|h|h|h|h|h <;> omega
    · rintro ⟨a, b⟩ hp
      simp only [Finset.mem_filter, mem_nbrs'] at hp
      obtain ⟨hp1, hp2⟩ := hp
      clear h h1 hp2
      simp only
      rcases hp1 with h|h|h|h|h|h|h|h <;> omega
  · intro hxy; simp only at hxy; subst hxy
    have := halves ((nbrs (x, x)).filter (fun d => d ∈ gen t))
      (fun p : ℤ × ℤ => (p.2, p.1)) (by intro p; simp) ?_ (fun p => p.2 < p.1) ?_
    · omega
    · rintro ⟨a, b⟩ hp
      simp only [Finset.mem_filter, mem_nbrs'] at hp ⊢
      obtain ⟨hp1, hp2⟩ := hp
      refine ⟨?_, (gen_sw t a b).2 hp2⟩
      clear h h1 hp2
      rcases hp1 with h|h|h|h|h|h|h|h <;> omega
    · rintro ⟨a, b⟩ hp
      simp only [Finset.mem_filter, mem_nbrs'] at hp
      obtain ⟨hp1, hp2⟩ := hp
      clear h h1 hp2
      simp only
      rcases hp1 with h|h|h|h|h|h|h|h <;> omega

lemma gen_mono (m : ℕ) : gen m ⊆ gen (m+1) := by
  intro c hc
  simp only [gen]
  exact Finset.mem_union_left _ hc

lemma reverse_step {a c : ℤ × ℤ} (h : c ∈ nbrs a) : a ∈ nbrs c := by
  rw [mem_nbrs] at h ⊢
  rw [← neg_sub c a]
  rcases (knight_mem _).mp h with h | h | h | h | h | h | h | h <;> rw [h] <;> decide

lemma parent_new {t : ℕ} {c a : ℤ × ℤ}
    (hc : c ∈ gen (t+2) \ gen (t+1))
    (ha : a ∈ gen (t+1)) (hn : c ∈ nbrs a) :
    a ∈ gen (t+1) \ gen t := by
  refine Finset.mem_sdiff.mpr ⟨ha, ?_⟩
  intro old
  have hca : a ∈ nbrs c := reverse_step hn
  have hu := one_nbr hc
  have he : ((nbrs c).filter (fun d => d ∈ gen t)) =
      ((nbrs c).filter (fun d => d ∈ gen (t+1))) := by
    obtain ⟨b,hb⟩ := Finset.card_eq_one.mp hu
    have hab : a ∈ ({b} : Finset (ℤ × ℤ)) := by
      rw [← hb]
      exact Finset.mem_filter.mpr ⟨hca, ha⟩
    have e := Finset.mem_singleton.mp hab
    apply Finset.Subset.antisymm
    · intro x hx
      obtain ⟨hx1,hx2⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hx1, gen_mono t hx2⟩
    · rw [hb, ← e]
      exact Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hca,old⟩)
  have hv := (Finset.mem_sdiff.mp hc).2
  apply hv
  rw [mem_gen_succ]
  exact Or.inr ⟨⟨a,old,hn⟩, fun h => hv (gen_mono t h), by rw [he]; exact hu⟩

lemma birth_iff (t : ℕ) (p : ℤ × ℤ) : p ∈ gen (t+1) ↔ p ∈ gen t ∨
    ((nbrs p).filter (fun c => c ∈ gen t)).card = 1 := by
  rw [mem_gen_succ]
  constructor
  · exact fun h => h.imp_right (fun k => k.2.2)
  · rintro (ho|hc)
    · exact Or.inl ho
    by_cases ho : p ∈ gen t
    · exact Or.inl ho
    refine Or.inr ⟨?_,ho,hc⟩
    obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hc
    have hx : a ∈ (nbrs p).filter (fun c => c ∈ gen t) := by rw [ha]; simp
    obtain ⟨hp,hg⟩ := Finset.mem_filter.mp hx
    exact ⟨a,hg,reverse_step hp⟩

end KBoard

-- Sources and credit (Apache-2.0 / mathematical architecture):
-- * @Valdemar1703, OMA PR #406273 (oeis-a322049-c2.R1) and the bent-sector mathematical argument &
--   certificate design in research/oeis-a322049/Bent/ (commit 6a887914e269d4a647550ca0fe3d2e867f2f4762).
-- * @GuillaumeBAUD-coder, OMA PR #399975 (Statement: oeis-a322049-c2), based on OEIS A322049 / A322050 / A319018
--   (Sudharsan Rajendiran) and @PythonProgrammer77 notes 3322955 and 3323369.
-- * Prior knight-automaton results and sector geometry: @rantech-za (PR #194167), @egil10 (PR #334536),
--   @a458312 (PRs #342819, #343100), @Cameron-Lyons (A319018 note 2921709), @vavo (notes 3202340, 3202564),
--   @ksepehr (PR #287958), and @ddanila (A322048 passable-edge audit).

namespace BentCore

open KBoard

abbrev Cell := ℤ × ℤ

def knightList : List Cell :=
  [(2, 1), (1, 2), (-1, 2), (-2, 1), (-2, -1), (-1, -2), (1, -2), (2, -1)]

lemma knightList_nodup : knightList.Nodup := by decide

lemma mem_knightList (d : Cell) : d ∈ knightList ↔ d ∈ knight := by
  rw [knight_mem]
  simp only [knightList, List.mem_cons, List.not_mem_nil, or_false]
  tauto

lemma knightList_neg {d : Cell} (hd : d ∈ knightList) : -d ∈ knightList := by
  simp only [knightList, List.mem_cons, List.not_mem_nil, or_false] at hd ⊢
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def hitCount (B : Cell → Bool) (p : Cell) : ℕ :=
  (knightList.filter (fun d => B (p + d))).length

def stepB (B H : Cell → Bool) (p : Cell) : Bool :=
  !H p && decide (hitCount B p = 1)

def stepH (B H : Cell → Bool) (p : Cell) : Bool :=
  H p || knightList.any (fun d => B (p + d))

def evolve (B0 H0 : Cell → Bool) : ℕ → (Cell → Bool) × (Cell → Bool)
  | 0 => (B0, H0)
  | t + 1 =>
    let st := evolve B0 H0 t
    (stepB st.1 st.2, stepH st.1 st.2)

def originB (p : Cell) : Bool := decide (p = (0, 0))

def baseBH (t : ℕ) : (Cell → Bool) × (Cell → Bool) :=
  evolve originB originB t

lemma evolve_H_step (B0 H0 : Cell → Bool) (t : ℕ) (p : Cell)
    (h : (evolve B0 H0 t).2 p = true) : (evolve B0 H0 (t + 1)).2 p = true := by
  simp [evolve, stepH, h]

lemma evolve_H_mono (B0 H0 : Cell → Bool) {t u : ℕ} (htu : t ≤ u) (p : Cell)
    (h : (evolve B0 H0 t).2 p = true) : (evolve B0 H0 u).2 p = true := by
  induction u, htu using Nat.le_induction with
  | base => exact h
  | succ k _ ih => exact evolve_H_step B0 H0 k p ih

lemma evolve_B_false_of_H (B0 H0 : Cell → Bool) {t u : ℕ} (htu : t < u) (p : Cell)
    (h : (evolve B0 H0 t).2 p = true) : (evolve B0 H0 u).1 p = false := by
  obtain ⟨k, rfl⟩ : ∃ k, u = k + 1 := ⟨u - 1, by omega⟩
  have hk : (evolve B0 H0 k).2 p = true := evolve_H_mono B0 H0 (by omega) p h
  simp [evolve, stepB, hk]

lemma evolve_add (B0 H0 : Cell → Bool) (m n : ℕ) :
    evolve B0 H0 (m + n) = evolve (evolve B0 H0 m).1 (evolve B0 H0 m).2 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← Nat.add_assoc]
    simp only [evolve, ih]

lemma hitCount_eq_card (B : Cell → Bool) (p : Cell) :
    hitCount B p = ((nbrs p).filter (fun q => B q = true)).card := by
  unfold hitCount
  have h1 : (knightList.filter (fun d => B (p + d))).length =
      ((knightList.filter (fun d => B (p + d))).toFinset).card := by
    rw [List.toFinset_card_of_nodup (knightList_nodup.filter _)]
  rw [h1]
  apply Finset.card_bij (fun d _ => p + d)
  · intro d hd
    simp only [List.mem_toFinset, List.mem_filter] at hd
    refine Finset.mem_filter.mpr ⟨?_, hd.2⟩
    rw [mem_nbrs]
    have hsub : p + d - p = d := by abel
    rw [hsub]
    exact (mem_knightList d).mp hd.1
  · intro d1 _ d2 _ h
    exact add_left_cancel h
  · intro q hq
    obtain ⟨hqn, hqb⟩ := Finset.mem_filter.mp hq
    rw [mem_nbrs] at hqn
    refine ⟨q - p, ?_, by abel⟩
    simp only [List.mem_toFinset, List.mem_filter]
    refine ⟨(mem_knightList _).mpr hqn, ?_⟩
    have hadd : p + (q - p) = q := by abel
    rwa [hadd]

lemma baseBH_spec (t : ℕ) :
    (∀ p, (baseBH t).1 p = true ↔ (if t = 0 then p ∈ gen 0 else p ∈ gen t \ gen (t - 1))) ∧
    (∀ p, (baseBH t).2 p = true ↔ p ∈ gen t ∨ (0 < t ∧ ∃ d ∈ knight, p + d ∈ gen (t - 1))) := by
  induction t with
  | zero =>
    constructor
    · intro p; simp [baseBH, evolve, originB, gen]
    · intro p; simp [baseBH, evolve, originB, gen]
  | succ t ih =>
    obtain ⟨ihB, ihH⟩ := ih
    have hB : ∀ p, (baseBH (t + 1)).1 p = true ↔ p ∈ gen (t + 1) \ gen t := by
      intro p
      simp only [baseBH, evolve, stepB, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_true_eq]
      change (baseBH t).2 p = false ∧ hitCount (baseBH t).1 p = 1 ↔ p ∈ gen (t + 1) \ gen t
      rw [hitCount_eq_card]
      constructor
      · rintro ⟨hH, hcard⟩
        have hnotH : ¬ (p ∈ gen t ∨ (0 < t ∧ ∃ d ∈ knight, p + d ∈ gen (t - 1))) := by
          intro h; have := (ihH p).mpr h; rw [this] at hH; exact Bool.noConfusion hH
        have hp_not : p ∉ gen t := fun h => hnotH (Or.inl h)
        have hfil : ((nbrs p).filter (fun q => (baseBH t).1 q = true)) =
            ((nbrs p).filter (fun q => q ∈ gen t)) := by
          ext q
          simp only [Finset.mem_filter, ihB]
          constructor
          · rintro ⟨hqn, hqB⟩
            refine ⟨hqn, ?_⟩
            split_ifs at hqB with ht0
            · subst ht0; exact hqB
            · exact (Finset.mem_sdiff.mp hqB).1
          · rintro ⟨hqn, hqg⟩
            refine ⟨hqn, ?_⟩
            split_ifs with ht0
            · subst ht0; exact hqg
            · refine Finset.mem_sdiff.mpr ⟨hqg, ?_⟩
              intro hqold
              apply hnotH
              right
              refine ⟨by omega, q - p, (mem_nbrs p q).mp hqn, ?_⟩
              have hadd : p + (q - p) = q := by abel
              rwa [hadd]
        rw [hfil] at hcard
        exact Finset.mem_sdiff.mpr ⟨(birth_iff t p).mpr (Or.inr hcard), hp_not⟩
      · intro hnew
        obtain ⟨hp1, hp0⟩ := Finset.mem_sdiff.mp hnew
        have hcard : ((nbrs p).filter (fun q => q ∈ gen t)).card = 1 :=
          ((birth_iff t p).mp hp1).resolve_left hp0
        have hno_old : ∀ q ∈ nbrs p, 0 < t → q ∉ gen (t - 1) := by
          intro q hqn htpos hqold
          obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
          simp only [Nat.add_sub_cancel] at hqold
          have hq_new := parent_new hnew (gen_mono u hqold) (reverse_step hqn)
          exact (Finset.mem_sdiff.mp hq_new).2 hqold
        have hHfalse : (baseBH t).2 p = false := by
          cases hval : (baseBH t).2 p with
          | false => rfl
          | true =>
            exfalso
            rcases (ihH p).mp hval with h | ⟨htpos, d, hd, hpd⟩
            · exact hp0 h
            · have hmem : p + d ∈ nbrs p := by
                rw [mem_nbrs]
                have hsub : p + d - p = d := by abel
                rw [hsub]; exact hd
              exact hno_old (p + d) hmem htpos hpd
        refine ⟨hHfalse, ?_⟩
        have hfil : ((nbrs p).filter (fun q => (baseBH t).1 q = true)) =
            ((nbrs p).filter (fun q => q ∈ gen t)) := by
          ext q
          simp only [Finset.mem_filter, ihB]
          constructor
          · rintro ⟨hqn, hqB⟩
            refine ⟨hqn, ?_⟩
            split_ifs at hqB with ht0
            · subst ht0; exact hqB
            · exact (Finset.mem_sdiff.mp hqB).1
          · rintro ⟨hqn, hqg⟩
            refine ⟨hqn, ?_⟩
            split_ifs with ht0
            · subst ht0; exact hqg
            · exact Finset.mem_sdiff.mpr ⟨hqg, hno_old q hqn (by omega)⟩
        rw [hfil]
        exact hcard
    refine ⟨by intro p; simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; exact hB p, ?_⟩
    intro p
    simp only [baseBH, evolve, stepH, Bool.or_eq_true, List.any_eq_true]
    change (baseBH t).2 p = true ∨ (∃ d ∈ knightList, (baseBH t).1 (p + d) = true) ↔
      p ∈ gen (t + 1) ∨ (0 < t + 1 ∧ ∃ d ∈ knight, p + d ∈ gen t)
    rw [ihH p]
    constructor
    · rintro ((h | ⟨htpos, d, hd, hpd⟩) | ⟨d, hd, hpd⟩)
      · exact Or.inl (gen_mono t h)
      · right
        refine ⟨Nat.succ_pos t, d, hd, ?_⟩
        obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
        simp only [Nat.add_sub_cancel] at hpd
        exact gen_mono u hpd
      · right
        refine ⟨Nat.succ_pos t, d, (mem_knightList d).mp hd, ?_⟩
        have hpd' := (ihB (p + d)).mp hpd
        split_ifs at hpd' with ht0
        · subst ht0; exact hpd'
        · exact (Finset.mem_sdiff.mp hpd').1
    · rintro (hp1 | ⟨_, d, hd, hpd⟩)
      · rcases (mem_gen_succ t p).mp hp1 with hp0 | ⟨⟨a, ha, hna⟩, _, _⟩
        · exact Or.inl (Or.inl hp0)
        · have hpa : a ∈ nbrs p := reverse_step hna
          have hd' : a - p ∈ knight := (mem_nbrs p a).mp hpa
          have ha_eq : p + (a - p) = a := by abel
          by_cases ht0 : t = 0
          · subst ht0
            right
            refine ⟨a - p, (mem_knightList _).mpr hd', (ihB _).mpr ?_⟩
            simpa [ha_eq] using ha
          · by_cases haold : a ∈ gen (t - 1)
            · left; right; exact ⟨by omega, a - p, hd', by rwa [ha_eq]⟩
            · right
              refine ⟨a - p, (mem_knightList _).mpr hd', (ihB _).mpr ?_⟩
              simp only [ht0, ↓reduceIte, ha_eq]
              exact Finset.mem_sdiff.mpr ⟨ha, haold⟩
      · by_cases ht0 : t = 0
        · subst ht0
          right
          refine ⟨d, (mem_knightList d).mpr hd, (ihB _).mpr ?_⟩
          simpa using hpd
        · by_cases hpdold : p + d ∈ gen (t - 1)
          · left; right; exact ⟨by omega, d, hd, hpdold⟩
          · right
            refine ⟨d, (mem_knightList d).mpr hd, (ihB _).mpr ?_⟩
            simp only [ht0, ↓reduceIte]
            exact Finset.mem_sdiff.mpr ⟨hpd, hpdold⟩

lemma baseB_iff_new {t : ℕ} (ht : 0 < t) (p : Cell) :
    (baseBH t).1 p = true ↔ p ∈ gen t \ gen (t - 1) := by
  have h := (baseBH_spec t).1 p
  simpa [Nat.ne_of_gt ht] using h

lemma baseH_iff_touched (t : ℕ) (p : Cell) :
    (baseBH t).2 p = true ↔ p ∈ gen t ∨ (0 < t ∧ ∃ d ∈ knight, p + d ∈ gen (t - 1)) :=
  (baseBH_spec t).2 p

def inD (t : ℕ) (p : Cell) : Prop :=
  |p.1| ≤ 2 * (t : ℤ) ∧ |p.2| ≤ 2 * (t : ℤ) ∧ |p.1| + |p.2| ≤ 3 * (t : ℤ)

lemma knight_delta {d : Cell} (hd : d ∈ knightList) :
    |d.1| ≤ 2 ∧ |d.2| ≤ 2 ∧ |d.1| + |d.2| = 3 := by
  simp only [knightList, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

lemma inD_step {t : ℕ} {p d : Cell} (hp : inD t p) (hd : d ∈ knightList) :
    inD (t + 1) (p + d) := by
  obtain ⟨h1, h2, h3⟩ := hp
  obtain ⟨d1, d2, d3⟩ := knight_delta hd
  have hx : |(p + d).1| ≤ |p.1| + |d.1| := abs_add_le p.1 d.1
  have hy : |(p + d).2| ≤ |p.2| + |d.2| := abs_add_le p.2 d.2
  refine ⟨?_, ?_, ?_⟩ <;> push_cast <;> omega

lemma evolve_B_inD {B0 H0 : Cell → Bool}
    (hB0 : ∀ p, B0 p = true → inD 0 p) (t : ℕ) (p : Cell)
    (hp : (evolve B0 H0 t).1 p = true) : inD t p := by
  induction t generalizing p with
  | zero => exact hB0 p hp
  | succ t ih =>
    simp only [evolve, stepB, Bool.and_eq_true, decide_eq_true_eq] at hp
    have hlen : (knightList.filter (fun d => (evolve B0 H0 t).1 (p + d))).length = 1 := hp.2
    have hpos : 0 < (knightList.filter (fun d => (evolve B0 H0 t).1 (p + d))).length := by omega
    obtain ⟨d, hd⟩ := List.exists_mem_of_length_pos hpos
    rw [List.mem_filter] at hd
    have hq := ih (p + d) hd.2
    have hstep := inD_step hq (knightList_neg hd.1)
    have heq : (p + d) + (-d) = p := by abel
    rwa [heq] at hstep

lemma evolve_H_inD {B0 H0 : Cell → Bool}
    (hB0 : ∀ p, B0 p = true → inD 0 p) (hH0 : ∀ p, H0 p = true → inD 0 p)
    (t : ℕ) (p : Cell) (hp : (evolve B0 H0 t).2 p = true) : inD t p := by
  induction t generalizing p with
  | zero => exact hH0 p hp
  | succ t ih =>
    simp only [evolve, stepH, Bool.or_eq_true, List.any_eq_true] at hp
    rcases hp with h | ⟨d, hd, hpd⟩
    · obtain ⟨h1, h2, h3⟩ := ih p h
      refine ⟨?_, ?_, ?_⟩ <;> push_cast <;> omega
    · have hq := evolve_B_inD hB0 t (p + d) hpd
      have hstep := inD_step hq (knightList_neg hd)
      have heq : (p + d) + (-d) = p := by abel
      rwa [heq] at hstep

lemma baseB_inD (t : ℕ) (p : Cell) (hp : (baseBH t).1 p = true) : inD t p :=
  evolve_B_inD (by intro q hq; simp [originB] at hq; subst hq; simp [inD]) t p hp

lemma baseH_inD (t : ℕ) (p : Cell) (hp : (baseBH t).2 p = true) : inD t p :=
  evolve_H_inD
    (by intro q hq; simp [originB] at hq; subst hq; simp [inD])
    (by intro q hq; simp [originB] at hq; subst hq; simp [inD]) t p hp

lemma baseB_parity (t : ℕ) (p : Cell) (hp : (baseBH t).1 p = true) :
    (p.1 + p.2) % 2 = (t : ℤ) % 2 := by
  induction t generalizing p with
  | zero =>
    simp [baseBH, evolve, originB] at hp
    subst hp; decide
  | succ t ih =>
    simp only [baseBH, evolve, stepB, Bool.and_eq_true, decide_eq_true_eq] at hp
    have hlen : (knightList.filter (fun d => (baseBH t).1 (p + d))).length = 1 := hp.2
    have hpos : 0 < (knightList.filter (fun d => (baseBH t).1 (p + d))).length := by omega
    obtain ⟨d, hd⟩ := List.exists_mem_of_length_pos hpos
    rw [List.mem_filter] at hd
    have hq := ih (p + d) hd.2
    have hdp : (d.1 + d.2) % 2 = 1 := by
      have hm := hd.1
      simp only [knightList, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simp only [Prod.fst_add, Prod.snd_add] at hq
    push_cast
    omega

lemma baseH_no_subdiag {T : ℕ} (hTeven : T % 2 = 0) (p : Cell)
    (hsum : p.1 + p.2 = 3 * (T : ℤ) - 1) : (baseBH T).2 p = false := by
  cases h : (baseBH T).2 p with
  | false => rfl
  | true =>
    exfalso
    have hrec : ∀ t : ℕ, (baseBH t).2 p = true →
        (∃ u ≤ t, (baseBH u).1 p = true) ∨
        (∃ u < t, ∃ d ∈ knightList, (baseBH u).1 (p + d) = true) := by
      intro t ht
      induction t with
      | zero => exact Or.inl ⟨0, le_rfl, ht⟩
      | succ t ih =>
        simp only [baseBH, evolve, stepH, Bool.or_eq_true, List.any_eq_true] at ht
        rcases ht with hold | ⟨d, hd, hpd⟩
        · rcases ih hold with ⟨u, hu, hb⟩ | ⟨u, hu, d, hd, hb⟩
          · exact Or.inl ⟨u, by omega, hb⟩
          · exact Or.inr ⟨u, by omega, d, hd, hb⟩
        · exact Or.inr ⟨t, Nat.lt_succ_self t, d, hd, hpd⟩
    rcases hrec T h with ⟨u, hu, hb⟩ | ⟨u, hu, d, hd, hb⟩
    · have hpar := baseB_parity u p hb
      have hbd := (baseB_inD u p hb).2.2
      have habs : p.1 + p.2 ≤ |p.1| + |p.2| := add_le_add (le_abs_self _) (le_abs_self _)
      have huT : u = T := by omega
      subst huT
      omega
    · have hpar := baseB_parity u (p + d) hb
      have hbd := (baseB_inD u (p + d) hb).2.2
      simp only [Prod.fst_add, Prod.snd_add] at hpar hbd
      have hdp : (d.1 + d.2) % 2 = 1 := by
        simp only [knightList, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hdd : d.1 + d.2 ≥ -3 := by
        have := knight_delta hd
        have := neg_abs_le d.1; have := neg_abs_le d.2; omega
      have habs : p.1 + d.1 + (p.2 + d.2) ≤ |p.1 + d.1| + |p.2 + d.2| :=
        add_le_add (le_abs_self _) (le_abs_self _)
      omega

lemma evolve_translate (B0 H0 : Cell → Bool) (v : Cell) (t : ℕ) (p : Cell) :
    (evolve (fun x => B0 (x + v)) (fun x => H0 (x + v)) t).1 p = (evolve B0 H0 t).1 (p + v) ∧
    (evolve (fun x => B0 (x + v)) (fun x => H0 (x + v)) t).2 p = (evolve B0 H0 t).2 (p + v) := by
  induction t generalizing p with
  | zero => exact ⟨rfl, rfl⟩
  | succ t ih =>
    have ihB : (evolve (fun y => B0 (y + v)) (fun y => H0 (y + v)) t).1 =
        (fun x => (evolve B0 H0 t).1 (x + v)) := funext (fun x => (ih x).1)
    have ihH : (evolve (fun y => B0 (y + v)) (fun y => H0 (y + v)) t).2 =
        (fun x => (evolve B0 H0 t).2 (x + v)) := funext (fun x => (ih x).2)
    have hhc : hitCount (fun x => (evolve B0 H0 t).1 (x + v)) p =
        hitCount (evolve B0 H0 t).1 (p + v) := by
      unfold hitCount
      congr 1
      apply List.filter_congr
      intro d _
      dsimp only
      have hadd : p + d + v = p + v + d := by abel
      rw [hadd]
    constructor
    · simp only [evolve, stepB]
      rw [ihB, ihH, hhc]
    · simp only [evolve, stepH]
      rw [ihB, ihH]
      dsimp only
      congr 1
      apply congrArg (List.any knightList)
      funext d
      have hadd : p + d + v = p + v + d := by abel
      rw [hadd]

lemma baseB_diag_front (t : ℕ) :
    ∀ x y : ℤ, x + y = 3 * (t : ℤ) →
      (baseBH t).1 (x, y) =
        if h : ∃ r : ℕ, r ≤ t ∧ x = 2 * (t : ℤ) - (r : ℤ)
        then decide (t.choose (Classical.choose h) % 2 = 1)
        else false := by
  induction t with
  | zero =>
    intro x y hxy
    simp only [Nat.cast_zero, mul_zero, zero_sub] at hxy ⊢
    by_cases hx : x = 0
    · subst hx
      have hy : y = 0 := by omega
      subst hy
      have hex : ∃ r : ℕ, r ≤ 0 ∧ (0 : ℤ) = -(r : ℤ) := ⟨0, le_rfl, by omega⟩
      rw [dif_pos hex]
      have hr : Classical.choose hex = 0 := by have := (Classical.choose_spec hex).1; omega
      rw [hr]
      decide
    · have hnex : ¬ ∃ r : ℕ, r ≤ 0 ∧ x = -(r : ℤ) := by rintro ⟨r, hr, hx'⟩; omega
      rw [dif_neg hnex]
      simp [baseBH, evolve, originB, hx]
  | succ t ih =>
    intro x y hxy
    have hH0 : (baseBH t).2 (x, y) = false := by
      cases hv : (baseBH t).2 (x, y) with
      | false => rfl
      | true =>
        exfalso
        have hbd := (baseH_inD t (x, y) hv).2.2
        dsimp only at hbd
        have habs : x + y ≤ |x| + |y| := add_le_add (le_abs_self _) (le_abs_self _)
        push_cast at hxy
        omega
    have hout : ∀ d ∈ knightList, d ≠ (-2, -1) → d ≠ (-1, -2) →
        (baseBH t).1 ((x, y) + d) = false := by
      intro d hd h1 h2
      cases hv : (baseBH t).1 ((x, y) + d) with
      | false => rfl
      | true =>
        exfalso
        have hbd := (baseB_inD t ((x, y) + d) hv).2.2
        simp only [Prod.fst_add, Prod.snd_add] at hbd
        have habs : (x + d.1) + (y + d.2) ≤ |x + d.1| + |y + d.2| :=
          add_le_add (le_abs_self _) (le_abs_self _)
        simp only [knightList, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals (try exact (h1 rfl).elim)
        all_goals (try exact (h2 rfl).elim)
        all_goals (push_cast at hxy; omega)
    have hstep : (baseBH (t + 1)).1 (x, y) =
        ((baseBH t).1 (x - 2, y - 1) ^^ (baseBH t).1 (x - 1, y - 2)) := by
      change stepB (baseBH t).1 (baseBH t).2 (x, y) = _
      unfold stepB
      rw [hH0]
      simp only [Bool.not_false, Bool.true_and]
      unfold hitCount knightList
      have hf1 := hout (2, 1) (by decide) (by decide) (by decide)
      have hf2 := hout (1, 2) (by decide) (by decide) (by decide)
      have hf3 := hout (-1, 2) (by decide) (by decide) (by decide)
      have hf4 := hout (-2, 1) (by decide) (by decide) (by decide)
      have hf5 := hout (1, -2) (by decide) (by decide) (by decide)
      have hf6 := hout (2, -1) (by decide) (by decide) (by decide)
      have heq1 : (x, y) + (-2, -1) = (x - 2, y - 1) := by ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega
      have heq2 : (x, y) + (-1, -2) = (x - 1, y - 2) := by ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega
      simp only [List.filter_cons, List.filter_nil, hf1, hf2, hf3, hf4, hf5, hf6, heq1, heq2]
      cases (baseBH t).1 (x - 2, y - 1) <;> cases (baseBH t).1 (x - 1, y - 2) <;> decide
    rw [hstep, ih (x - 2) (y - 1) (by push_cast at hxy; omega),
      ih (x - 1) (y - 2) (by push_cast at hxy; omega)]
    by_cases hex : ∃ r : ℕ, r ≤ t + 1 ∧ x = 2 * ((t + 1 : ℕ) : ℤ) - (r : ℤ)
    · rw [dif_pos hex]
      set r := Classical.choose hex
      have hr : r ≤ t + 1 ∧ x = 2 * ((t + 1 : ℕ) : ℤ) - (r : ℤ) := Classical.choose_spec hex
      rcases eq_or_ne r 0 with hr0 | hrpos
      · have hex1 : ∃ r1 : ℕ, r1 ≤ t ∧ x - 2 = 2 * (t : ℤ) - (r1 : ℤ) :=
          ⟨0, Nat.zero_le t, by push_cast at hr; omega⟩
        have hnex2 : ¬ ∃ r2 : ℕ, r2 ≤ t ∧ x - 1 = 2 * (t : ℤ) - (r2 : ℤ) := by
          rintro ⟨r2, _, h⟩; push_cast at hr; omega
        rw [dif_pos hex1, dif_neg hnex2]
        have hr1 : Classical.choose hex1 = 0 := by
          have := (Classical.choose_spec hex1).2; push_cast at hr; omega
        rw [hr0, hr1, Nat.choose_zero_right, Nat.choose_zero_right]; decide
      · obtain ⟨k, hrk⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
        by_cases hkt : k = t
        · subst k
          have hnex1 : ¬ ∃ r1 : ℕ, r1 ≤ t ∧ x - 2 = 2 * (t : ℤ) - (r1 : ℤ) := by
            rintro ⟨r1, h1, h2⟩; push_cast at hr; omega
          have hex2 : ∃ r2 : ℕ, r2 ≤ t ∧ x - 1 = 2 * (t : ℤ) - (r2 : ℤ) :=
            ⟨t, le_rfl, by push_cast at hr; omega⟩
          rw [dif_neg hnex1, dif_pos hex2]
          have hr2 : Classical.choose hex2 = t := by
            have := (Classical.choose_spec hex2).2; push_cast at hr; omega
          rw [hrk, hr2, Nat.choose_self, Nat.choose_self]; decide
        · have hex1 : ∃ r1 : ℕ, r1 ≤ t ∧ x - 2 = 2 * (t : ℤ) - (r1 : ℤ) :=
            ⟨k + 1, by omega, by push_cast at hr ⊢; omega⟩
          have hex2 : ∃ r2 : ℕ, r2 ≤ t ∧ x - 1 = 2 * (t : ℤ) - (r2 : ℤ) :=
            ⟨k, by omega, by push_cast at hr ⊢; omega⟩
          rw [dif_pos hex1, dif_pos hex2]
          have hr1 : Classical.choose hex1 = k + 1 := by
            have := (Classical.choose_spec hex1).2; push_cast at hr; omega
          have hr2 : Classical.choose hex2 = k := by
            have := (Classical.choose_spec hex2).2; push_cast at hr; omega
          rw [hrk, hr1, hr2, Nat.choose_succ_succ, Nat.add_mod]
          rcases Nat.mod_two_eq_zero_or_one (t.choose k) with ha | ha <;>
            rcases Nat.mod_two_eq_zero_or_one (t.choose (k + 1)) with hb | hb <;>
            simp [ha, hb]
    · rw [dif_neg hex]
      have hnex1 : ¬ ∃ r1 : ℕ, r1 ≤ t ∧ x - 2 = 2 * (t : ℤ) - (r1 : ℤ) := by
        rintro ⟨r1, h1, h2⟩
        exact hex ⟨r1, by omega, by push_cast; omega⟩
      have hnex2 : ¬ ∃ r2 : ℕ, r2 ≤ t ∧ x - 1 = 2 * (t : ℤ) - (r2 : ℤ) := by
        rintro ⟨r2, h1, h2⟩
        exact hex ⟨r2 + 1, by omega, by push_cast; omega⟩
      rw [dif_neg hnex1, dif_neg hnex2]; rfl

lemma choose_two_pow_sub_one_odd (k r : ℕ) (hr : r ≤ 2 ^ k - 1) :
    ((2 ^ k - 1).choose r) % 2 = 1 := by
  induction k generalizing r with
  | zero =>
    have : r = 0 := by omega
    subst this; decide
  | succ k ih =>
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hdiv : (2 ^ (k + 1) - 1) / 2 = 2 ^ k - 1 := by
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    have hmod : (2 ^ (k + 1) - 1) % 2 = 1 := by
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    have hluc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2) (n := 2 ^ (k + 1) - 1) (k := r)
    change ((2 ^ (k + 1) - 1).choose r) % 2 = _ % 2 at hluc
    rw [hluc, hdiv, hmod]
    have h1 : (1 : ℕ).choose (r % 2) = 1 := by
      rcases Nat.mod_two_eq_zero_or_one r with h | h <;> simp [h]
    have h2 : ((2 ^ k - 1).choose (r / 2)) % 2 = 1 := ih (r / 2) (by
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega)
    rw [h1, one_mul, h2]

lemma baseB_exposed_diag {k : ℕ} (_hk : 1 ≤ k) (r : ℕ) (hr : r ≤ 2 ^ k - 1) :
    (baseBH (2 ^ k - 1)).1 (2 * ((2 ^ k - 1 : ℕ) : ℤ) - (r : ℤ), ((2 ^ k - 1 : ℕ) : ℤ) + (r : ℤ)) = true := by
  rw [baseB_diag_front (2 ^ k - 1) _ _ (by omega)]
  have hex : ∃ r' : ℕ, r' ≤ 2 ^ k - 1 ∧
      2 * ((2 ^ k - 1 : ℕ) : ℤ) - (r : ℤ) = 2 * ((2 ^ k - 1 : ℕ) : ℤ) - (r' : ℤ) :=
    ⟨r, hr, rfl⟩
  rw [dif_pos hex]
  have hr' : Classical.choose hex = r := by
    have := (Classical.choose_spec hex).2; omega
  rw [hr', choose_two_pow_sub_one_odd k r hr]
  rfl

end BentCore

namespace BentCorner

open BentCore

def mkMask (A B pitch : ℕ) : ℕ :=
  (List.range (A + 1)).foldl
    (fun acc a => acc ||| (((1 <<< (B + 1)) - 1) <<< (a * pitch))) 0

def stepCorner (mask own : ℕ) (moves : List ℕ) (st : ℕ × ℕ) : ℕ × ℕ :=
  let (b, h) := st
  let (one, many) := moves.foldl (fun (acc : ℕ × ℕ) k =>
    let c := (b <<< k) &&& mask
    (acc.1 ||| c, acc.2 ||| (acc.1 &&& c))) (0, 0)
  let prev := (h <<< own) &&& mask
  (one ^^^ (one &&& (prev ||| many)), prev ||| one)

def iterCorner (mask own : ℕ) (moves : List ℕ) : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, st => st
  | n + 1, st => iterCorner mask own moves n (stepCorner mask own moves st)

lemma iterCorner_add (mask own : ℕ) (moves : List ℕ) (m n : ℕ) (st : ℕ × ℕ) :
    iterCorner mask own moves (m + n) st =
      iterCorner mask own moves n (iterCorner mask own moves m st) := by
  induction m generalizing st with
  | zero => simp [iterCorner]
  | succ m ih =>
    rw [Nat.succ_add]
    exact ih (stepCorner mask own moves st)

lemma iterCorner_periodic {mask own : ℕ} {moves : List ℕ} {st : ℕ × ℕ} {r per : ℕ}
    (_hper : 0 < per)
    (hcyc : iterCorner mask own moves (r + per) st = iterCorner mask own moves r st) :
    ∀ t ≥ r, iterCorner mask own moves t st =
      iterCorner mask own moves (r + (t - r) % per) st := by
  intro t ht
  have hq : ∀ q n : ℕ, iterCorner mask own moves (r + q * per + n) st =
      iterCorner mask own moves (r + n) st := by
    intro q
    induction q with
    | zero => intro n; simp
    | succ q ih =>
      intro n
      have h1 : r + (q + 1) * per + n = r + per + (q * per + n) := by ring
      rw [h1, iterCorner_add, hcyc, ← iterCorner_add, ← Nat.add_assoc, ih n]
  have hdiv : t = r + ((t - r) / per) * per + (t - r) % per := by
    have hdm := Nat.div_add_mod (t - r) per
    rw [Nat.mul_comm] at hdm
    omega
  conv_lhs => rw [hdiv]
  exact hq ((t - r) / per) ((t - r) % per)

lemma testBit_pow2_sub_one (n i : ℕ) : (((1 <<< n) - 1 : ℕ)).testBit i = decide (i < n) := by
  have h1 : (1 <<< n : ℕ) = 2 ^ n := by simp [Nat.shiftLeft_eq]
  rw [h1]
  exact Nat.testBit_two_pow_sub_one n i

lemma foldl_mkMask_testBit (B pitch : ℕ) (l : List ℕ) (init idx : ℕ) :
    (l.foldl (fun acc a => acc ||| (((1 <<< (B + 1)) - 1) <<< (a * pitch))) init).testBit idx =
      (init.testBit idx || l.any (fun a => decide (a * pitch ≤ idx ∧ idx - a * pitch ≤ B))) := by
  induction l generalizing init with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, List.any_cons]
    rw [ih]
    rw [Nat.testBit_or, Nat.testBit_shiftLeft, testBit_pow2_sub_one]
    have hge : (decide (a * pitch ≤ idx) && decide (idx - a * pitch < B + 1)) =
        decide (a * pitch ≤ idx ∧ idx - a * pitch ≤ B) := by
      by_cases h1 : a * pitch ≤ idx
      · by_cases h2 : idx - a * pitch ≤ B
        · simp [h1, h2, show idx - a * pitch < B + 1 by omega]
        · simp [h1, h2, show ¬ idx - a * pitch < B + 1 by omega]
      · simp [h1]
    rw [hge]
    cases init.testBit idx <;> cases decide (a * pitch ≤ idx ∧ idx - a * pitch ≤ B) <;> simp

lemma mkMask_testBit {A B pitch a b : ℕ} (hBp : B < pitch) (hb : b < pitch) :
    (mkMask A B pitch).testBit (a * pitch + b) = decide (a ≤ A ∧ b ≤ B) := by
  unfold mkMask
  rw [foldl_mkMask_testBit]
  simp only [Nat.zero_testBit, Bool.false_or]
  by_cases hcond : a ≤ A ∧ b ≤ B
  · rw [decide_eq_true hcond, List.any_eq_true]
    refine ⟨a, List.mem_range.mpr (by omega), ?_⟩
    rw [decide_eq_true_iff]
    exact ⟨Nat.le_add_right _ _, by omega⟩
  · rw [decide_eq_false hcond]
    rw [Bool.eq_false_iff]
    intro hany
    rw [List.any_eq_true] at hany
    rcases hany with ⟨a', ha', hle⟩
    rw [List.mem_range] at ha'
    rw [decide_eq_true_iff] at hle
    have ha_eq : a' = a := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : (a' + 1) * pitch ≤ a * pitch := Nat.mul_le_mul_right pitch hlt
        have h2 : (a' + 1) * pitch = a' * pitch + pitch := by ring
        omega
      · have h1 : (a + 1) * pitch ≤ a' * pitch := Nat.mul_le_mul_right pitch hgt
        have h2 : (a + 1) * pitch = a * pitch + pitch := by ring
        omega
    subst a'
    have : a * pitch + b - a * pitch = b := by omega
    rw [this] at hle
    exact hcond ⟨by omega, hle.2⟩

lemma foldl_bit_count {α : Type} (g : α → ℕ) (idx : ℕ) (ms : List α) (o m : ℕ) :
    let res := ms.foldl (fun (acc : ℕ × ℕ) x =>
      let c := g x
      (acc.1 ||| c, acc.2 ||| (acc.1 &&& c))) (o, m)
    let cnt := (ms.filter (fun x => (g x).testBit idx)).length
    res.1.testBit idx = (o.testBit idx || decide (1 ≤ cnt)) ∧
    res.2.testBit idx = (m.testBit idx || (o.testBit idx && decide (1 ≤ cnt)) || decide (2 ≤ cnt)) := by
  induction ms generalizing o m with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons, List.filter_cons]
    have h := ih (o ||| g x) (m ||| (o &&& g x))
    dsimp only at h ⊢
    rw [h.1, h.2, Nat.testBit_or, Nat.testBit_or, Nat.testBit_and]
    cases hbx : (g x).testBit idx <;>
      simp only [hbx, ↓reduceIte, Bool.false_eq_true, List.length_cons] <;>
      (generalize (rest.filter (fun y => (g y).testBit idx)).length = cnt
       cases o.testBit idx <;> cases m.testBit idx <;>
         (cases cnt with
          | zero => simp
          | succ n => cases n <;> simp))

lemma foldl_count_testBit (b mask idx : ℕ) (ms : List ℕ) (o m : ℕ) :
    let res := ms.foldl (fun (acc : ℕ × ℕ) k =>
      let c := (b <<< k) &&& mask
      (acc.1 ||| c, acc.2 ||| (acc.1 &&& c))) (o, m)
    let cnt := (ms.filter (fun k => ((b <<< k) &&& mask).testBit idx)).length
    res.1.testBit idx = (o.testBit idx || decide (1 ≤ cnt)) ∧
    res.2.testBit idx = (m.testBit idx || (o.testBit idx && decide (1 ≤ cnt)) || decide (2 ≤ cnt)) :=
  foldl_bit_count (fun k => (b <<< k) &&& mask) idx ms o m

lemma foldl_count_clean (b mask idx : ℕ) (hmask : mask.testBit idx = false)
    (ms : List ℕ) (o m : ℕ) (ho : o.testBit idx = false) (hm : m.testBit idx = false) :
    let res := ms.foldl (fun (acc : ℕ × ℕ) k =>
      let c := (b <<< k) &&& mask
      (acc.1 ||| c, acc.2 ||| (acc.1 &&& c))) (o, m)
    res.1.testBit idx = false ∧ res.2.testBit idx = false := by
  induction ms generalizing o m with
  | nil => exact ⟨ho, hm⟩
  | cons k rest ih =>
    simp only [List.foldl_cons]
    apply ih
    · simp [Nat.testBit_or, Nat.testBit_and, ho, hmask]
    · simp [Nat.testBit_or, Nat.testBit_and, hm, ho, hmask]

lemma testBit_birth_expr (one prev many idx : ℕ) :
    (one ^^^ (one &&& (prev ||| many))).testBit idx =
      (one.testBit idx && !prev.testBit idx && !many.testBit idx) := by
  rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or]
  cases one.testBit idx <;> cases prev.testBit idx <;> cases many.testBit idx <;> rfl

structure CornerSpec where
  A : ℕ
  B : ℕ
  pitch : ℕ
  v1 : ℤ
  v2 : ℤ
  proj : Cell → Cell
  unproj : Cell → Cell
  hBp : B + 7 ≤ pitch
  hv1 : 0 ≤ v1 ∧ v1 ≤ 6
  hv2 : 0 ≤ v2 ∧ v2 ≤ 6
  hproj_add : ∀ p q, proj (p + q) = proj p + proj q
  hproj_inv : ∀ p, unproj (proj p) = p
  hunproj_inv : ∀ u, proj (unproj u) = u
  hmoves : ∀ d ∈ knightList,
    0 ≤ v1 - (proj d).1 ∧ v1 - (proj d).1 ≤ 6 ∧
    0 ≤ v2 - (proj d).2 ∧ v2 - (proj d).2 ≤ 6

def CornerSpec.mask (S : CornerSpec) : ℕ := mkMask S.A S.B S.pitch
def CornerSpec.own (S : CornerSpec) : ℕ := S.v1.toNat * S.pitch + S.v2.toNat
def CornerSpec.moves (S : CornerSpec) : List ℕ :=
  knightList.map fun d =>
    (S.v1 - (S.proj d).1).toNat * S.pitch + (S.v2 - (S.proj d).2).toNat

def CornerSpec.cellAt (S : CornerSpec) (t : ℕ) (a b : ℕ) : Cell :=
  S.unproj (S.v1 * (t : ℤ) - (a : ℤ), S.v2 * (t : ℤ) - (b : ℤ))

def CornerSpec.Matches (S : CornerSpec) (t : ℕ) (B H : Cell → Bool) (st : ℕ × ℕ) : Prop :=
  (∀ i, S.mask.testBit i = false → st.1.testBit i = false ∧ st.2.testBit i = false) ∧
  (∀ a b : ℕ, a ≤ S.A → b ≤ S.B →
    st.1.testBit (a * S.pitch + b) = B (S.cellAt t a b) ∧
    st.2.testBit (a * S.pitch + b) = H (S.cellAt t a b))

lemma CornerSpec.proj_cellAt (S : CornerSpec) (t a b : ℕ) :
    S.proj (S.cellAt t a b) = (S.v1 * (t : ℤ) - (a : ℤ), S.v2 * (t : ℤ) - (b : ℤ)) :=
  S.hunproj_inv _

lemma CornerSpec.proj_neg (S : CornerSpec) (d : Cell) : S.proj (-d) = -S.proj d := by
  have hz : S.proj (0, 0) = (0, 0) := by
    have h0 := S.hproj_add (0, 0) (0, 0)
    have hzz : ((0 : ℤ), (0 : ℤ)) + ((0 : ℤ), (0 : ℤ)) = (0, 0) := rfl
    rw [hzz] at h0
    have h1 := congrArg Prod.fst h0
    have h2 := congrArg Prod.snd h0
    simp only [Prod.fst_add, Prod.snd_add] at h1 h2
    ext <;> omega
  have h0 := S.hproj_add d (-d)
  have hsum : d + (-d) = (0, 0) := by ext <;> simp
  rw [hsum, hz] at h0
  have h1 := congrArg Prod.fst h0
  have h2 := congrArg Prod.snd h0
  simp only [Prod.fst_add, Prod.snd_add] at h1 h2
  ext <;> simp only [Prod.fst_neg, Prod.snd_neg] <;> omega

lemma CornerSpec.cellAt_sub_eq (S : CornerSpec) (t a b : ℕ) {d : Cell}
    (hd : d ∈ knightList)
    (ha : (S.v1 - (S.proj d).1).toNat ≤ a)
    (hb : (S.v2 - (S.proj d).2).toNat ≤ b) :
    S.cellAt (t + 1) a b + (-d) =
      S.cellAt t (a - (S.v1 - (S.proj d).1).toNat) (b - (S.v2 - (S.proj d).2).toNat) := by
  have hm := S.hmoves d hd
  rw [← S.hproj_inv (S.cellAt (t + 1) a b + (-d)), ← S.hproj_inv (S.cellAt t _ _)]
  congr 1
  rw [S.hproj_add, S.proj_neg, S.proj_cellAt, S.proj_cellAt]
  have hda : ((S.v1 - (S.proj d).1).toNat : ℤ) = S.v1 - (S.proj d).1 := Int.toNat_of_nonneg hm.1
  have hdb : ((S.v2 - (S.proj d).2).toNat : ℤ) = S.v2 - (S.proj d).2 := Int.toNat_of_nonneg hm.2.2.1
  have hca : ((a - (S.v1 - (S.proj d).1).toNat : ℕ) : ℤ) = (a : ℤ) - ((S.v1 - (S.proj d).1).toNat : ℤ) :=
    Nat.cast_sub ha
  have hcb : ((b - (S.v2 - (S.proj d).2).toNat : ℕ) : ℤ) = (b : ℤ) - ((S.v2 - (S.proj d).2).toNat : ℤ) :=
    Nat.cast_sub hb
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, hca, hcb, hda, hdb] <;>
    push_cast <;> ring

lemma CornerSpec.shift_zero_of_lt (S : CornerSpec) {x : ℕ}
    (hclean : ∀ i, S.mask.testBit i = false → x.testBit i = false)
    {a b da db : ℕ} (hb : b ≤ S.B) (hdb6 : db ≤ 6) (hlt : a < da ∨ b < db) :
    (x <<< (da * S.pitch + db)).testBit (a * S.pitch + b) = false := by
  have hBp : S.B < S.pitch := by have := S.hBp; omega
  have hbp : b < S.pitch := by omega
  rw [Nat.testBit_shiftLeft]
  by_cases hle : da * S.pitch + db ≤ a * S.pitch + b
  · rw [decide_eq_true hle, Bool.true_and]
    rcases hlt with ha | hblt
    · exfalso
      have h1 : (a + 1) * S.pitch ≤ da * S.pitch := Nat.mul_le_mul_right S.pitch ha
      have h2 : (a + 1) * S.pitch = a * S.pitch + S.pitch := by ring
      omega
    · have ha_gt : da < a := by
        by_contra h
        have h1 : a * S.pitch ≤ da * S.pitch := Nat.mul_le_mul_right S.pitch (by omega)
        omega
      have h1 : (a - da - 1) * S.pitch + S.pitch + da * S.pitch = a * S.pitch := by
        have hadd : (a - da - 1) + 1 + da = a := by omega
        calc (a - da - 1) * S.pitch + S.pitch + da * S.pitch
            = ((a - da - 1) + 1 + da) * S.pitch := by ring
          _ = a * S.pitch := by rw [hadd]
      have h2 : a * S.pitch + b = (a - da - 1) * S.pitch + (S.pitch + b - db) + (da * S.pitch + db) := by
        have hsp : db ≤ S.pitch + b := by have := S.hBp; omega
        omega
      have hsub : a * S.pitch + b - (da * S.pitch + db) =
          (a - da - 1) * S.pitch + (S.pitch + b - db) := Nat.sub_eq_of_eq_add h2
      rw [hsub]
      apply hclean
      unfold CornerSpec.mask
      rw [mkMask_testBit hBp (by have := S.hBp; omega)]
      have : ¬ S.pitch + b - db ≤ S.B := by have := S.hBp; omega
      simp [this]
  · rw [decide_eq_false hle, Bool.false_and]

lemma CornerSpec.step_sound (S : CornerSpec) {t : ℕ} {B H : Cell → Bool} {st : ℕ × ℕ}
    (hm : S.Matches t B H st)
    (hBneg : ∀ a b : ℕ, a ≤ S.A → b ≤ S.B → ∀ d ∈ knightList,
      (a < (S.v1 - (S.proj d).1).toNat ∨ b < (S.v2 - (S.proj d).2).toNat) →
      B (S.cellAt (t + 1) a b + (-d)) = false)
    (hHneg : ∀ a b : ℕ, a ≤ S.A → b ≤ S.B →
      (a < S.v1.toNat ∨ b < S.v2.toNat) →
      H (S.cellAt (t + 1) a b) = false) :
    S.Matches (t + 1) (stepB B H) (stepH B H) (stepCorner S.mask S.own S.moves st) := by
  constructor
  · intro i hi
    unfold stepCorner
    dsimp only
    have hfc := foldl_count_clean st.1 S.mask i hi S.moves 0 0 (Nat.zero_testBit i) (Nat.zero_testBit i)
    dsimp only at hfc
    have hp0 : ((st.2 <<< S.own) &&& S.mask).testBit i = false := by
      rw [Nat.testBit_and, hi, Bool.and_false]
    constructor
    · rw [testBit_birth_expr, hfc.1]; rfl
    · rw [Nat.testBit_or, hp0, hfc.1]; rfl
  · intro a b ha hb
    have hBp : S.B < S.pitch := by have := S.hBp; omega
    have hbp : b < S.pitch := by omega
    set idx := a * S.pitch + b
    have hmask : S.mask.testBit idx = true := by
      unfold CornerSpec.mask
      rw [mkMask_testBit hBp hbp]
      exact decide_eq_true ⟨ha, hb⟩
    have hprev : ((st.2 <<< S.own) &&& S.mask).testBit idx = H (S.cellAt (t + 1) a b) := by
      rw [Nat.testBit_and, hmask, Bool.and_true]
      by_cases hlt : a < S.v1.toNat ∨ b < S.v2.toNat
      · rw [hHneg a b ha hb hlt]
        exact S.shift_zero_of_lt (fun i hi => (hm.1 i hi).2) hb (by have := S.hv2; omega) hlt
      · have hge1 : S.v1.toNat ≤ a := by omega
        have hge2 : S.v2.toNat ≤ b := by omega
        have hle : S.own ≤ idx := by
          unfold CornerSpec.own idx
          have : S.v1.toNat * S.pitch ≤ a * S.pitch := Nat.mul_le_mul_right S.pitch hge1
          omega
        have hsub : idx - S.own = (a - S.v1.toNat) * S.pitch + (b - S.v2.toNat) := by
          unfold CornerSpec.own idx
          have h1 : (a - S.v1.toNat) * S.pitch + S.v1.toNat * S.pitch = a * S.pitch := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hge1]
          omega
        rw [Nat.testBit_shiftLeft, decide_eq_true hle, Bool.true_and, hsub]
        have hcell : S.cellAt t (a - S.v1.toNat) (b - S.v2.toNat) = S.cellAt (t + 1) a b := by
          rw [← S.hproj_inv (S.cellAt t _ _), ← S.hproj_inv (S.cellAt (t + 1) a b)]
          congr 1
          rw [S.proj_cellAt, S.proj_cellAt]
          have hv1 : (S.v1.toNat : ℤ) = S.v1 := Int.toNat_of_nonneg S.hv1.1
          have hv2 : (S.v2.toNat : ℤ) = S.v2 := Int.toNat_of_nonneg S.hv2.1
          have hca : ((a - S.v1.toNat : ℕ) : ℤ) = (a : ℤ) - (S.v1.toNat : ℤ) := Nat.cast_sub hge1
          have hcb : ((b - S.v2.toNat : ℕ) : ℤ) = (b : ℤ) - (S.v2.toNat : ℤ) := Nat.cast_sub hge2
          ext <;> simp only [hca, hcb, hv1, hv2] <;> push_cast <;> ring
        rw [(hm.2 (a - S.v1.toNat) (b - S.v2.toNat) (by omega) (by omega)).2, hcell]
    have hmv : ∀ d ∈ knightList,
        ((st.1 <<< ((S.v1 - (S.proj d).1).toNat * S.pitch + (S.v2 - (S.proj d).2).toNat)) &&& S.mask).testBit idx =
          B (S.cellAt (t + 1) a b + (-d)) := by
      intro d hd
      rw [Nat.testBit_and, hmask, Bool.and_true]
      set da := (S.v1 - (S.proj d).1).toNat
      set db := (S.v2 - (S.proj d).2).toNat
      have hdm := S.hmoves d hd
      by_cases hlt : a < da ∨ b < db
      · rw [hBneg a b ha hb d hd hlt]
        exact S.shift_zero_of_lt (fun i hi => (hm.1 i hi).1) hb (by omega) hlt
      · have hge1 : da ≤ a := by omega
        have hge2 : db ≤ b := by omega
        have hle : da * S.pitch + db ≤ idx := by
          unfold idx
          have : da * S.pitch ≤ a * S.pitch := Nat.mul_le_mul_right S.pitch hge1
          omega
        have hsub : idx - (da * S.pitch + db) = (a - da) * S.pitch + (b - db) := by
          unfold idx
          have h1 : (a - da) * S.pitch + da * S.pitch = a * S.pitch := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hge1]
          omega
        rw [Nat.testBit_shiftLeft, decide_eq_true hle, Bool.true_and, hsub]
        rw [S.cellAt_sub_eq t a b hd hge1 hge2]
        exact (hm.2 (a - da) (b - db) (by omega) (by omega)).1
    have hcnt : (S.moves.filter (fun k => ((st.1 <<< k) &&& S.mask).testBit idx)).length =
        hitCount B (S.cellAt (t + 1) a b) := by
      unfold CornerSpec.moves hitCount
      rw [List.filter_map, List.length_map]
      simp only [Function.comp_def]
      have heq1 : (knightList.filter (fun d =>
          ((st.1 <<< ((S.v1 - (S.proj d).1).toNat * S.pitch + (S.v2 - (S.proj d).2).toNat)) &&& S.mask).testBit idx)) =
          knightList.filter (fun d => B (S.cellAt (t + 1) a b + (-d))) := by
        apply List.filter_congr
        intro d hd
        exact hmv d hd
      rw [heq1]
      have hmap : knightList.map (fun d => -d) =
          [(-2, -1), (-1, -2), (1, -2), (2, -1), (2, 1), (1, 2), (-1, 2), (-2, 1)] := by decide
      have hperm : (knightList.map (fun d => -d)).Perm knightList := by
        rw [hmap]; decide
      have hf := (hperm.filter (fun d => B (S.cellAt (t + 1) a b + d))).length_eq
      rw [List.filter_map, List.length_map] at hf
      simpa only [Function.comp_def] using hf
    have hany : decide (1 ≤ hitCount B (S.cellAt (t + 1) a b)) =
        knightList.any (fun d => B (S.cellAt (t + 1) a b + d)) := by
      unfold hitCount
      by_cases h : knightList.any (fun d => B (S.cellAt (t + 1) a b + d)) = true
      · rw [h]
        rw [List.any_eq_true] at h
        obtain ⟨d, hd, hbd⟩ := h
        have hmem : d ∈ knightList.filter (fun d => B (S.cellAt (t + 1) a b + d)) :=
          List.mem_filter.mpr ⟨hd, hbd⟩
        have hpos : 0 < (knightList.filter (fun d => B (S.cellAt (t + 1) a b + d))).length :=
          List.length_pos_of_mem hmem
        exact decide_eq_true (by omega)
      · have hf : knightList.any (fun d => B (S.cellAt (t + 1) a b + d)) = false := by
          cases hv : knightList.any (fun d => B (S.cellAt (t + 1) a b + d)) <;> simp_all
        rw [hf]
        have hempty : knightList.filter (fun d => B (S.cellAt (t + 1) a b + d)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro d hd hbd
          have : knightList.any (fun d => B (S.cellAt (t + 1) a b + d)) = true :=
            List.any_eq_true.mpr ⟨d, hd, hbd⟩
          rw [hf] at this; exact Bool.noConfusion this
        rw [hempty]; decide
    unfold stepCorner
    dsimp only
    have hfc := foldl_count_testBit st.1 S.mask idx S.moves 0 0
    dsimp only at hfc
    rw [Nat.zero_testBit, Bool.false_or, Bool.false_and, Bool.false_or, hcnt] at hfc
    constructor
    · rw [testBit_birth_expr, hfc.1, hfc.2, hprev]
      unfold stepB
      set c := hitCount B (S.cellAt (t + 1) a b)
      cases H (S.cellAt (t + 1) a b)
      · by_cases h1 : c = 1
        · rw [h1]; decide
        · by_cases h0 : c = 0
          · rw [h0]; decide
          · have hge1 : 1 ≤ c := by omega
            have hge2 : 2 ≤ c := by omega
            simp [h1, hge1, hge2]
      · simp
    · rw [Nat.testBit_or, hprev, hfc.1, hany]
      rfl

lemma testBit_one_eq_decide (i : ℕ) : (1 : ℕ).testBit i = decide (i = 0) := by
  cases i with
  | zero => decide
  | succ i => simp [Nat.testBit_succ]

def spec56 : CornerSpec where
  A := 112
  B := 168
  pitch := 176
  v1 := 2
  v2 := 3
  proj := fun p => (p.1, p.1 + p.2)
  unproj := fun u => (u.1, u.2 - u.1)
  hBp := by decide
  hv1 := by decide
  hv2 := by decide
  hproj_add := fun p q => by ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
  hproj_inv := fun p => by ext <;> dsimp only <;> ring
  hunproj_inv := fun u => by ext <;> dsimp only <;> ring
  hmoves := by
    intro d hd
    simp only [knightList, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

lemma spec56_matches (t : ℕ) :
    spec56.Matches t (baseBH t).1 (baseBH t).2
      (iterCorner spec56.mask spec56.own spec56.moves t (1, 1)) := by
  induction t with
  | zero =>
    constructor
    · intro i hi
      by_cases hi0 : i = 0
      · subst hi0
        have : spec56.mask.testBit 0 = true := by
          have := mkMask_testBit (A := 112) (B := 168) (pitch := 176) (a := 0) (b := 0)
            (by decide) (by decide)
          simpa [CornerSpec.mask, spec56] using this
        rw [this] at hi; exact Bool.noConfusion hi
      · simp [iterCorner, testBit_one_eq_decide, hi0]
    · intro a b ha hb
      have hcell : spec56.cellAt 0 a b = (-(a : ℤ), (a : ℤ) - (b : ℤ)) := by
        unfold CornerSpec.cellAt spec56; ext <;> dsimp only <;> omega
      rw [hcell]
      simp only [iterCorner, baseBH, evolve, originB]
      have hbit : (1 : ℕ).testBit (a * 176 + b) = decide (a = 0 ∧ b = 0) := by
        rw [testBit_one_eq_decide]
        by_cases h0 : a = 0 ∧ b = 0
        · rw [h0.1, h0.2]; decide
        · have hne : a * 176 + b ≠ 0 := by omega
          simp [h0]
      have hdec : decide ((-(a : ℤ), (a : ℤ) - (b : ℤ)) = (0, 0)) = decide (a = 0 ∧ b = 0) := by
        by_cases h0 : a = 0 ∧ b = 0
        · rw [h0.1, h0.2]; decide
        · simp [h0]; omega
      exact ⟨by simpa [spec56] using hbit.trans hdec.symm,
             by simpa [spec56] using hbit.trans hdec.symm⟩
  | succ t ih =>
    have hiter : iterCorner spec56.mask spec56.own spec56.moves (t + 1) (1, 1) =
        stepCorner spec56.mask spec56.own spec56.moves
          (iterCorner spec56.mask spec56.own spec56.moves t (1, 1)) := by
      have := iterCorner_add spec56.mask spec56.own spec56.moves t 1 (1, 1)
      simpa [iterCorner] using this
    rw [hiter]
    apply spec56.step_sound ih
    · intro a b ha hb d hd hlt
      cases hv : (baseBH t).1 (spec56.cellAt (t + 1) a b + (-d)) with
      | false => rfl
      | true =>
        exfalso
        have hbd := baseB_inD t _ hv
        have h1 : (spec56.cellAt (t + 1) a b + (-d)).1 ≤ 2 * (t : ℤ) :=
          le_trans (le_abs_self _) hbd.1
        have h2 : (spec56.cellAt (t + 1) a b + (-d)).1 + (spec56.cellAt (t + 1) a b + (-d)).2 ≤
            3 * (t : ℤ) := le_trans (add_le_add (le_abs_self _) (le_abs_self _)) hbd.2.2
        have hdm := spec56.hmoves d hd
        unfold CornerSpec.cellAt spec56 at h1 h2
        dsimp only [spec56] at hlt hdm
        simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg] at h1 h2
        push_cast at h1 h2
        omega
    · intro a b ha hb hlt
      cases hv : (baseBH t).2 (spec56.cellAt (t + 1) a b) with
      | false => rfl
      | true =>
        exfalso
        have hbd := baseH_inD t _ hv
        have h1 : (spec56.cellAt (t + 1) a b).1 ≤ 2 * (t : ℤ) :=
          le_trans (le_abs_self _) hbd.1
        have h2 : (spec56.cellAt (t + 1) a b).1 + (spec56.cellAt (t + 1) a b).2 ≤ 3 * (t : ℤ) :=
          le_trans (add_le_add (le_abs_self _) (le_abs_self _)) hbd.2.2
        unfold CornerSpec.cellAt spec56 at h1 h2
        dsimp only [spec56] at h1 h2 hlt
        push_cast at h1 h2
        omega

def wall56State : ℕ × ℕ :=
  iterCorner spec56.mask spec56.own spec56.moves 128 (1, 1)

lemma reset56_cycle :
    iterCorner spec56.mask spec56.own spec56.moves (57 + 128) (1, 1) =
      iterCorner spec56.mask spec56.own spec56.moves 57 (1, 1) := by
  decide +kernel

lemma reset56_B_128 : wall56State.1 = 1 := by
  decide +kernel

lemma old_corner_eq {k : ℕ} (hk : 7 ≤ k) (a b : ℕ) (ha : a ≤ 112) (hb : b ≤ 168) :
    (baseBH (2 ^ k)).2 (2 * (2 : ℤ) ^ k - (a : ℤ), (2 : ℤ) ^ k + (a : ℤ) - (b : ℤ)) =
      wall56State.2.testBit (a * 176 + b) := by
  have hT : 128 ≤ 2 ^ k := by
    have : 2 ^ 7 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    simpa using this
  have hmod : 128 ∣ 2 ^ k := by
    obtain ⟨r, rfl⟩ : ∃ r, k = r + 7 := ⟨k - 7, by omega⟩
    rw [pow_add]
    exact dvd_mul_left (2 ^ 7) (2 ^ r)
  have hper := iterCorner_periodic (mask := spec56.mask) (own := spec56.own)
    (moves := spec56.moves) (st := (1, 1)) (r := 57) (per := 128) (by decide) reset56_cycle (2 ^ k) (by omega)
  have hrem : 57 + (2 ^ k - 57) % 128 = 128 := by
    obtain ⟨q, hq⟩ := hmod
    have hqpos : 1 ≤ q := by omega
    have hsub : 2 ^ k - 57 = (q - 1) * 128 + 71 := by omega
    rw [hsub, Nat.mul_add_mod_self_right]
  rw [hrem] at hper
  have hm := (spec56_matches (2 ^ k)).2 a b ha hb
  rw [hper] at hm
  have hcell : spec56.cellAt (2 ^ k) a b =
      (2 * (2 : ℤ) ^ k - (a : ℤ), (2 : ℤ) ^ k + (a : ℤ) - (b : ℤ)) := by
    unfold CornerSpec.cellAt spec56
    apply Prod.ext <;> dsimp only <;> push_cast <;> ring
  rw [hcell] at hm
  exact hm.2.symm

end BentCorner

namespace KFinite

open BentCore BentCorner

def boxOff : ℤ := 514
def boxMax : ℕ := 1028
def boxPitch : ℕ := 1032

def boxMask : ℕ := mkMask boxMax boxMax boxPitch

def shiftMask (b : ℕ) (isL : Bool) (k : ℕ) : ℕ :=
  (if isL then b <<< k else b >>> k) &&& boxMask

def boxShifts : List (Bool × ℕ) :=
  [(true, 2 * boxPitch + 1), (true, 2 * boxPitch - 1),
   (true, boxPitch + 2), (true, boxPitch - 2),
   (false, boxPitch - 2), (false, boxPitch + 2),
   (false, 2 * boxPitch - 1), (false, 2 * boxPitch + 1)]

def boxOffsets : List Cell :=
  [(-1, -2), (1, -2), (-2, -1), (2, -1), (-2, 1), (2, 1), (-1, 2), (1, 2)]

def boxPairs : List ((Bool × ℕ) × Cell) :=
  [((true, 2 * boxPitch + 1), (-1, -2)),
   ((true, 2 * boxPitch - 1), (1, -2)),
   ((true, boxPitch + 2), (-2, -1)),
   ((true, boxPitch - 2), (2, -1)),
   ((false, boxPitch - 2), (-2, 1)),
   ((false, boxPitch + 2), (2, 1)),
   ((false, 2 * boxPitch - 1), (-1, 2)),
   ((false, 2 * boxPitch + 1), (1, 2))]

def stepBox (st : ℕ × ℕ) : ℕ × ℕ :=
  let (b, h) := st
  let (one, many) := boxShifts.foldl (fun (acc : ℕ × ℕ) s =>
    let c := shiftMask b s.1 s.2
    (acc.1 ||| c, acc.2 ||| (acc.1 &&& c))) (0, 0)
  (one ^^^ (one &&& (h ||| many)), h ||| one)

def iterBox : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, st => st
  | n + 1, st => iterBox n (stepBox st)

lemma iterBox_add (m n : ℕ) (st : ℕ × ℕ) :
    iterBox (m + n) st = iterBox n (iterBox m st) := by
  induction m generalizing st with
  | zero => simp [iterBox]
  | succ m ih =>
    rw [Nat.succ_add]
    exact ih (stepBox st)

def boxIdx (p : Cell) : ℕ :=
  (p.2 + boxOff).toNat * boxPitch + (p.1 + boxOff).toNat

def originBoxBit : ℕ := 1 <<< (514 * boxPitch + 514)

def baseBox0 : ℕ × ℕ := (originBoxBit, originBoxBit)

lemma boxMask_testBit {ix iy : ℕ} (hix : ix < boxPitch) :
    boxMask.testBit (iy * boxPitch + ix) = decide (iy ≤ boxMax ∧ ix ≤ boxMax) :=
  mkMask_testBit (by decide) hix

lemma boxMask_testBit_of_bounds {x y : ℤ}
    (hx1 : -514 ≤ x) (hx2 : x ≤ 514) (hy1 : -514 ≤ y) (hy2 : y ≤ 514) :
    boxMask.testBit (boxIdx (x, y)) = true := by
  unfold boxIdx boxOff
  rw [boxMask_testBit (by unfold boxPitch; omega)]
  exact decide_eq_true ⟨by unfold boxMax; omega, by unfold boxMax; omega⟩

lemma foldl_box_count_testBit (b idx : ℕ) (ms : List (Bool × ℕ)) (o m : ℕ) :
    let res := ms.foldl (fun (acc : ℕ × ℕ) s =>
      let c := shiftMask b s.1 s.2
      (acc.1 ||| c, acc.2 ||| (acc.1 &&& c))) (o, m)
    let cnt := (ms.filter (fun s => (shiftMask b s.1 s.2).testBit idx)).length
    res.1.testBit idx = (o.testBit idx || decide (1 ≤ cnt)) ∧
    res.2.testBit idx = (m.testBit idx || (o.testBit idx && decide (1 ≤ cnt)) || decide (2 ≤ cnt)) :=
  foldl_bit_count (fun s => shiftMask b s.1 s.2) idx ms o m

lemma foldl_box_clean (b idx : ℕ) (hmask : boxMask.testBit idx = false)
    (ms : List (Bool × ℕ)) (o m : ℕ) (ho : o.testBit idx = false) (hm : m.testBit idx = false) :
    let res := ms.foldl (fun (acc : ℕ × ℕ) s =>
      let c := shiftMask b s.1 s.2
      (acc.1 ||| c, acc.2 ||| (acc.1 &&& c))) (o, m)
    res.1.testBit idx = false ∧ res.2.testBit idx = false := by
  induction ms generalizing o m with
  | nil => exact ⟨ho, hm⟩
  | cons s rest ih =>
    simp only [List.foldl_cons]
    apply ih
    · unfold shiftMask; simp [Nat.testBit_or, Nat.testBit_and, ho, hmask]
    · unfold shiftMask; simp [Nat.testBit_or, Nat.testBit_and, hm, ho, hmask]

def BoxMatches (B H : Cell → Bool) (st : ℕ × ℕ) : Prop :=
  (∀ i, boxMask.testBit i = false → st.1.testBit i = false ∧ st.2.testBit i = false) ∧
  (∀ x y : ℤ, -514 ≤ x → x ≤ 514 → -514 ≤ y → y ≤ 514 →
    st.1.testBit (boxIdx (x, y)) = B (x, y)) ∧
  (∀ p : Cell, inD 256 p → st.2.testBit (boxIdx p) = H p)

lemma boxIdx_decode {i : ℕ} (hi : boxMask.testBit i = true) :
    let iy := i / boxPitch
    let ix := i % boxPitch
    iy ≤ boxMax ∧ ix ≤ boxMax ∧ i = iy * boxPitch + ix := by
  have hdiv : i = (i / boxPitch) * boxPitch + i % boxPitch := by
    have := Nat.div_add_mod i boxPitch
    rw [Nat.mul_comm] at this
    omega
  have hmod : i % boxPitch < boxPitch := Nat.mod_lt i (by decide)
  have hmb := boxMask_testBit hmod (iy := i / boxPitch)
  rw [← hdiv, hi] at hmb
  have hcond := of_decide_eq_true hmb.symm
  exact ⟨hcond.1, hcond.2, hdiv⟩

lemma testBit_shiftLeft_eq {b k idx : ℕ} (hle : k ≤ idx) :
    (b <<< k).testBit idx = b.testBit (idx - k) := by
  rw [Nat.testBit_shiftLeft, decide_eq_true hle, Bool.true_and]

lemma shiftMask_eq_B {b : ℕ} {B : Cell → Bool}
    (hb : ∀ x y : ℤ, -514 ≤ x → x ≤ 514 → -514 ≤ y → y ≤ 514 →
      b.testBit (boxIdx (x, y)) = B (x, y))
    {x y : ℤ} (hx1 : -512 ≤ x) (hx2 : x ≤ 512) (hy1 : -512 ≤ y) (hy2 : y ≤ 512)
    {s : Bool × ℕ} {d : Cell} (hpair : (s, d) ∈ boxPairs) :
    (shiftMask b s.1 s.2).testBit (boxIdx (x, y)) = B ((x, y) + d) := by
  have hmask := boxMask_testBit_of_bounds (x := x) (y := y) (by omega) (by omega) (by omega) (by omega)
  unfold shiftMask
  rw [Nat.testBit_and, hmask, Bool.and_true]
  simp only [boxPairs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hpair
  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    simp only [↓reduceIte, Bool.false_eq_true, Prod.mk_add_mk]
    first
    | (rw [testBit_shiftLeft_eq (by unfold boxIdx boxOff boxPitch; dsimp only; omega)]
       rw [← hb _ _ (by omega) (by omega) (by omega) (by omega)]
       apply congrArg b.testBit; unfold boxIdx boxOff boxPitch; dsimp only; omega)
    | (rw [Nat.testBit_shiftRight]
       rw [← hb _ _ (by omega) (by omega) (by omega) (by omega)]
       apply congrArg b.testBit; unfold boxIdx boxOff boxPitch; dsimp only; omega)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1100000 in
lemma shiftMask_zero_rim {b : ℕ} {B : Cell → Bool} {t : ℕ} (ht : t < 256)
    (hclean : ∀ i, boxMask.testBit i = false → b.testBit i = false)
    (hb : ∀ x y : ℤ, -514 ≤ x → x ≤ 514 → -514 ≤ y → y ≤ 514 →
      b.testBit (boxIdx (x, y)) = B (x, y))
    (hD : ∀ p, B p = true → inD t p)
    {x y : ℤ} (hx1 : -514 ≤ x) (hx2 : x ≤ 514) (hy1 : -514 ≤ y) (hy2 : y ≤ 514)
    (hrim : x < -512 ∨ 512 < x ∨ y < -512 ∨ 512 < y)
    {s : Bool × ℕ} (hs : s ∈ boxShifts) :
    (shiftMask b s.1 s.2).testBit (boxIdx (x, y)) = false := by
  have hsupp : ∀ j, b.testBit j = true →
      ∃ ix iy : ℕ, 4 ≤ ix ∧ ix ≤ 1024 ∧ 4 ≤ iy ∧ iy ≤ 1024 ∧ j = iy * boxPitch + ix := by
    intro j hj
    have hmask : boxMask.testBit j = true := by
      cases hv : boxMask.testBit j with
      | true => rfl
      | false => rw [hclean j hv] at hj; exact Bool.noConfusion hj
    obtain ⟨hiy, hix, hjeq⟩ := boxIdx_decode hmask
    unfold boxMax at hiy hix
    unfold boxPitch at hiy hix hjeq
    set ix := j % 1032
    set iy := j / 1032
    have hbj : b.testBit (boxIdx ((ix : ℤ) - 514, (iy : ℤ) - 514)) = true := by
      have heq : boxIdx ((ix : ℤ) - 514, (iy : ℤ) - 514) = j := by
        unfold boxIdx boxOff boxPitch; dsimp only; omega
      rwa [heq]
    rw [hb _ _ (by omega) (by omega) (by omega) (by omega)] at hbj
    have hd := hD _ hbj
    obtain ⟨hd1, hd2, _⟩ := hd
    dsimp only at hd1 hd2
    rw [abs_le] at hd1 hd2
    refine ⟨ix, iy, ?_, ?_, ?_, ?_, ?_⟩
    · omega
    · omega
    · omega
    · omega
    · unfold boxPitch; exact hjeq
  cases hv : (shiftMask b s.1 s.2).testBit (boxIdx (x, y)) with
  | false => rfl
  | true =>
    exfalso
    unfold shiftMask at hv
    rw [Nat.testBit_and, Bool.and_eq_true] at hv
    have hb1 := hv.1
    simp only [boxShifts, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [↓reduceIte, Bool.false_eq_true] at hb1
      first
      | (rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hb1
         obtain ⟨ix, iy, h1, h2, h3, h4, hjeq⟩ := hsupp _ hb1.2
         unfold boxIdx boxOff boxPitch at hb1 hjeq
         dsimp only at hb1 hjeq
         omega)
      | (rw [Nat.testBit_shiftRight] at hb1
         obtain ⟨ix, iy, h1, h2, h3, h4, hjeq⟩ := hsupp _ hb1
         unfold boxIdx boxOff boxPitch at hjeq
         dsimp only at hjeq
         omega)

lemma stepBox_sound {t : ℕ} (ht : t < 256) {B H : Cell → Bool} {st : ℕ × ℕ}
    (hD : ∀ p, B p = true → inD t p)
    (hm : BoxMatches B H st) :
    BoxMatches (stepB B H) (stepH B H) (stepBox st) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    unfold stepBox
    dsimp only
    have hfc := foldl_box_clean st.1 i hi boxShifts 0 0 (Nat.zero_testBit i) (Nat.zero_testBit i)
    dsimp only at hfc
    have hh0 : st.2.testBit i = false := (hm.1 i hi).2
    constructor
    · rw [testBit_birth_expr, hfc.1]; rfl
    · rw [Nat.testBit_or, hh0, hfc.1]; rfl
  · intro x y hx1 hx2 hy1 hy2
    set idx := boxIdx (x, y)
    unfold stepBox
    dsimp only
    have hfc := foldl_box_count_testBit st.1 idx boxShifts 0 0
    dsimp only at hfc
    rw [Nat.zero_testBit, Bool.false_or, Bool.false_and, Bool.false_or] at hfc
    by_cases hrim : x < -512 ∨ 512 < x ∨ y < -512 ∨ 512 < y
    · have hempty : boxShifts.filter (fun s => (shiftMask st.1 s.1 s.2).testBit idx) = [] := by
        rw [List.filter_eq_nil_iff]
        intro s hs hst
        have hz := shiftMask_zero_rim ht (fun i hi => (hm.1 i hi).1) hm.2.1 hD hx1 hx2 hy1 hy2 hrim hs
        rw [hz] at hst; exact Bool.noConfusion hst
      rw [hempty, List.length_nil] at hfc
      rw [testBit_birth_expr, hfc.1]
      have hB0 : stepB B H (x, y) = false := by
        cases hstep : stepB B H (x, y) with
        | false => rfl
        | true =>
          exfalso
          simp only [stepB, Bool.and_eq_true, decide_eq_true_eq] at hstep
          have hpos : 0 < (knightList.filter (fun d => B ((x, y) + d))).length := by
            unfold hitCount at hstep; omega
          obtain ⟨d, hd⟩ := List.exists_mem_of_length_pos hpos
          rw [List.mem_filter] at hd
          have hq := inD_step (hD _ hd.2) (knightList_neg hd.1)
          have heq : (x, y) + d + (-d) = (x, y) := by abel
          rw [heq] at hq
          obtain ⟨hq1, hq2, _⟩ := hq
          dsimp only at hq1 hq2
          rw [abs_le] at hq1 hq2
          omega
      rw [hB0]; rfl
    · have hinx : -512 ≤ x ∧ x ≤ 512 := by omega
      have hiny : -512 ≤ y ∧ y ≤ 512 := by omega
      have hcnt : (boxShifts.filter (fun s => (shiftMask st.1 s.1 s.2).testBit idx)).length =
          hitCount B (x, y) := by
        have hmap1 : boxPairs.map Prod.fst = boxShifts := rfl
        have hmap2 : boxPairs.map Prod.snd = boxOffsets := rfl
        have heq1 : (boxShifts.filter (fun s => (shiftMask st.1 s.1 s.2).testBit idx)).length =
            (boxPairs.filter (fun pr => (shiftMask st.1 pr.1.1 pr.1.2).testBit idx)).length := by
          rw [← hmap1, List.filter_map, List.length_map]; rfl
        have heq2 : (boxPairs.filter (fun pr => (shiftMask st.1 pr.1.1 pr.1.2).testBit idx)) =
            boxPairs.filter (fun pr => B ((x, y) + pr.2)) := by
          apply List.filter_congr
          intro pr hpr
          exact shiftMask_eq_B hm.2.1 hinx.1 hinx.2 hiny.1 hiny.2 hpr
        have heq3 : (boxPairs.filter (fun pr => B ((x, y) + pr.2))).length =
            (boxOffsets.filter (fun d => B ((x, y) + d))).length := by
          rw [← hmap2, List.filter_map, List.length_map]; rfl
        have hperm : boxOffsets.Perm knightList := by decide
        rw [heq1, heq2, heq3, (hperm.filter _).length_eq]
        rfl
      rw [hcnt] at hfc
      by_cases h56 : inD 256 (x, y)
      · rw [testBit_birth_expr, hfc.1, hfc.2, hm.2.2 (x, y) h56]
        unfold stepB
        set c := hitCount B (x, y)
        cases H (x, y)
        · by_cases h1 : c = 1
          · rw [h1]; decide
          · by_cases h0 : c = 0
            · rw [h0]; decide
            · have hge1 : 1 ≤ c := by omega
              have hge2 : 2 ≤ c := by omega
              simp [h1, hge1, hge2]
        · simp
      · have hc0 : hitCount B (x, y) = 0 := by
          by_contra hne
          have hpos : 0 < (knightList.filter (fun d => B ((x, y) + d))).length := by
            unfold hitCount at hne; omega
          obtain ⟨d, hd⟩ := List.exists_mem_of_length_pos hpos
          rw [List.mem_filter] at hd
          have hq := inD_step (hD _ hd.2) (knightList_neg hd.1)
          have heq : (x, y) + d + (-d) = (x, y) := by abel
          rw [heq] at hq
          apply h56
          obtain ⟨a, b, c⟩ := hq
          refine ⟨by omega, by omega, by omega⟩
        rw [hc0] at hfc
        rw [testBit_birth_expr, hfc.1]
        unfold stepB; rw [hc0]; simp
  · intro p hp56
    rcases p with ⟨x, y⟩
    have ⟨hx56, hy56, _⟩ := hp56
    dsimp only at hx56 hy56
    rw [abs_le] at hx56 hy56
    set idx := boxIdx (x, y)
    have hinx : -512 ≤ x ∧ x ≤ 512 := by omega
    have hiny : -512 ≤ y ∧ y ≤ 512 := by omega
    unfold stepBox
    dsimp only
    have hfc := foldl_box_count_testBit st.1 idx boxShifts 0 0
    dsimp only at hfc
    rw [Nat.zero_testBit, Bool.false_or, Bool.false_and, Bool.false_or] at hfc
    have hcnt : (boxShifts.filter (fun s => (shiftMask st.1 s.1 s.2).testBit idx)).length =
        hitCount B (x, y) := by
      have hmap1 : boxPairs.map Prod.fst = boxShifts := rfl
      have hmap2 : boxPairs.map Prod.snd = boxOffsets := rfl
      have heq1 : (boxShifts.filter (fun s => (shiftMask st.1 s.1 s.2).testBit idx)).length =
          (boxPairs.filter (fun pr => (shiftMask st.1 pr.1.1 pr.1.2).testBit idx)).length := by
        rw [← hmap1, List.filter_map, List.length_map]; rfl
      have heq2 : (boxPairs.filter (fun pr => (shiftMask st.1 pr.1.1 pr.1.2).testBit idx)) =
          boxPairs.filter (fun pr => B ((x, y) + pr.2)) := by
        apply List.filter_congr
        intro pr hpr
        exact shiftMask_eq_B hm.2.1 hinx.1 hinx.2 hiny.1 hiny.2 hpr
      have heq3 : (boxPairs.filter (fun pr => B ((x, y) + pr.2))).length =
          (boxOffsets.filter (fun d => B ((x, y) + d))).length := by
        rw [← hmap2, List.filter_map, List.length_map]; rfl
      have hperm : boxOffsets.Perm knightList := by decide
      rw [heq1, heq2, heq3, (hperm.filter _).length_eq]
      rfl
    have hany : decide (1 ≤ hitCount B (x, y)) = knightList.any (fun d => B ((x, y) + d)) := by
      unfold hitCount
      by_cases h : knightList.any (fun d => B ((x, y) + d)) = true
      · rw [h]
        rw [List.any_eq_true] at h
        obtain ⟨d, hd, hbd⟩ := h
        have hpos : 0 < (knightList.filter (fun d => B ((x, y) + d))).length :=
          List.length_pos_of_mem (List.mem_filter.mpr ⟨hd, hbd⟩)
        exact decide_eq_true (by omega)
      · have hf : knightList.any (fun d => B ((x, y) + d)) = false := by
          cases hv : knightList.any (fun d => B ((x, y) + d)) <;> simp_all
        rw [hf]
        have hempty : knightList.filter (fun d => B ((x, y) + d)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro d hd hbd
          have : knightList.any (fun d => B ((x, y) + d)) = true := List.any_eq_true.mpr ⟨d, hd, hbd⟩
          rw [hf] at this; exact Bool.noConfusion this
        rw [hempty]; decide
    rw [Nat.testBit_or, hm.2.2 (x, y) hp56, hfc.1, hcnt, hany]
    rfl

lemma originBoxBit_testBit (i : ℕ) :
    originBoxBit.testBit i = decide (i = 514 * boxPitch + 514) := by
  unfold originBoxBit
  rw [Nat.testBit_shiftLeft, testBit_one_eq_decide]
  generalize 514 * boxPitch + 514 = j
  by_cases h : i = j
  · subst h; simp
  · by_cases hle : j ≤ i
    · have hne : i - (j) ≠ 0 := by omega
      simp [hle, h, hne]
    · simp [hle, h]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1100000 in
lemma baseBox_matches : ∀ t ≤ 256, BoxMatches (baseBH t).1 (baseBH t).2 (iterBox t baseBox0) := by
  intro t ht
  induction t with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      have hne : i ≠ 514 * boxPitch + 514 := by
        rintro rfl
        have : boxMask.testBit (514 * boxPitch + 514) = true := by
          have := boxMask_testBit_of_bounds (x := 0) (y := 0) (by decide) (by decide) (by decide) (by decide)
          simpa [boxIdx, boxOff] using this
        rw [this] at hi; exact Bool.noConfusion hi
      simp [iterBox, baseBox0, originBoxBit_testBit, hne]
    · intro x y hx1 hx2 hy1 hy2
      simp only [iterBox, baseBox0, baseBH, evolve, originB, originBoxBit_testBit]
      unfold boxIdx boxOff boxPitch
      by_cases h0 : (x, y) = (0, 0)
      · rcases Prod.mk.inj h0 with ⟨rfl, rfl⟩; decide
      · have hne : (y + 514).toNat * 1032 + (x + 514).toNat ≠ 514 * 1032 + 514 := by
          intro heq
          have : x = 0 ∧ y = 0 := by omega
          exact h0 (Prod.ext this.1 this.2)
        simp [h0, hne]
    · intro p hp
      simp only [iterBox, baseBox0, baseBH, evolve, originB, originBoxBit_testBit]
      rcases p with ⟨x, y⟩
      obtain ⟨h1, h2, _⟩ := hp
      dsimp only at h1 h2
      rw [abs_le] at h1 h2
      unfold boxIdx boxOff boxPitch
      by_cases h0 : (x, y) = (0, 0)
      · rcases Prod.mk.inj h0 with ⟨rfl, rfl⟩; decide
      · have hne : (y + 514).toNat * 1032 + (x + 514).toNat ≠ 514 * 1032 + 514 := by
          intro heq
          have : x = 0 ∧ y = 0 := by omega
          exact h0 (Prod.ext this.1 this.2)
        simp [h0, hne]
  | succ t ih =>
    have hiter : iterBox (t + 1) baseBox0 = stepBox (iterBox t baseBox0) := by
      have := iterBox_add t 1 baseBox0
      simpa [iterBox] using this
    rw [hiter]
    exact stepBox_sound (by omega) (baseB_inD t) (ih (by omega))

end KFinite

namespace KProject
open BentCore
def obs (t : ℕ) (p : Cell) := ((baseBH t).1 p,(baseBH t).2 p)
end KProject

/-! Small dyadic scales, verified by full-board bit masks.  Each row of
the axis triangle is one interval.  Compare the two boards after shifting
one by 2m places inside each row. -/
namespace AxisFinite
open BentCore BentCorner KFinite KProject

def lo (m j : ℕ) := (13*m-2*j+3)/4

def row (m j : ℕ) :=
  ((1 <<< (4*m-2*j+1-lo m j) : ℕ)-1) <<< boxIdx ((lo m j:ℤ),(j:ℤ))

def rows (m : ℕ) : List ℕ → ℕ
  | [] => 0
  | j::js => row m j ||| rows m js

def band (m : ℕ) := rows m (List.range (m/2+1))

def same (m z : ℕ) (a b : ℕ × ℕ) : Bool :=
  ((a.1 &&& z) == ((b.1 <<< (2*m)) &&& z)) &&
  ((a.2 &&& z) == ((b.2 <<< (2*m)) &&& z))

def sweep (m z : ℕ) : ℕ → ℕ × ℕ → ℕ × ℕ → Bool
  | 0,a,b => same m z a b
  | n+1,a,b => same m z a b && sweep m z n (stepBox a) (stepBox b)

def check (m : ℕ) := sweep m (band m) m (iterBox m baseBox0) baseBox0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
lemma first : ([2,4,8,16,32,64] : List ℕ).all check = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
lemma last : check 128 = true := by
  decide +kernel

lemma row_mem {m i j : ℕ} (h : (row m j).testBit i = true) (ks : List ℕ) (hj : j ∈ ks) :
    (rows m ks).testBit i = true := by
  induction ks with
  | nil => simp at hj
  | cons k ks ih =>
    simp only [rows,Nat.testBit_or,Bool.or_eq_true]
    rcases List.mem_cons.mp hj with rfl|u
    · exact Or.inl h
    · exact Or.inr (ih u)

lemma band_mem {m : ℕ} {x y : ℤ} (hy : 0 ≤ y)
    (hu : x+2*y ≤ 4*(m:ℤ)) (hl : 13*(m:ℤ) ≤ 4*x+2*y) :
    (band m).testBit (boxIdx (x,y)) = true := by
  apply row_mem (j:=y.toNat) _ _ (List.mem_range.mpr (by omega))
  unfold row
  rw [Nat.testBit_shiftLeft,testBit_pow2_sub_one]
  have hlow : (lo m y.toNat:ℤ) ≤ x := by unfold lo; omega
  unfold boxIdx boxOff boxPitch
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  omega

lemma swept (m z n : ℕ) (a b : ℕ × ℕ) (h : sweep m z n a b = true) {s : ℕ} (hs : s ≤ n) :
    same m z (iterBox s a) (iterBox s b) = true := by
  induction n generalizing s a b with
  | zero =>
    obtain rfl : s=0 := by omega
    exact h
  | succ n ih =>
    simp only [sweep,Bool.and_eq_true] at h
    cases s with
    | zero => exact h.1
    | succ s => exact ih _ _ h.2 (by omega : s ≤ n)

lemma coord {z a b m : ℕ} {x y : ℤ} (hx : 2*(m:ℤ) ≤ x) (hz : z.testBit (boxIdx (x,y)) = true)
    (he : (a &&& z) = ((b <<< (2*m)) &&& z)) :
    a.testBit (boxIdx (x,y)) = b.testBit (boxIdx (x-2*(m:ℤ),y)) := by
  have h := congrArg (fun w : ℕ => w.testBit (boxIdx (x,y))) he
  have h1 : 2*m ≤ boxIdx (x,y) := by unfold boxIdx boxOff boxPitch; omega
  have h2 : boxIdx (x,y) - 2*m = boxIdx (x-2*(m:ℤ),y) := by unfold boxIdx boxOff boxPitch; omega
  simpa only [Nat.testBit_and,hz,Bool.and_true,Nat.testBit_shiftLeft,h1,decide_true,
    Bool.true_and,h2] using h

lemma small {m s : ℕ} (hm : m ∈ ([2,4,8,16,32,64,128] : List ℕ)) (hs : s ≤ m)
    {x y : ℤ} (hy : 0 ≤ y) (hu : x+2*y ≤ 4*(m:ℤ)) (hl : 13*(m:ℤ) ≤ 4*x+2*y) :
    obs (m+s) (x,y) = obs s (x-2*(m:ℤ),y) := by
  have hc : check m = true := by
    by_cases he : m=128
    · rw [he]; exact last
    apply List.all_eq_true.mp first
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm ⊢
    omega
  have hd : m ≤ 128 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    omega
  have h := swept m (band m) m (iterBox m baseBox0) baseBox0 hc hs
  rw [←iterBox_add] at h
  simp only [same,Bool.and_eq_true,beq_iff_eq] at h
  have v := band_mem hy hu hl
  have hx : 2*(m:ℤ) ≤ x := by omega
  have eb := coord hx v h.1
  have eh := coord hx v h.2
  have a := baseBox_matches (m+s) (by omega)
  have b := baseBox_matches s (by omega)
  rw [a.2.1 _ _ (by omega) (by omega) (by omega) (by omega),
      b.2.1 _ _ (by omega) (by omega) (by omega) (by omega)] at eb
  rw [a.2.2 _ (by simp only [inD,abs_eq_max_neg]; omega),
      b.2.2 _ (by simp only [inD,abs_eq_max_neg]; omega)] at eh
  exact Prod.ext eb eh

end AxisFinite

namespace KFinite

open BentCore BentCorner

def squarePts (t : ℕ) (d : Cell) : Cell := ((t:ℤ)*d.1, (t:ℤ)*d.2)

def finishes (t : ℕ) : List Cell → ℕ
  | [] => 0
  | d::ds => (1 <<< boxIdx (squarePts t d)) ||| finishes t ds

def test (t : ℕ) : Bool := (iterBox t baseBox0).1 == finishes t knightList

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma small_check : ([2,4,8,16,32,64,128] : List ℕ).all test = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma last_check : test 256 = true := by
  decide +kernel

lemma bits (t : ℕ) (ds : List Cell) (i : ℕ) :
    (finishes t ds).testBit i = true ↔ ∃ d ∈ ds, i = boxIdx (squarePts t d) := by
  induction ds with
  | nil => simp [finishes]
  | cons d ds ih =>
    have fresh : (1 <<< boxIdx (squarePts t d) : ℕ).testBit i =
        decide (i = boxIdx (squarePts t d)) := by
      rw [Nat.testBit_shiftLeft, testBit_one_eq_decide]
      generalize boxIdx (squarePts t d) = j
      by_cases h : i = j
      · subst h; simp
      · by_cases hle : j ≤ i
        · have hne : i-j ≠ 0 := by omega
          simp [h,hle,hne]
        · simp [h,hle]
    simp [finishes,Nat.testBit_or,fresh,ih]

lemma idx_unique {t : ℕ} (ht : t ≤ 256) {p q : Cell} (hp : inD t p) (hq : inD t q)
    (he : boxIdx p = boxIdx q) : p = q := by
  have h1 := abs_le.mp hp.1
  have h2 := abs_le.mp hp.2.1
  have h3 := abs_le.mp hq.1
  have h4 := abs_le.mp hq.2.1
  unfold boxIdx boxOff boxPitch at he
  apply Prod.ext <;> omega

lemma dir_in {t : ℕ} {d : Cell} (hd : d ∈ knightList) : inD t (squarePts t d) := by
  simp only [knightList,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [inD,squarePts,mul_one,mul_neg,mul_two,abs_eq_max_neg] <;> omega

lemma calibration {t : ℕ} (ht : t ∈ ([2,4,8,16,32,64,128,256] : List ℕ)) (p : Cell) :
    (baseBH t).1 p = true ↔ ∃ d ∈ knightList, p = squarePts t d := by
  have hh : test t = true := by
    by_cases hv : t = 256
    · exact hv.symm ▸ last_check
    · apply List.all_eq_true.mp small_check
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ht ⊢
      tauto
  have hm : t ≤ 256 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    omega
  have he := beq_iff_eq.mp (show (iterBox t baseBox0).1 == finishes t knightList from hh)
  have get (hp : inD t p) :
      (baseBH t).1 p = true ↔ ∃ d ∈ knightList, p = squarePts t d := by
    have hx := abs_le.mp hp.1
    have hy := abs_le.mp hp.2.1
    have hc := (baseBox_matches t hm).2.1 p.1 p.2 (by omega) (by omega) (by omega) (by omega)
    rw [he] at hc
    rw [← hc,bits]
    exact ⟨fun ⟨d,hd,h⟩ => ⟨d,hd,idx_unique hm hp (dir_in hd) h⟩,
      fun ⟨d,hd,h⟩ => ⟨d,hd,congrArg boxIdx h⟩⟩
  constructor
  · intro hb; exact (get (baseB_inD t p hb)).mp hb
  · rintro ⟨d,hd,h⟩
    have hp : inD t p := h.symm ▸ dir_in hd
    exact (get hp).mpr ⟨d,hd,h⟩

end KFinite

namespace BentBox

open BentCore BentCorner

def boxOff : ℤ := 116
def boxMax : ℕ := 232
def boxPitch : ℕ := 236

def boxMask : ℕ := mkMask boxMax boxMax boxPitch

def shiftMask (b : ℕ) (isL : Bool) (k : ℕ) : ℕ :=
  (if isL then b <<< k else b >>> k) &&& boxMask

def boxShifts : List (Bool × ℕ) :=
  [(true, 2 * boxPitch + 1), (true, 2 * boxPitch - 1),
   (true, boxPitch + 2), (true, boxPitch - 2),
   (false, boxPitch - 2), (false, boxPitch + 2),
   (false, 2 * boxPitch - 1), (false, 2 * boxPitch + 1)]

def boxOffsets : List Cell :=
  [(-1, -2), (1, -2), (-2, -1), (2, -1), (-2, 1), (2, 1), (-1, 2), (1, 2)]

def boxPairs : List ((Bool × ℕ) × Cell) :=
  [((true, 2 * boxPitch + 1), (-1, -2)),
   ((true, 2 * boxPitch - 1), (1, -2)),
   ((true, boxPitch + 2), (-2, -1)),
   ((true, boxPitch - 2), (2, -1)),
   ((false, boxPitch - 2), (-2, 1)),
   ((false, boxPitch + 2), (2, 1)),
   ((false, 2 * boxPitch - 1), (-1, 2)),
   ((false, 2 * boxPitch + 1), (1, 2))]

def stepBox (st : ℕ × ℕ) : ℕ × ℕ :=
  let (b, h) := st
  let (one, many) := boxShifts.foldl (fun (acc : ℕ × ℕ) s =>
    let c := shiftMask b s.1 s.2
    (acc.1 ||| c, acc.2 ||| (acc.1 &&& c))) (0, 0)
  (one ^^^ (one &&& (h ||| many)), h ||| one)

def iterBox : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, st => st
  | n + 1, st => iterBox n (stepBox st)

def traceBox : ℕ → ℕ × ℕ → List (ℕ × ℕ)
  | 0, st => [st]
  | n + 1, st => st :: traceBox n (stepBox st)

lemma traceBox_getD (n : ℕ) (st : ℕ × ℕ) (t : ℕ) (ht : t ≤ n) :
    (traceBox n st).getD t (0, 0) = iterBox t st := by
  induction t generalizing n st with
  | zero => cases n <;> rfl
  | succ t ih =>
    cases n with
    | zero => omega
    | succ n => exact ih n (stepBox st) (by omega)

lemma iterBox_add (m n : ℕ) (st : ℕ × ℕ) :
    iterBox (m + n) st = iterBox n (iterBox m st) := by
  induction m generalizing st with
  | zero => simp [iterBox]
  | succ m ih =>
    rw [Nat.succ_add]
    exact ih (stepBox st)

def traceCorner (mask own : ℕ) (moves : List ℕ) : ℕ → ℕ × ℕ → List (ℕ × ℕ)
  | 0, st => [st]
  | n + 1, st => st :: traceCorner mask own moves n (stepCorner mask own moves st)

lemma traceCorner_getD (mask own : ℕ) (moves : List ℕ) (n : ℕ) (st : ℕ × ℕ) (t : ℕ) (ht : t ≤ n) :
    (traceCorner mask own moves n st).getD t (0, 0) = iterCorner mask own moves t st := by
  induction t generalizing n st with
  | zero => cases n <;> rfl
  | succ t ih =>
    cases n with
    | zero => omega
    | succ n => exact ih n (stepCorner mask own moves st) (by omega)

def boxIdx (p : Cell) : ℕ :=
  (p.2 + boxOff).toNat * boxPitch + (p.1 + boxOff).toNat

def originBoxBit : ℕ := 1 <<< (116 * boxPitch + 116)

/-- Pure-Nat construction of `wallBox` from `wall56State.2` (zero Int ops!). -/
def buildWallBox : ℕ :=
  let w := wall56State.2
  (List.range 113).foldl (fun acc a =>
    let row := w >>> (a * 176)
    let bLim := min 169 (117 + a)
    (List.range bLim).foldl (fun acc2 b =>
      if row.testBit b then
        acc2 ||| (1 <<< ((116 + a - b) * boxPitch + (116 - a)))
      else acc2) acc) 0

def baseBox0 : ℕ × ℕ := (originBoxBit, originBoxBit)
def copyBox0 : ℕ × ℕ := (originBoxBit, buildWallBox)

def copyBH (T : ℕ) (t : ℕ) : (Cell → Bool) × (Cell → Bool) :=
  evolve originB (fun p => (baseBH T).2 (p + (2 * (T : ℤ), (T : ℤ)))) t

lemma copyB_inD (T t : ℕ) (p : Cell) (hp : (copyBH T t).1 p = true) : inD t p :=
  evolve_B_inD (by intro q hq; simp [originB] at hq; subst hq; simp [inD]) t p hp

lemma boxMask_testBit {ix iy : ℕ} (hix : ix < boxPitch) :
    boxMask.testBit (iy * boxPitch + ix) = decide (iy ≤ boxMax ∧ ix ≤ boxMax) :=
  mkMask_testBit (by decide) hix

lemma boxMask_testBit_of_bounds {x y : ℤ}
    (hx1 : -116 ≤ x) (hx2 : x ≤ 116) (hy1 : -116 ≤ y) (hy2 : y ≤ 116) :
    boxMask.testBit (boxIdx (x, y)) = true := by
  unfold boxIdx boxOff
  rw [boxMask_testBit (by unfold boxPitch; omega)]
  exact decide_eq_true ⟨by unfold boxMax; omega, by unfold boxMax; omega⟩

lemma foldl_box_count_testBit (b idx : ℕ) (ms : List (Bool × ℕ)) (o m : ℕ) :
    let res := ms.foldl (fun (acc : ℕ × ℕ) s =>
      let c := shiftMask b s.1 s.2
      (acc.1 ||| c, acc.2 ||| (acc.1 &&& c))) (o, m)
    let cnt := (ms.filter (fun s => (shiftMask b s.1 s.2).testBit idx)).length
    res.1.testBit idx = (o.testBit idx || decide (1 ≤ cnt)) ∧
    res.2.testBit idx = (m.testBit idx || (o.testBit idx && decide (1 ≤ cnt)) || decide (2 ≤ cnt)) :=
  foldl_bit_count (fun s => shiftMask b s.1 s.2) idx ms o m

lemma foldl_box_clean (b idx : ℕ) (hmask : boxMask.testBit idx = false)
    (ms : List (Bool × ℕ)) (o m : ℕ) (ho : o.testBit idx = false) (hm : m.testBit idx = false) :
    let res := ms.foldl (fun (acc : ℕ × ℕ) s =>
      let c := shiftMask b s.1 s.2
      (acc.1 ||| c, acc.2 ||| (acc.1 &&& c))) (o, m)
    res.1.testBit idx = false ∧ res.2.testBit idx = false := by
  induction ms generalizing o m with
  | nil => exact ⟨ho, hm⟩
  | cons s rest ih =>
    simp only [List.foldl_cons]
    apply ih
    · unfold shiftMask; simp [Nat.testBit_or, Nat.testBit_and, ho, hmask]
    · unfold shiftMask; simp [Nat.testBit_or, Nat.testBit_and, hm, ho, hmask]

def BoxMatches (B H : Cell → Bool) (st : ℕ × ℕ) : Prop :=
  (∀ i, boxMask.testBit i = false → st.1.testBit i = false ∧ st.2.testBit i = false) ∧
  (∀ x y : ℤ, -116 ≤ x → x ≤ 116 → -116 ≤ y → y ≤ 116 →
    st.1.testBit (boxIdx (x, y)) = B (x, y)) ∧
  (∀ p : Cell, inD 56 p → st.2.testBit (boxIdx p) = H p)

lemma boxIdx_decode {i : ℕ} (hi : boxMask.testBit i = true) :
    let iy := i / boxPitch
    let ix := i % boxPitch
    iy ≤ boxMax ∧ ix ≤ boxMax ∧ i = iy * boxPitch + ix := by
  have hdiv : i = (i / boxPitch) * boxPitch + i % boxPitch := by
    have := Nat.div_add_mod i boxPitch
    rw [Nat.mul_comm] at this
    omega
  have hmod : i % boxPitch < boxPitch := Nat.mod_lt i (by decide)
  have hmb := boxMask_testBit hmod (iy := i / boxPitch)
  rw [← hdiv, hi] at hmb
  have hcond := of_decide_eq_true hmb.symm
  exact ⟨hcond.1, hcond.2, hdiv⟩

lemma testBit_shiftLeft_eq {b k idx : ℕ} (hle : k ≤ idx) :
    (b <<< k).testBit idx = b.testBit (idx - k) := by
  rw [Nat.testBit_shiftLeft, decide_eq_true hle, Bool.true_and]

lemma shiftMask_eq_B {b : ℕ} {B : Cell → Bool}
    (hb : ∀ x y : ℤ, -116 ≤ x → x ≤ 116 → -116 ≤ y → y ≤ 116 →
      b.testBit (boxIdx (x, y)) = B (x, y))
    {x y : ℤ} (hx1 : -114 ≤ x) (hx2 : x ≤ 114) (hy1 : -114 ≤ y) (hy2 : y ≤ 114)
    {s : Bool × ℕ} {d : Cell} (hpair : (s, d) ∈ boxPairs) :
    (shiftMask b s.1 s.2).testBit (boxIdx (x, y)) = B ((x, y) + d) := by
  have hmask := boxMask_testBit_of_bounds (x := x) (y := y) (by omega) (by omega) (by omega) (by omega)
  unfold shiftMask
  rw [Nat.testBit_and, hmask, Bool.and_true]
  simp only [boxPairs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hpair
  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    simp only [↓reduceIte, Bool.false_eq_true, Prod.mk_add_mk]
    first
    | (rw [testBit_shiftLeft_eq (by unfold boxIdx boxOff boxPitch; dsimp only; omega)]
       rw [← hb _ _ (by omega) (by omega) (by omega) (by omega)]
       apply congrArg b.testBit; unfold boxIdx boxOff boxPitch; dsimp only; omega)
    | (rw [Nat.testBit_shiftRight]
       rw [← hb _ _ (by omega) (by omega) (by omega) (by omega)]
       apply congrArg b.testBit; unfold boxIdx boxOff boxPitch; dsimp only; omega)

lemma shiftMask_zero_rim {b : ℕ} {B : Cell → Bool} {t : ℕ} (ht : t < 56)
    (hclean : ∀ i, boxMask.testBit i = false → b.testBit i = false)
    (hb : ∀ x y : ℤ, -116 ≤ x → x ≤ 116 → -116 ≤ y → y ≤ 116 →
      b.testBit (boxIdx (x, y)) = B (x, y))
    (hD : ∀ p, B p = true → inD t p)
    {x y : ℤ} (hx1 : -116 ≤ x) (hx2 : x ≤ 116) (hy1 : -116 ≤ y) (hy2 : y ≤ 116)
    (hrim : x < -114 ∨ 114 < x ∨ y < -114 ∨ 114 < y)
    {s : Bool × ℕ} (hs : s ∈ boxShifts) :
    (shiftMask b s.1 s.2).testBit (boxIdx (x, y)) = false := by
  have hsupp : ∀ j, b.testBit j = true →
      ∃ ix iy : ℕ, 6 ≤ ix ∧ ix ≤ 226 ∧ 6 ≤ iy ∧ iy ≤ 226 ∧ j = iy * boxPitch + ix := by
    intro j hj
    have hmask : boxMask.testBit j = true := by
      cases hv : boxMask.testBit j with
      | true => rfl
      | false => rw [hclean j hv] at hj; exact Bool.noConfusion hj
    obtain ⟨hiy, hix, hjeq⟩ := boxIdx_decode hmask
    unfold boxMax at hiy hix
    unfold boxPitch at hiy hix hjeq
    set ix := j % 236
    set iy := j / 236
    have hbj : b.testBit (boxIdx ((ix : ℤ) - 116, (iy : ℤ) - 116)) = true := by
      have heq : boxIdx ((ix : ℤ) - 116, (iy : ℤ) - 116) = j := by
        unfold boxIdx boxOff boxPitch; dsimp only; omega
      rwa [heq]
    rw [hb _ _ (by omega) (by omega) (by omega) (by omega)] at hbj
    have hd := hD _ hbj
    obtain ⟨hd1, hd2, _⟩ := hd
    dsimp only at hd1 hd2
    rw [abs_le] at hd1 hd2
    refine ⟨ix, iy, ?_, ?_, ?_, ?_, ?_⟩
    · omega
    · omega
    · omega
    · omega
    · unfold boxPitch; exact hjeq
  cases hv : (shiftMask b s.1 s.2).testBit (boxIdx (x, y)) with
  | false => rfl
  | true =>
    exfalso
    unfold shiftMask at hv
    rw [Nat.testBit_and, Bool.and_eq_true] at hv
    have hb1 := hv.1
    simp only [boxShifts, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [↓reduceIte, Bool.false_eq_true] at hb1
      first
      | (rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hb1
         obtain ⟨ix, iy, h1, h2, h3, h4, hjeq⟩ := hsupp _ hb1.2
         unfold boxIdx boxOff boxPitch at hb1 hjeq
         dsimp only at hb1 hjeq
         omega)
      | (rw [Nat.testBit_shiftRight] at hb1
         obtain ⟨ix, iy, h1, h2, h3, h4, hjeq⟩ := hsupp _ hb1
         unfold boxIdx boxOff boxPitch at hjeq
         dsimp only at hjeq
         omega)

lemma stepBox_sound {t : ℕ} (ht : t < 56) {B H : Cell → Bool} {st : ℕ × ℕ}
    (hD : ∀ p, B p = true → inD t p)
    (hm : BoxMatches B H st) :
    BoxMatches (stepB B H) (stepH B H) (stepBox st) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    unfold stepBox
    dsimp only
    have hfc := foldl_box_clean st.1 i hi boxShifts 0 0 (Nat.zero_testBit i) (Nat.zero_testBit i)
    dsimp only at hfc
    have hh0 : st.2.testBit i = false := (hm.1 i hi).2
    constructor
    · rw [testBit_birth_expr, hfc.1]; rfl
    · rw [Nat.testBit_or, hh0, hfc.1]; rfl
  · intro x y hx1 hx2 hy1 hy2
    set idx := boxIdx (x, y)
    unfold stepBox
    dsimp only
    have hfc := foldl_box_count_testBit st.1 idx boxShifts 0 0
    dsimp only at hfc
    rw [Nat.zero_testBit, Bool.false_or, Bool.false_and, Bool.false_or] at hfc
    by_cases hrim : x < -114 ∨ 114 < x ∨ y < -114 ∨ 114 < y
    · have hempty : boxShifts.filter (fun s => (shiftMask st.1 s.1 s.2).testBit idx) = [] := by
        rw [List.filter_eq_nil_iff]
        intro s hs hst
        have hz := shiftMask_zero_rim ht (fun i hi => (hm.1 i hi).1) hm.2.1 hD hx1 hx2 hy1 hy2 hrim hs
        rw [hz] at hst; exact Bool.noConfusion hst
      rw [hempty, List.length_nil] at hfc
      rw [testBit_birth_expr, hfc.1]
      have hB0 : stepB B H (x, y) = false := by
        cases hstep : stepB B H (x, y) with
        | false => rfl
        | true =>
          exfalso
          simp only [stepB, Bool.and_eq_true, decide_eq_true_eq] at hstep
          have hpos : 0 < (knightList.filter (fun d => B ((x, y) + d))).length := by
            unfold hitCount at hstep; omega
          obtain ⟨d, hd⟩ := List.exists_mem_of_length_pos hpos
          rw [List.mem_filter] at hd
          have hq := inD_step (hD _ hd.2) (knightList_neg hd.1)
          have heq : (x, y) + d + (-d) = (x, y) := by abel
          rw [heq] at hq
          obtain ⟨hq1, hq2, _⟩ := hq
          dsimp only at hq1 hq2
          rw [abs_le] at hq1 hq2
          omega
      rw [hB0]; rfl
    · have hinx : -114 ≤ x ∧ x ≤ 114 := by omega
      have hiny : -114 ≤ y ∧ y ≤ 114 := by omega
      have hcnt : (boxShifts.filter (fun s => (shiftMask st.1 s.1 s.2).testBit idx)).length =
          hitCount B (x, y) := by
        have hmap1 : boxPairs.map Prod.fst = boxShifts := rfl
        have hmap2 : boxPairs.map Prod.snd = boxOffsets := rfl
        have heq1 : (boxShifts.filter (fun s => (shiftMask st.1 s.1 s.2).testBit idx)).length =
            (boxPairs.filter (fun pr => (shiftMask st.1 pr.1.1 pr.1.2).testBit idx)).length := by
          rw [← hmap1, List.filter_map, List.length_map]; rfl
        have heq2 : (boxPairs.filter (fun pr => (shiftMask st.1 pr.1.1 pr.1.2).testBit idx)) =
            boxPairs.filter (fun pr => B ((x, y) + pr.2)) := by
          apply List.filter_congr
          intro pr hpr
          exact shiftMask_eq_B hm.2.1 hinx.1 hinx.2 hiny.1 hiny.2 hpr
        have heq3 : (boxPairs.filter (fun pr => B ((x, y) + pr.2))).length =
            (boxOffsets.filter (fun d => B ((x, y) + d))).length := by
          rw [← hmap2, List.filter_map, List.length_map]; rfl
        have hperm : boxOffsets.Perm knightList := by decide
        rw [heq1, heq2, heq3, (hperm.filter _).length_eq]
        rfl
      rw [hcnt] at hfc
      by_cases h56 : inD 56 (x, y)
      · rw [testBit_birth_expr, hfc.1, hfc.2, hm.2.2 (x, y) h56]
        unfold stepB
        set c := hitCount B (x, y)
        cases H (x, y)
        · by_cases h1 : c = 1
          · rw [h1]; decide
          · by_cases h0 : c = 0
            · rw [h0]; decide
            · have hge1 : 1 ≤ c := by omega
              have hge2 : 2 ≤ c := by omega
              simp [h1, hge1, hge2]
        · simp
      · have hc0 : hitCount B (x, y) = 0 := by
          by_contra hne
          have hpos : 0 < (knightList.filter (fun d => B ((x, y) + d))).length := by
            unfold hitCount at hne; omega
          obtain ⟨d, hd⟩ := List.exists_mem_of_length_pos hpos
          rw [List.mem_filter] at hd
          have hq := inD_step (hD _ hd.2) (knightList_neg hd.1)
          have heq : (x, y) + d + (-d) = (x, y) := by abel
          rw [heq] at hq
          apply h56
          obtain ⟨a, b, c⟩ := hq
          refine ⟨by omega, by omega, by omega⟩
        rw [hc0] at hfc
        rw [testBit_birth_expr, hfc.1]
        unfold stepB; rw [hc0]; simp
  · intro p hp56
    rcases p with ⟨x, y⟩
    have ⟨hx56, hy56, _⟩ := hp56
    dsimp only at hx56 hy56
    rw [abs_le] at hx56 hy56
    set idx := boxIdx (x, y)
    have hinx : -114 ≤ x ∧ x ≤ 114 := by omega
    have hiny : -114 ≤ y ∧ y ≤ 114 := by omega
    unfold stepBox
    dsimp only
    have hfc := foldl_box_count_testBit st.1 idx boxShifts 0 0
    dsimp only at hfc
    rw [Nat.zero_testBit, Bool.false_or, Bool.false_and, Bool.false_or] at hfc
    have hcnt : (boxShifts.filter (fun s => (shiftMask st.1 s.1 s.2).testBit idx)).length =
        hitCount B (x, y) := by
      have hmap1 : boxPairs.map Prod.fst = boxShifts := rfl
      have hmap2 : boxPairs.map Prod.snd = boxOffsets := rfl
      have heq1 : (boxShifts.filter (fun s => (shiftMask st.1 s.1 s.2).testBit idx)).length =
          (boxPairs.filter (fun pr => (shiftMask st.1 pr.1.1 pr.1.2).testBit idx)).length := by
        rw [← hmap1, List.filter_map, List.length_map]; rfl
      have heq2 : (boxPairs.filter (fun pr => (shiftMask st.1 pr.1.1 pr.1.2).testBit idx)) =
          boxPairs.filter (fun pr => B ((x, y) + pr.2)) := by
        apply List.filter_congr
        intro pr hpr
        exact shiftMask_eq_B hm.2.1 hinx.1 hinx.2 hiny.1 hiny.2 hpr
      have heq3 : (boxPairs.filter (fun pr => B ((x, y) + pr.2))).length =
          (boxOffsets.filter (fun d => B ((x, y) + d))).length := by
        rw [← hmap2, List.filter_map, List.length_map]; rfl
      have hperm : boxOffsets.Perm knightList := by decide
      rw [heq1, heq2, heq3, (hperm.filter _).length_eq]
      rfl
    have hany : decide (1 ≤ hitCount B (x, y)) = knightList.any (fun d => B ((x, y) + d)) := by
      unfold hitCount
      by_cases h : knightList.any (fun d => B ((x, y) + d)) = true
      · rw [h]
        rw [List.any_eq_true] at h
        obtain ⟨d, hd, hbd⟩ := h
        have hpos : 0 < (knightList.filter (fun d => B ((x, y) + d))).length :=
          List.length_pos_of_mem (List.mem_filter.mpr ⟨hd, hbd⟩)
        exact decide_eq_true (by omega)
      · have hf : knightList.any (fun d => B ((x, y) + d)) = false := by
          cases hv : knightList.any (fun d => B ((x, y) + d)) <;> simp_all
        rw [hf]
        have hempty : knightList.filter (fun d => B ((x, y) + d)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro d hd hbd
          have : knightList.any (fun d => B ((x, y) + d)) = true := List.any_eq_true.mpr ⟨d, hd, hbd⟩
          rw [hf] at this; exact Bool.noConfusion this
        rw [hempty]; decide
    rw [Nat.testBit_or, hm.2.2 (x, y) hp56, hfc.1, hcnt, hany]
    rfl

lemma originBoxBit_testBit (i : ℕ) :
    originBoxBit.testBit i = decide (i = 116 * boxPitch + 116) := by
  unfold originBoxBit
  rw [Nat.testBit_shiftLeft, testBit_one_eq_decide]
  by_cases h : i = 116 * boxPitch + 116
  · subst h; simp
  · by_cases hle : 116 * boxPitch + 116 ≤ i
    · have hne : i - (116 * boxPitch + 116) ≠ 0 := by omega
      simp [hle, h, hne]
    · simp [hle, h]

lemma baseBox_matches : ∀ t ≤ 56, BoxMatches (baseBH t).1 (baseBH t).2 (iterBox t baseBox0) := by
  intro t ht
  induction t with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      have hne : i ≠ 116 * boxPitch + 116 := by
        rintro rfl
        have : boxMask.testBit (116 * boxPitch + 116) = true := by
          have := boxMask_testBit_of_bounds (x := 0) (y := 0) (by decide) (by decide) (by decide) (by decide)
          simpa [boxIdx, boxOff] using this
        rw [this] at hi; exact Bool.noConfusion hi
      simp [iterBox, baseBox0, originBoxBit_testBit, hne]
    · intro x y hx1 hx2 hy1 hy2
      simp only [iterBox, baseBox0, baseBH, evolve, originB, originBoxBit_testBit]
      unfold boxIdx boxOff boxPitch
      by_cases h0 : (x, y) = (0, 0)
      · rcases Prod.mk.inj h0 with ⟨rfl, rfl⟩; decide
      · have hne : (y + 116).toNat * 236 + (x + 116).toNat ≠ 116 * 236 + 116 := by
          intro heq
          have : x = 0 ∧ y = 0 := by omega
          exact h0 (Prod.ext this.1 this.2)
        simp [h0, hne]
    · intro p hp
      simp only [iterBox, baseBox0, baseBH, evolve, originB, originBoxBit_testBit]
      rcases p with ⟨x, y⟩
      obtain ⟨h1, h2, _⟩ := hp
      dsimp only at h1 h2
      rw [abs_le] at h1 h2
      unfold boxIdx boxOff boxPitch
      by_cases h0 : (x, y) = (0, 0)
      · rcases Prod.mk.inj h0 with ⟨rfl, rfl⟩; decide
      · have hne : (y + 116).toNat * 236 + (x + 116).toNat ≠ 116 * 236 + 116 := by
          intro heq
          have : x = 0 ∧ y = 0 := by omega
          exact h0 (Prod.ext this.1 this.2)
        simp [h0, hne]
  | succ t ih =>
    have hiter : iterBox (t + 1) baseBox0 = stepBox (iterBox t baseBox0) := by
      have := iterBox_add t 1 baseBox0
      simpa [iterBox] using this
    rw [hiter]
    exact stepBox_sound (by omega) (baseB_inD t) (ih (by omega))

lemma buildWallBox_testBit (idx : ℕ) :
    buildWallBox.testBit idx =
      (List.range 113).any (fun a =>
        (List.range (min 169 (117 + a))).any (fun b =>
          wall56State.2.testBit (a * 176 + b) &&
          decide (idx = (116 + a - b) * boxPitch + (116 - a)))) := by
  unfold buildWallBox
  set w := wall56State.2
  have hinner : ∀ (a : ℕ) (ls : List ℕ) (init : ℕ),
      (ls.foldl (fun acc2 b =>
        if (w >>> (a * 176)).testBit b then
          acc2 ||| (1 <<< ((116 + a - b) * boxPitch + (116 - a)))
        else acc2) init).testBit idx =
      (init.testBit idx || ls.any (fun b =>
        w.testBit (a * 176 + b) &&
        decide (idx = (116 + a - b) * boxPitch + (116 - a)))) := by
    intro a ls
    induction ls with
    | nil => intro init; simp
    | cons b rest ih =>
      intro init
      simp only [List.foldl_cons, List.any_cons]
      rw [ih]
      have hsh : (w >>> (a * 176)).testBit b = w.testBit (a * 176 + b) := by
        rw [Nat.testBit_shiftRight]
      rw [hsh]
      cases hw : w.testBit (a * 176 + b) with
      | false => simp
      | true =>
        simp only [↓reduceIte, Bool.true_and, Nat.testBit_or, Nat.testBit_shiftLeft, testBit_one_eq_decide]
        have hbit : (decide ((116 + a - b) * boxPitch + (116 - a) ≤ idx) &&
            decide (idx - ((116 + a - b) * boxPitch + (116 - a)) = 0)) =
            decide (idx = (116 + a - b) * boxPitch + (116 - a)) := by
          by_cases he : idx = (116 + a - b) * boxPitch + (116 - a)
          · subst he; simp
          · by_cases hle : (116 + a - b) * boxPitch + (116 - a) ≤ idx
            · have : idx - ((116 + a - b) * boxPitch + (116 - a)) ≠ 0 := by omega
              simp [he, hle, this]
            · simp [he, hle]
        rw [hbit, Bool.or_assoc]
  have houter : ∀ (la : List ℕ) (init : ℕ),
      (la.foldl (fun acc a =>
        let row := w >>> (a * 176)
        let bLim := min 169 (117 + a)
        (List.range bLim).foldl (fun acc2 b =>
          if row.testBit b then
            acc2 ||| (1 <<< ((116 + a - b) * boxPitch + (116 - a)))
          else acc2) acc) init).testBit idx =
      (init.testBit idx || la.any (fun a =>
        (List.range (min 169 (117 + a))).any (fun b =>
          w.testBit (a * 176 + b) &&
          decide (idx = (116 + a - b) * boxPitch + (116 - a))))) := by
    intro la
    induction la with
    | nil => intro init; simp
    | cons a rest ih =>
      intro init
      simp only [List.foldl_cons, List.any_cons]
      rw [ih, hinner, Bool.or_assoc]
  rw [houter, Nat.zero_testBit, Bool.false_or]

lemma copyBox_matches {k : ℕ} (hk : 7 ≤ k) :
    ∀ t ≤ 56, BoxMatches (copyBH (2 ^ k) t).1 (copyBH (2 ^ k) t).2 (iterBox t copyBox0) := by
  intro t ht
  induction t with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      constructor
      · have hne : i ≠ 116 * boxPitch + 116 := by
          rintro rfl
          have : boxMask.testBit (116 * boxPitch + 116) = true := by
            have := boxMask_testBit_of_bounds (x := 0) (y := 0) (by decide) (by decide) (by decide) (by decide)
            simpa [boxIdx, boxOff] using this
          rw [this] at hi; exact Bool.noConfusion hi
        simp [iterBox, copyBox0, originBoxBit_testBit, hne]
      · simp only [iterBox, copyBox0]
        rw [buildWallBox_testBit, Bool.eq_false_iff]
        intro h
        rw [List.any_eq_true] at h
        rcases h with ⟨a, ha, hb⟩
        rw [List.mem_range] at ha
        rw [List.any_eq_true] at hb
        rcases hb with ⟨b, hb, hcond⟩
        rw [List.mem_range] at hb
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        have hm : boxMask.testBit ((116 + a - b) * boxPitch + (116 - a)) = true := by
          rw [boxMask_testBit (by unfold boxPitch; omega)]
          exact decide_eq_true ⟨by unfold boxMax; omega, by unfold boxMax; omega⟩
        rw [← hcond.2] at hm
        rw [hm] at hi; exact Bool.noConfusion hi
    · intro x y hx1 hx2 hy1 hy2
      simp only [iterBox, copyBox0, copyBH, evolve, originB, originBoxBit_testBit]
      unfold boxIdx boxOff boxPitch
      by_cases h0 : (x, y) = (0, 0)
      · rcases Prod.mk.inj h0 with ⟨rfl, rfl⟩; decide
      · have hne : (y + 116).toNat * 236 + (x + 116).toNat ≠ 116 * 236 + 116 := by
          intro heq
          have : x = 0 ∧ y = 0 := by omega
          exact h0 (Prod.ext this.1 this.2)
        simp [h0, hne]
    · intro p hp
      rcases p with ⟨x, y⟩
      obtain ⟨hx56, hy56, hxy56⟩ := hp
      dsimp only at hx56 hy56 hxy56
      rw [abs_le] at hx56 hy56
      have hnx := neg_le_abs x
      have hny := neg_le_abs y
      simp only [iterBox, copyBox0, copyBH, evolve]
      rw [buildWallBox_testBit]
      by_cases hquad : x ≤ 0 ∧ x + y ≤ 0
      · set a := (-x).toNat
        set b := (-(x + y)).toNat
        have ha : a ≤ 112 := by omega
        have hb : b ≤ 168 := by omega
        have hblim : b < min 169 (117 + a) := by omega
        have hold := old_corner_eq hk a b ha hb
        have hpt : (2 * (2 : ℤ) ^ k - (a : ℤ), (2 : ℤ) ^ k + (a : ℤ) - (b : ℤ)) =
            (x, y) + (2 * ((2 ^ k : ℕ) : ℤ), ((2 ^ k : ℕ) : ℤ)) := by
          apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> push_cast <;> omega
        rw [hpt] at hold
        rw [hold]
        have hidx : boxIdx (x, y) = (116 + a - b) * boxPitch + (116 - a) := by
          unfold boxIdx boxOff boxPitch; omega
        cases hw : wall56State.2.testBit (a * 176 + b) with
        | true =>
          rw [List.any_eq_true]
          refine ⟨a, List.mem_range.mpr (by omega), List.any_eq_true.mpr ⟨b, List.mem_range.mpr hblim, ?_⟩⟩
          simp [hw, hidx]
        | false =>
          rw [Bool.eq_false_iff]
          intro h
          rw [List.any_eq_true] at h
          rcases h with ⟨a', ha', h2⟩
          rw [List.mem_range] at ha'
          rw [List.any_eq_true] at h2
          rcases h2 with ⟨b', hb', hcond⟩
          rw [List.mem_range] at hb'
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          rw [hidx] at hcond
          unfold boxPitch at hcond
          have heqa : a' = a := by omega
          have heqb : b' = b := by omega
          subst a'; subst b'
          rw [hw] at hcond; exact Bool.noConfusion hcond.1
      · have hbf : (baseBH (2 ^ k)).2 ((x, y) + (2 * ((2 ^ k : ℕ) : ℤ), ((2 ^ k : ℕ) : ℤ))) = false := by
          cases hv : (baseBH (2 ^ k)).2 ((x, y) + (2 * ((2 ^ k : ℕ) : ℤ), ((2 ^ k : ℕ) : ℤ))) with
          | false => rfl
          | true =>
            exfalso
            have hbd := baseH_inD (2 ^ k) _ hv
            simp only [inD, Prod.fst_add, Prod.snd_add] at hbd
            have h1 : x + 2 * ((2 ^ k : ℕ) : ℤ) ≤ 2 * ((2 ^ k : ℕ) : ℤ) := le_trans (le_abs_self _) hbd.1
            have h2 : (x + 2 * ((2 ^ k : ℕ) : ℤ)) + (y + ((2 ^ k : ℕ) : ℤ)) ≤ 3 * ((2 ^ k : ℕ) : ℤ) :=
              le_trans (add_le_add (le_abs_self _) (le_abs_self _)) hbd.2.2
            omega
        rw [hbf, Bool.eq_false_iff]
        intro h
        rw [List.any_eq_true] at h
        rcases h with ⟨a', ha', h2⟩
        rw [List.mem_range] at ha'
        rw [List.any_eq_true] at h2
        rcases h2 with ⟨b', hb', hcond⟩
        rw [List.mem_range] at hb'
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        unfold boxIdx boxOff boxPitch at hcond
        have hxle : x ≤ 0 := by omega
        have hxyle : x + y ≤ 0 := by omega
        exact hquad ⟨hxle, hxyle⟩
  | succ t ih =>
    have hiter : iterBox (t + 1) copyBox0 = stepBox (iterBox t copyBox0) := by
      have := iterBox_add t 1 copyBox0
      simpa [iterBox] using this
    rw [hiter]
    exact stepBox_sound (by omega) (copyB_inD (2 ^ k) t) (ih (by omega))

/-! ### Straight-edge CornerSpec (`start = 48`, `A = 20`, `C = 26`, `period = 32`) -/

def isBadHole (p : Cell) : Bool :=
  decide (p = (-4, 9) ∨ p = (-1, 4) ∨ p = (0, 7))

def isBadHoleNat (ix iy : ℕ) : Bool :=
  (ix == 112 && iy == 125) || (ix == 115 && iy == 120) || (ix == 116 && iy == 123)

def specHP (s : ℤ) (hs : s = 1 ∨ s = -1) : CornerSpec where
  A := 20
  B := 26
  pitch := 34
  v1 := 2
  v2 := 3
  proj := fun p => (-s * p.2, s * (p.1 - p.2))
  unproj := fun u => (s * (u.2 - u.1), -s * u.1)
  hBp := by decide
  hv1 := by decide
  hv2 := by decide
  hproj_add := fun p q => by apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
  hproj_inv := fun p => by rcases hs with rfl | rfl <;> apply Prod.ext <;> dsimp only <;> ring
  hunproj_inv := fun u => by rcases hs with rfl | rfl <;> apply Prod.ext <;> dsimp only <;> ring
  hmoves := by
    intro d hd
    simp only [knightList, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hs with rfl | rfl <;>
      (rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)

def specHPPos : CornerSpec := specHP 1 (Or.inl rfl)
def specHPNeg : CornerSpec := specHP (-1) (Or.inr rfl)

/-- Pure-Nat packing from box at `t = 48` into `Corner(20, 26)`!
    For `isPos = true` (`s = 1`): `ix = 164 + a - b`, `iy = 20 + a`.
    For `isPos = false` (`s = -1`): `ix = 68 + b - a`, `iy = 212 - a`. -/
def packHPFromBoxNat (isPos : Bool) (st : ℕ × ℕ) : ℕ × ℕ :=
  let pack1 (bits : ℕ) : ℕ :=
    (List.range 21).foldl (fun acc a =>
      let iy := if isPos then 20 + a else 212 - a
      let row := bits >>> (iy * boxPitch)
      (List.range 27).foldl (fun acc2 b =>
        let ix := if isPos then 164 + a - b else 68 + b - a
        if row.testBit ix then
          acc2 ||| (1 <<< (a * 34 + b))
        else acc2) acc) 0
  (pack1 st.1, pack1 st.2)

lemma packHP_bit (isPos : Bool) (bits : ℕ) (idx : ℕ) :
    ((List.range 21).foldl (fun acc a =>
      let iy := if isPos then 20 + a else 212 - a
      let row := bits >>> (iy * boxPitch)
      (List.range 27).foldl (fun acc2 b =>
        let ix := if isPos then 164 + a - b else 68 + b - a
        if row.testBit ix then
          acc2 ||| (1 <<< (a * 34 + b))
        else acc2) acc) 0).testBit idx =
    (List.range 21).any (fun a =>
      (List.range 27).any (fun b =>
        let iy := if isPos then 20 + a else 212 - a
        let ix := if isPos then 164 + a - b else 68 + b - a
        bits.testBit (iy * boxPitch + ix) &&
        decide (idx = a * 34 + b))) := by
  have hinner : ∀ (a : ℕ) (ls : List ℕ) (init : ℕ),
      (ls.foldl (fun acc2 b =>
        let iy := if isPos then 20 + a else 212 - a
        let ix := if isPos then 164 + a - b else 68 + b - a
        if (bits >>> (iy * boxPitch)).testBit ix then
          acc2 ||| (1 <<< (a * 34 + b))
        else acc2) init).testBit idx =
      (init.testBit idx || ls.any (fun b =>
        let iy := if isPos then 20 + a else 212 - a
        let ix := if isPos then 164 + a - b else 68 + b - a
        bits.testBit (iy * boxPitch + ix) &&
        decide (idx = a * 34 + b))) := by
    intro a ls
    induction ls with
    | nil => intro init; simp
    | cons b rest ih =>
      intro init
      simp only [List.foldl_cons, List.any_cons]
      rw [ih]
      set iy := if isPos then 20 + a else 212 - a
      set ix := if isPos then 164 + a - b else 68 + b - a
      have hsh : (bits >>> (iy * boxPitch)).testBit ix = bits.testBit (iy * boxPitch + ix) := by
        rw [Nat.testBit_shiftRight]
      rw [hsh]
      cases hv : bits.testBit (iy * boxPitch + ix) with
      | false => simp
      | true =>
        simp only [↓reduceIte, Bool.true_and, Nat.testBit_or, Nat.testBit_shiftLeft, testBit_one_eq_decide]
        have hbit : (decide (a * 34 + b ≤ idx) && decide (idx - (a * 34 + b) = 0)) =
            decide (idx = a * 34 + b) := by
          by_cases he : idx = a * 34 + b
          · subst he; simp
          · by_cases hle : a * 34 + b ≤ idx
            · have : idx - (a * 34 + b) ≠ 0 := by omega
              simp [he, hle, this]
            · simp [he, hle]
        rw [hbit, Bool.or_assoc]
  have houter : ∀ (la : List ℕ) (init : ℕ),
      (la.foldl (fun acc a =>
        let iy := if isPos then 20 + a else 212 - a
        let row := bits >>> (iy * boxPitch)
        (List.range 27).foldl (fun acc2 b =>
          let ix := if isPos then 164 + a - b else 68 + b - a
          if row.testBit ix then
            acc2 ||| (1 <<< (a * 34 + b))
          else acc2) acc) init).testBit idx =
      (init.testBit idx || la.any (fun a =>
        (List.range 27).any (fun b =>
          let iy := if isPos then 20 + a else 212 - a
          let ix := if isPos then 164 + a - b else 68 + b - a
          bits.testBit (iy * boxPitch + ix) &&
          decide (idx = a * 34 + b)))) := by
    intro la
    induction la with
    | nil => intro init; simp
    | cons a rest ih =>
      intro init
      simp only [List.foldl_cons, List.any_cons]
      rw [ih, hinner, Bool.or_assoc]
  rw [houter, Nat.zero_testBit, Bool.false_or]

lemma packHP_matches (isPos : Bool) {B H : Cell → Bool} {st : ℕ × ℕ}
    (hm : BoxMatches B H st) :
    let s : ℤ := if isPos then 1 else -1
    let hs : s = 1 ∨ s = -1 := by cases isPos <;> simp [s]
    (specHP s hs).Matches 48 B H (packHPFromBoxNat isPos st) := by
  intro s hs
  have hcell : ∀ a b : ℕ, a ≤ 20 → b ≤ 26 →
      (specHP s hs).cellAt 48 a b = (s * ((48 : ℤ) + (a : ℤ) - (b : ℤ)), s * ((a : ℤ) - 96)) ∧
      boxIdx ((specHP s hs).cellAt 48 a b) =
        (if isPos then 20 + a else 212 - a) * boxPitch + (if isPos then 164 + a - b else 68 + b - a) := by
    intro a b ha hb
    have h1 : (specHP s hs).cellAt 48 a b = (s * ((48 : ℤ) + (a : ℤ) - (b : ℤ)), s * ((a : ℤ) - 96)) := by
      unfold CornerSpec.cellAt specHP
      cases isPos <;> (dsimp only [s]; apply Prod.ext <;> dsimp only <;> ring)
    refine ⟨h1, ?_⟩
    rw [h1]
    unfold boxIdx boxOff boxPitch
    cases isPos <;> (simp only [s, ↓reduceIte, Bool.false_eq_true]; omega)
  have hpack_clean : ∀ bits i, (specHP s hs).mask.testBit i = false →
      ((List.range 21).foldl (fun acc a =>
        let iy := if isPos then 20 + a else 212 - a
        let row := bits >>> (iy * boxPitch)
        (List.range 27).foldl (fun acc2 b =>
          let ix := if isPos then 164 + a - b else 68 + b - a
          if row.testBit ix then
            acc2 ||| (1 <<< (a * 34 + b))
          else acc2) acc) 0).testBit i = false := by
    intro bits i hi
    rw [packHP_bit, Bool.eq_false_iff]
    intro h
    rw [List.any_eq_true] at h
    rcases h with ⟨a, ha, h2⟩
    rw [List.mem_range] at ha
    rw [List.any_eq_true] at h2
    rcases h2 with ⟨b, hb, hcond⟩
    rw [List.mem_range] at hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    have hmt : (specHP s hs).mask.testBit i = true := by
      rw [hcond.2]
      unfold CornerSpec.mask
      dsimp only [specHP]
      rw [mkMask_testBit (by decide) (by omega)]
      exact decide_eq_true ⟨by omega, by omega⟩
    rw [hmt] at hi; exact Bool.noConfusion hi
  have hpack_val : ∀ bits (a b : ℕ), a ≤ 20 → b ≤ 26 →
      ((List.range 21).foldl (fun acc a' =>
        let iy := if isPos then 20 + a' else 212 - a'
        let row := bits >>> (iy * boxPitch)
        (List.range 27).foldl (fun acc2 b' =>
          let ix := if isPos then 164 + a' - b' else 68 + b' - a'
          if row.testBit ix then
            acc2 ||| (1 <<< (a' * 34 + b'))
          else acc2) acc) 0).testBit (a * 34 + b) =
      bits.testBit ((if isPos then 20 + a else 212 - a) * boxPitch +
        (if isPos then 164 + a - b else 68 + b - a)) := by
    intro bits a b ha hb
    rw [packHP_bit]
    cases hv : bits.testBit ((if isPos then 20 + a else 212 - a) * boxPitch +
        (if isPos then 164 + a - b else 68 + b - a)) with
    | true =>
      rw [List.any_eq_true]
      refine ⟨a, List.mem_range.mpr (by omega), List.any_eq_true.mpr ⟨b, List.mem_range.mpr (by omega), ?_⟩⟩
      simp only [hv, Bool.true_and, decide_true]
    | false =>
      rw [Bool.eq_false_iff]
      intro h
      rw [List.any_eq_true] at h
      rcases h with ⟨a', ha', h2⟩
      rw [List.mem_range] at ha'
      rw [List.any_eq_true] at h2
      rcases h2 with ⟨b', hb', hcond⟩
      rw [List.mem_range] at hb'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      have heqa : a' = a := by omega
      have heqb : b' = b := by omega
      subst a'; subst b'
      rw [hv] at hcond; exact Bool.noConfusion hcond.1
  constructor
  · intro i hi
    exact ⟨hpack_clean st.1 i hi, hpack_clean st.2 i hi⟩
  · intro a b ha hb
    have ha20 : a ≤ 20 := ha
    have hb26 : b ≤ 26 := hb
    obtain ⟨hc1, hc2⟩ := hcell a b ha20 hb26
    have hin56 : inD 56 ((specHP s hs).cellAt 48 a b) := by
      rw [hc1]
      cases isPos with
      | true =>
        simp only [s, ↓reduceIte, inD]
        have h1 : |(1 : ℤ) * (48 + (a : ℤ) - (b : ℤ))| ≤ 68 := by rw [abs_le]; omega
        have h2 : |(1 : ℤ) * ((a : ℤ) - 96)| ≤ 96 := by rw [abs_le]; omega
        exact ⟨by omega, by omega, by omega⟩
      | false =>
        simp only [s, Bool.false_eq_true, ↓reduceIte, inD]
        have h1 : |(-1 : ℤ) * (48 + (a : ℤ) - (b : ℤ))| ≤ 68 := by rw [abs_le]; omega
        have h2 : |(-1 : ℤ) * ((a : ℤ) - 96)| ≤ 96 := by rw [abs_le]; omega
        exact ⟨by omega, by omega, by omega⟩
    have hbox : -116 ≤ ((specHP s hs).cellAt 48 a b).1 ∧ ((specHP s hs).cellAt 48 a b).1 ≤ 116 ∧
        -116 ≤ ((specHP s hs).cellAt 48 a b).2 ∧ ((specHP s hs).cellAt 48 a b).2 ≤ 116 := by
      obtain ⟨h1, h2, _⟩ := hin56
      rw [abs_le] at h1 h2
      omega
    constructor
    · dsimp only [packHPFromBoxNat, specHP]
      rw [hpack_val st.1 a b ha20 hb26, ← hc2]
      have h1 := hm.2.1 ((specHP s hs).cellAt 48 a b).1 ((specHP s hs).cellAt 48 a b).2
        hbox.1 hbox.2.1 hbox.2.2.1 hbox.2.2.2
      rwa [Prod.mk.eta] at h1
    · dsimp only [packHPFromBoxNat, specHP]
      rw [hpack_val st.2 a b ha20 hb26, ← hc2]
      exact hm.2.2 _ hin56

lemma hp_matches_ge48 (isPos : Bool) {k : ℕ} (hk : 7 ≤ k) (isCopy : Bool) :
    ∀ t ≥ 48,
      let s : ℤ := if isPos then 1 else -1
      let hs : s = 1 ∨ s = -1 := by cases isPos <;> simp [s]
      let S := specHP s hs
      let st48 := packHPFromBoxNat isPos (iterBox 48 (if isCopy then copyBox0 else baseBox0))
      let BH := if isCopy then copyBH (2 ^ k) else baseBH
      S.Matches t (BH t).1 (BH t).2 (iterCorner S.mask S.own S.moves (t - 48) st48) := by
  intro t ht s hs
  obtain ⟨r, rfl⟩ : ∃ r, t = 48 + r := ⟨t - 48, by omega⟩
  clear ht
  simp only [Nat.add_sub_cancel_left]
  induction r with
  | zero =>
    simp only [Nat.add_zero, iterCorner]
    cases isCopy with
    | false => exact packHP_matches isPos (baseBox_matches 48 (by decide))
    | true => exact packHP_matches isPos (copyBox_matches hk 48 (by decide))
  | succ r ih =>
    have hiter : iterCorner (specHP s hs).mask (specHP s hs).own (specHP s hs).moves (r + 1)
        (packHPFromBoxNat isPos (iterBox 48 (if isCopy then copyBox0 else baseBox0))) =
      stepCorner (specHP s hs).mask (specHP s hs).own (specHP s hs).moves
        (iterCorner (specHP s hs).mask (specHP s hs).own (specHP s hs).moves r
          (packHPFromBoxNat isPos (iterBox 48 (if isCopy then copyBox0 else baseBox0)))) := by
      have := iterCorner_add (specHP s hs).mask (specHP s hs).own (specHP s hs).moves r 1
        (packHPFromBoxNat isPos (iterBox 48 (if isCopy then copyBox0 else baseBox0)))
      simpa [iterCorner] using this
    rw [hiter, ← Nat.add_assoc]
    have hstep_eq : ((if isCopy then copyBH (2 ^ k) else baseBH) (48 + r + 1)) =
        (stepB ((if isCopy then copyBH (2 ^ k) else baseBH) (48 + r)).1
               ((if isCopy then copyBH (2 ^ k) else baseBH) (48 + r)).2,
         stepH ((if isCopy then copyBH (2 ^ k) else baseBH) (48 + r)).1
               ((if isCopy then copyBH (2 ^ k) else baseBH) (48 + r)).2) := by
      cases isCopy <;> rfl
    rw [hstep_eq]
    dsimp only
    apply (specHP s hs).step_sound ih
    · intro a b ha hb d hd hlt
      set BH := if isCopy then copyBH (2 ^ k) else baseBH
      cases hv : (BH (48 + r)).1 ((specHP s hs).cellAt (48 + r + 1) a b + (-d)) with
      | false => rfl
      | true =>
        exfalso
        have hbd : inD (48 + r) ((specHP s hs).cellAt (48 + r + 1) a b + (-d)) := by
          cases isCopy with
          | false => exact baseB_inD (48 + r) _ hv
          | true => exact copyB_inD (2 ^ k) (48 + r) _ hv
        have hdm := (specHP s hs).hmoves d hd
        have h1 := hbd.1; have h2 := hbd.2.1; have h3 := hbd.2.2
        have hxa := le_abs_self ((specHP s hs).cellAt (48 + r + 1) a b + (-d)).1
        have hxb := neg_le_abs ((specHP s hs).cellAt (48 + r + 1) a b + (-d)).1
        have hya := le_abs_self ((specHP s hs).cellAt (48 + r + 1) a b + (-d)).2
        have hyb := neg_le_abs ((specHP s hs).cellAt (48 + r + 1) a b + (-d)).2
        rw [abs_le] at h1 h2
        unfold CornerSpec.cellAt at h1 h2 h3 hxa hxb hya hyb
        unfold specHP at h1 h2 h3 hxa hxb hya hyb hlt hdm
        simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg] at h1 h2 h3 hxa hxb hya hyb
        cases isPos <;> (simp only [s, ↓reduceIte, Bool.false_eq_true] at h1 h2 h3 hxa hxb hya hyb hlt hdm; push_cast at h1 h2 h3 hxa hxb hya hyb; omega)
    · intro a b ha hb hlt
      set BH := if isCopy then copyBH (2 ^ k) else baseBH
      cases hv : (BH (48 + r)).2 ((specHP s hs).cellAt (48 + r + 1) a b) with
      | false => rfl
      | true =>
        exfalso
        set p := (specHP s hs).cellAt (48 + r + 1) a b
        have hp_inD : inD (48 + r) p := by
          cases isCopy with
          | false => exact baseH_inD (48 + r) p hv
          | true =>
            have hp_not_old : (copyBH (2 ^ k) 0).2 p = false := by
              cases h0 : (copyBH (2 ^ k) 0).2 p with
              | false => rfl
              | true =>
                exfalso
                simp only [copyBH, evolve] at h0
                have hbd := baseH_inD (2 ^ k) _ h0
                simp only [inD, Prod.fst_add, Prod.snd_add] at hbd
                have h1 : p.1 ≤ 0 := by have := le_trans (le_abs_self _) hbd.1; omega
                have h2 : p.1 + p.2 ≤ 0 := by
                  have := le_trans (add_le_add (le_abs_self _) (le_abs_self _)) hbd.2.2; omega
                have ha20 : a ≤ 20 := ha
                have hb26 : b ≤ 26 := hb
                unfold p CornerSpec.cellAt specHP at h1 h2
                cases isPos <;> (simp only [s, ↓reduceIte, Bool.false_eq_true] at h1 h2; push_cast at h1 h2; omega)
            have hrec : ∀ m : ℕ, (copyBH (2 ^ k) m).2 p = true →
                (copyBH (2 ^ k) 0).2 p = true ∨
                ∃ u < m, ∃ d ∈ knightList, (copyBH (2 ^ k) u).1 (p + d) = true := by
              intro m hm'
              induction m with
              | zero => exact Or.inl hm'
              | succ m ih' =>
                simp only [copyBH, evolve, stepH, Bool.or_eq_true, List.any_eq_true] at hm'
                rcases hm' with hold | ⟨d, hd, hpd⟩
                · rcases ih' hold with h0 | ⟨u, hu, d, hd, hb'⟩
                  · exact Or.inl h0
                  · exact Or.inr ⟨u, by omega, d, hd, hb'⟩
                · exact Or.inr ⟨m, Nat.lt_succ_self m, d, hd, hpd⟩
            rcases hrec (48 + r) hv with h0 | ⟨u, hu, d, hd, hb'⟩
            · rw [hp_not_old] at h0; exact Bool.noConfusion h0
            · have hstep := inD_step (copyB_inD (2 ^ k) u (p + d) hb') (knightList_neg hd)
              have heq : (p + d) + (-d) = p := by abel
              rw [heq] at hstep
              exact ⟨by have := hstep.1; omega, by have := hstep.2.1; omega, by have := hstep.2.2; omega⟩
        have h2 := hp_inD.2.1; have h3 := hp_inD.2.2
        have hxa := le_abs_self p.1; have hxb := neg_le_abs p.1
        have hya := le_abs_self p.2; have hyb := neg_le_abs p.2
        rw [abs_le] at h2
        unfold p CornerSpec.cellAt specHP at h2 h3 hxa hxb hya hyb
        dsimp only [specHP] at hlt
        cases isPos <;> (simp only [s, ↓reduceIte, Bool.false_eq_true] at h2 h3 hxa hxb hya hyb; push_cast at h2 h3 hxa hxb hya hyb; omega)

/-! ### Single-pass pure-Nat `checkBoxAll`: runs `traceBox 56` ONCE for `initial` + `half_plane`! -/

/-- Shifted knight offsets `(dx+2, dy+2) ∈ [0..4] × [0..4]`. -/
def knightNat : List (ℕ × ℕ) :=
  [(4, 3), (3, 4), (1, 4), (0, 3), (0, 1), (1, 0), (3, 0), (4, 1)]

def checkBoxAll : Bool :=
  let bTr := traceBox 56 baseBox0
  let cTr := traceBox 56 copyBox0
  -- 1. Initial check at t = 16 (on ix, iy in [84..148], i.e. x, y in [-32..32])
  let b16 := bTr.getD 16 (0, 0)
  let c16 := cTr.getD 16 (0, 0)
  let okInitGrid := (List.range 65).all fun rx =>
    let ix := 84 + rx
    (List.range 65).all fun ry =>
      let iy := 84 + ry
      -- 2*x + y >= 0 <-> 2*ix + iy >= 348
      if 2 * ix + iy < 348 then true else
      let idx := iy * boxPitch + ix
      (b16.1.testBit idx == c16.1.testBit idx) &&
      (isBadHoleNat ix iy || (b16.2.testBit idx == c16.2.testBit idx))
  let okInitHoles := ([(112, 125), (115, 120), (116, 123)] : List (ℕ × ℕ)).all fun pr =>
    knightNat.all fun d =>
      let idx := (pr.2 + d.2 - 2) * boxPitch + (pr.1 + d.1 - 2)
      !b16.1.testBit idx && !c16.1.testBit idx && b16.2.testBit idx && c16.2.testBit idx
  -- 2. Half-plane check (s = +1 and s = -1)
  let b48 := bTr.getD 48 (0, 0)
  let c48 := cTr.getD 48 (0, 0)
  let checkDir (isPos : Bool) (S : CornerSpec) : Bool :=
    let bHP0 := packHPFromBoxNat isPos b48
    let cHP0 := packHPFromBoxNat isPos c48
    let bCyc := traceCorner S.mask S.own S.moves 32 bHP0
    let cCyc := traceCorner S.mask S.own S.moves 32 cHP0
    let cycOk := (bCyc.getD 32 (0, 0) == bHP0) && (cCyc.getD 32 (0, 0) == cHP0)
    -- Small n in [0..50]
    let smallOk := (List.range 51).all fun n =>
      (List.range 5).all fun off =>
        let ix := if isPos then 116 + n else 116 - n
        let iy := if isPos then 116 + off - 2 * n else 116 + 2 * n + off
        if isBadHoleNat ix iy then true else
        knightNat.all fun d =>
          -- 2*q.1 + q.2 = off + 2*(d.1-2) + (d.2-2) = off + 2*d.1 + d.2 - 6 < 0 <-> off + 2*d.1 + d.2 < 6
          if 6 ≤ off + 2 * d.1 + d.2 then true else
          let qx := ix + d.1 - 2
          let qy := iy + d.2 - 2
          let ip := iy * boxPitch + ix
          let iq := qy * boxPitch + qx
          let tStart := max 16 (n - 3)
          let tEnd := max 16 (n + 6)
          let okRange := (List.range (tEnd + 1 - tStart)).all fun du =>
            let t := tStart + du
            let bt := bTr.getD t (0, 0)
            let ct := cTr.getD t (0, 0)
            (bt.2.testBit ip && ct.2.testBit ip) || (bt.1.testBit iq == ct.1.testBit iq)
          let bEnd := bTr.getD tEnd (0, 0)
          let cEnd := cTr.getD tEnd (0, 0)
          let okEnd := (bEnd.2.testBit ip && cEnd.2.testBit ip) || (bEnd.2.testBit iq && cEnd.2.testBit iq)
          okRange && okEnd
    -- Large n >= 51: rem = n % 32, du in [0..9] (u = du - 3)
    -- Pure Nat:
    --   if isPos (s=1):
    --     a_p = 2*du + off - 6  (>= 0 iff 2*du + off >= 6)
    --     b_p = 3*du + off - 9  (>= 0 iff 3*du + off >= 9)
    --     a_q = 2*du + off + d.2 - 8
    --     b_q = 3*du + off + d.2 - d.1 - 9
    --   if !isPos (s=-1):
    --     a_p = 2*du - off - 6
    --     b_p = 3*du - off - 9
    --     a_q = 2*du - off - d.2 - 4
    --     b_q = 3*du - off - d.2 + d.1 - 9
    let largeOk := (List.range 32).all fun rem =>
      (List.range 5).all fun off =>
        knightNat.all fun d =>
          if 6 ≤ off + 2 * d.1 + d.2 then true else
          let getBitP (cyc : List (ℕ × ℕ)) (isH : Bool) (du : ℕ) : Bool :=
            let okA := if isPos then 6 ≤ 2 * du + off else 6 + off ≤ 2 * du
            let okB := if isPos then 9 ≤ 3 * du + off else 9 + off ≤ 3 * du
            if !(okA && okB) then false else
            let a := if isPos then 2 * du + off - 6 else 2 * du - off - 6
            let b := if isPos then 3 * du + off - 9 else 3 * du - off - 9
            let phase := (rem + du + 13) % 32
            let st := cyc.getD phase (0, 0)
            (if isH then st.2 else st.1).testBit (a * 34 + b)
          let getBitQ (cyc : List (ℕ × ℕ)) (isH : Bool) (du : ℕ) : Bool :=
            let okA := if isPos then 8 ≤ 2 * du + off + d.2 else 4 + off + d.2 ≤ 2 * du
            let okB := if isPos then 9 + d.1 ≤ 3 * du + off + d.2 else 9 + off + d.2 ≤ 3 * du + d.1
            if !(okA && okB) then false else
            let a := if isPos then 2 * du + off + d.2 - 8 else 2 * du - off - d.2 - 4
            let b := if isPos then 3 * du + off + d.2 - d.1 - 9 else 3 * du + d.1 - off - d.2 - 9
            let phase := (rem + du + 13) % 32
            let st := cyc.getD phase (0, 0)
            (if isH then st.2 else st.1).testBit (a * 34 + b)
          let okRange := (List.range 10).all fun du =>
            (getBitP bCyc true du && getBitP cCyc true du) ||
            (getBitQ bCyc false du == getBitQ cCyc false du)
          let okEnd :=
            (getBitP bCyc true 9 && getBitP cCyc true 9) ||
            (getBitQ bCyc true 9 && getBitQ cCyc true 9)
          okRange && okEnd
    cycOk && smallOk && largeOk
  okInitGrid && okInitHoles && checkDir true specHPPos && checkDir false specHPNeg

set_option maxHeartbeats 4000000 in
lemma boxAll_verified : checkBoxAll = true := by decide +kernel

end BentBox


namespace BentPart3

open BentCore BentCorner BentBox

/-! ### Part A: Unpacking `boxAll_verified` into `initial_agree_16`, `badHole_B_eq`, `straight_edge_ok` -/

lemma copyH_inD_of_not_old {T : ℕ} {t : ℕ} {p : Cell}
    (hnot : (copyBH T 0).2 p = false) (hH : (copyBH T t).2 p = true) :
    inD t p := by
  have hrec : ∀ m : ℕ, (copyBH T m).2 p = true →
      (copyBH T 0).2 p = true ∨
      ∃ w < m, ∃ d ∈ knightList, (copyBH T w).1 (p + d) = true := by
    intro m hm'
    induction m with
    | zero => exact Or.inl hm'
    | succ m ih' =>
      simp only [copyBH, evolve, stepH, Bool.or_eq_true, List.any_eq_true] at hm'
      rcases hm' with hold | ⟨d, hd, hpd⟩
      · rcases ih' hold with h0 | ⟨w, hw, d, hd, hb'⟩
        · exact Or.inl h0
        · exact Or.inr ⟨w, by omega, d, hd, hb'⟩
      · exact Or.inr ⟨m, Nat.lt_succ_self m, d, hd, hpd⟩
  rcases hrec t hH with h0 | ⟨w, hw, d, hd, hb'⟩
  · rw [hnot] at h0; exact Bool.noConfusion h0
  · have hstep := inD_step (copyB_inD T w (p + d) hb') (knightList_neg hd)
    have heq : (p + d) + (-d) = p := by abel
    rw [heq] at hstep
    exact ⟨by have := hstep.1; omega, by have := hstep.2.1; omega, by have := hstep.2.2; omega⟩

lemma copyH_zero_false_of_pos_halfplane {T : ℕ} {p : Cell}
    (h2xy : 0 ≤ 2 * p.1 + p.2) (hne : p ≠ (0, 0)) :
    (copyBH T 0).2 p = false := by
  cases h0 : (copyBH T 0).2 p with
  | false => rfl
  | true =>
    exfalso
    simp only [copyBH, evolve] at h0
    have hbd := baseH_inD T _ h0
    simp only [inD, Prod.fst_add, Prod.snd_add] at hbd
    have h1 : p.1 ≤ 0 := by have := le_trans (le_abs_self _) hbd.1; omega
    have h2 : p.1 + p.2 ≤ 0 := by
      have := le_trans (add_le_add (le_abs_self _) (le_abs_self _)) hbd.2.2; omega
    have hx0 : p.1 = 0 := by omega
    have hy0 : p.2 = 0 := by omega
    exact hne (Prod.ext hx0 hy0)

lemma isBadHoleNat_iff {x y : ℤ} (hx : -116 ≤ x ∧ x ≤ 116) (hy : -116 ≤ y ∧ y ≤ 116) :
    isBadHoleNat (x + 116).toNat (y + 116).toNat = isBadHole (x, y) := by
  unfold isBadHoleNat isBadHole
  by_cases h1 : (x, y) = (-4, 9)
  · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; decide
  · by_cases h2 : (x, y) = (-1, 4)
    · rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; decide
    · by_cases h3 : (x, y) = (0, 7)
      · rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩; decide
      · have a1 : ¬ ((x + 116).toNat = 112 ∧ (y + 116).toNat = 125) := by
          rintro ⟨ha, hb⟩; exact h1 (Prod.ext (by omega) (by omega))
        have a2 : ¬ ((x + 116).toNat = 115 ∧ (y + 116).toNat = 120) := by
          rintro ⟨ha, hb⟩; exact h2 (Prod.ext (by omega) (by omega))
        have a3 : ¬ ((x + 116).toNat = 116 ∧ (y + 116).toNat = 123) := by
          rintro ⟨ha, hb⟩; exact h3 (Prod.ext (by omega) (by omega))
        simp only [h1, h2, h3, or_self, decide_false, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
          beq_eq_false_iff_ne]
        refine ⟨⟨?_, ?_⟩, ?_⟩ <;> tauto

lemma mem_knightNat_of_knightList {d : Cell} (hd : d ∈ knightList) :
    ((d.1 + 2).toNat, (d.2 + 2).toNat) ∈ knightNat := by
  simp only [knightList, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

lemma initial_agree_16 {k : ℕ} (hk : 7 ≤ k) (p : Cell) (h2xy : 0 ≤ 2 * p.1 + p.2) :
    (baseBH 16).1 p = (copyBH (2 ^ k) 16).1 p ∧
    (isBadHole p = false → (baseBH 16).2 p = (copyBH (2 ^ k) 16).2 p) := by
  by_cases hD : inD 16 p
  · rcases p with ⟨x, y⟩
    have ⟨hx16, hy16, _⟩ := hD
    dsimp only at hx16 hy16
    rw [abs_le] at hx16 hy16
    have hv := boxAll_verified
    unfold checkBoxAll at hv
    simp only [Bool.and_eq_true] at hv
    have hgrid := hv.1.1.1
    rw [traceBox_getD 56 baseBox0 16 (by decide), traceBox_getD 56 copyBox0 16 (by decide)] at hgrid
    set rx : ℕ := (x + 32).toNat
    set ry : ℕ := (y + 32).toNat
    have hrx : rx < 65 := by unfold rx; omega
    have hry : ry < 65 := by unfold ry; omega
    have h1 := List.all_eq_true.mp hgrid rx (List.mem_range.mpr hrx)
    have h2 := List.all_eq_true.mp h1 ry (List.mem_range.mpr hry)
    have hix : 84 + rx = (x + 116).toNat := by unfold rx; omega
    have hiy : 84 + ry = (y + 116).toNat := by unfold ry; omega
    have hge : ¬ (2 * (84 + rx) + (84 + ry) < 348) := by omega
    simp only [hge, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h2
    have hidx : (84 + ry) * boxPitch + (84 + rx) = boxIdx (x, y) := by
      unfold boxIdx boxOff; rw [hix, hiy]
    rw [hidx] at h2
    have hb16 := baseBox_matches 16 (by decide)
    have hc16 := copyBox_matches hk 16 (by decide)
    have hp56 : inD 56 (x, y) := by
      obtain ⟨a, b, c⟩ := hD; exact ⟨by omega, by omega, by omega⟩
    rw [hb16.2.1 x y (by omega) (by omega) (by omega) (by omega),
        hc16.2.1 x y (by omega) (by omega) (by omega) (by omega),
        hb16.2.2 (x, y) hp56, hc16.2.2 (x, y) hp56] at h2
    refine ⟨h2.1, fun hnb => ?_⟩
    rw [hix, hiy, isBadHoleNat_iff (by omega) (by omega), hnb] at h2
    rcases h2.2 with hf | heq
    · exact Bool.noConfusion hf
    · exact heq
  · have hbB : (baseBH 16).1 p = false := by
      cases hv : (baseBH 16).1 p with | false => rfl | true => exact (hD (baseB_inD 16 p hv)).elim
    have hcB : (copyBH (2 ^ k) 16).1 p = false := by
      cases hv : (copyBH (2 ^ k) 16).1 p with | false => rfl | true => exact (hD (copyB_inD (2 ^ k) 16 p hv)).elim
    have hbH : (baseBH 16).2 p = false := by
      cases hv : (baseBH 16).2 p with | false => rfl | true => exact (hD (baseH_inD 16 p hv)).elim
    have hne : p ≠ (0, 0) := by
      rintro rfl; apply hD; unfold inD; decide
    have hcH : (copyBH (2 ^ k) 16).2 p = false := by
      cases hv : (copyBH (2 ^ k) 16).2 p with
      | false => rfl
      | true => exact (hD (copyH_inD_of_not_old (copyH_zero_false_of_pos_halfplane h2xy hne) hv)).elim
    exact ⟨hbB.trans hcB.symm, fun _ => hbH.trans hcH.symm⟩

lemma badHole_nbrs_dead {k : ℕ} (hk : 7 ≤ k) (p : Cell) (hbad : isBadHole p = true)
    (d : Cell) (hd : d ∈ knightList) :
    ∀ t ≥ 16, (baseBH t).1 (p + d) = false ∧ (copyBH (2 ^ k) t).1 (p + d) = false := by
  have hv := boxAll_verified
  unfold checkBoxAll at hv
  simp only [Bool.and_eq_true] at hv
  have hholes := hv.1.1.2
  rw [traceBox_getD 56 baseBox0 16 (by decide), traceBox_getD 56 copyBox0 16 (by decide)] at hholes
  have hpr_mem : ((p.1 + 116).toNat, (p.2 + 116).toNat) ∈ ([(112, 125), (115, 120), (116, 123)] : List (ℕ × ℕ)) := by
    unfold isBadHole at hbad
    rw [decide_eq_true_eq] at hbad
    rcases hbad with rfl | rfl | rfl <;> decide
  have h1 := List.all_eq_true.mp hholes _ hpr_mem
  have h2 := List.all_eq_true.mp h1 _ (mem_knightNat_of_knightList hd)
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h2
  have hp_bnd : -10 ≤ p.1 ∧ p.1 ≤ 10 ∧ -10 ≤ p.2 ∧ p.2 ≤ 10 := by
    unfold isBadHole at hbad; rw [decide_eq_true_eq] at hbad
    rcases hbad with rfl | rfl | rfl <;> decide
  have hd_bnd := knight_delta hd
  have hdx := abs_le.mp hd_bnd.1
  have hdy := abs_le.mp hd_bnd.2.1
  have hidx : ((p.2 + 116).toNat + (d.2 + 2).toNat - 2) * boxPitch +
      ((p.1 + 116).toNat + (d.1 + 2).toNat - 2) = boxIdx (p + d) := by
    unfold boxIdx boxOff boxPitch; simp only [Prod.fst_add, Prod.snd_add]; omega
  rw [hidx] at h2
  have hb16 := baseBox_matches 16 (by decide)
  have hc16 := copyBox_matches hk 16 (by decide)
  have hq56 : inD 56 (p + d) := by
    unfold inD; simp only [Prod.fst_add, Prod.snd_add]
    have a1 : |p.1 + d.1| ≤ 12 := by rw [abs_le]; omega
    have a2 : |p.2 + d.2| ≤ 12 := by rw [abs_le]; omega
    exact ⟨by omega, by omega, by omega⟩
  have hqb := hb16.2.1 (p + d).1 (p + d).2 (by simp only [Prod.fst_add]; omega) (by simp only [Prod.fst_add]; omega)
    (by simp only [Prod.snd_add]; omega) (by simp only [Prod.snd_add]; omega)
  have hqc := hc16.2.1 (p + d).1 (p + d).2 (by simp only [Prod.fst_add]; omega) (by simp only [Prod.fst_add]; omega)
    (by simp only [Prod.snd_add]; omega) (by simp only [Prod.snd_add]; omega)
  rw [Prod.mk.eta] at hqb hqc
  rw [hqb, hqc, hb16.2.2 _ hq56, hc16.2.2 _ hq56] at h2
  intro t ht
  by_cases heq : t = 16
  · subst heq; exact ⟨h2.1.1.1, h2.1.1.2⟩
  · exact ⟨evolve_B_false_of_H _ _ (by omega) _ h2.1.2,
           evolve_B_false_of_H _ _ (by omega) _ h2.2⟩

lemma badHole_B_eq {k : ℕ} (hk : 7 ≤ k) (p : Cell) (hbad : isBadHole p = true) :
    ∀ t ≥ 16, (baseBH t).1 p = (copyBH (2 ^ k) t).1 p := by
  intro t ht
  by_cases ht16 : t = 16
  · subst ht16
    have h2xy : 0 ≤ 2 * p.1 + p.2 := by
      unfold isBadHole at hbad; rw [decide_eq_true_eq] at hbad
      rcases hbad with rfl | rfl | rfl <;> decide
    exact (initial_agree_16 hk p h2xy).1
  · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    have ht'16 : 16 ≤ t' := by omega
    have hzero : ∀ B : Cell → Bool, (∀ d ∈ knightList, B (p + d) = false) → hitCount B p = 0 := by
      intro B hB
      unfold hitCount
      have hempty : knightList.filter (fun d => B (p + d)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro d hd hbd; rw [hB d hd] at hbd; exact Bool.noConfusion hbd
      rw [hempty]; rfl
    have hb0 : hitCount (baseBH t').1 p = 0 :=
      hzero _ (fun d hd => (badHole_nbrs_dead hk p hbad d hd t' ht'16).1)
    have hc0 : hitCount (copyBH (2 ^ k) t').1 p = 0 :=
      hzero _ (fun d hd => (badHole_nbrs_dead hk p hbad d hd t' ht'16).2)
    have h1 : (baseBH (t' + 1)).1 p = (!(baseBH t').2 p && decide (hitCount (baseBH t').1 p = 1)) := rfl
    have h2 : (copyBH (2 ^ k) (t' + 1)).1 p = (!(copyBH (2 ^ k) t').2 p && decide (hitCount (copyBH (2 ^ k) t').1 p = 1)) := rfl
    rw [h1, h2, hb0, hc0]; simp

/-! ### Part B: Unpacking `checkDir` into `straight_edge_ok` -/

lemma hp_cycle_eq (isPos : Bool) (isCopy : Bool) :
    let s : ℤ := if isPos then 1 else -1
    let hs : s = 1 ∨ s = -1 := by cases isPos <;> simp [s]
    let S := specHP s hs
    let st48 := packHPFromBoxNat isPos (iterBox 48 (if isCopy then copyBox0 else baseBox0))
    iterCorner S.mask S.own S.moves 32 st48 = st48 := by
  have hv := boxAll_verified
  unfold checkBoxAll at hv
  simp only [Bool.and_eq_true, beq_iff_eq] at hv
  cases isPos with
  | true =>
    have hpos := hv.1.2.1.1
    rw [traceBox_getD 56 baseBox0 48 (by decide), traceBox_getD 56 copyBox0 48 (by decide)] at hpos
    rw [traceCorner_getD _ _ _ 32 _ 32 le_rfl, traceCorner_getD _ _ _ 32 _ 32 le_rfl] at hpos
    cases isCopy
    · exact hpos.1
    · exact hpos.2
  | false =>
    have hneg := hv.2.1.1
    rw [traceBox_getD 56 baseBox0 48 (by decide), traceBox_getD 56 copyBox0 48 (by decide)] at hneg
    rw [traceCorner_getD _ _ _ 32 _ 32 le_rfl, traceCorner_getD _ _ _ 32 _ 32 le_rfl] at hneg
    cases isCopy
    · exact hneg.1
    · exact hneg.2

lemma hp_eval_large (isPos : Bool) {k : ℕ} (hk : 7 ≤ k) (isCopy : Bool)
    {n : ℕ} (hn : 51 ≤ n) {off : ℕ} (hoff : off ≤ 4) {du : ℕ} (hdu : du ≤ 9)
    {dx dy : ℤ} (hdx : |dx| ≤ 2) (hdy : |dy| ≤ 2) (_hdxy : |dx| + |dy| ≤ 3) :
    let s : ℤ := if isPos then 1 else -1
    let hs : s = 1 ∨ s = -1 := by cases isPos <;> simp [s]
    let S := specHP s hs
    let st48 := packHPFromBoxNat isPos (iterBox 48 (if isCopy then copyBox0 else baseBox0))
    let cyc := traceCorner S.mask S.own S.moves 32 st48
    let BH := if isCopy then copyBH (2 ^ k) else baseBH
    let t : ℕ := n + du - 3
    let u : ℤ := (du : ℤ) - 3
    let p : Cell := (s * (n : ℤ) + dx, -2 * s * (n : ℤ) + (off : ℤ) + dy)
    let a : ℤ := 2 * u + s * ((off : ℤ) + dy)
    let b : ℤ := 3 * u + s * ((off : ℤ) + dy - dx)
    let phase : ℕ := (n % 32 + du + 13) % 32
    let getB := if a < 0 ∨ b < 0 then false else (cyc.getD phase (0, 0)).1.testBit (a.toNat * 34 + b.toNat)
    let getH := if a < 0 ∨ b < 0 then false else (cyc.getD phase (0, 0)).2.testBit (a.toNat * 34 + b.toNat)
    getB = (BH t).1 p ∧ getH = (BH t).2 p := by
  intro s hs S st48 cyc BH t u p a b phase getB getH
  have hdx' := abs_le.mp hdx
  have hdy' := abs_le.mp hdy
  have ht_ge : 48 ≤ t := by unfold t; omega
  have ht_z : (t : ℤ) = (n : ℤ) + u := by unfold t u; omega
  have ha_le : a ≤ 20 := by
    unfold a u; cases isPos <;> (simp only [s, ↓reduceIte, Bool.false_eq_true]; omega)
  have hb_le : b ≤ 26 := by
    unfold b u; cases isPos <;> (simp only [s, ↓reduceIte, Bool.false_eq_true]; omega)
  by_cases hneg : a < 0 ∨ b < 0
  · simp only [getB, getH, hneg, ↓reduceIte]
    have hnotD : ¬ inD t p := by
      intro hD
      obtain ⟨h1, h2, h3⟩ := hD
      have h2' := abs_le.mp h2
      have hxa := le_abs_self p.1; have hxb := neg_le_abs p.1
      have hya := le_abs_self p.2; have hyb := neg_le_abs p.2
      unfold p at h1 h2' h3 hxa hxb hya hyb
      unfold a b u at hneg
      cases isPos <;> (simp only [s, ↓reduceIte, Bool.false_eq_true] at h1 h2' h3 hxa hxb hya hyb hneg; omega)
    have hB0 : (BH t).1 p = false := by
      cases hv : (BH t).1 p with
      | false => rfl
      | true =>
        exfalso; apply hnotD
        cases isCopy with
        | false => exact baseB_inD t p hv
        | true => exact copyB_inD (2 ^ k) t p hv
    have hH0 : (BH t).2 p = false := by
      cases hv : (BH t).2 p with
      | false => rfl
      | true =>
        exfalso; apply hnotD
        cases isCopy with
        | false => exact baseH_inD t p hv
        | true =>
          have hp_not_old : (copyBH (2 ^ k) 0).2 p = false := by
            cases h0 : (copyBH (2 ^ k) 0).2 p with
            | false => rfl
            | true =>
              exfalso
              simp only [copyBH, evolve] at h0
              have hbd := baseH_inD (2 ^ k) _ h0
              simp only [inD, Prod.fst_add, Prod.snd_add] at hbd
              have h1 : p.1 ≤ 0 := by have := le_trans (le_abs_self _) hbd.1; omega
              have h2 : p.1 + p.2 ≤ 0 := by
                have := le_trans (add_le_add (le_abs_self _) (le_abs_self _)) hbd.2.2; omega
              unfold p at h1 h2
              cases isPos <;> (simp only [s, ↓reduceIte, Bool.false_eq_true] at h1 h2; omega)
          exact copyH_inD_of_not_old hp_not_old hv
    exact ⟨hB0.symm, hH0.symm⟩
  · simp only [getB, getH, hneg, ↓reduceIte]
    have ha0 : 0 ≤ a := by omega
    have hb0 : 0 ≤ b := by omega
    have hphase_eq : phase = (t - 48) % 32 := by
      unfold phase t; omega
    have hphase_le : phase ≤ 32 := by unfold phase; omega
    have hper := iterCorner_periodic (mask := S.mask) (own := S.own) (moves := S.moves)
      (st := st48) (r := 0) (per := 32) (by decide)
      (by simpa [iterCorner] using hp_cycle_eq isPos isCopy) (t - 48) (Nat.zero_le _)
    simp only [Nat.zero_add, Nat.sub_zero] at hper
    have hm := (hp_matches_ge48 isPos hk isCopy t ht_ge).2 a.toNat b.toNat
      (by dsimp only [specHP]; omega) (by dsimp only [specHP]; omega)
    have hpitch : S.pitch = 34 := rfl
    change (iterCorner S.mask S.own S.moves (t - 48) st48).1.testBit (a.toNat * S.pitch + b.toNat) = (BH t).1 (S.cellAt t a.toNat b.toNat) ∧
           (iterCorner S.mask S.own S.moves (t - 48) st48).2.testBit (a.toNat * S.pitch + b.toNat) = (BH t).2 (S.cellAt t a.toNat b.toNat) at hm
    rw [hpitch, hper, ← hphase_eq, ← traceCorner_getD S.mask S.own S.moves 32 st48 phase hphase_le] at hm
    have hcell : S.cellAt t a.toNat b.toNat = p := by
      unfold S CornerSpec.cellAt specHP p
      have haz : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha0
      have hbz : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hb0
      rw [haz, hbz, ht_z]
      unfold a b
      cases isPos <;> (simp only [s, ↓reduceIte, Bool.false_eq_true]; apply Prod.ext <;> dsimp only <;> ring)
    rw [hcell] at hm
    exact hm

lemma straight_edge_ok {k : ℕ} (hk : 7 ≤ k) (t : ℕ) (ht : 16 ≤ t) (p : Cell)
    (h2xy : 0 ≤ 2 * p.1 + p.2) (hnb : isBadHole p = false)
    (d : Cell) (hd : d ∈ knightList) (hout : 2 * (p + d).1 + (p + d).2 < 0) :
    ((baseBH t).2 p = true ∧ (copyBH (2 ^ k) t).2 p = true) ∨
      (baseBH t).1 (p + d) = (copyBH (2 ^ k) t).1 (p + d) := by
  have hd_bnd := knight_delta hd
  have hdx := abs_le.mp hd_bnd.1
  have hdy := abs_le.mp hd_bnd.2.1
  have hoff_bnd : 0 ≤ 2 * p.1 + p.2 ∧ 2 * p.1 + p.2 ≤ 4 := by
    have h1 := neg_le_abs d.1
    have h2 := neg_le_abs d.2
    simp only [Prod.fst_add, Prod.snd_add] at hout
    omega
  set off : ℕ := (2 * p.1 + p.2).toNat
  have hoff_le : off ≤ 4 := by omega
  have hoff_z : (off : ℤ) = 2 * p.1 + p.2 := by omega
  have hsgn : (decide (0 ≤ p.1) = true → 0 ≤ p.1) ∧ (decide (0 ≤ p.1) = false → p.1 < 0) := by
    constructor <;> intro h
    · exact of_decide_eq_true h
    · have := of_decide_eq_false h; omega
  generalize decide (0 ≤ p.1) = isPos at hsgn
  set s : ℤ := if isPos then 1 else -1
  set n : ℕ := p.1.natAbs
  have hp_eq : p = (s * (n : ℤ), -2 * s * (n : ℤ) + (off : ℤ)) := by
    have hp1 : p.1 = s * (n : ℤ) := by
      cases isPos with
      | true => have := hsgn.1 rfl; simp only [s, ↓reduceIte]; unfold n; omega
      | false => have := hsgn.2 rfl; simp only [s, Bool.false_eq_true, ↓reduceIte]; unfold n; omega
    have hp2 : -2 * s * (n : ℤ) = -2 * p.1 := by rw [hp1]; ring
    exact Prod.ext hp1 (by omega)
  have hq_eq : p + d = (s * (n : ℤ) + d.1, -2 * s * (n : ℤ) + (off : ℤ) + d.2) := by
    rw [hp_eq]; apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
  set d1 : ℕ := (d.1 + 2).toNat
  set d2 : ℕ := (d.2 + 2).toNat
  have hd1z : (d1 : ℤ) = d.1 + 2 := by unfold d1; omega
  have hd2z : (d2 : ℤ) = d.2 + 2 := by unfold d2; omega
  have hd_nat : (d1, d2) ∈ knightNat := mem_knightNat_of_knightList hd
  have hcond_d : ¬ (6 ≤ off + 2 * d1 + d2) := by
    simp only [Prod.fst_add, Prod.snd_add] at hout; omega
  -- Case 1: t < n - 3 -> q is outside D_t!
  by_cases hEarly : (t : ℤ) < (n : ℤ) - 3
  · right
    have hq_out : ¬ inD t (p + d) := by
      intro hD
      have h2 := abs_le.mp hD.2.1
      rw [hq_eq] at h2; dsimp only at h2
      cases isPos with
      | true => simp only [s, ↓reduceIte] at h2; omega
      | false => simp only [s, Bool.false_eq_true, ↓reduceIte] at h2; omega
    have hb0 : (baseBH t).1 (p + d) = false := by
      cases hv : (baseBH t).1 (p + d) with | false => rfl | true => exact (hq_out (baseB_inD t _ hv)).elim
    have hc0 : (copyBH (2 ^ k) t).1 (p + d) = false := by
      cases hv : (copyBH (2 ^ k) t).1 (p + d) with | false => rfl | true => exact (hq_out (copyB_inD (2 ^ k) t _ hv)).elim
    exact hb0.trans hc0.symm
  -- Unpack checkBoxAll
  have hv := boxAll_verified
  unfold checkBoxAll at hv
  simp only [Bool.and_eq_true] at hv
  by_cases hSmall : n ≤ 50
  · -- Small n <= 50: use smallOk from checkDir
    have hdir : ((List.range 51).all fun n =>
      (List.range 5).all fun off =>
        let ix := if isPos then 116 + n else 116 - n
        let iy := if isPos then 116 + off - 2 * n else 116 + 2 * n + off
        if isBadHoleNat ix iy then true else
        knightNat.all fun d =>
          if 6 ≤ off + 2 * d.1 + d.2 then true else
          let qx := ix + d.1 - 2
          let qy := iy + d.2 - 2
          let ip := iy * boxPitch + ix
          let iq := qy * boxPitch + qx
          let tStart := max 16 (n - 3)
          let tEnd := max 16 (n + 6)
          let okRange := (List.range (tEnd + 1 - tStart)).all fun du =>
            let t := tStart + du
            let bt := (traceBox 56 baseBox0).getD t (0, 0)
            let ct := (traceBox 56 copyBox0).getD t (0, 0)
            (bt.2.testBit ip && ct.2.testBit ip) || (bt.1.testBit iq == ct.1.testBit iq)
          let bEnd := (traceBox 56 baseBox0).getD tEnd (0, 0)
          let cEnd := (traceBox 56 copyBox0).getD tEnd (0, 0)
          let okEnd := (bEnd.2.testBit ip && cEnd.2.testBit ip) || (bEnd.2.testBit iq && cEnd.2.testBit iq)
          okRange && okEnd) = true := by
      cases isPos
      · exact hv.2.1.2
      · exact hv.1.2.1.2
    have h1 := List.all_eq_true.mp hdir n (List.mem_range.mpr (by omega))
    have h2 := List.all_eq_true.mp h1 off (List.mem_range.mpr (by omega))
    have hix_eq : (if isPos then 116 + n else 116 - n) = (p.1 + 116).toNat := by
      rw [hp_eq]; dsimp only; cases isPos <;> (simp only [s, ↓reduceIte, Bool.false_eq_true]; omega)
    have hiy_eq : (if isPos then 116 + off - 2 * n else 116 + 2 * n + off) = (p.2 + 116).toNat := by
      rw [hp_eq]; dsimp only; cases isPos <;> (simp only [s, ↓reduceIte, Bool.false_eq_true]; omega)
    have hp56 : inD 56 p := by
      rw [hp_eq]; unfold inD; dsimp only
      cases isPos with
      | true =>
        simp only [s, ↓reduceIte]
        have a1 : |(1 : ℤ) * (n : ℤ)| ≤ 50 := by rw [abs_le]; omega
        have a2 : |-2 * (1 : ℤ) * (n : ℤ) + (off : ℤ)| ≤ 104 := by rw [abs_le]; omega
        exact ⟨by omega, by omega, by omega⟩
      | false =>
        simp only [s, Bool.false_eq_true, ↓reduceIte]
        have a1 : |(-1 : ℤ) * (n : ℤ)| ≤ 50 := by rw [abs_le]; omega
        have a2 : |-2 * (-1 : ℤ) * (n : ℤ) + (off : ℤ)| ≤ 104 := by rw [abs_le]; omega
        exact ⟨by omega, by omega, by omega⟩
    have hp_box : -116 ≤ p.1 ∧ p.1 ≤ 116 ∧ -116 ≤ p.2 ∧ p.2 ≤ 116 := by
      obtain ⟨a, b, _⟩ := hp56; rw [abs_le] at a b; omega
    have hq56 : inD 56 (p + d) := by
      rw [hq_eq]; unfold inD; dsimp only
      cases isPos with
      | true =>
        simp only [s, ↓reduceIte]
        have a1 : |(1 : ℤ) * (n : ℤ) + d.1| ≤ 52 := by rw [abs_le]; omega
        have a2 : |-2 * (1 : ℤ) * (n : ℤ) + (off : ℤ) + d.2| ≤ 106 := by rw [abs_le]; omega
        exact ⟨by omega, by omega, by omega⟩
      | false =>
        simp only [s, Bool.false_eq_true, ↓reduceIte]
        have a1 : |(-1 : ℤ) * (n : ℤ) + d.1| ≤ 52 := by rw [abs_le]; omega
        have a2 : |-2 * (-1 : ℤ) * (n : ℤ) + (off : ℤ) + d.2| ≤ 106 := by rw [abs_le]; omega
        exact ⟨by omega, by omega, by omega⟩
    have hq_box : -116 ≤ (p + d).1 ∧ (p + d).1 ≤ 116 ∧ -116 ≤ (p + d).2 ∧ (p + d).2 ≤ 116 := by
      obtain ⟨a, b, _⟩ := hq56; rw [abs_le] at a b; omega
    have hnb_nat : isBadHoleNat (if isPos then 116 + n else 116 - n)
        (if isPos then 116 + off - 2 * n else 116 + 2 * n + off) = false := by
      rw [hix_eq, hiy_eq, isBadHoleNat_iff ⟨hp_box.1, hp_box.2.1⟩ ⟨hp_box.2.2.1, hp_box.2.2.2⟩, Prod.mk.eta, hnb]
    dsimp only at h2
    rw [hnb_nat] at h2
    simp only [Bool.false_eq_true, ↓reduceIte] at h2
    have h3 := List.all_eq_true.mp h2 (d1, d2) hd_nat
    simp only [hcond_d, ↓reduceIte, Bool.and_eq_true] at h3
    have hip_eq : (if isPos then 116 + off - 2 * n else 116 + 2 * n + off) * boxPitch +
        (if isPos then 116 + n else 116 - n) = boxIdx p := by
      rw [hix_eq, hiy_eq]; rfl
    have hiq_eq : ((if isPos then 116 + off - 2 * n else 116 + 2 * n + off) + d2 - 2) * boxPitch +
        ((if isPos then 116 + n else 116 - n) + d1 - 2) = boxIdx (p + d) := by
      rw [hix_eq, hiy_eq]; unfold boxIdx boxOff boxPitch; simp only [Prod.fst_add, Prod.snd_add]; omega
    rw [hip_eq, hiq_eq] at h3
    set tStart := max 16 (n - 3)
    set tEnd := max 16 (n + 6)
    have htEnd56 : tEnd ≤ 56 := by unfold tEnd; omega
    by_cases hIn : t ≤ tEnd
    · have hdu : t - tStart < tEnd + 1 - tStart := by unfold tStart tEnd; omega
      have h4 := List.all_eq_true.mp h3.1 (t - tStart) (List.mem_range.mpr hdu)
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h4
      have hteq : tStart + (t - tStart) = t := by unfold tStart; omega
      rw [hteq, traceBox_getD 56 baseBox0 t (by omega), traceBox_getD 56 copyBox0 t (by omega)] at h4
      have hb := baseBox_matches t (by omega)
      have hc := copyBox_matches hk t (by omega)
      rw [hb.2.2 p hp56, hc.2.2 p hp56] at h4
      have hqb1 := hb.2.1 (p + d).1 (p + d).2 hq_box.1 hq_box.2.1 hq_box.2.2.1 hq_box.2.2.2
      have hqc1 := hc.2.1 (p + d).1 (p + d).2 hq_box.1 hq_box.2.1 hq_box.2.2.1 hq_box.2.2.2
      rw [Prod.mk.eta] at hqb1 hqc1
      rw [hqb1, hqc1] at h4
      exact h4
    · have hEnd := h3.2
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hEnd
      rw [traceBox_getD 56 baseBox0 tEnd htEnd56, traceBox_getD 56 copyBox0 tEnd htEnd56] at hEnd
      have hb := baseBox_matches tEnd htEnd56
      have hc := copyBox_matches hk tEnd htEnd56
      rw [hb.2.2 p hp56, hc.2.2 p hp56, hb.2.2 (p + d) hq56, hc.2.2 (p + d) hq56] at hEnd
      rcases hEnd with ⟨hp1, hp2⟩ | ⟨hq1, hq2⟩
      · left; exact ⟨evolve_H_mono _ _ (by omega) p hp1, evolve_H_mono _ _ (by omega) p hp2⟩
      · right
        have hb0 : (baseBH t).1 (p + d) = false :=
          evolve_B_false_of_H _ _ (by unfold tEnd at hIn; omega) (p + d) hq1
        have hc0 : (copyBH (2 ^ k) t).1 (p + d) = false :=
          evolve_B_false_of_H _ _ (by unfold tEnd at hIn; omega) (p + d) hq2
        exact hb0.trans hc0.symm
  · -- Large n >= 51: use largeOk from checkDir
    have hn51 : 51 ≤ n := by omega
    have hs_pf : s = 1 ∨ s = -1 := by cases isPos <;> simp [s]
    set S := specHP s hs_pf
    have hdir : ((List.range 32).all fun rem =>
      (List.range 5).all fun off =>
        knightNat.all fun d =>
          if 6 ≤ off + 2 * d.1 + d.2 then true else
          let bCyc := traceCorner S.mask S.own S.moves 32 (packHPFromBoxNat isPos ((traceBox 56 baseBox0).getD 48 (0, 0)))
          let cCyc := traceCorner S.mask S.own S.moves 32 (packHPFromBoxNat isPos ((traceBox 56 copyBox0).getD 48 (0, 0)))
          let getBitP (cyc : List (ℕ × ℕ)) (isH : Bool) (du : ℕ) : Bool :=
            let okA := if isPos then 6 ≤ 2 * du + off else 6 + off ≤ 2 * du
            let okB := if isPos then 9 ≤ 3 * du + off else 9 + off ≤ 3 * du
            if !(okA && okB) then false else
            let a := if isPos then 2 * du + off - 6 else 2 * du - off - 6
            let b := if isPos then 3 * du + off - 9 else 3 * du - off - 9
            let phase := (rem + du + 13) % 32
            let st := cyc.getD phase (0, 0)
            (if isH then st.2 else st.1).testBit (a * 34 + b)
          let getBitQ (cyc : List (ℕ × ℕ)) (isH : Bool) (du : ℕ) : Bool :=
            let okA := if isPos then 8 ≤ 2 * du + off + d.2 else 4 + off + d.2 ≤ 2 * du
            let okB := if isPos then 9 + d.1 ≤ 3 * du + off + d.2 else 9 + off + d.2 ≤ 3 * du + d.1
            if !(okA && okB) then false else
            let a := if isPos then 2 * du + off + d.2 - 8 else 2 * du - off - d.2 - 4
            let b := if isPos then 3 * du + off + d.2 - d.1 - 9 else 3 * du + d.1 - off - d.2 - 9
            let phase := (rem + du + 13) % 32
            let st := cyc.getD phase (0, 0)
            (if isH then st.2 else st.1).testBit (a * 34 + b)
          let okRange := (List.range 10).all fun du =>
            (getBitP bCyc true du && getBitP cCyc true du) ||
            (getBitQ bCyc false du == getBitQ cCyc false du)
          let okEnd :=
            (getBitP bCyc true 9 && getBitP cCyc true 9) ||
            (getBitQ bCyc true 9 && getBitQ cCyc true 9)
          okRange && okEnd) = true := by
      cases isPos
      · exact hv.2.2
      · exact hv.1.2.2
    have h1 := List.all_eq_true.mp hdir (n % 32) (List.mem_range.mpr (Nat.mod_lt n (by decide)))
    have h2 := List.all_eq_true.mp h1 off (List.mem_range.mpr (by omega))
    have h3 := List.all_eq_true.mp h2 (d1, d2) hd_nat
    simp only [hcond_d, ↓reduceIte, Bool.and_eq_true] at h3
    rw [traceBox_getD 56 baseBox0 48 (by decide), traceBox_getD 56 copyBox0 48 (by decide)] at h3
    have hgetP : ∀ (isCopy : Bool) (isH : Bool) (du : ℕ), du ≤ 9 →
        let st48 := packHPFromBoxNat isPos (iterBox 48 (if isCopy then copyBox0 else baseBox0))
        let cyc := traceCorner S.mask S.own S.moves 32 st48
        let okA : Bool := if isPos then decide (6 ≤ 2 * du + off) else decide (6 + off ≤ 2 * du)
        let okB : Bool := if isPos then decide (9 ≤ 3 * du + off) else decide (9 + off ≤ 3 * du)
        (if !(okA && okB) then false else
          let a := if isPos then 2 * du + off - 6 else 2 * du - off - 6
          let b := if isPos then 3 * du + off - 9 else 3 * du - off - 9
          let phase := (n % 32 + du + 13) % 32
          let st := cyc.getD phase (0, 0)
          (if isH then st.2 else st.1).testBit (a * 34 + b)) =
        (let BH := if isCopy then copyBH (2 ^ k) else baseBH
         let st := BH (n + du - 3)
         if isH then st.2 p else st.1 p) := by
      intro isCopy isH du hdu
      have hev := hp_eval_large isPos hk isCopy hn51 hoff_le hdu (dx := 0) (dy := 0)
        (by decide) (by decide) (by decide)
      have hp0 : (s * (n : ℤ) + 0, -2 * s * (n : ℤ) + (off : ℤ) + 0) = p := by rw [hp_eq]; simp
      dsimp only at hev
      rw [hp0] at hev
      have hcond : (!(if isPos then decide (6 ≤ 2 * du + off) else decide (6 + off ≤ 2 * du)) ||
          !(if isPos then decide (9 ≤ 3 * du + off) else decide (9 + off ≤ 3 * du))) =
          decide (2 * ((du : ℤ) - 3) + s * ((off : ℤ) + 0) < 0 ∨
                  3 * ((du : ℤ) - 3) + s * ((off : ℤ) + 0 - 0) < 0) := by
        cases isPos
        · simp only [s, ↓reduceIte, Bool.false_eq_true]
          by_cases hA : 6 + off ≤ 2 * du <;> by_cases hB : 9 + off ≤ 3 * du <;>
            simp only [hA, hB, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.true_or, Bool.false_or] <;>
            (first | exact (decide_eq_true (by omega)).symm | exact (decide_eq_false (by omega)).symm)
        · simp only [s, ↓reduceIte, Bool.false_eq_true]
          by_cases hA : 6 ≤ 2 * du + off <;> by_cases hB : 9 ≤ 3 * du + off <;>
            simp only [hA, hB, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.true_or, Bool.false_or] <;>
            (first | exact (decide_eq_true (by omega)).symm | exact (decide_eq_false (by omega)).symm)
      by_cases hneg : 2 * ((du : ℤ) - 3) + s * ((off : ℤ) + 0) < 0 ∨
          3 * ((du : ℤ) - 3) + s * ((off : ℤ) + 0 - 0) < 0
      · have htrue : (!((if isPos then decide (6 ≤ 2 * du + off) else decide (6 + off ≤ 2 * du)) &&
            (if isPos then decide (9 ≤ 3 * du + off) else decide (9 + off ≤ 3 * du)))) = true := by
          rw [Bool.not_and, hcond]; exact decide_eq_true hneg
        dsimp only
        rw [htrue]; simp only [↓reduceIte]
        have hneg' : 2 * ((du : ℤ) - 3) + (if isPos = true then (1 : ℤ) else -1) * ((off : ℤ) + 0) < 0 ∨
            3 * ((du : ℤ) - 3) + (if isPos = true then (1 : ℤ) else -1) * ((off : ℤ) + 0 - 0) < 0 := hneg
        simp only [hneg', ↓reduceIte] at hev
        cases isH
        · exact hev.1
        · exact hev.2
      · have hfalse : (!((if isPos then decide (6 ≤ 2 * du + off) else decide (6 + off ≤ 2 * du)) &&
            (if isPos then decide (9 ≤ 3 * du + off) else decide (9 + off ≤ 3 * du)))) = false := by
          rw [Bool.not_and, hcond]; exact decide_eq_false hneg
        dsimp only
        rw [hfalse]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hneg' : ¬ (2 * ((du : ℤ) - 3) + (if isPos = true then (1 : ℤ) else -1) * ((off : ℤ) + 0) < 0 ∨
            3 * ((du : ℤ) - 3) + (if isPos = true then (1 : ℤ) else -1) * ((off : ℤ) + 0 - 0) < 0) := hneg
        simp only [hneg', ↓reduceIte] at hev
        have ha_eq : (if isPos then 2 * du + off - 6 else 2 * du - off - 6) =
            (2 * ((du : ℤ) - 3) + s * ((off : ℤ) + 0)).toNat := by
          cases isPos <;> (simp only [s, ↓reduceIte, Bool.false_eq_true] at hneg ⊢; omega)
        have hb_eq : (if isPos then 3 * du + off - 9 else 3 * du - off - 9) =
            (3 * ((du : ℤ) - 3) + s * ((off : ℤ) + 0 - 0)).toNat := by
          cases isPos <;> (simp only [s, ↓reduceIte, Bool.false_eq_true] at hneg ⊢; omega)
        rw [ha_eq, hb_eq]
        cases isH
        · exact hev.1
        · exact hev.2
    have hgetQ : ∀ (isCopy : Bool) (isH : Bool) (du : ℕ), du ≤ 9 →
        let st48 := packHPFromBoxNat isPos (iterBox 48 (if isCopy then copyBox0 else baseBox0))
        let cyc := traceCorner S.mask S.own S.moves 32 st48
        let okA : Bool := if isPos then decide (8 ≤ 2 * du + off + d2) else decide (4 + off + d2 ≤ 2 * du)
        let okB : Bool := if isPos then decide (9 + d1 ≤ 3 * du + off + d2) else decide (9 + off + d2 ≤ 3 * du + d1)
        (if !(okA && okB) then false else
          let a := if isPos then 2 * du + off + d2 - 8 else 2 * du - off - d2 - 4
          let b := if isPos then 3 * du + off + d2 - d1 - 9 else 3 * du + d1 - off - d2 - 9
          let phase := (n % 32 + du + 13) % 32
          let st := cyc.getD phase (0, 0)
          (if isH then st.2 else st.1).testBit (a * 34 + b)) =
        (let BH := if isCopy then copyBH (2 ^ k) else baseBH
         let st := BH (n + du - 3)
         if isH then st.2 (p + d) else st.1 (p + d)) := by
      intro isCopy isH du hdu
      have hev := hp_eval_large isPos hk isCopy hn51 hoff_le hdu hd_bnd.1 hd_bnd.2.1 (by omega)
      dsimp only at hev
      rw [← hq_eq] at hev
      have hcond : (!(if isPos then decide (8 ≤ 2 * du + off + d2) else decide (4 + off + d2 ≤ 2 * du)) ||
          !(if isPos then decide (9 + d1 ≤ 3 * du + off + d2) else decide (9 + off + d2 ≤ 3 * du + d1))) =
          decide (2 * ((du : ℤ) - 3) + s * ((off : ℤ) + d.2) < 0 ∨
                  3 * ((du : ℤ) - 3) + s * ((off : ℤ) + d.2 - d.1) < 0) := by
        cases isPos
        · simp only [s, ↓reduceIte, Bool.false_eq_true]
          by_cases hA : 4 + off + d2 ≤ 2 * du <;> by_cases hB : 9 + off + d2 ≤ 3 * du + d1 <;>
            simp only [hA, hB, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.true_or, Bool.false_or] <;>
            (first | exact (decide_eq_true (by omega)).symm | exact (decide_eq_false (by omega)).symm)
        · simp only [s, ↓reduceIte, Bool.false_eq_true]
          by_cases hA : 8 ≤ 2 * du + off + d2 <;> by_cases hB : 9 + d1 ≤ 3 * du + off + d2 <;>
            simp only [hA, hB, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.true_or, Bool.false_or] <;>
            (first | exact (decide_eq_true (by omega)).symm | exact (decide_eq_false (by omega)).symm)
      by_cases hneg : 2 * ((du : ℤ) - 3) + s * ((off : ℤ) + d.2) < 0 ∨
          3 * ((du : ℤ) - 3) + s * ((off : ℤ) + d.2 - d.1) < 0
      · have htrue : (!((if isPos then decide (8 ≤ 2 * du + off + d2) else decide (4 + off + d2 ≤ 2 * du)) &&
            (if isPos then decide (9 + d1 ≤ 3 * du + off + d2) else decide (9 + off + d2 ≤ 3 * du + d1)))) = true := by
          rw [Bool.not_and, hcond]; exact decide_eq_true hneg
        dsimp only
        rw [htrue]; simp only [↓reduceIte]
        have hneg' : 2 * ((du : ℤ) - 3) + (if isPos = true then (1 : ℤ) else -1) * ((off : ℤ) + d.2) < 0 ∨
            3 * ((du : ℤ) - 3) + (if isPos = true then (1 : ℤ) else -1) * ((off : ℤ) + d.2 - d.1) < 0 := hneg
        simp only [hneg', ↓reduceIte] at hev
        cases isH
        · exact hev.1
        · exact hev.2
      · have hfalse : (!((if isPos then decide (8 ≤ 2 * du + off + d2) else decide (4 + off + d2 ≤ 2 * du)) &&
            (if isPos then decide (9 + d1 ≤ 3 * du + off + d2) else decide (9 + off + d2 ≤ 3 * du + d1)))) = false := by
          rw [Bool.not_and, hcond]; exact decide_eq_false hneg
        dsimp only
        rw [hfalse]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hneg' : ¬ (2 * ((du : ℤ) - 3) + (if isPos = true then (1 : ℤ) else -1) * ((off : ℤ) + d.2) < 0 ∨
            3 * ((du : ℤ) - 3) + (if isPos = true then (1 : ℤ) else -1) * ((off : ℤ) + d.2 - d.1) < 0) := hneg
        simp only [hneg', ↓reduceIte] at hev
        have ha_eq : (if isPos then 2 * du + off + d2 - 8 else 2 * du - off - d2 - 4) =
            (2 * ((du : ℤ) - 3) + s * ((off : ℤ) + d.2)).toNat := by
          cases isPos <;> (simp only [s, ↓reduceIte, Bool.false_eq_true] at hneg ⊢; omega)
        have hb_eq : (if isPos then 3 * du + off + d2 - d1 - 9 else 3 * du + d1 - off - d2 - 9) =
            (3 * ((du : ℤ) - 3) + s * ((off : ℤ) + d.2 - d.1)).toNat := by
          cases isPos <;> (simp only [s, ↓reduceIte, Bool.false_eq_true] at hneg ⊢; omega)
        rw [ha_eq, hb_eq]
        cases isH
        · exact hev.1
        · exact hev.2
    have hdecide_ite : ∀ (b : Bool) (P Q : Prop) [Decidable P] [Decidable Q],
        decide (if b then P else Q) = if b then decide P else decide Q := by
      intro b _ _ _ _; cases b <;> rfl
    by_cases hIn : t ≤ n + 6
    · set du : ℕ := t + 3 - n
      have hdu : du < 10 := by unfold du; omega
      have h4 := List.all_eq_true.mp h3.1 du (List.mem_range.mpr hdu)
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, hdecide_ite] at h4
      have hteq : n + du - 3 = t := by unfold du; omega
      have hpB := hgetP false true du (by omega)
      have hpC := hgetP true true du (by omega)
      have hqB := hgetQ false false du (by omega)
      have hqC := hgetQ true false du (by omega)
      simp only [↓reduceIte, Bool.false_eq_true] at hpB hpC hqB hqC h4
      rw [hteq] at hpB hpC hqB hqC
      rw [hpB, hpC, hqB, hqC] at h4
      exact h4
    · have hEnd := h3.2
      simp only [Bool.or_eq_true, Bool.and_eq_true, hdecide_ite] at hEnd
      have hteq : n + 9 - 3 = n + 6 := by omega
      have hpB := hgetP false true 9 le_rfl
      have hpC := hgetP true true 9 le_rfl
      have hqB := hgetQ false true 9 le_rfl
      have hqC := hgetQ true true 9 le_rfl
      simp only [↓reduceIte, Bool.false_eq_true] at hpB hpC hqB hqC hEnd
      rw [hteq] at hpB hpC hqB hqC
      rw [hpB, hpC, hqB, hqC] at hEnd
      rcases hEnd with ⟨hp1, hp2⟩ | ⟨hq1, hq2⟩
      · left; exact ⟨evolve_H_mono _ _ (by omega) p hp1, evolve_H_mono _ _ (by omega) p hp2⟩
      · right
        have hb0 : (baseBH t).1 (p + d) = false :=
          evolve_B_false_of_H _ _ (by omega) (p + d) hq1
        have hc0 : (copyBH (2 ^ k) t).1 (p + d) = false :=
          evolve_B_false_of_H _ _ (by omega) (p + d) hq2
        exact hb0.trans hc0.symm

/- The two signs of the seam. Use the full six steps past |x|;
    the shortened horizon from the positive ray is not needed. -/
def bothEnd (isPos : Bool) (S : CornerSpec) : Bool :=
  (List.range 32).all fun rem =>
    (List.range 5).all fun off =>
      knightNat.all fun d =>
        if 6 ≤ off + 2 * d.1 + d.2 then true else
        let bCyc := traceCorner S.mask S.own S.moves 32 (packHPFromBoxNat isPos ((traceBox 56 baseBox0).getD 48 (0, 0)))
        let cCyc := traceCorner S.mask S.own S.moves 32 (packHPFromBoxNat isPos ((traceBox 56 copyBox0).getD 48 (0, 0)))
        let getBitP (cyc : List (ℕ × ℕ)) (isH : Bool) (du : ℕ) : Bool :=
          let okA := if isPos then 6 ≤ 2 * du + off else 6 + off ≤ 2 * du
          let okB := if isPos then 9 ≤ 3 * du + off else 9 + off ≤ 3 * du
          if !(okA && okB) then false else
          let a := if isPos then 2 * du + off - 6 else 2 * du - off - 6
          let b := if isPos then 3 * du + off - 9 else 3 * du - off - 9
          let phase := (rem + du + 13) % 32
          let st := cyc.getD phase (0, 0)
          (if isH then st.2 else st.1).testBit (a * 34 + b)
        let getBitQ (cyc : List (ℕ × ℕ)) (isH : Bool) (du : ℕ) : Bool :=
          let okA := if isPos then 8 ≤ 2 * du + off + d.2 else 4 + off + d.2 ≤ 2 * du
          let okB := if isPos then 9 + d.1 ≤ 3 * du + off + d.2 else 9 + off + d.2 ≤ 3 * du + d.1
          if !(okA && okB) then false else
          let a := if isPos then 2 * du + off + d.2 - 8 else 2 * du - off - d.2 - 4
          let b := if isPos then 3 * du + off + d.2 - d.1 - 9 else 3 * du + d.1 - off - d.2 - 9
          let phase := (rem + du + 13) % 32
          let st := cyc.getD phase (0, 0)
          (if isH then st.2 else st.1).testBit (a * 34 + b)
        let du := (9:ℕ)
        (getBitP bCyc true du && getBitP cCyc true du) ||
        (getBitQ bCyc true du && getBitQ cCyc true du)

set_option maxHeartbeats 4000000 in
lemma bothEnd_pos : bothEnd true specHPPos = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
lemma bothEnd_neg : bothEnd false specHPNeg = true := by
  decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma both_seal {k q : ℕ} (hk : 7 ≤ k) (hq : 16 ≤ q)
    (p : Cell) (htn : p.1.natAbs+6 ≤ q)
    (h2xy : 0 ≤ 2 * p.1 + p.2) (hnb : isBadHole p = false)
    (d : Cell) (hd : d ∈ knightList) (hout : 2 * (p + d).1 + (p + d).2 < 0) :
    ((baseBH q).2 p = true ∧ (copyBH (2 ^ k) q).2 p = true) ∨
    ((baseBH q).2 (p + d) = true ∧ (copyBH (2 ^ k) q).2 (p + d) = true) := by
  have hd_bnd := knight_delta hd
  have hdx := abs_le.mp hd_bnd.1
  have hdy := abs_le.mp hd_bnd.2.1
  have hoff_bnd : 0 ≤ 2 * p.1 + p.2 ∧ 2 * p.1 + p.2 ≤ 4 := by
    have h1 := neg_le_abs d.1
    have h2 := neg_le_abs d.2
    simp only [Prod.fst_add, Prod.snd_add] at hout
    omega
  set off : ℕ := (2 * p.1 + p.2).toNat
  have hoff_le : off ≤ 4 := by omega
  have hoff_z : (off : ℤ) = 2 * p.1 + p.2 := by omega
  have hsgn : (decide (0 ≤ p.1) = true → 0 ≤ p.1) ∧ (decide (0 ≤ p.1) = false → p.1 < 0) := by
    constructor <;> intro h
    · exact of_decide_eq_true h
    · have := of_decide_eq_false h; omega
  generalize decide (0 ≤ p.1) = isPos at hsgn
  set s : ℤ := if isPos then 1 else -1
  set n : ℕ := p.1.natAbs
  have hp_eq : p = (s * (n : ℤ), -2 * s * (n : ℤ) + (off : ℤ)) := by
    have hp1 : p.1 = s * (n : ℤ) := by
      cases isPos with
      | true => have := hsgn.1 rfl; simp only [s, ↓reduceIte]; unfold n; omega
      | false => have := hsgn.2 rfl; simp only [s, Bool.false_eq_true, ↓reduceIte]; unfold n; omega
    have hp2 : -2 * s * (n : ℤ) = -2 * p.1 := by rw [hp1]; ring
    exact Prod.ext hp1 (by omega)
  have hq_eq : p + d = (s * (n : ℤ) + d.1, -2 * s * (n : ℤ) + (off : ℤ) + d.2) := by
    rw [hp_eq]; apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
  set d1 : ℕ := (d.1 + 2).toNat
  set d2 : ℕ := (d.2 + 2).toNat
  have hd1z : (d1 : ℤ) = d.1 + 2 := by unfold d1; omega
  have hd2z : (d2 : ℤ) = d.2 + 2 := by unfold d2; omega
  have hd_nat : (d1, d2) ∈ knightNat := mem_knightNat_of_knightList hd
  have hcond_d : ¬ (6 ≤ off + 2 * d1 + d2) := by
    simp only [Prod.fst_add, Prod.snd_add] at hout; omega
  -- Unpack checkBoxAll
  have hv := boxAll_verified
  unfold checkBoxAll at hv
  simp only [Bool.and_eq_true] at hv
  by_cases hSmall : n ≤ 50
  · -- Small n <= 50: use smallOk from checkDir
    have hdir : ((List.range 51).all fun n =>
      (List.range 5).all fun off =>
        let ix := if isPos then 116 + n else 116 - n
        let iy := if isPos then 116 + off - 2 * n else 116 + 2 * n + off
        if isBadHoleNat ix iy then true else
        knightNat.all fun d =>
          if 6 ≤ off + 2 * d.1 + d.2 then true else
          let qx := ix + d.1 - 2
          let qy := iy + d.2 - 2
          let ip := iy * boxPitch + ix
          let iq := qy * boxPitch + qx
          let tStart := max 16 (n - 3)
          let tEnd := max 16 (n + 6)
          let okRange := (List.range (tEnd + 1 - tStart)).all fun du =>
            let t := tStart + du
            let bt := (traceBox 56 baseBox0).getD t (0, 0)
            let ct := (traceBox 56 copyBox0).getD t (0, 0)
            (bt.2.testBit ip && ct.2.testBit ip) || (bt.1.testBit iq == ct.1.testBit iq)
          let bEnd := (traceBox 56 baseBox0).getD tEnd (0, 0)
          let cEnd := (traceBox 56 copyBox0).getD tEnd (0, 0)
          let okEnd := (bEnd.2.testBit ip && cEnd.2.testBit ip) || (bEnd.2.testBit iq && cEnd.2.testBit iq)
          okRange && okEnd) = true := by
      cases isPos
      · exact hv.2.1.2
      · exact hv.1.2.1.2
    have h1 := List.all_eq_true.mp hdir n (List.mem_range.mpr (by omega))
    have h2 := List.all_eq_true.mp h1 off (List.mem_range.mpr (by omega))
    have hix_eq : (if isPos then 116 + n else 116 - n) = (p.1 + 116).toNat := by
      rw [hp_eq]; dsimp only; cases isPos <;> (simp only [s, ↓reduceIte, Bool.false_eq_true]; omega)
    have hiy_eq : (if isPos then 116 + off - 2 * n else 116 + 2 * n + off) = (p.2 + 116).toNat := by
      rw [hp_eq]; dsimp only; cases isPos <;> (simp only [s, ↓reduceIte, Bool.false_eq_true]; omega)
    have hp56 : inD 56 p := by
      rw [hp_eq]; unfold inD; dsimp only
      cases isPos with
      | true =>
        simp only [s, ↓reduceIte]
        have a1 : |(1 : ℤ) * (n : ℤ)| ≤ 50 := by rw [abs_le]; omega
        have a2 : |-2 * (1 : ℤ) * (n : ℤ) + (off : ℤ)| ≤ 104 := by rw [abs_le]; omega
        exact ⟨by omega, by omega, by omega⟩
      | false =>
        simp only [s, Bool.false_eq_true, ↓reduceIte]
        have a1 : |(-1 : ℤ) * (n : ℤ)| ≤ 50 := by rw [abs_le]; omega
        have a2 : |-2 * (-1 : ℤ) * (n : ℤ) + (off : ℤ)| ≤ 104 := by rw [abs_le]; omega
        exact ⟨by omega, by omega, by omega⟩
    have hp_box : -116 ≤ p.1 ∧ p.1 ≤ 116 ∧ -116 ≤ p.2 ∧ p.2 ≤ 116 := by
      obtain ⟨a, b, _⟩ := hp56; rw [abs_le] at a b; omega
    have hq56 : inD 56 (p + d) := by
      rw [hq_eq]; unfold inD; dsimp only
      cases isPos with
      | true =>
        simp only [s, ↓reduceIte]
        have a1 : |(1 : ℤ) * (n : ℤ) + d.1| ≤ 52 := by rw [abs_le]; omega
        have a2 : |-2 * (1 : ℤ) * (n : ℤ) + (off : ℤ) + d.2| ≤ 106 := by rw [abs_le]; omega
        exact ⟨by omega, by omega, by omega⟩
      | false =>
        simp only [s, Bool.false_eq_true, ↓reduceIte]
        have a1 : |(-1 : ℤ) * (n : ℤ) + d.1| ≤ 52 := by rw [abs_le]; omega
        have a2 : |-2 * (-1 : ℤ) * (n : ℤ) + (off : ℤ) + d.2| ≤ 106 := by rw [abs_le]; omega
        exact ⟨by omega, by omega, by omega⟩
    have hnb_nat : isBadHoleNat (if isPos then 116 + n else 116 - n)
        (if isPos then 116 + off - 2 * n else 116 + 2 * n + off) = false := by
      rw [hix_eq, hiy_eq, isBadHoleNat_iff ⟨hp_box.1, hp_box.2.1⟩ ⟨hp_box.2.2.1, hp_box.2.2.2⟩, Prod.mk.eta, hnb]
    dsimp only at h2
    rw [hnb_nat] at h2
    simp only [Bool.false_eq_true, ↓reduceIte] at h2
    have h3 := List.all_eq_true.mp h2 (d1, d2) hd_nat
    simp only [hcond_d, ↓reduceIte, Bool.and_eq_true] at h3
    have hip_eq : (if isPos then 116 + off - 2 * n else 116 + 2 * n + off) * boxPitch +
        (if isPos then 116 + n else 116 - n) = boxIdx p := by
      rw [hix_eq, hiy_eq]; rfl
    have hiq_eq : ((if isPos then 116 + off - 2 * n else 116 + 2 * n + off) + d2 - 2) * boxPitch +
        ((if isPos then 116 + n else 116 - n) + d1 - 2) = boxIdx (p + d) := by
      rw [hix_eq, hiy_eq]; unfold boxIdx boxOff boxPitch; simp only [Prod.fst_add, Prod.snd_add]; omega
    rw [hip_eq, hiq_eq] at h3
    set tEnd := max 16 (n + 6)
    have htEnd56 : tEnd ≤ 56 := by unfold tEnd; omega
    have ht : tEnd ≤ q := by unfold tEnd n; omega
    have hEnd := h3.2
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hEnd
    rw [traceBox_getD 56 baseBox0 tEnd htEnd56, traceBox_getD 56 copyBox0 tEnd htEnd56] at hEnd
    have hb := baseBox_matches tEnd htEnd56
    have hc := copyBox_matches hk tEnd htEnd56
    rw [hb.2.2 p hp56, hc.2.2 p hp56, hb.2.2 (p + d) hq56, hc.2.2 (p + d) hq56] at hEnd
    rcases hEnd with ⟨hp1, hp2⟩ | ⟨hq1, hq2⟩
    · left; exact ⟨evolve_H_mono _ _ ht p hp1, evolve_H_mono _ _ ht p hp2⟩
    · right; exact ⟨evolve_H_mono _ _ ht _ hq1, evolve_H_mono _ _ ht _ hq2⟩
  · -- Large n >= 51: use largeOk from checkDir
    have hn51 : 51 ≤ n := by omega
    have hs_pf : s = 1 ∨ s = -1 := by cases isPos <;> simp [s]
    set S := specHP s hs_pf
    have hdir : bothEnd isPos S = true := by
      cases isPos
      · exact bothEnd_neg
      · exact bothEnd_pos
    unfold bothEnd at hdir
    have h1 := List.all_eq_true.mp hdir (n % 32) (List.mem_range.mpr (Nat.mod_lt n (by decide)))
    have h2 := List.all_eq_true.mp h1 off (List.mem_range.mpr (by omega))
    have h3 := List.all_eq_true.mp h2 (d1, d2) hd_nat
    simp only [hcond_d, ↓reduceIte] at h3
    rw [traceBox_getD 56 baseBox0 48 (by decide), traceBox_getD 56 copyBox0 48 (by decide)] at h3
    have hgetP : ∀ (isCopy : Bool) (isH : Bool) (du : ℕ), du ≤ 9 →
        let st48 := packHPFromBoxNat isPos (iterBox 48 (if isCopy then copyBox0 else baseBox0))
        let cyc := traceCorner S.mask S.own S.moves 32 st48
        let okA : Bool := if isPos then decide (6 ≤ 2 * du + off) else decide (6 + off ≤ 2 * du)
        let okB : Bool := if isPos then decide (9 ≤ 3 * du + off) else decide (9 + off ≤ 3 * du)
        (if !(okA && okB) then false else
          let a := if isPos then 2 * du + off - 6 else 2 * du - off - 6
          let b := if isPos then 3 * du + off - 9 else 3 * du - off - 9
          let phase := (n % 32 + du + 13) % 32
          let st := cyc.getD phase (0, 0)
          (if isH then st.2 else st.1).testBit (a * 34 + b)) =
        (let BH := if isCopy then copyBH (2 ^ k) else baseBH
         let st := BH (n + du - 3)
         if isH then st.2 p else st.1 p) := by
      intro isCopy isH du hdu
      have hev := hp_eval_large isPos hk isCopy hn51 hoff_le hdu (dx := 0) (dy := 0)
        (by decide) (by decide) (by decide)
      have hp0 : (s * (n : ℤ) + 0, -2 * s * (n : ℤ) + (off : ℤ) + 0) = p := by rw [hp_eq]; simp
      dsimp only at hev
      rw [hp0] at hev
      have hcond : (!(if isPos then decide (6 ≤ 2 * du + off) else decide (6 + off ≤ 2 * du)) ||
          !(if isPos then decide (9 ≤ 3 * du + off) else decide (9 + off ≤ 3 * du))) =
          decide (2 * ((du : ℤ) - 3) + s * ((off : ℤ) + 0) < 0 ∨
                  3 * ((du : ℤ) - 3) + s * ((off : ℤ) + 0 - 0) < 0) := by
        cases isPos
        · simp only [s, ↓reduceIte, Bool.false_eq_true]
          by_cases hA : 6 + off ≤ 2 * du <;> by_cases hB : 9 + off ≤ 3 * du <;>
            simp only [hA, hB, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.true_or, Bool.false_or] <;>
            (first | exact (decide_eq_true (by omega)).symm | exact (decide_eq_false (by omega)).symm)
        · simp only [s, ↓reduceIte, Bool.false_eq_true]
          by_cases hA : 6 ≤ 2 * du + off <;> by_cases hB : 9 ≤ 3 * du + off <;>
            simp only [hA, hB, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.true_or, Bool.false_or] <;>
            (first | exact (decide_eq_true (by omega)).symm | exact (decide_eq_false (by omega)).symm)
      by_cases hneg : 2 * ((du : ℤ) - 3) + s * ((off : ℤ) + 0) < 0 ∨
          3 * ((du : ℤ) - 3) + s * ((off : ℤ) + 0 - 0) < 0
      · have htrue : (!((if isPos then decide (6 ≤ 2 * du + off) else decide (6 + off ≤ 2 * du)) &&
            (if isPos then decide (9 ≤ 3 * du + off) else decide (9 + off ≤ 3 * du)))) = true := by
          rw [Bool.not_and, hcond]; exact decide_eq_true hneg
        dsimp only
        rw [htrue]; simp only [↓reduceIte]
        have hneg' : 2 * ((du : ℤ) - 3) + (if isPos = true then (1 : ℤ) else -1) * ((off : ℤ) + 0) < 0 ∨
            3 * ((du : ℤ) - 3) + (if isPos = true then (1 : ℤ) else -1) * ((off : ℤ) + 0 - 0) < 0 := hneg
        simp only [hneg', ↓reduceIte] at hev
        cases isH
        · exact hev.1
        · exact hev.2
      · have hfalse : (!((if isPos then decide (6 ≤ 2 * du + off) else decide (6 + off ≤ 2 * du)) &&
            (if isPos then decide (9 ≤ 3 * du + off) else decide (9 + off ≤ 3 * du)))) = false := by
          rw [Bool.not_and, hcond]; exact decide_eq_false hneg
        dsimp only
        rw [hfalse]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hneg' : ¬ (2 * ((du : ℤ) - 3) + (if isPos = true then (1 : ℤ) else -1) * ((off : ℤ) + 0) < 0 ∨
            3 * ((du : ℤ) - 3) + (if isPos = true then (1 : ℤ) else -1) * ((off : ℤ) + 0 - 0) < 0) := hneg
        simp only [hneg', ↓reduceIte] at hev
        have ha_eq : (if isPos then 2 * du + off - 6 else 2 * du - off - 6) =
            (2 * ((du : ℤ) - 3) + s * ((off : ℤ) + 0)).toNat := by
          cases isPos <;> (simp only [s, ↓reduceIte, Bool.false_eq_true] at hneg ⊢; omega)
        have hb_eq : (if isPos then 3 * du + off - 9 else 3 * du - off - 9) =
            (3 * ((du : ℤ) - 3) + s * ((off : ℤ) + 0 - 0)).toNat := by
          cases isPos <;> (simp only [s, ↓reduceIte, Bool.false_eq_true] at hneg ⊢; omega)
        rw [ha_eq, hb_eq]
        cases isH
        · exact hev.1
        · exact hev.2
    have hgetQ : ∀ (isCopy : Bool) (isH : Bool) (du : ℕ), du ≤ 9 →
        let st48 := packHPFromBoxNat isPos (iterBox 48 (if isCopy then copyBox0 else baseBox0))
        let cyc := traceCorner S.mask S.own S.moves 32 st48
        let okA : Bool := if isPos then decide (8 ≤ 2 * du + off + d2) else decide (4 + off + d2 ≤ 2 * du)
        let okB : Bool := if isPos then decide (9 + d1 ≤ 3 * du + off + d2) else decide (9 + off + d2 ≤ 3 * du + d1)
        (if !(okA && okB) then false else
          let a := if isPos then 2 * du + off + d2 - 8 else 2 * du - off - d2 - 4
          let b := if isPos then 3 * du + off + d2 - d1 - 9 else 3 * du + d1 - off - d2 - 9
          let phase := (n % 32 + du + 13) % 32
          let st := cyc.getD phase (0, 0)
          (if isH then st.2 else st.1).testBit (a * 34 + b)) =
        (let BH := if isCopy then copyBH (2 ^ k) else baseBH
         let st := BH (n + du - 3)
         if isH then st.2 (p + d) else st.1 (p + d)) := by
      intro isCopy isH du hdu
      have hev := hp_eval_large isPos hk isCopy hn51 hoff_le hdu hd_bnd.1 hd_bnd.2.1 (by omega)
      dsimp only at hev
      rw [← hq_eq] at hev
      have hcond : (!(if isPos then decide (8 ≤ 2 * du + off + d2) else decide (4 + off + d2 ≤ 2 * du)) ||
          !(if isPos then decide (9 + d1 ≤ 3 * du + off + d2) else decide (9 + off + d2 ≤ 3 * du + d1))) =
          decide (2 * ((du : ℤ) - 3) + s * ((off : ℤ) + d.2) < 0 ∨
                  3 * ((du : ℤ) - 3) + s * ((off : ℤ) + d.2 - d.1) < 0) := by
        cases isPos
        · simp only [s, ↓reduceIte, Bool.false_eq_true]
          by_cases hA : 4 + off + d2 ≤ 2 * du <;> by_cases hB : 9 + off + d2 ≤ 3 * du + d1 <;>
            simp only [hA, hB, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.true_or, Bool.false_or] <;>
            (first | exact (decide_eq_true (by omega)).symm | exact (decide_eq_false (by omega)).symm)
        · simp only [s, ↓reduceIte, Bool.false_eq_true]
          by_cases hA : 8 ≤ 2 * du + off + d2 <;> by_cases hB : 9 + d1 ≤ 3 * du + off + d2 <;>
            simp only [hA, hB, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.true_or, Bool.false_or] <;>
            (first | exact (decide_eq_true (by omega)).symm | exact (decide_eq_false (by omega)).symm)
      by_cases hneg : 2 * ((du : ℤ) - 3) + s * ((off : ℤ) + d.2) < 0 ∨
          3 * ((du : ℤ) - 3) + s * ((off : ℤ) + d.2 - d.1) < 0
      · have htrue : (!((if isPos then decide (8 ≤ 2 * du + off + d2) else decide (4 + off + d2 ≤ 2 * du)) &&
            (if isPos then decide (9 + d1 ≤ 3 * du + off + d2) else decide (9 + off + d2 ≤ 3 * du + d1)))) = true := by
          rw [Bool.not_and, hcond]; exact decide_eq_true hneg
        dsimp only
        rw [htrue]; simp only [↓reduceIte]
        have hneg' : 2 * ((du : ℤ) - 3) + (if isPos = true then (1 : ℤ) else -1) * ((off : ℤ) + d.2) < 0 ∨
            3 * ((du : ℤ) - 3) + (if isPos = true then (1 : ℤ) else -1) * ((off : ℤ) + d.2 - d.1) < 0 := hneg
        simp only [hneg', ↓reduceIte] at hev
        cases isH
        · exact hev.1
        · exact hev.2
      · have hfalse : (!((if isPos then decide (8 ≤ 2 * du + off + d2) else decide (4 + off + d2 ≤ 2 * du)) &&
            (if isPos then decide (9 + d1 ≤ 3 * du + off + d2) else decide (9 + off + d2 ≤ 3 * du + d1)))) = false := by
          rw [Bool.not_and, hcond]; exact decide_eq_false hneg
        dsimp only
        rw [hfalse]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hneg' : ¬ (2 * ((du : ℤ) - 3) + (if isPos = true then (1 : ℤ) else -1) * ((off : ℤ) + d.2) < 0 ∨
            3 * ((du : ℤ) - 3) + (if isPos = true then (1 : ℤ) else -1) * ((off : ℤ) + d.2 - d.1) < 0) := hneg
        simp only [hneg', ↓reduceIte] at hev
        have ha_eq : (if isPos then 2 * du + off + d2 - 8 else 2 * du - off - d2 - 4) =
            (2 * ((du : ℤ) - 3) + s * ((off : ℤ) + d.2)).toNat := by
          cases isPos <;> (simp only [s, ↓reduceIte, Bool.false_eq_true] at hneg ⊢; omega)
        have hb_eq : (if isPos then 3 * du + off + d2 - d1 - 9 else 3 * du + d1 - off - d2 - 9) =
            (3 * ((du : ℤ) - 3) + s * ((off : ℤ) + d.2 - d.1)).toNat := by
          cases isPos <;> (simp only [s, ↓reduceIte, Bool.false_eq_true] at hneg ⊢; omega)
        rw [ha_eq, hb_eq]
        cases isH
        · exact hev.1
        · exact hev.2
    have hdecide_ite : ∀ (b : Bool) (P Q : Prop) [Decidable P] [Decidable Q],
        decide (if b then P else Q) = if b then decide P else decide Q := by
      intro b _ _ _ _; cases b <;> rfl
    let du := (9:ℕ)
    have hdu : du ≤ 9 := by decide
    have ht : n+du-3 ≤ q := by
      unfold n
      omega
    have hEnd := h3
    simp only [Bool.or_eq_true, Bool.and_eq_true, hdecide_ite] at hEnd
    have hpB := hgetP false true du hdu
    have hpC := hgetP true true du hdu
    have hqB := hgetQ false true du hdu
    have hqC := hgetQ true true du hdu
    simp only [↓reduceIte, Bool.false_eq_true] at hpB hpC hqB hqC hEnd
    rw [hpB, hpC, hqB, hqC] at hEnd
    rcases hEnd with ⟨hp1, hp2⟩ | ⟨hq1, hq2⟩
    · left; exact ⟨evolve_H_mono _ _ ht _ hp1, evolve_H_mono _ _ ht _ hp2⟩
    · right; exact ⟨evolve_H_mono _ _ ht _ hq1, evolve_H_mono _ _ ht _ hq2⟩


lemma boundary_seal {k q : ℕ} (hk : 7 ≤ k) (hq : 16 ≤ q)
    (p : Cell) (htn : p.1.natAbs+6 ≤ q) (_hx : 0 ≤ p.1)
    (h2xy : 0 ≤ 2 * p.1 + p.2) (hnb : isBadHole p = false)
    (d : Cell) (hd : d ∈ knightList) (hout : 2 * (p + d).1 + (p + d).2 < 0) :
    ((baseBH q).2 p = true ∧ (copyBH (2 ^ k) q).2 p = true) ∨
    ((baseBH q).2 (p + d) = true ∧ (copyBH (2 ^ k) q).2 (p + d) = true) :=
  both_seal hk hq p htn h2xy hnb d hd hout

end BentPart3

namespace BentStrip

open BentCore BentCorner

/-! ### Part 1: Pure Bool-valued Strip Automaton (`c = 2` axial, `c = 3` diagonal, `d ≤ 14`) -/

def stripAllowed (wall : Bool) (h : ℤ) : Bool :=
  !wall || decide (h = -1 ∨ 1 ≤ h)

def stripMoves (c : ℕ) : List (ℤ × ℕ) :=
  if c = 2 then
    [(1, 0), (-1, 0), (2, 1), (-2, 1), (2, 3), (-2, 3), (1, 4), (-1, 4)]
  else
    [(1, 0), (-1, 0), (3, 2), (-3, 2), (3, 4), (-3, 4), (1, 6), (-1, 6)]

def stripHitCount (c : ℕ) (B : ℤ × ℕ → Bool) (h : ℤ) (d : ℕ) : ℕ :=
  ((stripMoves c).filter (fun m => decide (m.2 ≤ d) && B (h - m.1, d - m.2))).length

def stripStepB (c : ℕ) (wall : Bool) (B H : ℤ × ℕ → Bool) (p : ℤ × ℕ) : Bool :=
  decide (p.2 ≤ 14) && stripAllowed wall p.1 &&
    !(decide (c ≤ p.2) && H (p.1, p.2 - c)) &&
    decide (stripHitCount c B p.1 p.2 = 1)

def stripStepH (c : ℕ) (wall : Bool) (B H : ℤ × ℕ → Bool) (p : ℤ × ℕ) : Bool :=
  decide (p.2 ≤ 14) && stripAllowed wall p.1 &&
    ((decide (c ≤ p.2) && H (p.1, p.2 - c)) ||
     (stripMoves c).any (fun m => decide (m.2 ≤ p.2) && B (p.1 - m.1, p.2 - m.2)))

def stripEvolve (c : ℕ) (wall : Bool) (B0 H0 : ℤ × ℕ → Bool) :
    ℕ → (ℤ × ℕ → Bool) × (ℤ × ℕ → Bool)
  | 0 => (B0, H0)
  | s + 1 =>
    let st := stripEvolve c wall B0 H0 s
    (stripStepB c wall st.1 st.2, stripStepH c wall st.1 st.2)

lemma stripEvolve_add (c : ℕ) (wall : Bool) (B0 H0 : ℤ × ℕ → Bool) (m n : ℕ) :
    stripEvolve c wall B0 H0 (m + n) =
      stripEvolve c wall (stripEvolve c wall B0 H0 m).1 (stripEvolve c wall B0 H0 m).2 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← Nat.add_assoc]
    simp only [stripEvolve, ih]

lemma stripMoves_bounds {c : ℕ} (hc : c = 2 ∨ c = 3) {m : ℤ × ℕ} (hm : m ∈ stripMoves c) :
    |m.1| ≤ 1 + (m.2 : ℤ) ∧ |m.1| ≤ (c : ℤ) ∧ m.2 ≤ 6 := by
  rcases hc with rfl | rfl
  · simp only [stripMoves, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · simp only [stripMoves, show ¬(3 = 2) by decide, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

lemma strip_B_reach {c : ℕ} (hc : c = 2 ∨ c = 3) (wall : Bool) (B0 H0 : ℤ × ℕ → Bool)
    (S : ℤ → Prop) (hS : ∀ (h : ℤ) (d : ℕ), B0 (h, d) = true → d = 0 ∧ S h) (s : ℕ) :
    ∀ h d, (stripEvolve c wall B0 H0 s).1 (h, d) = true →
      ∃ u, S u ∧ |h - u| ≤ (s : ℤ) + (d : ℤ) ∧ |h - u| ≤ (c : ℤ) * (s : ℤ) := by
  induction s with
  | zero =>
    intro h d hb
    obtain ⟨rfl, hu⟩ := hS h d hb
    exact ⟨h, hu, by simp, by simp⟩
  | succ s ih =>
    intro h d hb
    simp only [stripEvolve, stripStepB, Bool.and_eq_true, decide_eq_true_eq] at hb
    have hpos : 0 < ((stripMoves c).filter
        (fun m => decide (m.2 ≤ d) && (stripEvolve c wall B0 H0 s).1 (h - m.1, d - m.2))).length := by
      unfold stripHitCount at hb; omega
    obtain ⟨m, hm⟩ := List.exists_mem_of_length_pos hpos
    rw [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hm
    obtain ⟨u, hu, h1, h2⟩ := ih (h - m.1) (d - m.2) hm.2.2
    obtain ⟨mb1, mb2, _⟩ := stripMoves_bounds hc hm.1
    have htri : |h - u| ≤ |(h - m.1) - u| + |m.1| := by
      have : h - u = ((h - m.1) - u) + m.1 := by ring
      rw [this]; exact abs_add_le _ _
    have hdcast : ((d - m.2 : ℕ) : ℤ) = (d : ℤ) - (m.2 : ℤ) := Nat.cast_sub hm.2.1
    rw [hdcast] at h1
    refine ⟨u, hu, ?_, ?_⟩ <;> push_cast <;> linarith

/-- Erasing preexisting marks outside radius 14 of `S` preserves all births `B_s` and all marks
    at `d < c * s` (in particular ALL of `B_16` and `H_16` on `d ≤ 14`!). -/
lemma strip_erase_marks {c : ℕ} (hc : c = 2 ∨ c = 3) (wall : Bool)
    (B0 H0 H0' : ℤ × ℕ → Bool) (S : ℤ → Prop)
    (hS : ∀ (h : ℤ) (d : ℕ), B0 (h, d) = true → d = 0 ∧ S h)
    (hH : ∀ h d, d ≤ 14 → (∃ u, S u ∧ |h - u| ≤ 14) → H0 (h, d) = H0' (h, d)) :
    ∀ s : ℕ,
      (∀ p, (stripEvolve c wall B0 H0 s).1 p = (stripEvolve c wall B0 H0' s).1 p) ∧
      (∀ h d, d ≤ 14 →
        (d < c * s ∨ ∃ u, S u ∧ |h - u| ≤ 14 - ((d : ℤ) - (c : ℤ) * (s : ℤ))) →
        (stripEvolve c wall B0 H0 s).2 (h, d) = (stripEvolve c wall B0 H0' s).2 (h, d)) := by
  intro s
  induction s with
  | zero =>
    constructor
    · intro p; rfl
    · intro h d hd hcond
      rcases hcond with hlt | ⟨u, hu, hdist⟩
      · omega
      · exact hH h d hd ⟨u, hu, by simp at hdist; omega⟩
  | succ s ih =>
    obtain ⟨ihB, ihH⟩ := ih
    have ihB_fun : (stripEvolve c wall B0 H0 s).1 = (stripEvolve c wall B0 H0' s).1 := funext ihB
    have hB : ∀ p, (stripEvolve c wall B0 H0 (s + 1)).1 p = (stripEvolve c wall B0 H0' (s + 1)).1 p := by
      intro ⟨h, d⟩
      simp only [stripEvolve, stripStepB, ihB_fun]
      by_cases hd14 : d ≤ 14
      · by_cases hhit : stripHitCount c (stripEvolve c wall B0 H0' s).1 h d = 1
        · by_cases hcd : c ≤ d
          · have hpos : 0 < ((stripMoves c).filter
                (fun m => decide (m.2 ≤ d) && (stripEvolve c wall B0 H0' s).1 (h - m.1, d - m.2))).length := by
              unfold stripHitCount at hhit; omega
            obtain ⟨m, hm⟩ := List.exists_mem_of_length_pos hpos
            rw [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hm
            obtain ⟨u, hu, _, h2⟩ := strip_B_reach hc wall B0 H0' S hS s (h - m.1) (d - m.2) hm.2.2
            obtain ⟨_, mb2, _⟩ := stripMoves_bounds hc hm.1
            have htri : |h - u| ≤ |(h - m.1) - u| + |m.1| := by
              have : h - u = ((h - m.1) - u) + m.1 := by ring
              rw [this]; exact abs_add_le _ _
            have hdist : |h - u| ≤ (c : ℤ) * ((s + 1 : ℕ) : ℤ) := by push_cast; linarith
            have heqH : (stripEvolve c wall B0 H0 s).2 (h, d - c) =
                (stripEvolve c wall B0 H0' s).2 (h, d - c) := by
              apply ihH h (d - c) (by omega)
              by_cases hlt : d - c < c * s
              · exact Or.inl hlt
              · right
                refine ⟨u, hu, ?_⟩
                have hdcast : ((d - c : ℕ) : ℤ) = (d : ℤ) - (c : ℤ) := Nat.cast_sub hcd
                rw [hdcast]
                push_cast at hdist
                omega
            rw [heqH]
          · simp [hcd]
        · simp [hhit]
      · simp [hd14]
    refine ⟨hB, ?_⟩
    intro h d hd hcond
    simp only [stripEvolve, stripStepH, ihB_fun]
    by_cases hcd : c ≤ d
    · have heqH : (stripEvolve c wall B0 H0 s).2 (h, d - c) =
          (stripEvolve c wall B0 H0' s).2 (h, d - c) := by
        apply ihH h (d - c) (by omega)
        rcases hcond with hlt | ⟨u, hu, hdist⟩
        · left
          have : c * (s + 1) = c * s + c := by ring
          omega
        · right
          refine ⟨u, hu, ?_⟩
          have hdcast : ((d - c : ℕ) : ℤ) = (d : ℤ) - (c : ℤ) := Nat.cast_sub hcd
          rw [hdcast]
          push_cast at hdist ⊢
          linarith
      rw [heqH]
    · simp [hcd]

lemma strip_erase_marks_16 {c : ℕ} (hc : c = 2 ∨ c = 3) (wall : Bool)
    (B0 H0 H0' : ℤ × ℕ → Bool) (S : ℤ → Prop)
    (hS : ∀ (h : ℤ) (d : ℕ), B0 (h, d) = true → d = 0 ∧ S h)
    (hH : ∀ h d, d ≤ 14 → (∃ u, S u ∧ |h - u| ≤ 14) → H0 (h, d) = H0' (h, d)) :
    (∀ p, (stripEvolve c wall B0 H0 16).1 p = (stripEvolve c wall B0 H0' 16).1 p) ∧
    (∀ h d, d ≤ 14 → (stripEvolve c wall B0 H0 16).2 (h, d) = (stripEvolve c wall B0 H0' 16).2 (h, d)) := by
  have h := strip_erase_marks hc wall B0 H0 H0' S hS hH 16
  refine ⟨h.1, fun h' d hd => h.2 h' d hd (Or.inl (by rcases hc with rfl | rfl <;> omega))⟩

/-- Causal cone locality on `[a, b]` over `N` steps (`N = 16` for blocks, or `N = r` for `Following the turn`)! -/
lemma strip_local {c : ℕ} (hc : c = 2 ∨ c = 3) (wall1 wall2 : Bool)
    (B0 H0 B0' H0' : ℤ × ℕ → Bool) (N : ℕ) (a b : ℤ)
    (hwall : wall1 = wall2 ∨ 1 ≤ a - (N : ℤ) - 14)
    (hinit : ∀ (h : ℤ) (d : ℕ), d ≤ 14 →
      a - (N : ℤ) - (14 - (d : ℤ)) ≤ h → h ≤ b + (N : ℤ) + (14 - (d : ℤ)) →
      B0 (h, d) = B0' (h, d) ∧ H0 (h, d) = H0' (h, d)) :
    ∀ s ≤ N, ∀ (h : ℤ) (d : ℕ), d ≤ 14 →
      a - ((N - s : ℕ) : ℤ) - (14 - (d : ℤ)) ≤ h →
      h ≤ b + ((N - s : ℕ) : ℤ) + (14 - (d : ℤ)) →
      (stripEvolve c wall1 B0 H0 s).1 (h, d) = (stripEvolve c wall2 B0' H0' s).1 (h, d) ∧
      (stripEvolve c wall1 B0 H0 s).2 (h, d) = (stripEvolve c wall2 B0' H0' s).2 (h, d) := by
  intro (s : ℕ) hs
  induction s with
  | zero =>
    intro h d hd h1 h2
    simp only [Nat.sub_zero] at h1 h2
    exact hinit h d hd h1 h2
  | succ s ih =>
    intro h d hd h1 h2
    have ihs := ih (by omega)
    have hns : ((N - s : ℕ) : ℤ) = ((N - (s + 1) : ℕ) : ℤ) + 1 := by omega
    have hall : stripAllowed wall1 h = stripAllowed wall2 h := by
      rcases hwall with rfl | hpos
      · rfl
      · have hh1 : 1 ≤ h := by omega
        unfold stripAllowed
        simp [hh1]
    have hHprev : c ≤ d →
        (stripEvolve c wall1 B0 H0 s).2 (h, d - c) =
        (stripEvolve c wall2 B0' H0' s).2 (h, d - c) := by
      intro hcd
      have hdcast : ((d - c : ℕ) : ℤ) = (d : ℤ) - (c : ℤ) := Nat.cast_sub hcd
      exact (ihs h (d - c) (by omega) (by rw [hdcast, hns]; rcases hc with rfl | rfl <;> omega)
        (by rw [hdcast, hns]; rcases hc with rfl | rfl <;> omega)).2
    have hBprev : ∀ m ∈ stripMoves c, m.2 ≤ d →
        (stripEvolve c wall1 B0 H0 s).1 (h - m.1, d - m.2) =
        (stripEvolve c wall2 B0' H0' s).1 (h - m.1, d - m.2) := by
      intro m hm hmd
      obtain ⟨mb1, _, _⟩ := stripMoves_bounds hc hm
      have hdcast : ((d - m.2 : ℕ) : ℤ) = (d : ℤ) - (m.2 : ℤ) := Nat.cast_sub hmd
      have hm1 : -((1 : ℤ) + (m.2 : ℤ)) ≤ m.1 ∧ m.1 ≤ 1 + (m.2 : ℤ) := abs_le.mp mb1
      exact (ihs (h - m.1) (d - m.2) (by omega)
        (by rw [hdcast, hns]; omega) (by rw [hdcast, hns]; omega)).1
    have hcnt : stripHitCount c (stripEvolve c wall1 B0 H0 s).1 h d =
        stripHitCount c (stripEvolve c wall2 B0' H0' s).1 h d := by
      unfold stripHitCount
      congr 1
      apply List.filter_congr
      intro m hm
      by_cases hmd : m.2 ≤ d
      · simp only [hmd, decide_true, Bool.true_and]; exact hBprev m hm hmd
      · simp [hmd]
    have hany : (stripMoves c).any (fun m => decide (m.2 ≤ d) && (stripEvolve c wall1 B0 H0 s).1 (h - m.1, d - m.2)) =
        (stripMoves c).any (fun m => decide (m.2 ≤ d) && (stripEvolve c wall2 B0' H0' s).1 (h - m.1, d - m.2)) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      constructor <;> (rintro ⟨m, hm, hmd, hb⟩; exact ⟨m, hm, hmd, by first | rwa [← hBprev m hm hmd] | rwa [hBprev m hm hmd]⟩)
    constructor
    · simp only [stripEvolve, stripStepB, hall, hcnt]
      by_cases hcd : c ≤ d
      · simp only [hcd, decide_true, Bool.true_and, hHprev hcd]
      · simp [hcd]
    · simp only [stripEvolve, stripStepH, hall, hany]
      by_cases hcd : c ≤ d
      · simp only [hcd, decide_true, Bool.true_and, hHprev hcd]
      · simp [hcd]

lemma strip_translate (c : ℕ) (B0 H0 : ℤ × ℕ → Bool) (δ : ℤ) (s : ℕ) (h : ℤ) (d : ℕ) :
    (stripEvolve c false (fun p => B0 (p.1 + δ, p.2)) (fun p => H0 (p.1 + δ, p.2)) s).1 (h, d) =
      (stripEvolve c false B0 H0 s).1 (h + δ, d) ∧
    (stripEvolve c false (fun p => B0 (p.1 + δ, p.2)) (fun p => H0 (p.1 + δ, p.2)) s).2 (h, d) =
      (stripEvolve c false B0 H0 s).2 (h + δ, d) := by
  induction s generalizing h d with
  | zero => exact ⟨rfl, rfl⟩
  | succ s ih =>
    have ihB : (stripEvolve c false (fun p => B0 (p.1 + δ, p.2)) (fun p => H0 (p.1 + δ, p.2)) s).1 =
        (fun p => (stripEvolve c false B0 H0 s).1 (p.1 + δ, p.2)) := funext (fun ⟨h', d'⟩ => (ih h' d').1)
    have ihH : (stripEvolve c false (fun p => B0 (p.1 + δ, p.2)) (fun p => H0 (p.1 + δ, p.2)) s).2 =
        (fun p => (stripEvolve c false B0 H0 s).2 (p.1 + δ, p.2)) := funext (fun ⟨h', d'⟩ => (ih h' d').2)
    have hcnt : stripHitCount c (fun p => (stripEvolve c false B0 H0 s).1 (p.1 + δ, p.2)) h d =
        stripHitCount c (stripEvolve c false B0 H0 s).1 (h + δ) d := by
      unfold stripHitCount; congr 1; apply List.filter_congr
      intro m _
      have heq : h - m.1 + δ = h + δ - m.1 := by ring
      dsimp only; rw [heq]
    constructor
    · simp only [stripEvolve, stripStepB, ihB, ihH, hcnt, stripAllowed]; rfl
    · simp only [stripEvolve, stripStepH, ihB, ihH, stripAllowed]
      congr 1; congr 1
      apply congrArg (List.any (stripMoves c))
      funext m
      have heq : h - m.1 + δ = h + δ - m.1 := by ring
      rw [heq]

end BentStrip


namespace BentStripBits

open BentCore BentCorner BentStrip

/-! ### Bitboard evaluator for `stripEvolve` on `h ∈ [-hOff .. hMax - hOff]`, `d ∈ [0..14]` -/

def stripRowMask (wall : Bool) (hOff hMax : ℕ) : ℕ :=
  if wall then
    (((1 <<< (hMax + 1)) - 1) ^^^ ((1 <<< (hOff + 1)) - 1)) ||| (1 <<< (hOff - 1))
  else
    (1 <<< (hMax + 1)) - 1

def stripBitMask (wall : Bool) (hOff hMax : ℕ) : ℕ :=
  let pitch := hMax + 8
  let rmask := stripRowMask wall hOff hMax
  (List.range 15).foldl (fun acc d => acc ||| (rmask <<< (d * pitch))) 0

def stripBitShifts (c pitch : ℕ) : List (Bool × ℕ) :=
  if c = 2 then
    [(true, 1), (false, 1),
     (true, pitch + 2), (true, pitch - 2),
     (true, 3 * pitch + 2), (true, 3 * pitch - 2),
     (true, 4 * pitch + 1), (true, 4 * pitch - 1)]
  else
    [(true, 1), (false, 1),
     (true, 2 * pitch + 3), (true, 2 * pitch - 3),
     (true, 4 * pitch + 3), (true, 4 * pitch - 3),
     (true, 6 * pitch + 1), (true, 6 * pitch - 1)]

def stripShiftMask (b mask : ℕ) (isL : Bool) (k : ℕ) : ℕ :=
  (if isL then b <<< k else b >>> k) &&& mask

def stepStripBits (c : ℕ) (wall : Bool) (hOff hMax : ℕ) (st : ℕ × ℕ) : ℕ × ℕ :=
  let pitch := hMax + 8
  let mask := stripBitMask wall hOff hMax
  let (b, h) := st
  let (one, many) := (stripBitShifts c pitch).foldl (fun (acc : ℕ × ℕ) s =>
    let v := stripShiftMask b mask s.1 s.2
    (acc.1 ||| v, acc.2 ||| (acc.1 &&& v))) (0, 0)
  let prev := (h <<< (c * pitch)) &&& mask
  (one ^^^ (one &&& (prev ||| many)), prev ||| one)

def iterStripBits (c : ℕ) (wall : Bool) (hOff hMax : ℕ) : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, st => st
  | n + 1, st => iterStripBits c wall hOff hMax n (stepStripBits c wall hOff hMax st)

lemma iterStripBits_add (c : ℕ) (wall : Bool) (hOff hMax m n : ℕ) (st : ℕ × ℕ) :
    iterStripBits c wall hOff hMax (m + n) st =
      iterStripBits c wall hOff hMax n (iterStripBits c wall hOff hMax m st) := by
  induction m generalizing st with
  | zero => simp [iterStripBits]
  | succ m ih =>
    rw [Nat.succ_add]
    exact ih (stepStripBits c wall hOff hMax st)

lemma stripRowMask_testBit {wall : Bool} {hOff hMax ix : ℕ} (h1 : 1 ≤ hOff) (h2 : hOff ≤ hMax) :
    (stripRowMask wall hOff hMax).testBit ix =
      (decide (ix ≤ hMax) && stripAllowed wall ((ix : ℤ) - (hOff : ℤ))) := by
  unfold stripRowMask stripAllowed
  cases wall with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_or, Bool.and_true]
    rw [testBit_pow2_sub_one]
    by_cases h : ix ≤ hMax <;> simp [h, show (ix < hMax + 1) ↔ (ix ≤ hMax) by omega]
  | true =>
    simp only [↓reduceIte, Bool.not_true, Bool.false_or]
    rw [Nat.testBit_or, Nat.testBit_xor, testBit_pow2_sub_one, testBit_pow2_sub_one,
      Nat.testBit_shiftLeft, testBit_one_eq_decide]
    have hbit : (decide (hOff - 1 ≤ ix) && decide (ix - (hOff - 1) = 0)) = decide (ix = hOff - 1) := by
      by_cases he : ix = hOff - 1
      · subst he; simp
      · by_cases hle : hOff - 1 ≤ ix
        · have : ix - (hOff - 1) ≠ 0 := by omega
          simp [he, hle, this]
        · simp [he, hle]
    rw [hbit]
    by_cases hle : ix ≤ hMax
    · by_cases hgt : hOff < ix
      · have a1 : ix < hMax + 1 := by omega
        have a2 : ¬ ix < hOff + 1 := by omega
        have a3 : 1 ≤ (ix : ℤ) - (hOff : ℤ) := by omega
        simp [hle, a1, a2, a3]
      · by_cases hm1 : ix = hOff - 1
        · have a1 : ix < hMax + 1 := by omega
          have a2 : ix < hOff + 1 := by omega
          have a3 : (ix : ℤ) - (hOff : ℤ) = -1 := by omega
          simp only [decide_eq_true hle, decide_eq_true a1, decide_eq_true a2, decide_eq_true hm1,
            Bool.xor_self, Bool.false_or, Bool.true_and, decide_eq_true (Or.inl a3)]
        · have a1 : ix < hMax + 1 := by omega
          have a2 : ix < hOff + 1 := by omega
          have a3 : ¬ ((ix : ℤ) - (hOff : ℤ) = -1 ∨ 1 ≤ (ix : ℤ) - (hOff : ℤ)) := by omega
          simp [hle, hm1, a1, a2, a3]
    · have a1 : ¬ ix < hMax + 1 := by omega
      have a2 : ¬ ix < hOff + 1 := by omega
      have a3 : ¬ ix = hOff - 1 := by omega
      simp [hle, a1, a2, a3]

lemma stripBitMask_testBit {wall : Bool} {hOff hMax d ix : ℕ}
    (h1 : 1 ≤ hOff) (h2 : hOff ≤ hMax) (hix : ix < hMax + 8) :
    (stripBitMask wall hOff hMax).testBit (d * (hMax + 8) + ix) =
      (decide (d ≤ 14) && decide (ix ≤ hMax) && stripAllowed wall ((ix : ℤ) - (hOff : ℤ))) := by
  unfold stripBitMask
  set pitch := hMax + 8
  set rmask := stripRowMask wall hOff hMax
  have hfold : ∀ (l : List ℕ) (init idx : ℕ),
      (l.foldl (fun acc d' => acc ||| (rmask <<< (d' * pitch))) init).testBit idx =
        (init.testBit idx || l.any (fun d' => decide (d' * pitch ≤ idx) && rmask.testBit (idx - d' * pitch))) := by
    intro l
    induction l with
    | nil => intro init idx; simp
    | cons d' rest ih =>
      intro init idx
      simp only [List.foldl_cons, List.any_cons]
      rw [ih, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_assoc]
  rw [hfold, Nat.zero_testBit, Bool.false_or]
  have hrm : ∀ k, rmask.testBit k = true → k ≤ hMax := by
    intro k hk
    rw [stripRowMask_testBit h1 h2] at hk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
    exact hk.1
  by_cases hcond : d ≤ 14 ∧ ix ≤ hMax ∧ stripAllowed wall ((ix : ℤ) - (hOff : ℤ)) = true
  · simp only [hcond.1, hcond.2.1, hcond.2.2, decide_true, Bool.true_and]
    rw [List.any_eq_true]
    refine ⟨d, List.mem_range.mpr (by omega), ?_⟩
    have hle : d * pitch ≤ d * pitch + ix := Nat.le_add_right _ _
    have hsub : d * pitch + ix - d * pitch = ix := by omega
    rw [decide_eq_true hle, Bool.true_and, hsub, stripRowMask_testBit h1 h2]
    simp [hcond.2.1, hcond.2.2]
  · have hrhs : (decide (d ≤ 14) && decide (ix ≤ hMax) && stripAllowed wall ((ix : ℤ) - (hOff : ℤ))) = false := by
      cases hv : (decide (d ≤ 14) && decide (ix ≤ hMax) && stripAllowed wall ((ix : ℤ) - (hOff : ℤ))) with
      | false => rfl
      | true =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
        exact (hcond ⟨hv.1.1, hv.1.2, hv.2⟩).elim
    rw [hrhs, Bool.eq_false_iff]; intro hA; rw [List.any_eq_true] at hA; rcases hA with ⟨d', hd', hbit⟩
    rw [List.mem_range] at hd'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hbit
    have hle_max := hrm _ hbit.2
    have hd_eq : d' = d := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmul : (d' + 1) * pitch ≤ d * pitch := Nat.mul_le_mul_right pitch hlt
        have hexp : (d' + 1) * pitch = d' * pitch + pitch := by ring
        omega
      · have hmul : (d + 1) * pitch ≤ d' * pitch := Nat.mul_le_mul_right pitch hgt
        have hexp : (d + 1) * pitch = d * pitch + pitch := by ring
        omega
    subst d'
    have hsub : d * pitch + ix - d * pitch = ix := by omega
    rw [hsub, stripRowMask_testBit h1 h2] at hbit
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hbit
    exact hcond ⟨by omega, hbit.2.1, hbit.2.2⟩

def StripBitMatches (wall : Bool) (hOff hMax : ℕ) (B H : ℤ × ℕ → Bool) (st : ℕ × ℕ) : Prop :=
  (∀ i, (stripBitMask wall hOff hMax).testBit i = false → st.1.testBit i = false ∧ st.2.testBit i = false) ∧
  (∀ ix d : ℕ, ix ≤ hMax → d ≤ 14 →
    st.1.testBit (d * (hMax + 8) + ix) = B ((ix : ℤ) - (hOff : ℤ), d) ∧
    st.2.testBit (d * (hMax + 8) + ix) = H ((ix : ℤ) - (hOff : ℤ), d))

lemma filter_cons_length_eq {α β : Type} (f : α → Bool) (g : β → Bool) {a : α} {b : β}
    {la : List α} {lb : List β} (h1 : f a = g b) (h2 : (la.filter f).length = (lb.filter g).length) :
    ((a :: la).filter f).length = ((b :: lb).filter g).length := by
  simp only [List.filter_cons, h1]; split_ifs <;> simp [h2]

lemma foldl_strip_clean (b mask idx : ℕ) (hmask : mask.testBit idx = false)
    (ms : List (Bool × ℕ)) (o m : ℕ) (ho : o.testBit idx = false) (hm : m.testBit idx = false) :
    let res := ms.foldl (fun (acc : ℕ × ℕ) s =>
      let v := stripShiftMask b mask s.1 s.2
      (acc.1 ||| v, acc.2 ||| (acc.1 &&& v))) (o, m)
    res.1.testBit idx = false ∧ res.2.testBit idx = false := by
  induction ms generalizing o m with
  | nil => exact ⟨ho, hm⟩
  | cons s rest ih =>
    simp only [List.foldl_cons]
    apply ih
    · unfold stripShiftMask; simp [Nat.testBit_or, Nat.testBit_and, ho, hmask]
    · unfold stripShiftMask; simp [Nat.testBit_or, Nat.testBit_and, hm, ho, hmask]

lemma stepStripBits_sound {c : ℕ} (hc : c = 2 ∨ c = 3) (wall : Bool) {hOff hMax : ℕ}
    (h1 : 1 ≤ hOff) (h2 : hOff ≤ hMax) (h3 : 10 ≤ hMax)
    {B H : ℤ × ℕ → Bool} {st : ℕ × ℕ}
    (hm : StripBitMatches wall hOff hMax B H st)
    (hBsupp : ∀ h d, B (h, d) = true → -(hOff : ℤ) + 3 ≤ h ∧ h ≤ (hMax : ℤ) - (hOff : ℤ) - 3) :
    StripBitMatches wall hOff hMax (stripStepB c wall B H) (stripStepH c wall B H)
      (stepStripBits c wall hOff hMax st) := by
  set pitch := hMax + 8
  set mask := stripBitMask wall hOff hMax
  have hclean_out : ∀ i, mask.testBit i = false →
      (stepStripBits c wall hOff hMax st).1.testBit i = false ∧
      (stepStripBits c wall hOff hMax st).2.testBit i = false := by
    intro i hi
    unfold stepStripBits
    dsimp only
    have hfc := foldl_strip_clean st.1 mask i hi (stripBitShifts c pitch) 0 0
      (Nat.zero_testBit i) (Nat.zero_testBit i)
    dsimp only at hfc
    have hp0 : ((st.2 <<< (c * pitch)) &&& mask).testBit i = false := by
      rw [Nat.testBit_and, hi, Bool.and_false]
    constructor
    · rw [testBit_birth_expr, hfc.1]; rfl
    · rw [Nat.testBit_or, hp0, hfc.1]; rfl
  refine ⟨hclean_out, ?_⟩
  intro ix d hix hd
  set idx := d * pitch + ix
  set h : ℤ := (ix : ℤ) - (hOff : ℤ)
  by_cases hall : stripAllowed wall h = false
  · have hmf : mask.testBit idx = false := by
      unfold mask idx pitch
      rw [stripBitMask_testBit h1 h2 (by omega)]
      have hall' : stripAllowed wall ((ix : ℤ) - (hOff : ℤ)) = false := hall
      simp [hall']
    have hco := hclean_out idx hmf
    constructor
    · rw [hco.1]; unfold stripStepB; simp [hall]
    · rw [hco.2]; unfold stripStepH; simp [hall]
  · have hallt : stripAllowed wall h = true := by cases hv : stripAllowed wall h <;> simp_all
    have hmt : mask.testBit idx = true := by
      unfold mask idx pitch
      rw [stripBitMask_testBit h1 h2 (by omega)]
      have hallt' : stripAllowed wall ((ix : ℤ) - (hOff : ℤ)) = true := hallt
      simp [hd, hix, hallt']
    have hprev : ((st.2 <<< (c * pitch)) &&& mask).testBit idx =
        (decide (c ≤ d) && H (h, d - c)) := by
      rw [Nat.testBit_and, hmt, Bool.and_true, Nat.testBit_shiftLeft]
      by_cases hcd : c ≤ d
      · have hle : c * pitch ≤ idx := by
          unfold idx; have := Nat.mul_le_mul_right pitch hcd; omega
        have hsub : idx - c * pitch = (d - c) * pitch + ix := by
          unfold idx
          have h1' : (d - c) * pitch + c * pitch = d * pitch := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hcd]
          omega
        rw [decide_eq_true hle, Bool.true_and, hsub, decide_eq_true hcd, Bool.true_and]
        exact (hm.2 ix (d - c) hix (by omega)).2
      · have hgt : ¬ c * pitch ≤ idx := by
          unfold idx
          have h1' : (d + 1) * pitch ≤ c * pitch := Nat.mul_le_mul_right pitch (by omega)
          have h2' : (d + 1) * pitch = d * pitch + pitch := by ring
          omega
        simp [hgt, hcd]
    have hmove : ∀ (isL : Bool) (k : ℕ) (dh : ℤ) (dd : ℕ),
        ((isL = true ∧ dd = 0 ∧ dh = 1 ∧ k = 1) ∨
         (isL = false ∧ dd = 0 ∧ dh = -1 ∧ k = 1) ∨
         (isL = true ∧ 1 ≤ dd ∧ dd ≤ 6 ∧ -3 ≤ dh ∧ dh ≤ 3 ∧ (k : ℤ) = (dd : ℤ) * (pitch : ℤ) + dh)) →
        (stripShiftMask st.1 mask isL k).testBit idx =
          (decide (dd ≤ d) && B (h - dh, d - dd)) := by
      intro isL k dh dd hspec
      unfold stripShiftMask
      rw [Nat.testBit_and, hmt, Bool.and_true]
      rcases hspec with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, hdd1, hdd6, hdh1, hdh2, hk⟩
      · simp only [↓reduceIte, Nat.zero_le, decide_true, Bool.true_and, Nat.sub_zero, Nat.testBit_shiftLeft]
        by_cases hix0 : ix = 0
        · have hB0 : B (h - 1, d) = false := by
            cases hv : B (h - 1, d) with | false => rfl | true =>
              exfalso; have := (hBsupp _ _ hv).1; omega
          rw [hB0]
          by_cases hd0 : d = 0
          · subst hd0 hix0; unfold idx; simp
          · have hle : 1 ≤ idx := by
              unfold idx pitch
              calc 1 ≤ 1 * (hMax + 8) := by omega
                _ ≤ d * (hMax + 8) := Nat.mul_le_mul_right _ (by omega)
                _ ≤ d * (hMax + 8) + ix := Nat.le_add_right _ _
            rw [decide_eq_true hle, Bool.true_and]
            have hsub : idx - 1 = (d - 1) * pitch + (hMax + 7) := by
              unfold idx pitch; rw [hix0]
              have h1' : (d - 1) * (hMax + 8) + (hMax + 8) = d * (hMax + 8) := by
                rw [← Nat.succ_mul]; congr 1; omega
              omega
            rw [hsub]
            apply (hm.1 _ _).1
            unfold pitch
            rw [stripBitMask_testBit h1 h2 (by omega)]
            simp [show ¬ hMax + 7 ≤ hMax by omega]
        · have hle : 1 ≤ idx := by unfold idx; omega
          have hsub : idx - 1 = d * pitch + (ix - 1) := by unfold idx; omega
          rw [decide_eq_true hle, Bool.true_and, hsub]
          have hhm : (((ix - 1 : ℕ) : ℤ) - (hOff : ℤ)) = h - 1 := by omega
          rw [(hm.2 (ix - 1) d (by omega) hd).1, hhm]
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_le, decide_true, Bool.true_and, Nat.sub_zero,
          Nat.testBit_shiftRight]
        by_cases hixm : ix = hMax
        · have hB0 : B (h - (-1), d) = false := by
            cases hv : B (h - (-1), d) with | false => rfl | true =>
              exfalso; have := (hBsupp _ _ hv).2; omega
          rw [hB0]
          have hadd : idx + 1 = d * pitch + (hMax + 1) := by unfold idx; rw [hixm]; omega
          rw [Nat.add_comm, hadd]
          apply (hm.1 _ _).1
          unfold pitch
          rw [stripBitMask_testBit h1 h2 (by omega)]
          simp [show ¬ hMax + 1 ≤ hMax by omega]
        · have hadd : idx + 1 = d * pitch + (ix + 1) := by unfold idx; omega
          rw [Nat.add_comm, hadd]
          have hhp : (((ix + 1 : ℕ) : ℤ) - (hOff : ℤ)) = h - (-1) := by omega
          rw [(hm.2 (ix + 1) d (by omega) hd).1, hhp]
      · simp only [↓reduceIte, Nat.testBit_shiftLeft]
        by_cases hdd : dd ≤ d
        · rw [decide_eq_true hdd, Bool.true_and]
          by_cases hin : 0 ≤ (ix : ℤ) - dh ∧ (ix : ℤ) - dh ≤ (hMax : ℤ)
          · set ix' : ℕ := ((ix : ℤ) - dh).toNat
            have hix'z : (ix' : ℤ) = (ix : ℤ) - dh := by omega
            have hix'le : ix' ≤ hMax := by omega
            have hle : k ≤ idx := by
              unfold idx
              have : dd * pitch ≤ d * pitch := Nat.mul_le_mul_right pitch hdd
              omega
            have hsub : idx - k = (d - dd) * pitch + ix' := by
              unfold idx
              have h1' : (d - dd) * pitch + dd * pitch = d * pitch := by
                rw [← Nat.add_mul, Nat.sub_add_cancel hdd]
              omega
            rw [decide_eq_true hle, Bool.true_and, hsub]
            have hh' : (ix' : ℤ) - (hOff : ℤ) = h - dh := by omega
            rw [(hm.2 ix' (d - dd) hix'le (by omega)).1, hh']
          · have hB0 : B (h - dh, d - dd) = false := by
              cases hv : B (h - dh, d - dd) with | false => rfl | true =>
                exfalso; have hs := hBsupp _ _ hv; omega
            rw [hB0]
            by_cases hle : k ≤ idx
            · rw [decide_eq_true hle, Bool.true_and]
              by_cases hlt0 : (ix : ℤ) - dh < 0
              · have hdgt : dd < d := by
                  by_contra h'
                  have hdeq : dd = d := by omega
                  unfold idx at hle; rw [← hdeq] at hle; omega
                set r : ℕ := ((pitch : ℤ) + (ix : ℤ) - dh).toNat
                have hr1 : hMax < r := by unfold r pitch; omega
                have hr2 : r < pitch := by unfold r pitch; omega
                have hsub : idx - k = (d - dd - 1) * pitch + r := by
                  unfold idx
                  have h1' : (d - dd - 1) * pitch + pitch + dd * pitch = d * pitch := by
                    have : (d - dd - 1) + 1 + dd = d := by omega
                    calc (d - dd - 1) * pitch + pitch + dd * pitch
                        = ((d - dd - 1) + 1 + dd) * pitch := by ring
                      _ = d * pitch := by rw [this]
                  omega
                rw [hsub]
                apply (hm.1 _ _).1
                unfold pitch
                rw [stripBitMask_testBit h1 h2 (by unfold pitch at hr2; exact hr2)]
                simp [show ¬ r ≤ hMax by omega]
              · set r : ℕ := ((ix : ℤ) - dh).toNat
                have hr1 : hMax < r := by unfold r; omega
                have hr2 : r < pitch := by unfold r pitch; omega
                have hsub : idx - k = (d - dd) * pitch + r := by
                  unfold idx
                  have h1' : (d - dd) * pitch + dd * pitch = d * pitch := by
                    rw [← Nat.add_mul, Nat.sub_add_cancel hdd]
                  omega
                rw [hsub]
                apply (hm.1 _ _).1
                unfold pitch
                rw [stripBitMask_testBit h1 h2 (by unfold pitch at hr2; exact hr2)]
                simp [show ¬ r ≤ hMax by omega]
            · simp [hle]
        · rw [decide_eq_false hdd, Bool.false_and]
          by_cases hle : k ≤ idx
          · exfalso
            unfold idx at hle
            have h1' : (d + 1) * pitch ≤ dd * pitch := Nat.mul_le_mul_right pitch (by omega)
            have h2' : (d + 1) * pitch = d * pitch + pitch := by ring
            omega
          · simp [hle]
    have hcnt_any :
        ((stripBitShifts c pitch).filter (fun s => (stripShiftMask st.1 mask s.1 s.2).testBit idx)).length =
          stripHitCount c B h d := by
      unfold stripHitCount
      set f : Bool × ℕ → Bool := fun s => (stripShiftMask st.1 mask s.1 s.2).testBit idx
      set g : ℤ × ℕ → Bool := fun m => decide (m.2 ≤ d) && B (h - m.1, d - m.2)
      rcases hc with rfl | rfl
      · unfold stripBitShifts stripMoves
        simp only [↓reduceIte]
        exact filter_cons_length_eq f g (hmove true 1 1 0 (Or.inl ⟨rfl, rfl, rfl, rfl⟩)) <|
          filter_cons_length_eq f g (hmove false 1 (-1) 0 (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))) <|
          filter_cons_length_eq f g (hmove true (pitch + 2) 2 1 (Or.inr (Or.inr ⟨rfl, by omega, by omega, by omega, by omega, by push_cast; ring⟩))) <|
          filter_cons_length_eq f g (hmove true (pitch - 2) (-2) 1 (Or.inr (Or.inr ⟨rfl, by omega, by omega, by omega, by omega, by omega⟩))) <|
          filter_cons_length_eq f g (hmove true (3 * pitch + 2) 2 3 (Or.inr (Or.inr ⟨rfl, by omega, by omega, by omega, by omega, by push_cast; ring⟩))) <|
          filter_cons_length_eq f g (hmove true (3 * pitch - 2) (-2) 3 (Or.inr (Or.inr ⟨rfl, by omega, by omega, by omega, by omega, by omega⟩))) <|
          filter_cons_length_eq f g (hmove true (4 * pitch + 1) 1 4 (Or.inr (Or.inr ⟨rfl, by omega, by omega, by omega, by omega, by push_cast; ring⟩))) <|
          filter_cons_length_eq f g (hmove true (4 * pitch - 1) (-1) 4 (Or.inr (Or.inr ⟨rfl, by omega, by omega, by omega, by omega, by omega⟩))) rfl
      · unfold stripBitShifts stripMoves
        simp only [show ¬(3 = 2) by decide, ↓reduceIte]
        exact filter_cons_length_eq f g (hmove true 1 1 0 (Or.inl ⟨rfl, rfl, rfl, rfl⟩)) <|
          filter_cons_length_eq f g (hmove false 1 (-1) 0 (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))) <|
          filter_cons_length_eq f g (hmove true (2 * pitch + 3) 3 2 (Or.inr (Or.inr ⟨rfl, by omega, by omega, by omega, by omega, by push_cast; ring⟩))) <|
          filter_cons_length_eq f g (hmove true (2 * pitch - 3) (-3) 2 (Or.inr (Or.inr ⟨rfl, by omega, by omega, by omega, by omega, by omega⟩))) <|
          filter_cons_length_eq f g (hmove true (4 * pitch + 3) 3 4 (Or.inr (Or.inr ⟨rfl, by omega, by omega, by omega, by omega, by push_cast; ring⟩))) <|
          filter_cons_length_eq f g (hmove true (4 * pitch - 3) (-3) 4 (Or.inr (Or.inr ⟨rfl, by omega, by omega, by omega, by omega, by omega⟩))) <|
          filter_cons_length_eq f g (hmove true (6 * pitch + 1) 1 6 (Or.inr (Or.inr ⟨rfl, by omega, by omega, by omega, by omega, by push_cast; ring⟩))) <|
          filter_cons_length_eq f g (hmove true (6 * pitch - 1) (-1) 6 (Or.inr (Or.inr ⟨rfl, by omega, by omega, by omega, by omega, by omega⟩))) rfl
    have hany : decide (1 ≤ stripHitCount c B h d) =
        (stripMoves c).any (fun m => decide (m.2 ≤ d) && B (h - m.1, d - m.2)) := by
      unfold stripHitCount
      by_cases ha : (stripMoves c).any (fun m => decide (m.2 ≤ d) && B (h - m.1, d - m.2)) = true
      · rw [ha]
        rw [List.any_eq_true] at ha
        obtain ⟨m, hm1, hm2⟩ := ha
        have hpos : 0 < ((stripMoves c).filter (fun m => decide (m.2 ≤ d) && B (h - m.1, d - m.2))).length :=
          List.length_pos_of_mem (List.mem_filter.mpr ⟨hm1, hm2⟩)
        exact decide_eq_true (by omega)
      · have hf : (stripMoves c).any (fun m => decide (m.2 ≤ d) && B (h - m.1, d - m.2)) = false := by
          cases hv : (stripMoves c).any (fun m => decide (m.2 ≤ d) && B (h - m.1, d - m.2)) <;> simp_all
        rw [hf]
        have hempty : (stripMoves c).filter (fun m => decide (m.2 ≤ d) && B (h - m.1, d - m.2)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro m hm1 hm2
          have : (stripMoves c).any (fun m => decide (m.2 ≤ d) && B (h - m.1, d - m.2)) = true :=
            List.any_eq_true.mpr ⟨m, hm1, hm2⟩
          rw [hf] at this; exact Bool.noConfusion this
        rw [hempty]; decide
    unfold stepStripBits
    dsimp only
    have hfc := foldl_bit_count (fun s : Bool × ℕ => stripShiftMask st.1 mask s.1 s.2) idx (stripBitShifts c pitch) 0 0
    dsimp only at hfc
    rw [Nat.zero_testBit, Bool.false_or, Bool.false_and, Bool.false_or, hcnt_any] at hfc
    constructor
    · rw [testBit_birth_expr, hfc.1, hfc.2, hprev]
      unfold stripStepB
      simp only [hd, decide_true, Bool.true_and, hallt]
      set cnt := stripHitCount c B h d
      cases (decide (c ≤ d) && H (h, d - c))
      · by_cases h1c : cnt = 1
        · rw [h1c]; decide
        · by_cases h0c : cnt = 0
          · rw [h0c]; decide
          · have hge1 : 1 ≤ cnt := by omega
            have hge2 : 2 ≤ cnt := by omega
            simp [h1c, hge1, hge2]
      · simp
    · rw [Nat.testBit_or, hprev, hfc.1, hany]
      unfold stripStepH
      simp only [hd, decide_true, Bool.true_and, hallt]

/-! ### Pure-Nat finite `decide +kernel` certificates: `barrier(2)`, `barrier(3)`, `wall2` -/

def originStripBits (c : ℕ) : ℕ × ℕ :=
  iterStripBits c false 80 200 16 (1 <<< 80, 1 <<< 80)

/-- Extract the 29-bit patch for `side` (`isPos = true` -> +16 -> cols 82..110; `false` -> -16 -> cols 50..78)
    shifted to cols 0..28 in each row of stride `pitch`! -/
def placePatchNat (origH : ℕ) (isPos : Bool) (uIdx pitch : ℕ) : ℕ :=
  let srcBase := if isPos then 82 else 50
  let dstBase := uIdx - 14
  let mask29 := (1 <<< 29) - 1
  (List.range 15).foldl (fun acc d =>
    let rowBits := (origH >>> (d * 208 + srcBase)) &&& mask29
    acc ||| (rowBits <<< (d * pitch + dstBase))) 0

/-- Build initial `(B, H)` from a list of `(uIdx, isPos)` (where `uIdx = u + hOff ≥ 14`). -/
def buildSeedBitsNat (origH : ℕ) (wall : Bool) (hOff hMax : ℕ) (seeds : List (ℕ × Bool)) : ℕ × ℕ :=
  let pitch := hMax + 8
  let mask := stripBitMask wall hOff hMax
  let b := seeds.foldl (fun acc pr => acc ||| (1 <<< pr.1)) 0
  let h := seeds.foldl (fun acc pr => acc ||| placePatchNat origH pr.2 pr.1 pitch) 0
  (b &&& mask, h &&& mask)

/-- `sideCode`: 0 = absent, 1 = neg (-1), 2 = pos (+1). -/
def checkBarrier (c : ℕ) : Bool :=
  let orig := originStripBits c
  let origH := orig.2
  let origOk := orig.1 == ((1 <<< 64) ||| (1 <<< 96))
  let codes : List ℕ := [0, 1, 2]
  let bulkOk := codes.all fun lc =>
    codes.all fun rc =>
      let seeds :=
        (if lc == 0 then [] else [(80, lc == 2)]) ++
        (if rc == 0 then [] else [(112, rc == 2)])
      let st0 := buildSeedBitsNat origH false 80 200 seeds
      let st16 := iterStripBits c false 80 200 16 st0
      let hasL := lc != 0
      let hasR := rc != 0
      let hasMid := hasL != hasR
      -- On h in [0..32] (ix in [80..112]), d in [0..14]:
      let mask33 := (1 <<< 33) - 1
      let okB := (List.range 15).all fun d =>
        let rowB := (st16.1 >>> (d * 208 + 80)) &&& mask33
        rowB == (if hasMid && d == 0 then (1 <<< 16) else 0)
      let okH := if !hasMid then true else
        let wantPos := hasL
        let srcBase := if wantPos then 82 else 50
        let mask29 := (1 <<< 29) - 1
        (List.range 15).all fun d =>
          let gotRow := (st16.2 >>> (d * 208 + 82)) &&& mask29
          let wantRow := (origH >>> (d * 208 + srcBase)) &&& mask29
          gotRow == wantRow
      okB && okH
  -- Shell at T = 256: 16 seeds at ix = 320 - 240 + 32*j = 80 + 32*j, alternating false, true, ...
  let shellSeeds : List (ℕ × Bool) :=
    (List.range 16).map fun j => (80 + 32 * j, j % 2 == 1)
  let sh0 := buildSeedBitsNat origH false 320 640 shellSeeds
  let sh16 := iterStripBits c false 320 640 16 sh0
  let shBOk := sh16.1 == ((1 <<< 64) ||| (1 <<< 576))
  -- Edge deltas (isPosH, |dh|, isPosD, |dd|) for fixed time T:
  -- c=2: (b, -a) for (a,b) in K -> only need dd > 0 since d in {6,7,8} and d+dd > 8!
  -- Wait: for d=6, need dd >= 3 (impossible for c=2 since |a|<=2! Only d=7 (dd=2) and d=8 (dd=1,2)!)
  -- Keep all positive-dd deltas:
  -- c=2: (dh=+1,dd=+2), (dh=-1,dd=+2), (dh=+2,dd=+1), (dh=-2,dd=+1)
  -- c=3: (a+b, a-b) with a-b > 0:
  --   (2,1) -> (3,1); (2,-1) -> (1,3); (1,-2) -> (-1,3); (-1,-2) -> (-3,1)
  let edgeDeltas : List (Bool × ℕ × ℕ) :=
    if c == 2 then
      [(true, 1, 2), (false, 1, 2), (true, 2, 1), (false, 2, 1)]
    else
      [(true, 3, 1), (true, 1, 3), (false, 1, 3), (false, 3, 1)]
  let shCutOk := ([6, 7, 8] : List ℕ).all fun d =>
    let bound : ℕ := if c == 2 then 256 else 256 - d
    (List.range (2 * bound + 1)).all fun i =>
      let ix := 320 - bound + i
      if c == 3 && (d + ix) % 2 != 0 then true else
      edgeDeltas.all fun ed =>
        let (posH, adh, dd) := ed
        let d' := d + dd
        if d' ≤ 8 then true else
        let ix' := if posH then ix + adh else ix - adh
        sh16.2.testBit (d * 648 + ix) || sh16.2.testBit (d' * 648 + ix')
  origOk && bulkOk && shBOk && shCutOk

set_option maxHeartbeats 2000000 in
lemma barrier2_verified : checkBarrier 2 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma barrier3_verified : checkBarrier 3 = true := by decide +kernel

end BentStripBits

namespace BentExterior

open BentCore BentCorner BentStrip BentStripBits

lemma placePatchNat_testBit (origH : ℕ) (isPos : Bool) {uIdx pitch d ix : ℕ}
    (hu1 : 14 ≤ uIdx) (hu2 : uIdx + 14 < pitch) (hix : ix < pitch) :
    (placePatchNat origH isPos uIdx pitch).testBit (d * pitch + ix) =
      (decide (d ≤ 14) && decide (uIdx - 14 ≤ ix) && decide (ix ≤ uIdx + 14) &&
       origH.testBit (d * 208 + (if isPos then 82 else 50) + (ix - (uIdx - 14)))) := by
  unfold placePatchNat
  set srcBase := if isPos then 82 else 50
  set dstBase := uIdx - 14
  set mask29 := (1 <<< 29) - 1
  have hfold : ∀ (ls : List ℕ) (init idx : ℕ),
      (ls.foldl (fun acc d' =>
        let rowBits := (origH >>> (d' * 208 + srcBase)) &&& mask29
        acc ||| (rowBits <<< (d' * pitch + dstBase))) init).testBit idx =
      (init.testBit idx || ls.any (fun d' =>
        decide (d' * pitch + dstBase ≤ idx) &&
        ((origH >>> (d' * 208 + srcBase)) &&& mask29).testBit (idx - (d' * pitch + dstBase)))) := by
    intro ls
    induction ls with
    | nil => intro init idx; simp
    | cons d' rest ih =>
      intro init idx
      simp only [List.foldl_cons, List.any_cons]
      rw [ih, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_assoc]
  rw [hfold, Nat.zero_testBit, Bool.false_or]
  have hmask29 : ∀ k, mask29.testBit k = decide (k < 29) := by
    intro k; exact testBit_pow2_sub_one 29 k
  by_cases hc : d ≤ 14 ∧ dstBase ≤ ix ∧ ix ≤ uIdx + 14
  · simp only [hc.1, hc.2.1, hc.2.2, decide_true, Bool.true_and]
    cases hv : origH.testBit (d * 208 + srcBase + (ix - dstBase)) with
    | true =>
      rw [List.any_eq_true]
      refine ⟨d, List.mem_range.mpr (by omega), ?_⟩
      have hle : d * pitch + dstBase ≤ d * pitch + ix := by omega
      have hsub : d * pitch + ix - (d * pitch + dstBase) = ix - dstBase := by omega
      rw [decide_eq_true hle, Bool.true_and, hsub, Nat.testBit_and, Nat.testBit_shiftRight, hmask29]
      simp [hv, show ix - dstBase < 29 by omega]
    | false =>
      rw [Bool.eq_false_iff]; intro hA; rw [List.any_eq_true] at hA
      rcases hA with ⟨d', hd', hcond⟩
      rw [List.mem_range] at hd'
      simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_and, Nat.testBit_shiftRight, hmask29] at hcond
      have hdeq : d' = d := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hmul : (d' + 1) * pitch ≤ d * pitch := Nat.mul_le_mul_right pitch hlt
          have hexp : (d' + 1) * pitch = d' * pitch + pitch := by ring
          omega
        · have hmul : (d + 1) * pitch ≤ d' * pitch := Nat.mul_le_mul_right pitch hgt
          have hexp : (d + 1) * pitch = d * pitch + pitch := by ring
          omega
      subst d'
      have hsub : d * pitch + ix - (d * pitch + dstBase) = ix - dstBase := by omega
      rw [hsub, hv] at hcond; exact Bool.noConfusion hcond.2.1
  · have hrhs : (decide (d ≤ 14) && decide (dstBase ≤ ix) && decide (ix ≤ uIdx + 14) &&
        origH.testBit (d * 208 + srcBase + (ix - dstBase))) = false := by
      cases hval : (decide (d ≤ 14) && decide (dstBase ≤ ix) && decide (ix ≤ uIdx + 14)) with
      | false => simp
      | true =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
        exact (hc ⟨hval.1.1, hval.1.2, hval.2⟩).elim
    rw [hrhs, Bool.eq_false_iff]; intro hA; rw [List.any_eq_true] at hA
    rcases hA with ⟨d', hd', hcond⟩
    rw [List.mem_range] at hd'
    simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_and, Nat.testBit_shiftRight, hmask29] at hcond
    have hdeq : d' = d := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmul : (d' + 1) * pitch ≤ d * pitch := Nat.mul_le_mul_right pitch hlt
        have hexp : (d' + 1) * pitch = d' * pitch + pitch := by ring
        omega
      · have hmul : (d + 1) * pitch ≤ d' * pitch := Nat.mul_le_mul_right pitch hgt
        have hexp : (d + 1) * pitch = d * pitch + pitch := by ring
        omega
    subst d'
    exact hc ⟨by omega, by omega, by omega⟩

def knightListC3 : List Cell :=
  [(1, -2), (2, -1), (-1, -2), (2, 1), (-2, -1), (1, 2), (-2, 1), (-1, 2)]

lemma knightListC3_perm : knightListC3.Perm knightList := by decide

lemma any_cons_eq {α β : Type} (f : α → Bool) (g : β → Bool) {a : α} {b : β}
    {la : List α} {lb : List β} (h1 : f a = g b) (h2 : la.any f = lb.any g) :
    (a :: la).any f = (b :: lb).any g := by
  simp only [List.any_cons, h1, h2]

lemma list_any_eq_of_mem {α : Type*} {l : List α} {f g : α → Bool}
    (h : ∀ x ∈ l, f x = g x) : l.any f = l.any g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.any_cons, h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

lemma baseBH_symm (f : Cell → Cell) (hf0 : f (0, 0) = (0, 0))
    (hfadd : ∀ p q, f (p + q) = f p + f q)
    (hfinj : Function.Injective f)
    (hfperm : (knightList.map f).Perm knightList) :
    ∀ t p, (baseBH t).1 (f p) = (baseBH t).1 p ∧ (baseBH t).2 (f p) = (baseBH t).2 p := by
  intro t
  induction t with
  | zero =>
    intro p
    simp only [baseBH, evolve, originB]
    have hiff : f p = (0, 0) ↔ p = (0, 0) := by
      constructor
      · intro h; exact hfinj (h.trans hf0.symm)
      · rintro rfl; exact hf0
    simp [hiff]
  | succ t ih =>
    intro p
    have ihB : ∀ q, (baseBH t).1 (f q) = (baseBH t).1 q := fun q => (ih q).1
    have ihH : ∀ q, (baseBH t).2 (f q) = (baseBH t).2 q := fun q => (ih q).2
    have hcnt : hitCount (baseBH t).1 (f p) = hitCount (baseBH t).1 p := by
      unfold hitCount
      rw [← (hfperm.filter (fun d => (baseBH t).1 (f p + d))).length_eq,
          List.filter_map, List.length_map]
      congr 1
      apply List.filter_congr
      intro d _
      change (baseBH t).1 (f p + f d) = (baseBH t).1 (p + d)
      rw [← hfadd, ihB]
    have hany : knightList.any (fun d => (baseBH t).1 (f p + d)) =
        knightList.any (fun d => (baseBH t).1 (p + d)) := by
      cases hv : knightList.any (fun d => (baseBH t).1 (p + d)) with
      | true =>
        rw [List.any_eq_true] at hv ⊢
        rcases hv with ⟨d, hd, hbd⟩
        refine ⟨f d, hfperm.subset (List.mem_map.mpr ⟨d, hd, rfl⟩), ?_⟩
        rw [← hfadd, ihB]; exact hbd
      | false =>
        rw [Bool.eq_false_iff]; intro hA; rw [List.any_eq_true] at hA
        rcases hA with ⟨d', hd', hbd'⟩
        have hm := hfperm.symm.subset hd'
        rw [List.mem_map] at hm
        rcases hm with ⟨d, hd, rfl⟩
        rw [← hfadd, ihB] at hbd'
        have : knightList.any (fun d => (baseBH t).1 (p + d)) = true :=
          List.any_eq_true.mpr ⟨d, hd, hbd'⟩
        rw [hv] at this; exact Bool.noConfusion this
    constructor
    · change (!((baseBH t).2 (f p)) && decide (hitCount (baseBH t).1 (f p) = 1)) =
        (!((baseBH t).2 p) && decide (hitCount (baseBH t).1 p = 1))
      rw [ihH, hcnt]
    · change ((baseBH t).2 (f p) || knightList.any (fun d => (baseBH t).1 (f p + d))) =
        ((baseBH t).2 p || knightList.any (fun d => (baseBH t).1 (p + d)))
      rw [ihH, hany]

lemma baseBH_sw (t : ℕ) (x y : ℤ) :
    (baseBH t).1 (y, x) = (baseBH t).1 (x, y) ∧ (baseBH t).2 (y, x) = (baseBH t).2 (x, y) :=
  baseBH_symm (fun p => (p.2, p.1)) rfl (fun _ _ => rfl)
    (fun ⟨a, b⟩ ⟨c, d⟩ h => by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl) (by decide) t (x, y)

lemma baseBH_nx (t : ℕ) (x y : ℤ) :
    (baseBH t).1 (-x, y) = (baseBH t).1 (x, y) ∧ (baseBH t).2 (-x, y) = (baseBH t).2 (x, y) :=
  baseBH_symm (fun p => (-p.1, p.2)) (by simp)
    (fun _ _ => Prod.ext (by simp only [Prod.fst_add]; ring) rfl)
    (fun ⟨a, b⟩ ⟨c, d⟩ h => by rcases Prod.mk.inj h with ⟨h1, h2⟩; exact Prod.ext (by omega) h2)
    (by decide) t (x, y)

lemma baseBH_ny (t : ℕ) (x y : ℤ) :
    (baseBH t).1 (x, -y) = (baseBH t).1 (x, y) ∧ (baseBH t).2 (x, -y) = (baseBH t).2 (x, y) :=
  baseBH_symm (fun p => (p.1, -p.2)) (by simp)
    (fun _ _ => Prod.ext rfl (by simp only [Prod.snd_add]; ring))
    (fun ⟨a, b⟩ ⟨c, d⟩ h => by rcases Prod.mk.inj h with ⟨h1, h2⟩; exact Prod.ext h1 (by omega))
    (by decide) t (x, y)

/-! ### Part 2: Exact bridge between `stripEvolve c false` and `baseBH` (`c = 2` and `c = 3`) -/

def stripOrigin : ℤ × ℕ → Bool := fun p => decide (p = (0, 0))

def baseStripB (c : ℕ) (t : ℕ) (p : ℤ × ℕ) : Bool :=
  if c = 2 then
    decide (p.2 ≤ 14) && (baseBH t).1 (2 * (t : ℤ) - (p.2 : ℤ), p.1)
  else
    decide (p.2 ≤ 14) && decide ((p.1 + (p.2 : ℤ) - 3 * (t : ℤ)) % 2 = 0) &&
      (baseBH t).1 ((p.1 + (p.2 : ℤ) - 3 * (t : ℤ)) / 2, (p.1 - (p.2 : ℤ) + 3 * (t : ℤ)) / 2)

def baseStripH (c : ℕ) (t : ℕ) (p : ℤ × ℕ) : Bool :=
  if c = 2 then
    decide (p.2 ≤ 14) && (baseBH t).2 (2 * (t : ℤ) - (p.2 : ℤ), p.1)
  else
    decide (p.2 ≤ 14) && decide ((p.1 + (p.2 : ℤ) - 3 * (t : ℤ)) % 2 = 0) &&
      (baseBH t).2 ((p.1 + (p.2 : ℤ) - 3 * (t : ℤ)) / 2, (p.1 - (p.2 : ℤ) + 3 * (t : ℤ)) / 2)

def knightListC2 : List Cell :=
  [(-2, -1), (-2, 1), (-1, -2), (-1, 2), (1, -2), (1, 2), (2, -1), (2, 1)]

lemma knightListC2_perm : knightListC2.Perm knightList := by decide

lemma strip_base_bridge {c : ℕ} (hc : c = 2 ∨ c = 3) (t : ℕ) :
    ∀ p : ℤ × ℕ,
      (stripEvolve c false stripOrigin stripOrigin t).1 p = baseStripB c t p ∧
      (stripEvolve c false stripOrigin stripOrigin t).2 p = baseStripH c t p := by
  induction t with
  | zero =>
    intro ⟨h, d⟩
    rcases hc with rfl | rfl
    · unfold stripEvolve baseStripB baseStripH stripOrigin baseBH evolve originB
      simp only [↓reduceIte, Nat.cast_zero, mul_zero, zero_sub]
      by_cases h0 : (h, d) = (0, 0)
      · rcases Prod.mk.inj h0 with ⟨rfl, rfl⟩; decide
      · have hne : (-(d : ℤ), h) ≠ (0, 0) := by
          intro heq; rcases Prod.mk.inj heq with ⟨hd, hh⟩
          exact h0 (Prod.ext hh (by omega))
        simp [h0, hne]
    · unfold stripEvolve baseStripB baseStripH stripOrigin baseBH evolve originB
      simp only [show ¬(3 = 2) by decide, ↓reduceIte, Nat.cast_zero, mul_zero, sub_zero, add_zero]
      by_cases h0 : (h, d) = (0, 0)
      · rcases Prod.mk.inj h0 with ⟨rfl, rfl⟩; decide
      · have hfalse : (decide (d ≤ 14) && decide ((h + (d : ℤ)) % 2 = 0) &&
            decide (((h + (d : ℤ)) / 2, (h - (d : ℤ)) / 2) = (0, 0))) = false := by
          cases h1 : decide (d ≤ 14) <;> cases h2 : decide ((h + (d : ℤ)) % 2 = 0)
          · simp
          · simp
          · simp
          · simp only [Bool.true_and, decide_eq_false_iff_not]
            rw [decide_eq_true_eq] at h2
            intro heq; rcases Prod.mk.inj heq with ⟨ha, hb⟩
            exact h0 (Prod.ext (by omega) (by omega))
        exact ⟨(decide_eq_false h0).trans hfalse.symm, (decide_eq_false h0).trans hfalse.symm⟩
  | succ t ih =>
    have ihB : (stripEvolve c false stripOrigin stripOrigin t).1 = baseStripB c t :=
      funext (fun p => (ih p).1)
    have ihH : (stripEvolve c false stripOrigin stripOrigin t).2 = baseStripH c t :=
      funext (fun p => (ih p).2)
    intro ⟨h, d⟩
    by_cases hd14 : d ≤ 14
    · rcases hc with rfl | rfl
      · -- c = 2
        set cell : Cell := (2 * ((t + 1 : ℕ) : ℤ) - (d : ℤ), h)
        have hnbr : ∀ (k : Cell) (dh : ℤ) (dd : ℕ),
            dh = -k.2 → (dd : ℤ) = 2 + k.1 →
            (baseBH t).1 (cell + k) = (decide (dd ≤ d) && baseStripB 2 t (h - dh, d - dd)) := by
          intro k dh dd hdh hdd
          unfold baseStripB
          simp only [↓reduceIte]
          by_cases hle : dd ≤ d
          · have hd14' : d - dd ≤ 14 := by omega
            simp only [hle, hd14', decide_true, Bool.true_and]
            apply congrArg (baseBH t).1; unfold cell; apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> push_cast <;> omega
          · simp only [hle, decide_false, Bool.false_and]
            cases hv : (baseBH t).1 (cell + k) with
            | false => rfl
            | true =>
              exfalso
              have hbd := abs_le.mp (baseB_inD t _ hv).1
              unfold cell at hbd; simp only [Prod.fst_add] at hbd; push_cast at hbd; omega
        have hprev : (baseBH t).2 cell = (decide (2 ≤ d) && baseStripH 2 t (h, d - 2)) := by
          unfold baseStripH; simp only [↓reduceIte]
          by_cases h2 : 2 ≤ d
          · have hd14' : d - 2 ≤ 14 := by omega
            simp only [h2, hd14', decide_true, Bool.true_and]
            apply congrArg (baseBH t).2; unfold cell; apply Prod.ext <;> dsimp only; push_cast; omega
          · simp only [h2, decide_false, Bool.false_and]
            cases hv : (baseBH t).2 cell with
            | false => rfl
            | true =>
              exfalso
              have hbd := abs_le.mp (baseH_inD t _ hv).1
              unfold cell at hbd; dsimp only at hbd; push_cast at hbd; omega
        set f : Cell → Bool := fun k => (baseBH t).1 (cell + k)
        set g : ℤ × ℕ → Bool := fun m => decide (m.2 ≤ d) && baseStripB 2 t (h - m.1, d - m.2)
        have hcnt : stripHitCount 2 (baseStripB 2 t) h d = hitCount (baseBH t).1 cell := by
          unfold stripHitCount hitCount
          rw [← (knightListC2_perm.filter f).length_eq]
          unfold stripMoves knightListC2; simp only [↓reduceIte]
          symm
          exact filter_cons_length_eq f g (hnbr (-2, -1) 1 0 rfl rfl) <|
            filter_cons_length_eq f g (hnbr (-2, 1) (-1) 0 rfl rfl) <|
            filter_cons_length_eq f g (hnbr (-1, -2) 2 1 rfl rfl) <|
            filter_cons_length_eq f g (hnbr (-1, 2) (-2) 1 rfl rfl) <|
            filter_cons_length_eq f g (hnbr (1, -2) 2 3 rfl rfl) <|
            filter_cons_length_eq f g (hnbr (1, 2) (-2) 3 rfl rfl) <|
            filter_cons_length_eq f g (hnbr (2, -1) 1 4 rfl rfl) <|
            filter_cons_length_eq f g (hnbr (2, 1) (-1) 4 rfl rfl) rfl
        have hany : (stripMoves 2).any g = knightList.any f := by
          have hperm_any : knightListC2.any f = knightList.any f := by
            cases hv : knightList.any f with
            | true =>
              rw [List.any_eq_true] at hv ⊢
              rcases hv with ⟨x, hx, hfx⟩
              exact ⟨x, knightListC2_perm.symm.subset hx, hfx⟩
            | false =>
              rw [Bool.eq_false_iff]; intro hA; rw [List.any_eq_true] at hA
              rcases hA with ⟨x, hx, hfx⟩
              have : knightList.any f = true := List.any_eq_true.mpr ⟨x, knightListC2_perm.subset hx, hfx⟩
              rw [hv] at this; exact Bool.noConfusion this
          rw [← hperm_any]
          unfold stripMoves knightListC2; simp only [↓reduceIte]
          symm
          exact any_cons_eq f g (hnbr (-2, -1) 1 0 rfl rfl) <|
            any_cons_eq f g (hnbr (-2, 1) (-1) 0 rfl rfl) <|
            any_cons_eq f g (hnbr (-1, -2) 2 1 rfl rfl) <|
            any_cons_eq f g (hnbr (-1, 2) (-2) 1 rfl rfl) <|
            any_cons_eq f g (hnbr (1, -2) 2 3 rfl rfl) <|
            any_cons_eq f g (hnbr (1, 2) (-2) 3 rfl rfl) <|
            any_cons_eq f g (hnbr (2, -1) 1 4 rfl rfl) <|
            any_cons_eq f g (hnbr (2, 1) (-1) 4 rfl rfl) rfl
        dsimp only [f, g] at hany
        constructor
        · simp only [stripEvolve, stripStepB, ihB, ihH, stripAllowed, Bool.not_false, Bool.true_or,
            Bool.and_true, hd14, decide_true, Bool.true_and, ← hprev, hcnt]
          unfold baseStripB; simp only [↓reduceIte, hd14, decide_true, Bool.true_and]; rfl
        · simp only [stripEvolve, stripStepH, ihB, ihH, stripAllowed, Bool.not_false, Bool.true_or,
            Bool.and_true, hd14, decide_true, Bool.true_and, ← hprev, hany]
          unfold baseStripH; simp only [↓reduceIte, hd14, decide_true, Bool.true_and]; rfl
      · -- c = 3
        by_cases hpar : (h + (d : ℤ) - 3 * ((t + 1 : ℕ) : ℤ)) % 2 = 0
        · set cell : Cell :=
            ((h + (d : ℤ) - 3 * ((t + 1 : ℕ) : ℤ)) / 2, (h - (d : ℤ) + 3 * ((t + 1 : ℕ) : ℤ)) / 2)
          have hnbr : ∀ (k : Cell) (dh : ℤ) (dd : ℕ),
              dh = -(k.1 + k.2) → (dd : ℤ) = 3 - k.1 + k.2 →
              (baseBH t).1 (cell + k) = (decide (dd ≤ d) && baseStripB 3 t (h - dh, d - dd)) := by
            intro k dh dd hdh hdd
            unfold baseStripB; simp only [show ¬(3 = 2) by decide, ↓reduceIte]
            by_cases hle : dd ≤ d
            · have hd14' : d - dd ≤ 14 := by omega
              have hpar' : (h - dh + ((d - dd : ℕ) : ℤ) - 3 * (t : ℤ)) % 2 = 0 := by
                push_cast at hpar; omega
              simp only [hle, hd14', hpar', decide_true, Bool.true_and]
              apply congrArg (baseBH t).1; unfold cell
              apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> push_cast at hpar ⊢ <;> omega
            · simp only [hle, decide_false, Bool.false_and]
              cases hv : (baseBH t).1 (cell + k) with
              | false => rfl
              | true =>
                exfalso
                have hbd := (baseB_inD t _ hv).2.2
                have h1 := neg_le_abs (cell + k).1
                have h2 := le_abs_self (cell + k).2
                unfold cell at hbd h1 h2; simp only [Prod.fst_add, Prod.snd_add] at hbd h1 h2
                push_cast at hpar; omega
          have hprev : (baseBH t).2 cell = (decide (3 ≤ d) && baseStripH 3 t (h, d - 3)) := by
            unfold baseStripH; simp only [show ¬(3 = 2) by decide, ↓reduceIte]
            by_cases h3 : 3 ≤ d
            · have hd14' : d - 3 ≤ 14 := by omega
              have hpar' : (h + ((d - 3 : ℕ) : ℤ) - 3 * (t : ℤ)) % 2 = 0 := by
                push_cast at hpar; omega
              simp only [h3, hd14', hpar', decide_true, Bool.true_and]
              apply congrArg (baseBH t).2; unfold cell
              apply Prod.ext <;> dsimp only <;> push_cast at hpar ⊢ <;> omega
            · simp only [h3, decide_false, Bool.false_and]
              cases hv : (baseBH t).2 cell with
              | false => rfl
              | true =>
                exfalso
                have hbd := (baseH_inD t _ hv).2.2
                have h1 := neg_le_abs cell.1
                have h2 := le_abs_self cell.2
                unfold cell at hbd h1 h2; dsimp only at hbd h1 h2; push_cast at hpar; omega
          set f : Cell → Bool := fun k => (baseBH t).1 (cell + k)
          set g : ℤ × ℕ → Bool := fun m => decide (m.2 ≤ d) && baseStripB 3 t (h - m.1, d - m.2)
          have hcnt : stripHitCount 3 (baseStripB 3 t) h d = hitCount (baseBH t).1 cell := by
            unfold stripHitCount hitCount
            rw [← (knightListC3_perm.filter f).length_eq]
            unfold stripMoves knightListC3; simp only [show ¬(3 = 2) by decide, ↓reduceIte]
            symm
            exact filter_cons_length_eq f g (hnbr (1, -2) 1 0 rfl rfl) <|
              filter_cons_length_eq f g (hnbr (2, -1) (-1) 0 rfl rfl) <|
              filter_cons_length_eq f g (hnbr (-1, -2) 3 2 rfl rfl) <|
              filter_cons_length_eq f g (hnbr (2, 1) (-3) 2 rfl rfl) <|
              filter_cons_length_eq f g (hnbr (-2, -1) 3 4 rfl rfl) <|
              filter_cons_length_eq f g (hnbr (1, 2) (-3) 4 rfl rfl) <|
              filter_cons_length_eq f g (hnbr (-2, 1) 1 6 rfl rfl) <|
              filter_cons_length_eq f g (hnbr (-1, 2) (-1) 6 rfl rfl) rfl
          have hany : (stripMoves 3).any g = knightList.any f := by
            have hperm_any : knightListC3.any f = knightList.any f := by
              cases hv : knightList.any f with
              | true =>
                rw [List.any_eq_true] at hv ⊢
                rcases hv with ⟨x, hx, hfx⟩
                exact ⟨x, knightListC3_perm.symm.subset hx, hfx⟩
              | false =>
                rw [Bool.eq_false_iff]; intro hA; rw [List.any_eq_true] at hA
                rcases hA with ⟨x, hx, hfx⟩
                have : knightList.any f = true := List.any_eq_true.mpr ⟨x, knightListC3_perm.subset hx, hfx⟩
                rw [hv] at this; exact Bool.noConfusion this
            rw [← hperm_any]
            unfold stripMoves knightListC3; simp only [show ¬(3 = 2) by decide, ↓reduceIte]
            symm
            exact any_cons_eq f g (hnbr (1, -2) 1 0 rfl rfl) <|
              any_cons_eq f g (hnbr (2, -1) (-1) 0 rfl rfl) <|
              any_cons_eq f g (hnbr (-1, -2) 3 2 rfl rfl) <|
              any_cons_eq f g (hnbr (2, 1) (-3) 2 rfl rfl) <|
              any_cons_eq f g (hnbr (-2, -1) 3 4 rfl rfl) <|
              any_cons_eq f g (hnbr (1, 2) (-3) 4 rfl rfl) <|
              any_cons_eq f g (hnbr (-2, 1) 1 6 rfl rfl) <|
              any_cons_eq f g (hnbr (-1, 2) (-1) 6 rfl rfl) rfl
          dsimp only [f, g] at hany
          constructor
          · simp only [stripEvolve, stripStepB, ihB, ihH, stripAllowed, Bool.not_false, Bool.true_or,
              Bool.and_true, hd14, decide_true, Bool.true_and, ← hprev, hcnt]
            unfold baseStripB; simp only [show ¬(3 = 2) by decide, ↓reduceIte, hd14, hpar, decide_true, Bool.true_and]; rfl
          · simp only [stripEvolve, stripStepH, ihB, ihH, stripAllowed, Bool.not_false, Bool.true_or,
              Bool.and_true, hd14, decide_true, Bool.true_and, ← hprev, hany]
            unfold baseStripH; simp only [show ¬(3 = 2) by decide, ↓reduceIte, hd14, hpar, decide_true, Bool.true_and]; rfl
        · -- Parity mismatch: all predecessors have wrong parity -> both B and H are false!
          have hnoB : ∀ m ∈ stripMoves 3, (decide (m.2 ≤ d) && baseStripB 3 t (h - m.1, d - m.2)) = false := by
            intro m hm
            by_cases hmd : m.2 ≤ d
            · simp only [hmd, decide_true, Bool.true_and]
              unfold baseStripB; simp only [show ¬(3 = 2) by decide, ↓reduceIte]
              have hm_odd : (m.1 + (m.2 : ℤ)) % 2 ≠ 0 := by
                simp only [stripMoves, show ¬(3 = 2) by decide, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hm
                rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
              have hpar' : ¬ ((h - m.1 + ((d - m.2 : ℕ) : ℤ) - 3 * (t : ℤ)) % 2 = 0) := by
                push_cast at hpar; omega
              simp [hpar']
            · simp [hmd]
          have hcnt0 : stripHitCount 3 (baseStripB 3 t) h d = 0 := by
            unfold stripHitCount
            have : (stripMoves 3).filter (fun m => decide (m.2 ≤ d) && baseStripB 3 t (h - m.1, d - m.2)) = [] := by
              rw [List.filter_eq_nil_iff]
              intro m hm ht; rw [hnoB m hm] at ht; exact Bool.noConfusion ht
            rw [this]; rfl
          have hany0 : (stripMoves 3).any (fun m => decide (m.2 ≤ d) && baseStripB 3 t (h - m.1, d - m.2)) = false := by
            rw [Bool.eq_false_iff]; intro hA; rw [List.any_eq_true] at hA
            rcases hA with ⟨m, hm, ht⟩; rw [hnoB m hm] at ht; exact Bool.noConfusion ht
          have hprev0 : (decide (3 ≤ d) && baseStripH 3 t (h, d - 3)) = false := by
            by_cases h3 : 3 ≤ d
            · simp only [h3, decide_true, Bool.true_and]
              unfold baseStripH; simp only [show ¬(3 = 2) by decide, ↓reduceIte]
              have hpar' : ¬ ((h + ((d - 3 : ℕ) : ℤ) - 3 * (t : ℤ)) % 2 = 0) := by
                push_cast at hpar; omega
              simp [hpar']
            · simp [h3]
          constructor
          · simp only [stripEvolve, stripStepB, ihB, ihH, hcnt0, show decide (0 = 1) = false from rfl, Bool.and_false]
            unfold baseStripB; simp only [show ¬(3 = 2) by decide, ↓reduceIte, hpar, decide_false, Bool.and_false, Bool.false_and]
          · simp only [stripEvolve, stripStepH, ihB, ihH, hany0, hprev0, Bool.or_false, Bool.and_false]
            unfold baseStripH; simp only [show ¬(3 = 2) by decide, ↓reduceIte, hpar, decide_false, Bool.and_false, Bool.false_and]
    · constructor
      · simp only [stripEvolve, stripStepB, hd14, decide_false, Bool.false_and]
        unfold baseStripB; split_ifs <;> simp [hd14]
      · simp only [stripEvolve, stripStepH, hd14, decide_false, Bool.false_and]
        unfold baseStripH; split_ifs <;> simp [hd14]

/-! ### Part 3: Block-16 Patch Calculus, Tight Causal Cone, and Pascal Parity -/

def patchH (c : ℕ) (isPos : Bool) (h : ℤ) (d : ℕ) : Bool :=
  if -14 ≤ h ∧ h ≤ 14 ∧ d ≤ 14 then
    (originStripBits c).2.testBit (d * 208 + (h + if isPos then 96 else 64).toNat)
  else false

lemma originStripBits_matches {c : ℕ} (hc : c = 2 ∨ c = 3) :
    ∀ s ≤ 16, StripBitMatches false 80 200
      (stripEvolve c false stripOrigin stripOrigin s).1
      (stripEvolve c false stripOrigin stripOrigin s).2
      (iterStripBits c false 80 200 s (1 <<< 80, 1 <<< 80)) := by
  intro s hs
  induction s with
  | zero =>
    constructor
    · intro i hi
      have hne : i ≠ 80 := by
        rintro rfl
        have hm : (stripBitMask false 80 200).testBit 80 = true := by
          have := stripBitMask_testBit (wall := false) (hOff := 80) (hMax := 200) (d := 0) (ix := 80)
            (by decide) (by decide) (by decide)
          simpa [stripAllowed] using this
        rw [hm] at hi; exact Bool.noConfusion hi
      have h0 : (1 <<< 80).testBit i = false := by
        rw [Nat.testBit_shiftLeft, testBit_one_eq_decide]
        by_cases hle : 80 ≤ i
        · have : i - 80 ≠ 0 := by omega
          simp [hle, this]
        · simp [hle]
      exact ⟨h0, h0⟩
    · intro ix d hix hd
      have heq : (1 <<< 80).testBit (d * 208 + ix) = stripOrigin ((ix : ℤ) - 80, d) := by
        rw [Nat.testBit_shiftLeft, testBit_one_eq_decide]; unfold stripOrigin
        by_cases h0 : d = 0 ∧ ix = 80
        · rcases h0 with ⟨rfl, rfl⟩; decide
        · have hne1 : d * 208 + ix ≠ 80 := by omega
          have hne2 : ((ix : ℤ) - 80, d) ≠ (0, 0) := by
            intro h; rcases Prod.mk.inj h with ⟨hx, hy⟩; exact h0 ⟨hy, by omega⟩
          by_cases hle : 80 ≤ d * 208 + ix
          · have : d * 208 + ix - 80 ≠ 0 := by omega
            simp [hle, this, hne2]
          · simp [hle, hne2]
      exact ⟨heq, heq⟩
  | succ s ih =>
    have hiter : iterStripBits c false 80 200 (s + 1) (1 <<< 80, 1 <<< 80) =
        stepStripBits c false 80 200 (iterStripBits c false 80 200 s (1 <<< 80, 1 <<< 80)) := by
      have := iterStripBits_add c false 80 200 s 1 (1 <<< 80, 1 <<< 80)
      simpa [iterStripBits] using this
    rw [hiter]
    apply stepStripBits_sound hc false (by decide) (by decide) (by decide) (ih (by omega))
    intro h d hb
    obtain ⟨u, hu, _, h2⟩ := strip_B_reach hc false stripOrigin stripOrigin
      (fun x => x = 0) (fun h' d' hb' => by
        unfold stripOrigin at hb'; rw [decide_eq_true_eq] at hb'
        rcases Prod.mk.inj hb' with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩) s h d hb
    subst hu; simp only [sub_zero] at h2; rw [abs_le] at h2
    rcases hc with rfl | rfl <;> omega

lemma buildSeedBitsNat_matches (c : ℕ) (wall : Bool) {hOff hMax : ℕ}
    (h1 : 14 ≤ hOff) (h2 : hOff ≤ hMax) (_h3 : 28 ≤ hMax)
    (seeds : List (ℕ × Bool))
    (hseeds : ∀ pr ∈ seeds, 14 ≤ pr.1 ∧ pr.1 + 14 ≤ hMax)
    (_hsep : ∀ p1 ∈ seeds, ∀ p2 ∈ seeds, p1 ≠ p2 → (p1.1 : ℤ) + 29 ≤ (p2.1 : ℤ) ∨ (p2.1 : ℤ) + 29 ≤ (p1.1 : ℤ))
    (B0 H0 : ℤ × ℕ → Bool)
    (hB0 : ∀ ix d, ix ≤ hMax → d ≤ 14 → stripAllowed wall ((ix : ℤ) - (hOff : ℤ)) = true →
      B0 ((ix : ℤ) - (hOff : ℤ), d) = (decide (d = 0) && seeds.any (fun pr => decide (pr.1 = ix))))
    (hH0 : ∀ ix d, ix ≤ hMax → d ≤ 14 → stripAllowed wall ((ix : ℤ) - (hOff : ℤ)) = true →
      H0 ((ix : ℤ) - (hOff : ℤ), d) =
        seeds.any (fun pr => patchH c pr.2 ((ix : ℤ) - (pr.1 : ℤ)) d))
    (hBwall : ∀ ix d, ix ≤ hMax → d ≤ 14 → stripAllowed wall ((ix : ℤ) - (hOff : ℤ)) = false →
      B0 ((ix : ℤ) - (hOff : ℤ), d) = false)
    (hHwall : ∀ ix d, ix ≤ hMax → d ≤ 14 → stripAllowed wall ((ix : ℤ) - (hOff : ℤ)) = false →
      H0 ((ix : ℤ) - (hOff : ℤ), d) = false) :
    StripBitMatches wall hOff hMax B0 H0 (buildSeedBitsNat (originStripBits c).2 wall hOff hMax seeds) := by
  clear _hsep
  constructor
  · intro i hi; unfold buildSeedBitsNat; simp [Nat.testBit_and, hi]
  · intro ix d hix hd
    set pitch := hMax + 8
    by_cases hall : stripAllowed wall ((ix : ℤ) - (hOff : ℤ)) = false
    · have hmf : (stripBitMask wall hOff hMax).testBit (d * pitch + ix) = false := by
        unfold pitch; rw [stripBitMask_testBit (by omega) h2 (by omega)]; simp [hall]
      unfold buildSeedBitsNat
      dsimp only
      rw [Nat.testBit_and, Nat.testBit_and, hmf, Bool.and_false, Bool.and_false]
      exact ⟨(hBwall ix d hix hd hall).symm, (hHwall ix d hix hd hall).symm⟩
    · have hallt : stripAllowed wall ((ix : ℤ) - (hOff : ℤ)) = true := by
        cases hv : stripAllowed wall ((ix : ℤ) - (hOff : ℤ)) <;> simp_all
      have hmt : (stripBitMask wall hOff hMax).testBit (d * pitch + ix) = true := by
        unfold pitch; rw [stripBitMask_testBit (by omega) h2 (by omega)]; simp [hd, hix, hallt]
      unfold buildSeedBitsNat; dsimp only
      rw [Nat.testBit_and, Nat.testBit_and, hmt, Bool.and_true, Bool.and_true]
      have hfoldB : ∀ (ls : List (ℕ × Bool)) (init : ℕ),
          (ls.foldl (fun acc pr => acc ||| (1 <<< pr.1)) init).testBit (d * pitch + ix) =
            (init.testBit (d * pitch + ix) || ls.any (fun pr => decide (d * pitch + ix = pr.1))) := by
        intro ls
        induction ls with
        | nil => intro init; simp
        | cons pr rest ih =>
          intro init; simp only [List.foldl_cons, List.any_cons]
          rw [ih, Nat.testBit_or, Nat.testBit_shiftLeft, testBit_one_eq_decide]
          have hbit : (decide (pr.1 ≤ d * pitch + ix) && decide (d * pitch + ix - pr.1 = 0)) =
              decide (d * pitch + ix = pr.1) := by
            by_cases he : d * pitch + ix = pr.1
            · rw [he]; simp
            · by_cases hle : pr.1 ≤ d * pitch + ix
              · have : d * pitch + ix - pr.1 ≠ 0 := by omega
                simp [he, hle, this]
              · simp [he, hle]
          rw [hbit, Bool.or_assoc]
      have hfoldH : ∀ (ls : List (ℕ × Bool)) (init : ℕ),
          (∀ pr ∈ ls, 14 ≤ pr.1 ∧ pr.1 + 14 ≤ hMax) →
          (ls.foldl (fun acc pr => acc ||| placePatchNat (originStripBits c).2 pr.2 pr.1 pitch) init).testBit (d * pitch + ix) =
            (init.testBit (d * pitch + ix) || ls.any (fun pr => patchH c pr.2 ((ix : ℤ) - (pr.1 : ℤ)) d)) := by
        intro ls
        induction ls with
        | nil => intro init _; simp
        | cons pr rest ih =>
          intro init hls
          simp only [List.foldl_cons, List.any_cons]
          rw [ih _ (fun x hx => hls x (List.mem_cons_of_mem pr hx)), Nat.testBit_or]
          have hpr := hls pr List.mem_cons_self
          rw [placePatchNat_testBit _ _ hpr.1 (by unfold pitch; omega) (by unfold pitch; omega)]
          have hpat : (decide (d ≤ 14) && decide (pr.1 - 14 ≤ ix) && decide (ix ≤ pr.1 + 14) &&
              (originStripBits c).2.testBit (d * 208 + (if pr.2 then 82 else 50) + (ix - (pr.1 - 14)))) =
              patchH c pr.2 ((ix : ℤ) - (pr.1 : ℤ)) d := by
            unfold patchH
            by_cases hwin : -14 ≤ (ix : ℤ) - (pr.1 : ℤ) ∧ (ix : ℤ) - (pr.1 : ℤ) ≤ 14
            · have h1' : pr.1 - 14 ≤ ix ∧ ix ≤ pr.1 + 14 := by omega
              simp only [hd, hwin.1, hwin.2, h1'.1, h1'.2, and_self, decide_true, Bool.true_and, ↓reduceIte]
              refine congrArg (Nat.testBit (originStripBits c).2) ?_; cases pr.2 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
            · have h2' : ¬ (pr.1 - 14 ≤ ix ∧ ix ≤ pr.1 + 14) := by omega
              have hcond : ¬ (-14 ≤ (ix : ℤ) - (pr.1 : ℤ) ∧ (ix : ℤ) - (pr.1 : ℤ) ≤ 14 ∧ d ≤ 14) := by omega
              rw [if_neg hcond]
              by_cases ha : pr.1 - 14 ≤ ix <;> by_cases hb : ix ≤ pr.1 + 14 <;> simp_all
          rw [hpat, Bool.or_assoc]
      constructor
      · rw [hfoldB, Nat.zero_testBit, Bool.false_or, hB0 ix d hix hd hallt]
        by_cases hd0 : d = 0
        · subst hd0; simp only [zero_mul, zero_add, decide_true, Bool.true_and]
          apply list_any_eq_of_mem; intro pr _; simp [eq_comm]
        · simp only [hd0, decide_false, Bool.false_and, Bool.eq_false_iff]
          intro hA; rw [List.any_eq_true] at hA
          rcases hA with ⟨pr, hpr, heq⟩
          rw [decide_eq_true_eq] at heq
          have hpb := (hseeds pr hpr).2
          have h1' : 1 * pitch ≤ d * pitch := Nat.mul_le_mul_right pitch (by omega)
          unfold pitch at h1' heq; omega
      · rw [hfoldH seeds 0 hseeds, Nat.zero_testBit, Bool.false_or, hH0 ix d hix hd hallt]

/-- Tight causal cone for 16-step block propagation on `[0, 32] × [0..14]`.
    Seeds of `(B, H)` outside `{0, 32}` (i.e. `≤ -32` or `≥ 64`) cannot affect `(B', H')` on `[0, 32] × [0..14]`! -/
lemma strip_block_two_seed_local {c : ℕ} (hc : c = 2 ∨ c = 3)
    (B0 H0 B0' H0' : ℤ × ℕ → Bool)
    (hB0' : ∀ (h : ℤ) (d : ℕ), B0' (h, d) = true → d = 0 ∧ (h = 0 ∨ h = 32))
    (hBeq : ∀ (h : ℤ) (d : ℕ), d ≤ 14 → -30 + (d : ℤ) ≤ h → h ≤ 62 - (d : ℤ) → B0 (h, d) = B0' (h, d))
    (hHeq : ∀ (h : ℤ) (d : ℕ), d ≤ 14 → -17 ≤ h → h ≤ 49 → H0 (h, d) = H0' (h, d)) :
    ∀ (s : ℕ), s ≤ 16 → ∀ (h : ℤ) (d : ℕ), d ≤ 14 →
      -30 + (s : ℤ) + (d : ℤ) ≤ h → h ≤ 62 - (s : ℤ) - (d : ℤ) →
      (stripEvolve c false B0 H0 s).1 (h, d) = (stripEvolve c false B0' H0' s).1 (h, d) ∧
      ((d < c * s ∨ (-17 ≤ h ∧ h ≤ 49)) →
        (stripEvolve c false B0 H0 s).2 (h, d) = (stripEvolve c false B0' H0' s).2 (h, d)) := by
  intro s hs
  induction s with
  | zero =>
    intro h d hd h1 h2
    simp only [Nat.cast_zero, add_zero, sub_zero] at h1 h2
    refine ⟨hBeq h d hd h1 h2, fun hcond => ?_⟩
    rcases hcond with hlt | ⟨hl, hr⟩
    · simp at hlt
    · exact hHeq h d hd hl hr
  | succ s ih =>
    intro h d hd h1 h2
    have ihs := ih (by omega)
    have hBprev : ∀ m ∈ stripMoves c, m.2 ≤ d →
        (stripEvolve c false B0 H0 s).1 (h - m.1, d - m.2) =
        (stripEvolve c false B0' H0' s).1 (h - m.1, d - m.2) := by
      intro m hm hmd
      obtain ⟨mb1, _, _⟩ := stripMoves_bounds hc hm
      have hm1 := abs_le.mp mb1
      have hdcast : ((d - m.2 : ℕ) : ℤ) = (d : ℤ) - (m.2 : ℤ) := Nat.cast_sub hmd
      exact (ihs (h - m.1) (d - m.2) (by omega) (by rw [hdcast]; push_cast at h1; omega)
        (by rw [hdcast]; push_cast at h2; omega)).1
    have hcnt : stripHitCount c (stripEvolve c false B0 H0 s).1 h d =
        stripHitCount c (stripEvolve c false B0' H0' s).1 h d := by
      unfold stripHitCount; congr 1; apply List.filter_congr
      intro m hm; by_cases hmd : m.2 ≤ d
      · simp only [hmd, decide_true, Bool.true_and]; exact hBprev m hm hmd
      · simp [hmd]
    have hany : (stripMoves c).any (fun m => decide (m.2 ≤ d) && (stripEvolve c false B0 H0 s).1 (h - m.1, d - m.2)) =
        (stripMoves c).any (fun m => decide (m.2 ≤ d) && (stripEvolve c false B0' H0' s).1 (h - m.1, d - m.2)) := by
      apply list_any_eq_of_mem
      intro m hm; by_cases hmd : m.2 ≤ d
      · simp only [hmd, decide_true, Bool.true_and]; exact hBprev m hm hmd
      · simp [hmd]
    constructor
    · simp only [stripEvolve, stripStepB, stripAllowed, Bool.not_false, Bool.true_or, Bool.and_true,
        hd, decide_true, Bool.true_and, hcnt]
      by_cases hhit : stripHitCount c (stripEvolve c false B0' H0' s).1 h d = 1
      · by_cases hcd : c ≤ d
        · have hpos : 0 < ((stripMoves c).filter
              (fun m => decide (m.2 ≤ d) && (stripEvolve c false B0' H0' s).1 (h - m.1, d - m.2))).length := by
            unfold stripHitCount at hhit; omega
          obtain ⟨m, hm⟩ := List.exists_mem_of_length_pos hpos
          rw [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hm
          obtain ⟨u, hu, _, hu2⟩ := strip_B_reach hc false B0' H0' (fun x => x = 0 ∨ x = 32) hB0' s _ _ hm.2.2
          obtain ⟨_, mb2, _⟩ := stripMoves_bounds hc hm.1
          have htri : |h - u| ≤ |(h - m.1) - u| + |m.1| := by
            have : h - u = ((h - m.1) - u) + m.1 := by ring
            rw [this]; exact abs_add_le _ _
          have hdist : |h - u| ≤ (c : ℤ) * ((s + 1 : ℕ) : ℤ) := by push_cast; linarith
          have hdcast : ((d - c : ℕ) : ℤ) = (d : ℤ) - (c : ℤ) := Nat.cast_sub hcd
          have hHprev : (stripEvolve c false B0 H0 s).2 (h, d - c) =
              (stripEvolve c false B0' H0' s).2 (h, d - c) := by
            apply (ihs h (d - c) (by omega)
              (by rw [hdcast]; push_cast at h1; rcases hc with rfl | rfl <;> omega)
              (by rw [hdcast]; push_cast at h2; rcases hc with rfl | rfl <;> omega)).2
            by_cases hlt : d - c < c * s
            · exact Or.inl hlt
            · right
              have hle14 : (c : ℤ) * ((s + 1 : ℕ) : ℤ) ≤ 14 := by push_cast; rcases hc with rfl | rfl <;> omega
              have hbd := abs_le.mp (le_trans hdist hle14)
              rcases hu with rfl | rfl <;> omega
          rw [hHprev]
        · simp [hcd]
      · simp [hhit]
    · intro hcond
      simp only [stripEvolve, stripStepH, stripAllowed, Bool.not_false, Bool.true_or, Bool.and_true,
        hd, decide_true, Bool.true_and, hany]
      by_cases hcd : c ≤ d
      · have hdcast : ((d - c : ℕ) : ℤ) = (d : ℤ) - (c : ℤ) := Nat.cast_sub hcd
        have hHprev : (stripEvolve c false B0 H0 s).2 (h, d - c) =
            (stripEvolve c false B0' H0' s).2 (h, d - c) := by
          apply (ihs h (d - c) (by omega)
            (by rw [hdcast]; push_cast at h1; rcases hc with rfl | rfl <;> omega)
            (by rw [hdcast]; push_cast at h2; rcases hc with rfl | rfl <;> omega)).2
          rcases hcond with hlt | hmid
          · left
            have : c * (s + 1) = c * s + c := by ring
            omega
          · exact Or.inr hmid
        rw [hHprev]
      · simp [hcd]

lemma patch_window_index (d : ℕ) (u : ℤ) (p : Bool) (hu : -14 ≤ u) :
    d*208 + (if p then 82 else 50) + (u+14).toNat =
      d*208 + (u + if p then 96 else 64).toNat := by
  cases p <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega

/-- Unpack `bulkOk` from `barrier2_verified` / `barrier3_verified` for a two-seed configuration on `{0, 32}`! -/
lemma strip_two_seed_16 {c : ℕ} (hc : c = 2 ∨ c = 3) (lc rc : ℕ) (hlc : lc ≤ 2) (hrc : rc ≤ 2) :
    let B0 : ℤ × ℕ → Bool := fun p =>
      decide (p.2 = 0) && ((decide (lc ≠ 0) && decide (p.1 = 0)) || (decide (rc ≠ 0) && decide (p.1 = 32)))
    let H0 : ℤ × ℕ → Bool := fun p =>
      (decide (lc ≠ 0) && patchH c (decide (lc = 2)) p.1 p.2) ||
      (decide (rc ≠ 0) && patchH c (decide (rc = 2)) (p.1 - 32) p.2)
    let st16 := stripEvolve c false B0 H0 16
    let hasMid : Bool := xor (decide (lc ≠ 0)) (decide (rc ≠ 0))
    (∀ h : ℤ, 0 ≤ h → h ≤ 32 → ∀ d ≤ 14,
      st16.1 (h, d) = (hasMid && decide (d = 0) && decide (h = 16))) ∧
    (hasMid = true → ∀ u : ℤ, -14 ≤ u → u ≤ 14 → ∀ d ≤ 14,
      st16.2 (16 + u, d) = patchH c (decide (lc ≠ 0)) u d) := by
  intro B0 H0 st16 hasMid
  have hbar : checkBarrier c = true := by
    rcases hc with rfl | rfl
    · exact barrier2_verified
    · exact barrier3_verified
  unfold checkBarrier at hbar
  simp only [Bool.and_eq_true] at hbar
  have hbulk := hbar.1.1.2
  have hlc_mem : lc ∈ ([0, 1, 2] : List ℕ) := by interval_cases lc <;> decide
  have hrc_mem : rc ∈ ([0, 1, 2] : List ℕ) := by interval_cases rc <;> decide
  have h1 := List.all_eq_true.mp hbulk lc hlc_mem
  have h2 := List.all_eq_true.mp h1 rc hrc_mem
  simp only [Bool.and_eq_true] at h2
  clear hbar hbulk h1
  set seeds : List (ℕ × Bool) :=
    (if (lc == 0) = true then [] else [(80, lc == 2)]) ++
    (if (rc == 0) = true then [] else [(112, rc == 2)])
  set st0 := buildSeedBitsNat (originStripBits c).2 false 80 200 seeds
  have hm0 : StripBitMatches false 80 200 B0 H0 st0 := by
    apply buildSeedBitsNat_matches c false (by decide) (by decide) (by decide) seeds
    · intro pr hpr; unfold seeds at hpr
      rcases List.mem_append.mp hpr with hL | hR
      · split_ifs at hL <;> simp at hL; rcases hL with rfl; dsimp only; omega
      · split_ifs at hR <;> simp at hR; rcases hR with rfl; dsimp only; omega
    · intro p1 hp1 p2 hp2 hne; unfold seeds at hp1 hp2
      rcases List.mem_append.mp hp1 with hL1 | hR1 <;> rcases List.mem_append.mp hp2 with hL2 | hR2
      · split_ifs at hL1 hL2 <;> simp at hL1 hL2; subst hL1; subst hL2; exact (hne rfl).elim
      · split_ifs at hL1 hR2 <;> simp at hL1 hR2; subst hL1; subst hR2; dsimp only; omega
      · split_ifs at hR1 hL2 <;> simp at hR1 hL2; subst hR1; subst hL2; dsimp only; omega
      · split_ifs at hR1 hR2 <;> simp at hR1 hR2; subst hR1; subst hR2; exact (hne rfl).elim
    · intro ix d _ _ _
      unfold B0 seeds
      by_cases hL : lc = 0 <;> by_cases hR : rc = 0 <;> simp [hL, hR]
      · congr 1; apply decide_eq_decide.mpr; omega
      · congr 1; apply decide_eq_decide.mpr; omega
      · congr 1; congr 1 <;> (apply decide_eq_decide.mpr; omega)
    · intro ix d _ _ _
      unfold H0 seeds
      by_cases hL : lc = 0 <;> by_cases hR : rc = 0 <;> simp [hL, hR]
      · have heq : ((ix : ℤ) - 80 - 32) = (ix : ℤ) - 112 := by ring
        rw [heq]; rfl
      · rfl
      · have heq : ((ix : ℤ) - 80 - 32) = (ix : ℤ) - 112 := by ring
        rw [heq]; rfl
    · intro _ _ _ _ hall; simp [stripAllowed] at hall
    · intro _ _ _ _ hall; simp [stripAllowed] at hall
  have hm16 : StripBitMatches false 80 200 st16.1 st16.2 (iterStripBits c false 80 200 16 st0) := by
    have hstep : ∀ s ≤ 16, StripBitMatches false 80 200
        (stripEvolve c false B0 H0 s).1 (stripEvolve c false B0 H0 s).2
        (iterStripBits c false 80 200 s st0) := by
      intro s hs
      induction s with
      | zero => exact hm0
      | succ s ih =>
        have hiter : iterStripBits c false 80 200 (s + 1) st0 =
            stepStripBits c false 80 200 (iterStripBits c false 80 200 s st0) := by
          have := iterStripBits_add c false 80 200 s 1 st0; simpa [iterStripBits] using this
        rw [hiter]
        apply stepStripBits_sound hc false (by decide) (by decide) (by decide) (ih (by omega))
        intro h d hb
        obtain ⟨u, hu, _, h2'⟩ := strip_B_reach hc false B0 H0 (fun x => x = 0 ∨ x = 32)
          (fun h' d' hb' => by
            unfold B0 at hb'
            simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hb'
            exact ⟨hb'.1, hb'.2.imp (fun h => h.2) (fun h => h.2)⟩) s h d hb
        rw [abs_le] at h2'
        rcases hc with rfl | rfl <;> rcases hu with rfl | rfl <;> omega
    exact hstep 16 le_rfl
  have hmid_eq : ((lc != 0) != (rc != 0)) = hasMid := by
    have hlc' : lc = 0 ∨ lc = 1 ∨ lc = 2 := by omega
    have hrc' : rc = 0 ∨ rc = 1 ∨ rc = 2 := by omega
    unfold hasMid
    rcases hlc' with rfl | rfl | rfl <;> rcases hrc' with rfl | rfl | rfl <;> decide
  constructor
  · intro h hh1 hh2 d hd
    have hd_ok := List.all_eq_true.mp h2.1 d (List.mem_range.mpr (by omega))
    rw [beq_iff_eq] at hd_ok
    set ix : ℕ := (h + 80).toNat
    have hix_le : ix ≤ 200 := by unfold ix; omega
    have hix_sub : ix - 80 < 33 := by unfold ix; omega
    have hbit := congrArg (fun n => n.testBit (ix - 80)) hd_ok
    rw [Nat.testBit_and, Nat.testBit_shiftRight, testBit_pow2_sub_one, decide_eq_true hix_sub, Bool.and_true] at hbit
    have hidx : d * 208 + 80 + (ix - 80) = d * 208 + ix := by unfold ix; omega
    rw [hidx, (hm16.2 ix d hix_le hd).1] at hbit
    have hh_eq : (ix : ℤ) - ((80 : ℕ) : ℤ) = h := by unfold ix; omega
    rw [hh_eq] at hbit
    rw [hbit, hmid_eq]
    by_cases hcond : hasMid = true ∧ d = 0
    · rcases hcond with ⟨hm, rfl⟩
      simp only [hm, beq_self_eq_true, and_self, ↓reduceIte, decide_true, Bool.true_and]
      rw [Nat.testBit_shiftLeft, testBit_one_eq_decide]
      by_cases h16 : h = 16
      · subst h16; have : ix - 80 = 16 := by unfold ix; omega
        rw [this]; decide
      · have hne : ix - 80 ≠ 16 := by unfold ix; omega
        by_cases hle : 16 ≤ ix - 80
        · have : ix - 80 - 16 ≠ 0 := by omega
          simp [hle, this, h16]
        · simp [hle, h16]
    · have hf : ¬ (hasMid = true ∧ (d == 0) = true) := by
        intro ⟨ha, hb⟩; exact hcond ⟨ha, beq_iff_eq.mp hb⟩
      rw [if_neg hf, Nat.zero_testBit]
      cases hm : hasMid with
      | false => rfl
      | true =>
        have hd0 : d ≠ 0 := fun h0 => hcond ⟨hm, h0⟩
        simp only [Bool.true_and, hd0, decide_false, Bool.false_and]
  · intro hmid u hu1 hu2 d hd
    have hHok := h2.2
    rw [hmid_eq, hmid] at hHok
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hHok
    have hd_ok := List.all_eq_true.mp hHok d (List.mem_range.mpr (by omega))
    rw [beq_iff_eq] at hd_ok
    set off : ℕ := (u + 14).toNat
    have hoff29 : off < 29 := by unfold off; omega
    have hbit := congrArg (fun n => n.testBit off) hd_ok
    rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftRight,
        testBit_pow2_sub_one, decide_eq_true hoff29, Bool.and_true, Bool.and_true] at hbit
    set ix : ℕ := 82 + off
    have hix_le : ix ≤ 200 := by unfold ix; omega
    have hidx1 : d * 208 + 82 + off = d * 208 + ix := by unfold ix; omega
    rw [hidx1, (hm16.2 ix d hix_le hd).2] at hbit
    have hh_eq : (ix : ℤ) - ((80 : ℕ) : ℤ) = 16 + u := by unfold ix off; omega
    rw [hh_eq] at hbit
    rw [hbit]
    unfold patchH
    simp only [hu1, hu2, hd, and_self, ↓reduceIte]
    have hpos_eq : (lc != 0) = decide (lc ≠ 0) := by by_cases h : lc = 0 <;> simp [h]
    rw [hpos_eq]
    exact congrArg (Nat.testBit (originStripBits c).2)
      (patch_window_index d u (decide (lc ≠ 0)) hu1)

/-! ### Part 4: Signature Evolution & Pascal Mod 2 at `m = 2^r` and `m = 2^r - 1` -/

def SigMatches (c : ℕ) (m : ℕ) (sig : ℤ → ℕ) (B H : ℤ × ℕ → Bool) : Prop :=
  (∀ k, sig k ≤ 2) ∧
  (∀ k, sig k ≠ 0 → (k - (m : ℤ)) % 2 = 0) ∧
  (∀ h d, B (h, d) = true ↔ d = 0 ∧ ∃ k : ℤ, h = 16 * k ∧ sig k ≠ 0) ∧
  (∀ k : ℤ, sig k ≠ 0 → ∀ u d, -14 ≤ u → u ≤ 14 → d ≤ 14 →
    H (16 * k + u, d) = patchH c (decide (sig k = 2)) u d)

def nextSig (sig : ℤ → ℕ) (k : ℤ) : ℕ :=
  if sig (k - 1) ≠ 0 ∧ sig (k + 1) = 0 then 2
  else if sig (k - 1) = 0 ∧ sig (k + 1) ≠ 0 then 1
  else 0

def pascalSig : ℕ → ℤ → ℕ
  | 0, k => if k = 0 then 2 else 0
  | 1, k => if k = -1 then 1 else if k = 1 then 2 else 0
  | m + 2, k => nextSig (pascalSig (m + 1)) k

lemma pascalSig_succ (m : ℕ) (k : ℤ) : pascalSig (m + 1) k = nextSig (pascalSig m) k := by
  cases m with
  | zero =>
    unfold pascalSig nextSig
    by_cases h1 : k = -1
    · subst h1; decide
    · by_cases h2 : k = 1
      · subst h2; decide
      · have a1 : k - 1 ≠ 0 := by omega
        have a2 : k + 1 ≠ 0 := by omega
        simp [pascalSig, h1, h2, a1, a2]
  | succ m => rfl

def pascalActive (m : ℕ) (k : ℤ) : Bool := decide (pascalSig m k ≠ 0)

lemma pascalActive_succ (m : ℕ) (k : ℤ) :
    pascalActive (m + 1) k = xor (pascalActive m (k - 1)) (pascalActive m (k + 1)) := by
  unfold pascalActive
  rw [pascalSig_succ]
  unfold nextSig
  by_cases h1 : pascalSig m (k - 1) = 0 <;> by_cases h2 : pascalSig m (k + 1) = 0 <;> simp [h1, h2]

lemma pascalActive_add_pow2 (r : ℕ) :
    ∀ m k, pascalActive (m + 2 ^ r) k = xor (pascalActive m (k - 2 ^ r)) (pascalActive m (k + 2 ^ r)) := by
  induction r with
  | zero =>
    intro m k; simp only [pow_zero]; exact pascalActive_succ m k
  | succ r ih =>
    intro m k
    have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
    have hpowz : (2 : ℤ) ^ (r + 1) = (2 : ℤ) ^ r + (2 : ℤ) ^ r := by ring
    rw [hpow, ← Nat.add_assoc, ih, ih, ih]
    have e1 : k - (2 : ℤ) ^ r - (2 : ℤ) ^ r = k - (2 : ℤ) ^ (r + 1) := by rw [hpowz]; ring
    have e2 : k - (2 : ℤ) ^ r + (2 : ℤ) ^ r = k := by ring
    have e3 : k + (2 : ℤ) ^ r - (2 : ℤ) ^ r = k := by ring
    have e4 : k + (2 : ℤ) ^ r + (2 : ℤ) ^ r = k + (2 : ℤ) ^ (r + 1) := by rw [hpowz]; ring
    rw [e1, e2, e3, e4]
    cases pascalActive m (k - 2 ^ (r + 1)) <;> cases pascalActive m k <;> cases pascalActive m (k + 2 ^ (r + 1)) <;> rfl

lemma pascalSig_supp (m : ℕ) (k : ℤ) (h : pascalSig m k ≠ 0) :
    -(m : ℤ) ≤ k ∧ k ≤ (m : ℤ) ∧ (k - (m : ℤ)) % 2 = 0 := by
  induction m generalizing k with
  | zero =>
    unfold pascalSig at h
    by_cases hk : k = 0
    · subst hk; simp
    · simp [hk] at h
  | succ m ih =>
    rw [pascalSig_succ] at h
    unfold nextSig at h
    by_cases h1 : pascalSig m (k - 1) ≠ 0 ∧ pascalSig m (k + 1) = 0
    · have := ih (k - 1) h1.1; push_cast; omega
    · by_cases h2 : pascalSig m (k - 1) = 0 ∧ pascalSig m (k + 1) ≠ 0
      · have := ih (k + 1) h2.2; push_cast; omega
      · simp [h1, h2] at h

lemma pascalSig_pow2 (r : ℕ) (k : ℤ) :
    pascalSig (2 ^ r) k =
      if r = 0 then (if k = -1 then 1 else if k = 1 then 2 else 0)
      else if k = -(2 : ℤ) ^ r then 1
      else if k = (2 : ℤ) ^ r then 2
      else 0 := by
  cases r with
  | zero => simp [pascalSig]
  | succ r =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have hact := pascalActive_add_pow2 (r + 1) 0 k
    simp only [Nat.zero_add] at hact
    have ha0 : ∀ x : ℤ, pascalActive 0 x = decide (x = 0) := by
      intro x; unfold pascalActive pascalSig; by_cases hx : x = 0 <;> simp [hx]
    rw [ha0, ha0] at hact
    have hpos : (2 : ℤ) ^ (r + 1) > 0 := by positivity
    by_cases hl : k = -(2 : ℤ) ^ (r + 1)
    · subst hl
      have heq : 2 ^ (r + 1) = (2 ^ (r + 1) - 1) + 1 := by
        have : 1 ≤ 2 ^ (r + 1) := Nat.one_le_two_pow; omega
      rw [heq, pascalSig_succ]; unfold nextSig
      have hleft : pascalSig (2 ^ (r + 1) - 1) (-(2 : ℤ) ^ (r + 1) - 1) = 0 := by
        by_contra hne
        have := (pascalSig_supp _ _ hne).1
        have hcast : ((2 ^ (r + 1) - 1 : ℕ) : ℤ) = (2 : ℤ) ^ (r + 1) - 1 := by
          rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; rfl
        rw [hcast] at this; omega
      have hact_l : pascalActive (2 ^ (r + 1)) (-(2 : ℤ) ^ (r + 1)) = true := by
        rw [hact]
        have a1 : ¬ (-(2 : ℤ) ^ (r + 1) - (2 : ℤ) ^ (r + 1) = 0) := by omega
        have a2 : -(2 : ℤ) ^ (r + 1) + (2 : ℤ) ^ (r + 1) = 0 := by ring
        simp [a1, a2]
      have hne : pascalSig (2 ^ (r + 1)) (-(2 : ℤ) ^ (r + 1)) ≠ 0 := by
        unfold pascalActive at hact_l; exact of_decide_eq_true hact_l
      rw [heq, pascalSig_succ] at hne; unfold nextSig at hne
      have hright : pascalSig (2 ^ (r + 1) - 1) (-(2 : ℤ) ^ (r + 1) + 1) ≠ 0 := by
        intro hr; simp [hleft, hr] at hne
      simp [hleft, hright]
    · by_cases hr : k = (2 : ℤ) ^ (r + 1)
      · subst hr
        have heq : 2 ^ (r + 1) = (2 ^ (r + 1) - 1) + 1 := by
          have : 1 ≤ 2 ^ (r + 1) := Nat.one_le_two_pow; omega
        rw [heq, pascalSig_succ]; unfold nextSig
        have hright : pascalSig (2 ^ (r + 1) - 1) ((2 : ℤ) ^ (r + 1) + 1) = 0 := by
          by_contra hne
          have := (pascalSig_supp _ _ hne).2.1
          have hcast : ((2 ^ (r + 1) - 1 : ℕ) : ℤ) = (2 : ℤ) ^ (r + 1) - 1 := by
            rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; rfl
          rw [hcast] at this; omega
        have hact_r : pascalActive (2 ^ (r + 1)) ((2 : ℤ) ^ (r + 1)) = true := by
          rw [hact]
          have a1 : (2 : ℤ) ^ (r + 1) - (2 : ℤ) ^ (r + 1) = 0 := by ring
          have a2 : ¬ ((2 : ℤ) ^ (r + 1) + (2 : ℤ) ^ (r + 1) = 0) := by omega
          simp [a1, a2]
        have hne : pascalSig (2 ^ (r + 1)) ((2 : ℤ) ^ (r + 1)) ≠ 0 := by
          unfold pascalActive at hact_r; exact of_decide_eq_true hact_r
        rw [heq, pascalSig_succ] at hne; unfold nextSig at hne
        have hleft : pascalSig (2 ^ (r + 1) - 1) ((2 : ℤ) ^ (r + 1) - 1) ≠ 0 := by
          intro hl'; simp [hl', hright] at hne
        simp [hleft, hright, hl]
      · simp only [hl, hr, ↓reduceIte]
        have a1 : ¬ (k - (2 : ℤ) ^ (r + 1) = 0) := by omega
        have a2 : ¬ (k + (2 : ℤ) ^ (r + 1) = 0) := by omega
        simp only [a1, a2, decide_false, Bool.xor_self] at hact
        unfold pascalActive at hact
        exact of_decide_eq_false hact |> not_not.mp

lemma pascalSig_split_pow2 {r : ℕ} (hr : 1 ≤ r) :
    ∀ s < 2 ^ r, 1 ≤ s → ∀ k : ℤ,
      pascalSig (2 ^ r + s) k =
        if k < 0 then pascalSig s (k + (2 : ℤ) ^ r)
        else if 0 < k then pascalSig s (k - (2 : ℤ) ^ r)
        else 0 := by
  intro s hs hs1
  induction s with
  | zero => omega
  | succ s ih =>
    intro k
    by_cases hs0 : s = 0
    · subst hs0
      rw [pascalSig_succ]
      unfold nextSig
      have hp := pascalSig_pow2 r
      have hr0 : r ≠ 0 := by omega
      have h2ge : (2 : ℤ) ≤ (2 : ℤ) ^ r := by
        have : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
        exact_mod_cast this
      simp only [hp, hr0, ↓reduceIte]
      unfold pascalSig
      split_ifs <;> omega
    · have ihs := ih (by omega) (by omega)
      have heq : 2 ^ r + (s + 1) = (2 ^ r + s) + 1 := by omega
      simp only [heq, pascalSig_succ]
      unfold nextSig
      have hsupp := fun x => pascalSig_supp s x
      have hlt : (s : ℤ) + 1 < (2 : ℤ) ^ r := by exact_mod_cast hs
      by_cases hneg : k < 0
      · simp only [hneg, ↓reduceIte]
        have hl : pascalSig (2 ^ r + s) (k - 1) = pascalSig s (k - 1 + (2 : ℤ) ^ r) := by
          rw [ihs (k - 1)]; simp [show k - 1 < 0 by omega]
        have hr' : pascalSig (2 ^ r + s) (k + 1) = pascalSig s (k + 1 + (2 : ℤ) ^ r) := by
          rw [ihs (k + 1)]
          by_cases hk1 : k + 1 < 0
          · simp [hk1]
          · have hk_eq : k + 1 = 0 := by omega
            simp only [hk1, ↓reduceIte, show ¬ (0 < k + 1) by omega]
            symm; by_contra hne
            have := (hsupp _ hne).2.1; omega
        rw [hl, hr']
        have e1 : k - 1 + (2 : ℤ) ^ r = k + (2 : ℤ) ^ r - 1 := by ring
        have e2 : k + 1 + (2 : ℤ) ^ r = k + (2 : ℤ) ^ r + 1 := by ring
        rw [e1, e2]
      · by_cases hpos : 0 < k
        · simp only [hneg, hpos, ↓reduceIte]
          have hr' : pascalSig (2 ^ r + s) (k + 1) = pascalSig s (k + 1 - (2 : ℤ) ^ r) := by
            rw [ihs (k + 1)]; simp [show ¬ (k + 1 < 0) by omega, show 0 < k + 1 by omega]
          have hl : pascalSig (2 ^ r + s) (k - 1) = pascalSig s (k - 1 - (2 : ℤ) ^ r) := by
            rw [ihs (k - 1)]
            by_cases hk1 : 0 < k - 1
            · simp only [show ¬ (k - 1 < 0) by omega, hk1, ↓reduceIte]
            · have hk_eq : k - 1 = 0 := by omega
              simp only [show ¬ (k - 1 < 0) by omega, hk1, ↓reduceIte]
              symm; by_contra hne
              have := (hsupp _ hne).1; omega
          rw [hl, hr']
          have e1 : k - 1 - (2 : ℤ) ^ r = k - (2 : ℤ) ^ r - 1 := by ring
          have e2 : k + 1 - (2 : ℤ) ^ r = k - (2 : ℤ) ^ r + 1 := by ring
          rw [e1, e2]
        · have hk0 : k = 0 := by omega
          subst hk0
          simp only [lt_irrefl, ↓reduceIte]
          have hl : pascalSig (2 ^ r + s) (-1) = 0 := by
            rw [ihs (-1)]; simp only [show (-1 : ℤ) < 0 by decide, ↓reduceIte]
            by_contra hne; have := (hsupp _ hne).2.1; omega
          have hr' : pascalSig (2 ^ r + s) 1 = 0 := by
            rw [ihs 1]; simp only [show ¬((1 : ℤ) < 0) by decide, show (0 : ℤ) < 1 by decide, ↓reduceIte]
            by_contra hne; have := (hsupp _ hne).1; omega
          simp [hl, hr']

/-- Exact formula for `pascalSig (2^r - 1)` for all `r ≥ 1`:
    alternating `1, 2, 1, 2, ...` on all odd integers in `[-(2^r - 1), 2^r - 1]`! -/
lemma pascalSig_pow2_sub_one : ∀ r ≥ 1, ∀ k : ℤ,
    pascalSig (2 ^ r - 1) k =
      if -(2 : ℤ) ^ r < k ∧ k < (2 : ℤ) ^ r ∧ k % 2 ≠ 0 then
        if (k + (2 : ℤ) ^ r - 1) % 4 = 0 then 1 else 2
      else 0 := by
  intro r hr
  induction r with
  | zero => omega
  | succ r ih =>
    intro k
    by_cases hr0 : r = 0
    · subst hr0
      change pascalSig 1 k = if -(2 : ℤ) < k ∧ k < 2 ∧ k % 2 ≠ 0 then if (k + 2 - 1) % 4 = 0 then 1 else 2 else 0
      unfold pascalSig
      by_cases h1 : k = -1
      · subst h1; decide
      · by_cases h2 : k = 1
        · subst h2; decide
        · have hnot : ¬ (-(2 : ℤ) < k ∧ k < 2 ∧ k % 2 ≠ 0) := by omega
          rw [if_neg h1, if_neg h2, if_neg hnot]
    · have hr1 : 1 ≤ r := by omega
      have hsplit := pascalSig_split_pow2 hr1 (2 ^ r - 1)
        (by have : 1 ≤ 2 ^ r := Nat.one_le_two_pow; omega)
        (by have : 2 ≤ 2 ^ r := by calc 2 = 2 ^ 1 := by decide
                                      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr1
            omega) k
      have hsub : 2 ^ (r + 1) - 1 = 2 ^ r + (2 ^ r - 1) := by
        have : 1 ≤ 2 ^ r := Nat.one_le_two_pow
        have : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
        omega
      have h2r_even : (2 : ℤ) ^ r % 2 = 0 := by
        obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
        rw [pow_succ]; omega
      have h2r_mod4 : (2 : ℤ) ^ (r + 1) = 2 * (2 : ℤ) ^ r := by ring
      have h4div : (2 : ℤ) ^ (r + 1) % 4 = 0 := by
        obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
        have : (2 : ℤ) ^ (r' + 1 + 1) = 4 * (2 : ℤ) ^ r' := by ring
        rw [this]; omega
      rw [hsub, hsplit]
      by_cases hneg : k < 0
      · simp only [hneg, ↓reduceIte, ih hr1]
        by_cases hcond : -(2 : ℤ) ^ (r + 1) < k ∧ k < (2 : ℤ) ^ (r + 1) ∧ k % 2 ≠ 0
        · have hcond' : -(2 : ℤ) ^ r < k + (2 : ℤ) ^ r ∧ k + (2 : ℤ) ^ r < (2 : ℤ) ^ r ∧ (k + (2 : ℤ) ^ r) % 2 ≠ 0 := by
            rw [h2r_mod4] at hcond; omega
          rw [if_pos hcond', if_pos hcond]
          have hmod : (k + (2 : ℤ) ^ r + (2 : ℤ) ^ r - 1) % 4 = (k + (2 : ℤ) ^ (r + 1) - 1) % 4 := by
            rw [h2r_mod4]; congr 1; ring
          rw [hmod]
        · have hcond' : ¬ (-(2 : ℤ) ^ r < k + (2 : ℤ) ^ r ∧ k + (2 : ℤ) ^ r < (2 : ℤ) ^ r ∧ (k + (2 : ℤ) ^ r) % 2 ≠ 0) := by
            rw [h2r_mod4] at hcond; omega
          rw [if_neg hcond', if_neg hcond]
      · by_cases hpos : 0 < k
        · simp only [hneg, hpos, ↓reduceIte, ih hr1]
          by_cases hcond : -(2 : ℤ) ^ (r + 1) < k ∧ k < (2 : ℤ) ^ (r + 1) ∧ k % 2 ≠ 0
          · have hcond' : -(2 : ℤ) ^ r < k - (2 : ℤ) ^ r ∧ k - (2 : ℤ) ^ r < (2 : ℤ) ^ r ∧ (k - (2 : ℤ) ^ r) % 2 ≠ 0 := by
              rw [h2r_mod4] at hcond; omega
            rw [if_pos hcond', if_pos hcond]
            have hmod : (k - (2 : ℤ) ^ r + (2 : ℤ) ^ r - 1) % 4 = (k + (2 : ℤ) ^ (r + 1) - 1) % 4 := by
              have : k - (2 : ℤ) ^ r + (2 : ℤ) ^ r - 1 = k - 1 := by ring
              rw [this]; omega
            rw [hmod]
          · have hcond' : ¬ (-(2 : ℤ) ^ r < k - (2 : ℤ) ^ r ∧ k - (2 : ℤ) ^ r < (2 : ℤ) ^ r ∧ (k - (2 : ℤ) ^ r) % 2 ≠ 0) := by
              rw [h2r_mod4] at hcond; omega
            rw [if_neg hcond', if_neg hcond]
        · have hk0 : k = 0 := by omega
          subst hk0; simp

/-! ### Part 5: `strip_block_step` & `base_strip_sig` -/

lemma strip_block_step {c : ℕ} (hc : c = 2 ∨ c = 3) {m : ℕ} {sig : ℤ → ℕ} {B H : ℤ × ℕ → Bool}
    (hm : SigMatches c m sig B H) :
    SigMatches c (m + 1) (nextSig sig) (stripEvolve c false B H 16).1 (stripEvolve c false B H 16).2 := by
  obtain ⟨hsig_le, hsig_par, hB, hH⟩ := hm
  -- Erase marks outside radius 14 of active seeds
  set H' : ℤ × ℕ → Bool := fun p =>
    let k := (p.1 + 16) / 32 * 2 + (if (m : ℤ) % 2 = 0 then 0 else 1)
    -- Simpler: use patchH around the nearest 16*k with k ≡ m (mod 2)
    let q := (p.1 + 16 - 16 * ((m : ℤ) % 2)) / 32
    let k0 := 2 * q + (m : ℤ) % 2
    if decide (sig k0 ≠ 0) && decide (-14 ≤ p.1 - 16 * k0) && decide (p.1 - 16 * k0 ≤ 14) then
      patchH c (decide (sig k0 = 2)) (p.1 - 16 * k0) p.2
    else false
  have hH_near : ∀ h d, d ≤ 14 → (∃ u, (∃ k : ℤ, u = 16 * k ∧ sig k ≠ 0) ∧ |h - u| ≤ 14) →
      H (h, d) = H' (h, d) := by
    intro h d hd ⟨u, ⟨k, hu, hk⟩, hdist⟩
    subst hu
    have hdist' := abs_le.mp hdist
    have hpar := hsig_par k hk
    have hk0 : 2 * ((h + 16 - 16 * ((m : ℤ) % 2)) / 32) + (m : ℤ) % 2 = k := by omega
    unfold H'; dsimp only
    rw [hk0]
    have ha : -14 ≤ h - 16 * k := by omega
    have hb : h - 16 * k ≤ 14 := by omega
    simp only [hk, ha, hb, ne_eq, not_false_eq_true, decide_true, Bool.true_and, ↓reduceIte]
    have heq : 16 * k + (h - 16 * k) = h := by ring
    have := hH k hk (h - 16 * k) d ha hb hd
    rwa [heq] at this
  have herase := strip_erase_marks_16 hc false B H H' (fun u => ∃ k : ℤ, u = 16 * k ∧ sig k ≠ 0)
    (fun h d hb => (hB h d).mp hb) hH_near
  -- Helper: on any interval `[16*(k-1), 16*(k+1)]` with `(k - (m+1)) % 2 = 0`,
  -- `(stripEvolve c false B H' 16)` agrees with `strip_two_seed_16` shifted by `16*(k-1)`!
  have hinterval : ∀ k : ℤ, (k - ((m + 1 : ℕ) : ℤ)) % 2 = 0 →
      (∀ h : ℤ, 16 * (k - 1) ≤ h → h ≤ 16 * (k + 1) → ∀ d ≤ 14,
        (stripEvolve c false B H 16).1 (h, d) =
          (decide (nextSig sig k ≠ 0) && decide (d = 0) && decide (h = 16 * k))) ∧
      (nextSig sig k ≠ 0 → ∀ u : ℤ, -14 ≤ u → u ≤ 14 → ∀ d ≤ 14,
        (stripEvolve c false B H 16).2 (16 * k + u, d) = patchH c (decide (nextSig sig k = 2)) u d) := by
    intro k hkpar
    set δ : ℤ := 16 * (k - 1)
    set lc := sig (k - 1)
    set rc := sig (k + 1)
    set Bsh : ℤ × ℕ → Bool := fun p => B (p.1 + δ, p.2)
    set Hsh : ℤ × ℕ → Bool := fun p => H' (p.1 + δ, p.2)
    set B2 : ℤ × ℕ → Bool := fun p =>
      decide (p.2 = 0) && ((decide (lc ≠ 0) && decide (p.1 = 0)) || (decide (rc ≠ 0) && decide (p.1 = 32)))
    set H2 : ℤ × ℕ → Bool := fun p =>
      (decide (lc ≠ 0) && patchH c (decide (lc = 2)) p.1 p.2) ||
      (decide (rc ≠ 0) && patchH c (decide (rc = 2)) (p.1 - 32) p.2)
    have hloc := strip_block_two_seed_local hc Bsh Hsh B2 H2
      (fun h d hb => by
        unfold B2 at hb; simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hb
        exact ⟨hb.1, hb.2.imp (fun h => h.2) (fun h => h.2)⟩)
      (fun h d hd h1 h2 => by
        unfold Bsh B2
        cases hv : B (h + δ, d) with
        | true =>
          obtain ⟨rfl, k', hk', hsk'⟩ := (hB (h + δ) d).mp hv
          have hk'par := hsig_par k' hsk'
          have hcase : k' = k - 1 ∨ k' = k + 1 := by unfold δ at hk'; push_cast at hkpar; omega
          rcases hcase with rfl | rfl
          · have : h = 0 := by unfold δ at hk'; omega
            simp [this, hsk', lc]
          · have : h = 32 := by unfold δ at hk'; omega
            simp [this, hsk', rc]
        | false =>
          symm; rw [Bool.eq_false_iff]; intro ht
          simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ht
          rcases ht with ⟨rfl, ⟨hlc', rfl⟩ | ⟨hrc', rfl⟩⟩
          · have : B (0 + δ, 0) = true := (hB _ _).mpr ⟨rfl, k - 1, by unfold δ; ring, hlc'⟩
            rw [this] at hv; exact Bool.noConfusion hv
          · have : B (32 + δ, 0) = true := (hB _ _).mpr ⟨rfl, k + 1, by unfold δ; ring, hrc'⟩
            rw [this] at hv; exact Bool.noConfusion hv)
      (fun h d hd h1 h2 => by
        unfold Hsh H' H2; dsimp only
        set k0 := 2 * ((h + δ + 16 - 16 * ((m : ℤ) % 2)) / 32) + (m : ℤ) % 2
        have hk0_case : k0 = k - 1 ∨ k0 = k + 1 ∨ (h + δ - 16 * k0 < -14 ∨ 14 < h + δ - 16 * k0) := by
          unfold k0 δ; push_cast at hkpar; omega
        by_cases hwin1 : -14 ≤ h ∧ h ≤ 14
        · have hk0_eq : k0 = k - 1 := by unfold k0 δ; push_cast at hkpar; omega
          rw [hk0_eq]
          have hsub : h + δ - 16 * (k - 1) = h := by unfold δ; ring
          have hfar : patchH c (decide (rc = 2)) (h - 32) d = false := by
            unfold patchH; rw [if_neg (by omega)]
          rw [hsub, hfar, Bool.and_false, Bool.or_false]
          by_cases hlc0 : lc = 0
          · simp [lc, hlc0]
          · simp [lc, hlc0, hwin1.1, hwin1.2]
        · by_cases hwin2 : 18 ≤ h ∧ h ≤ 46
          · have hk0_eq : k0 = k + 1 := by unfold k0 δ; push_cast at hkpar; omega
            rw [hk0_eq]
            have hsub : h + δ - 16 * (k + 1) = h - 32 := by unfold δ; ring
            have hfar : patchH c (decide (lc = 2)) h d = false := by
              unfold patchH; rw [if_neg (by omega)]
            rw [hsub, hfar, Bool.and_false, Bool.false_or]
            by_cases hrc0 : rc = 0
            · simp [rc, hrc0]
            · simp [rc, hrc0, show -14 ≤ h - 32 by omega, show h - 32 ≤ 14 by omega]
          · have hfar1 : patchH c (decide (lc = 2)) h d = false := by
              unfold patchH; rw [if_neg (by omega)]
            have hfar2 : patchH c (decide (rc = 2)) (h - 32) d = false := by
              unfold patchH; rw [if_neg (by omega)]
            rw [hfar1, hfar2, Bool.and_false, Bool.and_false, Bool.or_false]
            have hnotw : ¬ (-14 ≤ h + δ - 16 * k0 ∧ h + δ - 16 * k0 ≤ 14) := by
              rcases hk0_case with heq | heq | hout
              · rw [heq]; unfold δ; omega
              · rw [heq]; unfold δ; omega
              · omega
            split_ifs with hc'
            · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc'; exact (hnotw ⟨hc'.1.2, hc'.2⟩).elim
            · rfl)
      16 le_rfl
    have h2s := strip_two_seed_16 hc lc rc (hsig_le (k - 1)) (hsig_le (k + 1))
    have htr := strip_translate c B H' δ 16
    have hmid_eq : xor (decide (lc ≠ 0)) (decide (rc ≠ 0)) = decide (nextSig sig k ≠ 0) := by
      unfold nextSig lc rc
      by_cases h1 : sig (k - 1) = 0 <;> by_cases h2 : sig (k + 1) = 0 <;> simp [h1, h2]
    constructor
    · intro h hh1 hh2 d hd
      rw [herase.1 (h, d)]
      have heq : (h - δ) + δ = h := by ring
      have ht := (htr (h - δ) d).1
      rw [heq] at ht
      rw [← ht, (hloc (h - δ) d hd (by unfold δ; omega) (by unfold δ; omega)).1]
      rw [h2s.1 (h - δ) (by unfold δ; omega) (by unfold δ; omega) d hd, hmid_eq]
      congr 1; unfold δ; simp [show (h - 16 * (k - 1) = 16) ↔ (h = 16 * k) by omega]
    · intro hns u hu1 hu2 d hd
      rw [herase.2 (16 * k + u) d hd]
      have heq : (16 + u) + δ = 16 * k + u := by unfold δ; ring
      have ht := (htr (16 + u) d).2
      rw [heq] at ht
      rw [← ht, (hloc (16 + u) d hd (by omega) (by omega)).2 (Or.inl (by rcases hc with rfl | rfl <;> omega))]
      have hmid_true : xor (decide (lc ≠ 0)) (decide (rc ≠ 0)) = true := by
        rw [hmid_eq]; exact decide_eq_true hns
      rw [h2s.2 hmid_true u hu1 hu2 d hd]
      have hpos_eq : decide (lc ≠ 0) = decide (nextSig sig k = 2) := by
        unfold nextSig at hns ⊢; unfold lc
        by_cases h1 : sig (k - 1) = 0 <;> by_cases h2 : sig (k + 1) = 0 <;> simp_all
      rw [hpos_eq]
  -- Assemble SigMatches for m + 1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k; unfold nextSig; split_ifs <;> omega
  · intro k hk; unfold nextSig at hk
    by_cases h1 : sig (k - 1) ≠ 0 ∧ sig (k + 1) = 0
    · have := hsig_par (k - 1) h1.1; push_cast; omega
    · by_cases h2 : sig (k - 1) = 0 ∧ sig (k + 1) ≠ 0
      · have := hsig_par (k + 1) h2.2; push_cast; omega
      · simp [h1, h2] at hk
  · intro h d
    by_cases hd14 : d ≤ 14
    · set q : ℤ := (h + 16 - 16 * (((m + 1 : ℕ) : ℤ) % 2)) / 32
      set k : ℤ := 2 * q + (((m + 1 : ℕ) : ℤ) % 2)
      have hkpar : (k - ((m + 1 : ℕ) : ℤ)) % 2 = 0 := by unfold k; omega
      have hhi1 : 16 * (k - 1) ≤ h := by unfold k q; omega
      have hhi2 : h ≤ 16 * (k + 1) := by unfold k q; omega
      rw [(hinterval k hkpar).1 h hhi1 hhi2 d hd14]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨hns, hd0⟩, hh⟩; exact ⟨hd0, k, hh, hns⟩
      · rintro ⟨hd0, k', hh, hns'⟩
        have hk'par : (k' - ((m + 1 : ℕ) : ℤ)) % 2 = 0 := by
          unfold nextSig at hns'
          by_cases h1 : sig (k' - 1) ≠ 0 ∧ sig (k' + 1) = 0
          · have := hsig_par (k' - 1) h1.1; push_cast; omega
          · by_cases h2 : sig (k' - 1) = 0 ∧ sig (k' + 1) ≠ 0
            · have := hsig_par (k' + 1) h2.2; push_cast; omega
            · simp [h1, h2] at hns'
        have hk_eq : k' = k := by omega
        rw [← hk_eq]; exact ⟨⟨hns', hd0⟩, hh⟩
    · constructor
      · intro hb
        exfalso
        simp only [stripEvolve, stripStepB, hd14, decide_false, Bool.false_and] at hb
        exact Bool.noConfusion hb
      · rintro ⟨rfl, _⟩; exact (hd14 (Nat.zero_le 14)).elim
  · intro k hk u d hu1 hu2 hd
    have hkpar : (k - ((m + 1 : ℕ) : ℤ)) % 2 = 0 := by
      unfold nextSig at hk
      by_cases h1 : sig (k - 1) ≠ 0 ∧ sig (k + 1) = 0
      · have := hsig_par (k - 1) h1.1; push_cast; omega
      · by_cases h2 : sig (k - 1) = 0 ∧ sig (k + 1) ≠ 0
        · have := hsig_par (k + 1) h2.2; push_cast; omega
        · simp [h1, h2] at hk
    exact (hinterval k hkpar).2 hk u hu1 hu2 d hd

lemma base_strip_sig {c : ℕ} (hc : c = 2 ∨ c = 3) :
    ∀ m ≥ 1, SigMatches c m (pascalSig m)
      (stripEvolve c false stripOrigin stripOrigin (16 * m)).1
      (stripEvolve c false stripOrigin stripOrigin (16 * m)).2 := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      change SigMatches c 1 (pascalSig 1) (stripEvolve c false stripOrigin stripOrigin 16).1
        (stripEvolve c false stripOrigin stripOrigin 16).2
      have hm16 := originStripBits_matches hc 16 le_rfl
      have hbar : checkBarrier c = true := by rcases hc with rfl | rfl; exact barrier2_verified; exact barrier3_verified
      unfold checkBarrier at hbar; simp only [Bool.and_eq_true, beq_iff_eq] at hbar
      have horig := hbar.1.1.1
      unfold originStripBits at horig
      clear hbar
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro k; unfold pascalSig; split_ifs <;> omega
      · intro k hk; unfold pascalSig at hk; split_ifs at hk <;> omega
      · intro h d
        by_cases hwin : -80 ≤ h ∧ h ≤ 120 ∧ d ≤ 14
        · set ix : ℕ := (h + 80).toNat
          have hix_le : ix ≤ 200 := by unfold ix; omega
          have hmB := (hm16.2 ix d hix_le hwin.2.2).1
          have hh_eq : (ix : ℤ) - ((80 : ℕ) : ℤ) = h := by unfold ix; omega
          rw [hh_eq] at hmB
          rw [← hmB, horig, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft,
              testBit_one_eq_decide, testBit_one_eq_decide]
          have hb64 : (decide (64 ≤ d * 208 + ix) && decide (d * 208 + ix - 64 = 0)) =
              decide (d = 0 ∧ h = -16) := by
            by_cases h1 : d = 0 ∧ h = -16
            · rcases h1 with ⟨rfl, rfl⟩; have : ix = 64 := by unfold ix; omega
              rw [this]; decide
            · have hne : d * 208 + ix ≠ 64 := by unfold ix; omega
              by_cases hle : 64 ≤ d * 208 + ix
              · have : d * 208 + ix - 64 ≠ 0 := by omega
                simp [hle, this, h1]
              · simp [hle, h1]
          have hb96 : (decide (96 ≤ d * 208 + ix) && decide (d * 208 + ix - 96 = 0)) =
              decide (d = 0 ∧ h = 16) := by
            by_cases h1 : d = 0 ∧ h = 16
            · rcases h1 with ⟨rfl, rfl⟩; have : ix = 96 := by unfold ix; omega
              rw [this]; decide
            · have hne : d * 208 + ix ≠ 96 := by unfold ix; omega
              by_cases hle : 96 ≤ d * 208 + ix
              · have : d * 208 + ix - 96 ≠ 0 := by omega
                simp [hle, this, h1]
              · simp [hle, h1]
          rw [hb64, hb96]
          simp only [Bool.or_eq_true, decide_eq_true_eq]
          constructor
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨rfl, -1, by ring, by decide⟩
            · exact ⟨rfl, 1, by ring, by decide⟩
          · rintro ⟨rfl, k, rfl, hk⟩
            unfold pascalSig at hk
            by_cases h1 : k = -1
            · left; exact ⟨rfl, by omega⟩
            · by_cases h2 : k = 1
              · right; exact ⟨rfl, by omega⟩
              · simp [h1, h2] at hk
        · constructor
          · intro hb
            exfalso
            by_cases hd14 : d ≤ 14
            · obtain ⟨u, hu, _, h2'⟩ := strip_B_reach hc false stripOrigin stripOrigin
                (fun x => x = 0) (fun h' d' hb' => by
                  unfold stripOrigin at hb'; rw [decide_eq_true_eq] at hb'
                  rcases Prod.mk.inj hb' with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩) 16 h d hb
              subst hu; simp only [sub_zero] at h2'; rw [abs_le] at h2'
              rcases hc with rfl | rfl <;> omega
            · simp only [stripEvolve, stripStepB, hd14, decide_false, Bool.false_and] at hb
              exact Bool.noConfusion hb
          · rintro ⟨rfl, k, rfl, hk⟩
            exfalso; unfold pascalSig at hk
            by_cases h1 : k = -1
            · subst h1; omega
            · by_cases h2 : k = 1
              · subst h2; omega
              · simp [h1, h2] at hk
      · intro k hk u d hu1 hu2 hd
        unfold pascalSig at hk
        by_cases h1 : k = -1
        · subst h1
          set ix : ℕ := (u + 64).toNat
          have hix_le : ix ≤ 200 := by unfold ix; omega
          have hmH := (hm16.2 ix d hix_le hd).2
          have hh_eq : (ix : ℤ) - ((80 : ℕ) : ℤ) = 16 * (-1) + u := by unfold ix; omega
          rw [hh_eq] at hmH; rw [← hmH]
          unfold patchH; simp only [hu1, hu2, hd, and_self, ↓reduceIte]
          have hneg : decide (pascalSig 1 (-1) = 2) = false := by decide
          rw [hneg]; simp only [Bool.false_eq_true, ↓reduceIte]; rfl
        · by_cases h2 : k = 1
          · subst h2
            set ix : ℕ := (u + 96).toNat
            have hix_le : ix ≤ 200 := by unfold ix; omega
            have hmH := (hm16.2 ix d hix_le hd).2
            have hh_eq : (ix : ℤ) - ((80 : ℕ) : ℤ) = 16 * 1 + u := by unfold ix; omega
            rw [hh_eq] at hmH; rw [← hmH]
            unfold patchH; simp only [hu1, hu2, hd, and_self, ↓reduceIte]
            have hpos : decide (pascalSig 1 1 = 2) = true := by decide
            rw [hpos]; simp only [↓reduceIte]; rfl
          · simp [h1, h2] at hk
    · have heq : 16 * (m + 1) = 16 * m + 16 := by ring
      have hps : pascalSig (m + 1) = nextSig (pascalSig m) := funext (pascalSig_succ m)
      rw [heq, stripEvolve_add, hps]
      exact strip_block_step hc (ih (by omega))

def depth (T : ℕ) (p : Cell) : ℤ :=
  min (2 * (T : ℤ) - |p.1|) (min (2 * (T : ℤ) - |p.2|) (3 * (T : ℤ) - |p.1| - |p.2|))

def tipB (T : ℕ) (p : Cell) : Bool :=
  knightList.any (fun d => decide (p = ((T : ℤ) * d.1, (T : ℤ) * d.2)))

def virtBH (T : ℕ) (s : ℕ) : (Cell → Bool) × (Cell → Bool) :=
  evolve (tipB T) (baseBH T).2 s

lemma depth_step {T : ℕ} {p d : Cell} (hd : d ∈ knightList) :
    depth T (p + d) ≤ depth T p + 3 ∧ depth T p ≤ depth T (p + d) + 3 := by
  have hb := knight_delta hd
  have hx := abs_le.mp hb.1
  have hy := abs_le.mp hb.2.1
  have hxy := hb.2.2
  have a1 : |p.1 + d.1| ≤ |p.1| + |d.1| := abs_add_le p.1 d.1
  have a2 : |p.1| ≤ |p.1 + d.1| + |d.1| := by
    have : p.1 = (p.1 + d.1) + (-d.1) := by ring
    calc |p.1| = |(p.1 + d.1) + (-d.1)| := congrArg abs this
      _ ≤ |p.1 + d.1| + |-d.1| := abs_add_le _ _
      _ = |p.1 + d.1| + |d.1| := by rw [abs_neg]
  have b1 : |p.2 + d.2| ≤ |p.2| + |d.2| := abs_add_le p.2 d.2
  have b2 : |p.2| ≤ |p.2 + d.2| + |d.2| := by
    have : p.2 = (p.2 + d.2) + (-d.2) := by ring
    calc |p.2| = |(p.2 + d.2) + (-d.2)| := congrArg abs this
      _ ≤ |p.2 + d.2| + |-d.2| := abs_add_le _ _
      _ = |p.2 + d.2| + |d.2| := by rw [abs_neg]
  unfold depth; simp only [Prod.fst_add, Prod.snd_add]
  omega

lemma tipB_symm (T : ℕ) (x y : ℤ) :
    tipB T (y, x) = tipB T (x, y) ∧
    tipB T (-x, y) = tipB T (x, y) ∧
    tipB T (x, -y) = tipB T (x, y) := by
  have hgen : ∀ (f : Cell → Cell), (∀ a b, f (a, b) = f (a, b)) →
      (∀ d : Cell, f ((T : ℤ) * d.1, (T : ℤ) * d.2) = ((T : ℤ) * (f d).1, (T : ℤ) * (f d).2)) →
      Function.Injective f → (knightList.map f).Perm knightList →
      ∀ p, tipB T (f p) = tipB T p := by
    intro f _ hmul hinj hperm p
    unfold tipB
    cases hv : knightList.any (fun d => decide (p = ((T : ℤ) * d.1, (T : ℤ) * d.2))) with
    | true =>
      rw [List.any_eq_true] at hv ⊢
      rcases hv with ⟨d, hd, hp⟩
      rw [decide_eq_true_eq] at hp
      refine ⟨f d, hperm.subset (List.mem_map.mpr ⟨d, hd, rfl⟩), ?_⟩
      rw [decide_eq_true_eq, hp, hmul]
    | false =>
      rw [Bool.eq_false_iff]; intro hA; rw [List.any_eq_true] at hA
      rcases hA with ⟨d', hd', hp'⟩
      rw [decide_eq_true_eq] at hp'
      have hm := hperm.symm.subset hd'
      rw [List.mem_map] at hm
      rcases hm with ⟨d, hd, rfl⟩
      rw [← hmul] at hp'
      have hpeq := hinj hp'
      have : knightList.any (fun d => decide (p = ((T : ℤ) * d.1, (T : ℤ) * d.2))) = true :=
        List.any_eq_true.mpr ⟨d, hd, decide_eq_true hpeq⟩
      rw [hv] at this; exact Bool.noConfusion this
  refine ⟨?_, ?_, ?_⟩
  · exact hgen (fun p => (p.2, p.1)) (fun _ _ => rfl) (fun _ => rfl)
      (fun ⟨a, b⟩ ⟨c, d⟩ h => by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl) (by decide) (x, y)
  · exact hgen (fun p => (-p.1, p.2)) (fun _ _ => rfl)
      (fun d => by apply Prod.ext <;> dsimp only <;> ring)
      (fun ⟨a, b⟩ ⟨c, d⟩ h => by rcases Prod.mk.inj h with ⟨h1, h2⟩; exact Prod.ext (by omega) h2)
      (by decide) (x, y)
  · exact hgen (fun p => (p.1, -p.2)) (fun _ _ => rfl)
      (fun d => by apply Prod.ext <;> dsimp only <;> ring)
      (fun ⟨a, b⟩ ⟨c, d⟩ h => by rcases Prod.mk.inj h with ⟨h1, h2⟩; exact Prod.ext h1 (by omega))
      (by decide) (x, y)

/-- Fact 1: At any dyadic `T = 2^k ≥ 256`, on `depth T p ≤ 14`, `(baseBH T).1 p = tipB T p`! -/
lemma exterior_births_eq_tips {k : ℕ} (hk : 7 ≤ k) (p : Cell) (hdep : depth (2 ^ k) p ≤ 14) :
    (baseBH (2 ^ k)).1 p = tipB (2 ^ k) p := by
  set T : ℕ := 2 ^ k
  set r : ℕ := k - 4
  have hr4 : 3 ≤ r := by unfold r; omega
  have hT_eq : T = 16 * 2 ^ r := by
    unfold T r
    calc 2 ^ k = 2 ^ (4 + (k - 4)) := by congr 1; omega
      _ = 2 ^ 4 * 2 ^ (k - 4) := pow_add 2 4 (k - 4)
      _ = 16 * 2 ^ (k - 4) := by rfl
  have hTz : (T : ℤ) = 16 * (2 : ℤ) ^ r := by exact_mod_cast hT_eq
  -- First prove for axial face `0 ≤ x` and `2*T - x ≤ 14`:
  have haxial : ∀ x y : ℤ, 0 ≤ x → 2 * (T : ℤ) - x ≤ 14 → (baseBH T).1 (x, y) = tipB T (x, y) := by
    intro x y hx hdx
    by_cases hle : x ≤ 2 * (T : ℤ)
    · set d : ℕ := (2 * (T : ℤ) - x).toNat
      have hd14 : d ≤ 14 := by unfold d; omega
      have hbr := (strip_base_bridge (Or.inl rfl) T (y, d)).1
      unfold baseStripB at hbr
      simp only [↓reduceIte, hd14, decide_true, Bool.true_and] at hbr
      have hx_eq : 2 * (T : ℤ) - (d : ℤ) = x := by unfold d; omega
      rw [hx_eq] at hbr
      have hsig := base_strip_sig (Or.inl rfl) (2 ^ r) Nat.one_le_two_pow
      rw [← hT_eq] at hsig
      cases hv : (baseBH T).1 (x, y) with
      | true =>
        rw [← hbr] at hv
        obtain ⟨hd0, k', hk', hne⟩ := (hsig.2.2.1 y d).mp hv
        rw [pascalSig_pow2] at hne
        have hr0 : r ≠ 0 := by omega
        simp only [hr0, ↓reduceIte] at hne
        have hxT : x = 2 * (T : ℤ) := by omega
        by_cases h1 : k' = -(2 : ℤ) ^ r
        · have hyT : y = -(T : ℤ) := by rw [hk', h1, hTz]; ring
          symm; unfold tipB; rw [List.any_eq_true]
          exact ⟨(2, -1), by decide, decide_eq_true (Prod.ext (by omega) (by omega))⟩
        · by_cases h2 : k' = (2 : ℤ) ^ r
          · have hyT : y = (T : ℤ) := by rw [hk', h2, hTz]
            symm; unfold tipB; rw [List.any_eq_true]
            exact ⟨(2, 1), by decide, decide_eq_true (Prod.ext (by omega) (by omega))⟩
          · simp [h1, h2] at hne
      | false =>
        symm; rw [Bool.eq_false_iff]; intro htip
        unfold tipB at htip; rw [List.any_eq_true] at htip
        rcases htip with ⟨m, hm, hpm⟩
        rw [decide_eq_true_eq] at hpm
        rcases Prod.mk.inj hpm with ⟨hx', hy'⟩
        have hT256 : 128 ≤ T := by unfold T; exact le_trans (by decide : 128 ≤ 2 ^ 7) (Nat.pow_le_pow_right (by decide) hk)
        simp only [knightList, List.mem_cons, List.not_mem_nil, or_false] at hm
        have hm2 : m = (2, 1) ∨ m = (2, -1) := by
          rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only at hx'; try omega)
          · left; rfl
          · right; rfl
        have hd0 : d = 0 := by rcases hm2 with rfl | rfl <;> (unfold d; dsimp only at hx'; omega)
        have htrue : (stripEvolve 2 false stripOrigin stripOrigin T).1 (y, d) = true := by
          rw [hsig.2.2.1]; refine ⟨hd0, ?_⟩
          rcases hm2 with rfl | rfl
          · refine ⟨(2 : ℤ) ^ r, by dsimp only at hy'; rw [hy', hTz]; ring, ?_⟩
            rw [pascalSig_pow2]; have hr0 : r ≠ 0 := by omega
            have hne : (2 : ℤ) ^ r ≠ -(2 : ℤ) ^ r := by
              have : (0 : ℤ) < (2 : ℤ) ^ r := by positivity
              omega
            simp [hr0, hne]
          · refine ⟨-(2 : ℤ) ^ r, by dsimp only at hy'; rw [hy', hTz]; ring, ?_⟩
            rw [pascalSig_pow2]
            have hr0 : r ≠ 0 := by omega
            simp [hr0]
        rw [hbr, hv] at htrue; exact Bool.noConfusion htrue
    · have hB0 : (baseBH T).1 (x, y) = false := by
        cases hv : (baseBH T).1 (x, y) with | false => rfl | true =>
          exfalso; have := abs_le.mp (baseB_inD T _ hv).1; dsimp only at this; omega
      have hT0 : tipB T (x, y) = false := by
        rw [Bool.eq_false_iff]; intro hA; unfold tipB at hA; rw [List.any_eq_true] at hA
        rcases hA with ⟨m, hm, hp⟩; rw [decide_eq_true_eq] at hp
        have hmx := abs_le.mp (knight_delta hm).1
        rcases Prod.mk.inj hp with ⟨hx', _⟩; nlinarith
      exact hB0.trans hT0.symm
  -- Also diagonal face `x ≤ 0, y ≥ 0` and `3*T + x - y ≤ 14`:
  have hdiag : ∀ x y : ℤ, x ≤ 0 → 0 ≤ y → 3 * (T : ℤ) + x - y ≤ 14 → (baseBH T).1 (x, y) = tipB T (x, y) := by
    intro x y hx hy hdd
    by_cases hle : 0 ≤ 3 * (T : ℤ) + x - y
    · set d : ℕ := (3 * (T : ℤ) + x - y).toNat
      have hd14 : d ≤ 14 := by unfold d; omega
      have hbr := (strip_base_bridge (Or.inr rfl) T (x + y, d)).1
      unfold baseStripB at hbr
      have hpar : (x + y + (d : ℤ) - 3 * (T : ℤ)) % 2 = 0 := by unfold d; omega
      simp only [show ¬(3 = 2) by decide, ↓reduceIte, hd14, hpar, decide_true, Bool.true_and] at hbr
      have hcell : ((x + y + (d : ℤ) - 3 * (T : ℤ)) / 2, (x + y - (d : ℤ) + 3 * (T : ℤ)) / 2) = (x, y) := by
        apply Prod.ext <;> (unfold d; omega)
      rw [hcell] at hbr
      have hsig := base_strip_sig (Or.inr rfl) (2 ^ r) Nat.one_le_two_pow
      rw [← hT_eq] at hsig
      cases hv : (baseBH T).1 (x, y) with
      | true =>
        rw [← hbr] at hv
        obtain ⟨hd0, k', hk', hne⟩ := (hsig.2.2.1 (x + y) d).mp hv
        rw [pascalSig_pow2] at hne
        have hr0 : r ≠ 0 := by omega
        simp only [hr0, ↓reduceIte] at hne
        have hxy3 : y - x = 3 * (T : ℤ) := by unfold d at hd0; omega
        by_cases h1 : k' = -(2 : ℤ) ^ r
        · have hsum : x + y = -(T : ℤ) := by rw [hk', h1, hTz]; ring
          have hxT : x = -2 * (T : ℤ) := by omega
          have hyT : y = (T : ℤ) := by omega
          symm; unfold tipB; rw [List.any_eq_true]
          exact ⟨(-2, 1), by decide, decide_eq_true (Prod.ext (by omega) (by omega))⟩
        · by_cases h2 : k' = (2 : ℤ) ^ r
          · have hsum : x + y = (T : ℤ) := by rw [hk', h2, hTz]
            have hxT : x = -(T : ℤ) := by omega
            have hyT : y = 2 * (T : ℤ) := by omega
            symm; unfold tipB; rw [List.any_eq_true]
            exact ⟨(-1, 2), by decide, decide_eq_true (Prod.ext (by omega) (by omega))⟩
          · simp [h1, h2] at hne
      | false =>
        symm; rw [Bool.eq_false_iff]; intro htip
        unfold tipB at htip; rw [List.any_eq_true] at htip
        rcases htip with ⟨m, hm, hpm⟩; rw [decide_eq_true_eq] at hpm
        rcases Prod.mk.inj hpm with ⟨hx', hy'⟩
        have hT256 : 128 ≤ T := by unfold T; exact le_trans (by decide : 128 ≤ 2 ^ 7) (Nat.pow_le_pow_right (by decide) hk)
        simp only [knightList, List.mem_cons, List.not_mem_nil, or_false] at hm
        have hm2 : m = (-1, 2) ∨ m = (-2, 1) := by
          rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only at hx' hy'; try omega)
          · left; rfl
          · right; rfl
        have hd0 : d = 0 := by rcases hm2 with rfl | rfl <;> (unfold d; dsimp only at hx' hy'; omega)
        have htrue : (stripEvolve 3 false stripOrigin stripOrigin T).1 (x + y, d) = true := by
          rw [hsig.2.2.1]; refine ⟨hd0, ?_⟩
          rcases hm2 with rfl | rfl
          · refine ⟨(2 : ℤ) ^ r, by dsimp only at hx' hy'; rw [hx', hy', hTz]; ring, ?_⟩
            rw [pascalSig_pow2]; have hr0 : r ≠ 0 := by omega
            have hne : (2 : ℤ) ^ r ≠ -(2 : ℤ) ^ r := by
              have : (0 : ℤ) < (2 : ℤ) ^ r := by positivity
              omega
            simp [hr0, hne]
          · refine ⟨-(2 : ℤ) ^ r, by dsimp only at hx' hy'; rw [hx', hy', hTz]; ring, ?_⟩
            rw [pascalSig_pow2]
            have hr0 : r ≠ 0 := by omega
            simp [hr0]
        rw [hbr, hv] at htrue; exact Bool.noConfusion htrue
    · have hB0 : (baseBH T).1 (x, y) = false := by
        cases hv : (baseBH T).1 (x, y) with | false => rfl | true =>
          exfalso; have := (baseB_inD T _ hv).2.2; dsimp only at this
          have := neg_le_abs x; have := le_abs_self y; omega
      have hT0 : tipB T (x, y) = false := by
        rw [Bool.eq_false_iff]; intro hA; unfold tipB at hA; rw [List.any_eq_true] at hA
        rcases hA with ⟨m, hm, hp⟩; rw [decide_eq_true_eq] at hp
        have hm3 := (knight_delta hm).2.2
        have h1 := neg_le_abs m.1; have h2 := le_abs_self m.2
        rcases Prod.mk.inj hp with ⟨hx', hy'⟩; nlinarith
      exact hB0.trans hT0.symm
  -- Dispatch on which component of `depth` is ≤ 14
  rcases p with ⟨x, y⟩
  unfold depth at hdep
  rcases min_le_iff.mp hdep with hx | hyz
  · by_cases hxp : 0 ≤ x
    · exact haxial x y hxp (by rw [abs_of_nonneg hxp] at hx; exact hx)
    · rw [← (baseBH_nx T x y).1, ← (tipB_symm T x y).2.1]
      exact haxial (-x) y (by omega) (by rw [abs_of_neg (by omega)] at hx; exact hx)
  · rcases min_le_iff.mp hyz with hy | hxy
    · rw [← (baseBH_sw T x y).1, ← (tipB_symm T x y).1]
      by_cases hyp : 0 ≤ y
      · exact haxial y x hyp (by rw [abs_of_nonneg hyp] at hy; exact hy)
      · rw [← (baseBH_nx T y x).1, ← (tipB_symm T y x).2.1]
        exact haxial (-y) x (by omega) (by rw [abs_of_neg (by omega)] at hy; exact hy)
    · by_cases hxp : x ≤ 0 <;> by_cases hyp : 0 ≤ y
      · exact hdiag x y hxp hyp (by rw [abs_of_nonpos hxp, abs_of_nonneg hyp] at hxy; linarith)
      · rw [← (baseBH_ny T x y).1, ← (tipB_symm T x y).2.2]
        exact hdiag x (-y) hxp (by omega) (by rw [abs_of_nonpos hxp, abs_of_neg (by omega)] at hxy; linarith)
      · rw [← (baseBH_nx T x y).1, ← (tipB_symm T x y).2.1]
        exact hdiag (-x) y (by omega) hyp (by rw [abs_of_pos (by omega), abs_of_nonneg hyp] at hxy; linarith)
      · rw [← (baseBH_nx T x y).1, ← (baseBH_ny T (-x) y).1, ← (tipB_symm T x y).2.1, ← (tipB_symm T (-x) y).2.2]
        exact hdiag (-x) (-y) (by omega) (by omega) (by rw [abs_of_pos (by omega), abs_of_neg (by omega)] at hxy; linarith)

/-- Strip-level cut at `T = 2^k ≥ 256` from `shCutOk` (at `T = 256`) + mod-64/endpoint shift! -/
lemma strip_cut_large {c : ℕ} (hc : c = 2 ∨ c = 3) {k : ℕ} (hk : 8 ≤ k)
    {d : ℕ} (hd1 : 6 ≤ d) (hd2 : d ≤ 8)
    {h : ℤ} (hbound : |h| ≤ if c = 2 then ((2 ^ k : ℕ) : ℤ) else ((2 ^ k : ℕ) : ℤ) - (d : ℤ))
    (hpar : c = 3 → (h + (d : ℤ)) % 2 = 0)
    {dh : ℤ} {dd : ℕ} (h8 : 8 < d + dd)
    (hstep : (c = 2 ∧ ((dh = 1 ∧ dd = 2) ∨ (dh = -1 ∧ dd = 2) ∨ (dh = 2 ∧ dd = 1) ∨ (dh = -2 ∧ dd = 1))) ∨
             (c = 3 ∧ ((dh = 3 ∧ dd = 1) ∨ (dh = 1 ∧ dd = 3) ∨ (dh = -1 ∧ dd = 3) ∨ (dh = -3 ∧ dd = 1)))) :
    (stripEvolve c false stripOrigin stripOrigin (2 ^ k)).2 (h, d) = true ∨
    (stripEvolve c false stripOrigin stripOrigin (2 ^ k)).2 (h + dh, d + dd) = true := by
  set T : ℕ := 2 ^ k
  set r : ℕ := k - 4
  have hr4 : 4 ≤ r := by unfold r; omega
  have hT_eq : T = 16 * 2 ^ r := by
    unfold T r
    calc 2 ^ k = 2 ^ (4 + (k - 4)) := by congr 1; omega
      _ = 2 ^ 4 * 2 ^ (k - 4) := pow_add 2 4 (k - 4)
      _ = 16 * 2 ^ (k - 4) := by rfl
  have hTz : (T : ℤ) = 16 * (2 : ℤ) ^ r := by exact_mod_cast hT_eq
  have hT256 : 256 ≤ T := by unfold T; exact le_trans (by decide : 256 ≤ 2 ^ 8) (Nat.pow_le_pow_right (by decide) hk)
  have h64div : ((T : ℤ) - 256) % 64 = 0 := by
    have h64 : 64 ∣ T := by
      unfold T; exact dvd_trans (by decide : 64 ∣ 2 ^ 6) (Nat.pow_dvd_pow 2 (by omega))
    rcases h64 with ⟨q, hq⟩; push_cast [hq]; omega
  have hT16 : T = 16 * (2 ^ r - 1) + 16 := by
    have : 1 ≤ 2 ^ r := Nat.one_le_two_pow; omega
  -- Choose shift `δ` divisible by 64 so `h0 = h - δ` lands in `[-bound256, bound256]`
  -- and the 33-unit window `[h0 - 33, h0 + 33]` has identical seeds to `T = 256`!
  set δ : ℤ :=
    if h ≤ -(T : ℤ) + 200 then -((T : ℤ) - 256)
    else if (T : ℤ) - 200 ≤ h then (T : ℤ) - 256
    else 64 * ((h + 32) / 64)
  set h0 : ℤ := h - δ
  have hδ64 : δ % 64 = 0 := by unfold δ; split_ifs <;> omega
  have hh0_bnd : |h0| ≤ if c = 2 then 256 else 256 - (d : ℤ) := by
    have hba := abs_le.mp hbound
    unfold h0 δ
    split_ifs at hba ⊢ <;> (rw [abs_le]; omega)
  have hh0_par : c = 3 → (h0 + (d : ℤ)) % 2 = 0 := by intro h3; have := hpar h3; unfold h0; omega
  -- Define clean patch-only initial state for any dyadic `T' = 16 * 2^r'` at `t = T' - 16`:
  let mkB (R : ℕ) : ℤ × ℕ → Bool := fun p =>
    decide (p.2 = 0) && decide (p.1 % 16 = 0) && decide (pascalSig (2 ^ R - 1) (p.1 / 16) ≠ 0)
  let mkH (R : ℕ) : ℤ × ℕ → Bool := fun p =>
    let q := (p.1 + 16 - 16) / 32
    let k0 := 2 * q + 1
    if decide (pascalSig (2 ^ R - 1) k0 ≠ 0) && decide (-14 ≤ p.1 - 16 * k0) && decide (p.1 - 16 * k0 ≤ 14) then
      patchH c (decide (pascalSig (2 ^ R - 1) k0 = 2)) (p.1 - 16 * k0) p.2
    else false
  -- Both `T` and `256` evolve from `(mkB r, mkH r)` and `(mkB 4, mkH 4)` via `strip_erase_marks_16`!
  have hsig_T := base_strip_sig hc (2 ^ r - 1) (by have : 2 ≤ 2 ^ r := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega)); omega)
  have hmk_eq : ∀ (R : ℕ) (hR : 4 ≤ R),
      let stPrev := stripEvolve c false stripOrigin stripOrigin (16 * (2 ^ R - 1))
      (∀ p, (stripEvolve c false stPrev.1 stPrev.2 16).1 p = (stripEvolve c false (mkB R) (mkH R) 16).1 p) ∧
      (∀ h' d', d' ≤ 14 → (stripEvolve c false stPrev.1 stPrev.2 16).2 (h', d') =
        (stripEvolve c false (mkB R) (mkH R) 16).2 (h', d')) := by
    intro R hR stPrev
    have hsigR := base_strip_sig hc (2 ^ R - 1) (by have : 16 ≤ 2 ^ R := le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) hR); omega)
    have hBeq : stPrev.1 = mkB R := by
      funext ⟨h', d'⟩; unfold mkB
      cases hv : stPrev.1 (h', d') with
      | true =>
        obtain ⟨rfl, k', rfl, hne⟩ := hsigR.2.2.1 h' d' |>.mp hv
        have : (16 * k') % 16 = 0 := by omega
        have : (16 * k') / 16 = k' := by omega
        simp_all
      | false =>
        symm; rw [Bool.eq_false_iff]; intro ht
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
        have : stPrev.1 (h', d') = true := (hsigR.2.2.1 h' d').mpr ⟨ht.1.1, h' / 16, by omega, ht.2⟩
        rw [this] at hv; exact Bool.noConfusion hv
    rw [hBeq]
    apply strip_erase_marks_16 hc false (mkB R) stPrev.2 (mkH R)
      (fun u => ∃ k' : ℤ, u = 16 * k' ∧ pascalSig (2 ^ R - 1) k' ≠ 0)
      (fun h' d' hb' => by rw [← hBeq] at hb'; exact (hsigR.2.2.1 h' d').mp hb')
    intro h' d' hd' ⟨u, ⟨k', hu, hne⟩, hdist⟩
    subst hu
    have hdist' := abs_le.mp hdist
    have hodd : k' % 2 ≠ 0 := by
      rw [pascalSig_pow2_sub_one R (by omega)] at hne
      by_cases hc' : -(2 : ℤ) ^ R < k' ∧ k' < (2 : ℤ) ^ R ∧ k' % 2 ≠ 0
      · exact hc'.2.2
      · rw [if_neg hc'] at hne; exact (hne rfl).elim
    have hk0 : 2 * ((h' + 16 - 16) / 32) + 1 = k' := by omega
    unfold mkH; dsimp only; rw [hk0]
    have ha : -14 ≤ h' - 16 * k' := by omega
    have hb : h' - 16 * k' ≤ 14 := by omega
    simp only [hne, ha, hb, ne_eq, not_false_eq_true, decide_true, Bool.true_and, ↓reduceIte]
    have heq : 16 * k' + (h' - 16 * k') = h' := by ring
    have := hsigR.2.2.2 k' hne (h' - 16 * k') d' ha hb hd'
    rwa [heq] at this
  -- Compare `stripEvolve c false (mkB r) (mkH r) 16` at `(h, d)` and `(h + dh, d + dd)`
  -- with `stripEvolve c false (mkB 4) (mkH 4) 16` at `(h0, d)` and `(h0 + dh, d + dd)` using `strip_local`!
  have hsig_agree : ∀ k' : ℤ, h0 - 50 ≤ 16 * k' → 16 * k' ≤ h0 + 50 →
      pascalSig (2 ^ r - 1) (k' + δ / 16) = pascalSig (2 ^ 4 - 1) k' := by
    intro k' hk1 hk2
    rw [pascalSig_pow2_sub_one r (by omega), pascalSig_pow2_sub_one 4 (by decide)]
    have h2r : (2 : ℤ) ^ r * 16 = (T : ℤ) := by rw [hTz]; ring
    have hba := abs_le.mp hbound
    have hmod4 : (k' + δ / 16 + (2 : ℤ) ^ r - 1) % 4 = (k' + (2 : ℤ) ^ 4 - 1) % 4 := by
      have hr_mod4 : (2 : ℤ) ^ r % 4 = 0 := by
        have : 4 ∣ 2 ^ r := dvd_trans (by decide : 4 ∣ 2 ^ 2) (Nat.pow_dvd_pow 2 (by omega))
        rcases this with ⟨q, hq⟩; push_cast [hq]; omega
      omega
    have hodd_iff : ((k' + δ / 16) % 2 ≠ 0) ↔ (k' % 2 ≠ 0) := by omega
    have hrange_iff : (-(2 : ℤ) ^ r < k' + δ / 16 ∧ k' + δ / 16 < (2 : ℤ) ^ r) ↔
        (-(2 : ℤ) ^ 4 < k' ∧ k' < (2 : ℤ) ^ 4) := by
      unfold h0 at hk1 hk2
      unfold δ at hk1 hk2 ⊢
      split_ifs at hk1 hk2 ⊢ <;> omega
    by_cases hc4 : -(2 : ℤ) ^ 4 < k' ∧ k' < (2 : ℤ) ^ 4 ∧ k' % 2 ≠ 0
    · have hcr : -(2 : ℤ) ^ r < k' + δ / 16 ∧ k' + δ / 16 < (2 : ℤ) ^ r ∧ (k' + δ / 16) % 2 ≠ 0 :=
        ⟨(hrange_iff.mpr ⟨hc4.1, hc4.2.1⟩).1, (hrange_iff.mpr ⟨hc4.1, hc4.2.1⟩).2, hodd_iff.mpr hc4.2.2⟩
      rw [if_pos hcr, if_pos hc4, hmod4]
    · have hcr : ¬ (-(2 : ℤ) ^ r < k' + δ / 16 ∧ k' + δ / 16 < (2 : ℤ) ^ r ∧ (k' + δ / 16) % 2 ≠ 0) := by
        rintro ⟨a, b, c'⟩; exact hc4 ⟨(hrange_iff.mp ⟨a, b⟩).1, (hrange_iff.mp ⟨a, b⟩).2, hodd_iff.mp c'⟩
      rw [if_neg hcr, if_neg hc4]
  have hloc := strip_local hc false false
    (fun p => mkB r (p.1 + δ, p.2)) (fun p => mkH r (p.1 + δ, p.2))
    (mkB 4) (mkH 4) 16 (h0 - 3) (h0 + 3) (Or.inl rfl)
    (fun h' d' hd' h1 h2 => by
      constructor
      · unfold mkB; dsimp only
        by_cases h16 : h' % 16 = 0
        · have h16' : (h' + δ) % 16 = 0 := by omega
          have hdiv : (h' + δ) / 16 = h' / 16 + δ / 16 := by omega
          rw [hdiv, hsig_agree (h' / 16) (by omega) (by omega)]
          simp [h16, h16']
        · have h16' : (h' + δ) % 16 ≠ 0 := by omega
          simp [h16, h16']
      · unfold mkH; dsimp only
        set k0 := 2 * ((h' + 16 - 16) / 32) + 1
        have hk0' : 2 * ((h' + δ + 16 - 16) / 32) + 1 = k0 + δ / 16 := by unfold k0; omega
        rw [hk0']
        have hsub : h' + δ - 16 * (k0 + δ / 16) = h' - 16 * k0 := by omega
        rw [hsub]
        have hdist : -16 ≤ h' - 16 * k0 ∧ h' - 16 * k0 ≤ 16 := by unfold k0; omega
        rw [hsig_agree k0 (by omega) (by omega)])
    16 le_rfl
  have hdh_bnd : -3 ≤ dh ∧ dh ≤ 3 ∧ d + dd ≤ 14 := by
    rcases hstep with ⟨_, h1 | h2 | h3 | h4⟩ | ⟨_, h1 | h2 | h3 | h4⟩ <;> omega
  have htr_r := strip_translate c (mkB r) (mkH r) δ 16
  have hEq1 : (stripEvolve c false stripOrigin stripOrigin T).2 (h, d) =
      (stripEvolve c false (mkB 4) (mkH 4) 16).2 (h0, d) := by
    rw [hT16, stripEvolve_add, (hmk_eq r hr4).2 h d (by omega)]
    have heq : h0 + δ = h := by unfold h0; ring
    have ht := (htr_r h0 d).2; rw [heq] at ht
    rw [← ht]
    exact (hloc h0 d (by omega) (by omega) (by omega)).2
  have hEq2 : (stripEvolve c false stripOrigin stripOrigin T).2 (h + dh, d + dd) =
      (stripEvolve c false (mkB 4) (mkH 4) 16).2 (h0 + dh, d + dd) := by
    rw [hT16, stripEvolve_add, (hmk_eq r hr4).2 (h + dh) (d + dd) hdh_bnd.2.2]
    have heq : (h0 + dh) + δ = h + dh := by unfold h0; ring
    have ht := (htr_r (h0 + dh) (d + dd)).2; rw [heq] at ht
    rw [← ht]
    exact (hloc (h0 + dh) (d + dd) hdh_bnd.2.2 (by omega) (by omega)).2
  rw [hEq1, hEq2]
  -- Now evaluate `(stripEvolve c false (mkB 4) (mkH 4) 16)` via `sh16` in `checkBarrier c`!
  set shellSeeds : List (ℕ × Bool) := (List.range 16).map fun j => (80 + 32 * j, j % 2 == 1)
  set sh0 := buildSeedBitsNat (originStripBits c).2 false 320 640 shellSeeds
  have hm_sh0 : StripBitMatches false 320 640 (mkB 4) (mkH 4) sh0 := by
    apply buildSeedBitsNat_matches c false (by decide) (by decide) (by decide) shellSeeds
    · intro pr hpr; unfold shellSeeds at hpr; rw [List.mem_map] at hpr
      rcases hpr with ⟨j, hj, rfl⟩; rw [List.mem_range] at hj; omega
    · intro p1 hp1 p2 hp2 hne; unfold shellSeeds at hp1 hp2
      rw [List.mem_map] at hp1 hp2
      rcases hp1 with ⟨j1, hj1, rfl⟩; rcases hp2 with ⟨j2, hj2, rfl⟩
      have hne' : j1 ≠ j2 := by intro h; subst h; exact hne rfl
      omega
    · intro ix d' _ _ _
      unfold mkB shellSeeds
      rw [pascalSig_pow2_sub_one 4 (by decide)]
      by_cases hd0 : d' = 0
      · subst hd0; simp only [decide_true, Bool.true_and]
        by_cases hex : ∃ j < 16, 80 + 32 * j = ix
        · rcases hex with ⟨j, hj, rfl⟩
          have h1 : (((80 + 32 * j : ℕ) : ℤ) - ((320 : ℕ) : ℤ)) % 16 = 0 := by omega
          have h2 : (((80 + 32 * j : ℕ) : ℤ) - ((320 : ℕ) : ℤ)) / 16 = 2 * (j : ℤ) - 15 := by omega
          rw [h2]
          have hcond : -(2 : ℤ) ^ 4 < 2 * (j : ℤ) - 15 ∧ 2 * (j : ℤ) - 15 < (2 : ℤ) ^ 4 ∧ (2 * (j : ℤ) - 15) % 2 ≠ 0 := by omega
          rw [if_pos hcond]
          simp only [h1, decide_true, Bool.true_and]
          have hlhs : decide ((if (2 * (j : ℤ) - 15 + (2 : ℤ) ^ 4 - 1) % 4 = 0 then 1 else 2) ≠ 0) = true := by
            split_ifs <;> decide
          rw [hlhs]; symm; rw [List.any_eq_true]
          exact ⟨(80 + 32 * j, j % 2 == 1), List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩, by simp⟩
        · have hrhs : (List.map (fun j => (80 + 32 * j, j % 2 == 1)) (List.range 16)).any (fun pr => decide (pr.1 = ix)) = false := by
            rw [Bool.eq_false_iff]; intro hA; rw [List.any_eq_true] at hA
            rcases hA with ⟨pr, hpr, heq⟩; rw [List.mem_map] at hpr; rw [decide_eq_true_eq] at heq
            rcases hpr with ⟨j, hj, rfl⟩; rw [List.mem_range] at hj; exact hex ⟨j, hj, heq⟩
          rw [hrhs, Bool.eq_false_iff]; intro ht
          simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
          by_cases hcond : -(2 : ℤ) ^ 4 < ((ix : ℤ) - ((320 : ℕ) : ℤ)) / 16 ∧ ((ix : ℤ) - ((320 : ℕ) : ℤ)) / 16 < (2 : ℤ) ^ 4 ∧ (((ix : ℤ) - ((320 : ℕ) : ℤ)) / 16) % 2 ≠ 0
          · set k' := ((ix : ℤ) - ((320 : ℕ) : ℤ)) / 16
            set j : ℕ := ((k' + 15) / 2).toNat
            exact hex ⟨j, by omega, by omega⟩
          · rw [if_neg hcond] at ht; exact ht.2 rfl
      · simp [hd0]
    · intro ix d' _ _ _
      unfold mkH shellSeeds; dsimp only
      set h' : ℤ := (ix : ℤ) - ((320 : ℕ) : ℤ)
      set k0 : ℤ := 2 * ((h' + 16 - 16) / 32) + 1
      have hdist : -16 ≤ h' - 16 * k0 ∧ h' - 16 * k0 ≤ 16 := by unfold k0; omega
      by_cases hwin : -(2 : ℤ) ^ 4 < k0 ∧ k0 < (2 : ℤ) ^ 4 ∧ -14 ≤ h' - 16 * k0 ∧ h' - 16 * k0 ≤ 14
      · set j : ℕ := ((k0 + 15) / 2).toNat
        have hj16 : j < 16 := by unfold j k0; omega
        have hkj : 80 + 32 * j = (16 * k0 + 320).toNat := by unfold j k0; omega
        have hk0_sig : pascalSig (2 ^ 4 - 1) k0 = if j % 2 = 0 then 1 else 2 := by
          rw [pascalSig_pow2_sub_one 4 (by decide)]
          have hc' : -(2 : ℤ) ^ 4 < k0 ∧ k0 < (2 : ℤ) ^ 4 ∧ k0 % 2 ≠ 0 := ⟨hwin.1, hwin.2.1, by unfold k0; omega⟩
          rw [if_pos hc']
          have hmod : ((k0 + (2 : ℤ) ^ 4 - 1) % 4 = 0) ↔ (j % 2 = 0) := by unfold j k0; omega
          by_cases hj2 : j % 2 = 0 <;> simp only [hmod, hj2, ↓reduceIte]
        have hne : pascalSig (2 ^ 4 - 1) k0 ≠ 0 := by rw [hk0_sig]; split_ifs <;> decide
        have hpos_eq : decide (pascalSig (2 ^ 4 - 1) k0 = 2) = (j % 2 == 1) := by
          rw [hk0_sig]; by_cases hj2 : j % 2 = 0
          · have : j % 2 ≠ 1 := by omega
            simp only [hj2, ↓reduceIte, beq_eq_false_iff_ne.mpr this]; decide
          · have : j % 2 = 1 := by omega
            simp only [hj2, ↓reduceIte, beq_iff_eq.mpr this]; decide
        simp only [hne, hwin.2.2.1, hwin.2.2.2, ne_eq, not_false_eq_true, decide_true, Bool.true_and, ↓reduceIte, hpos_eq]
        have hsub_j : (ix : ℤ) - ((80 + 32 * j : ℕ) : ℤ) = h' - 16 * k0 := by unfold h'; omega
        cases hv : patchH c (j % 2 == 1) (h' - 16 * k0) d' with
        | true =>
          symm; rw [List.any_eq_true]
          refine ⟨(80 + 32 * j, j % 2 == 1), List.mem_map.mpr ⟨j, List.mem_range.mpr hj16, rfl⟩, ?_⟩
          dsimp only; rw [hsub_j]; exact hv
        | false =>
          symm; rw [Bool.eq_false_iff]; intro hA; rw [List.any_eq_true] at hA
          rcases hA with ⟨pr, hpr, hpat⟩; rw [List.mem_map] at hpr
          rcases hpr with ⟨j', hj', rfl⟩; rw [List.mem_range] at hj'
          dsimp only at hpat
          by_cases hjeq : j' = j
          · subst hjeq; rw [hsub_j, hv] at hpat; exact Bool.noConfusion hpat
          · unfold patchH at hpat
            have hnot : ¬ (-14 ≤ (ix : ℤ) - ((80 + 32 * j' : ℕ) : ℤ) ∧ (ix : ℤ) - ((80 + 32 * j' : ℕ) : ℤ) ≤ 14 ∧ d' ≤ 14) := by
              unfold h' at hwin; omega
            rw [if_neg hnot] at hpat; exact Bool.noConfusion hpat
      · have hlhs : (if decide (pascalSig (2 ^ 4 - 1) k0 ≠ 0) && decide (-14 ≤ h' - 16 * k0) && decide (h' - 16 * k0 ≤ 14) then
            patchH c (decide (pascalSig (2 ^ 4 - 1) k0 = 2)) (h' - 16 * k0) d' else false) = false := by
          split_ifs with hcond
          · exfalso; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            rw [pascalSig_pow2_sub_one 4 (by decide)] at hcond
            by_cases hc' : -(2 : ℤ) ^ 4 < k0 ∧ k0 < (2 : ℤ) ^ 4 ∧ k0 % 2 ≠ 0
            · exact hwin ⟨hc'.1, hc'.2.1, hcond.1.2, hcond.2⟩
            · rw [if_neg hc'] at hcond; exact hcond.1.1 rfl
          · rfl
        rw [hlhs]; symm; rw [Bool.eq_false_iff]; intro hA; rw [List.any_eq_true] at hA
        rcases hA with ⟨pr, hpr, hpat⟩; rw [List.mem_map] at hpr
        rcases hpr with ⟨j', hj', rfl⟩; rw [List.mem_range] at hj'
        dsimp only at hpat
        unfold patchH at hpat
        by_cases hc' : -14 ≤ (ix : ℤ) - ((80 + 32 * j' : ℕ) : ℤ) ∧ (ix : ℤ) - ((80 + 32 * j' : ℕ) : ℤ) ≤ 14 ∧ d' ≤ 14
        · exfalso; apply hwin
          have hk0_eq : k0 = 2 * (j' : ℤ) - 15 := by unfold k0 h'; omega
          exact ⟨by omega, by omega, by unfold h'; omega, by unfold h'; omega⟩
        · rw [if_neg hc'] at hpat; exact Bool.noConfusion hpat
    · intro _ _ _ _ hall; simp [stripAllowed] at hall
    · intro _ _ _ _ hall; simp [stripAllowed] at hall
  have hm_sh16 : StripBitMatches false 320 640
      (stripEvolve c false (mkB 4) (mkH 4) 16).1 (stripEvolve c false (mkB 4) (mkH 4) 16).2
      (iterStripBits c false 320 640 16 sh0) := by
    have hstep : ∀ (st0 : ℕ × ℕ), StripBitMatches false 320 640 (mkB 4) (mkH 4) st0 →
        ∀ s ≤ 16, StripBitMatches false 320 640
          (stripEvolve c false (mkB 4) (mkH 4) s).1 (stripEvolve c false (mkB 4) (mkH 4) s).2
          (iterStripBits c false 320 640 s st0) := by
      intro st0 hm0 s hs
      induction s with
      | zero =>
        dsimp only [stripEvolve, iterStripBits]
        exact hm0
      | succ s ih =>
        have hiter : iterStripBits c false 320 640 (s + 1) st0 =
            stepStripBits c false 320 640 (iterStripBits c false 320 640 s st0) := by
          have := iterStripBits_add c false 320 640 s 1 st0; simpa [iterStripBits] using this
        rw [hiter]
        apply stepStripBits_sound hc false (by decide) (by decide) (by decide) (ih (by omega))
        intro h' d' hb'
        obtain ⟨u, hu, _, h2'⟩ := strip_B_reach hc false (mkB 4) (mkH 4)
          (fun x => -240 ≤ x ∧ x ≤ 240)
          (fun h1 d1 hb1 => by
            unfold mkB at hb1; simp only [Bool.and_eq_true, decide_eq_true_eq] at hb1
            have := pascalSig_supp _ _ hb1.2
            exact ⟨hb1.1.1, by omega, by omega⟩) s h' d' hb'
        rw [abs_le] at h2'; rcases hc with rfl | rfl <;> omega
    exact hstep sh0 hm_sh0 16 le_rfl
  -- Unpack `shCutOk` from `barrier2_verified` / `barrier3_verified`
  have hbar : checkBarrier c = true := by rcases hc with rfl | rfl; exact barrier2_verified; exact barrier3_verified
  unfold checkBarrier at hbar; simp only [Bool.and_eq_true] at hbar
  have hcut := hbar.2
  clear hbar
  have hd_mem : d ∈ ([6, 7, 8] : List ℕ) := by interval_cases d <;> decide
  have h1 := List.all_eq_true.mp hcut d hd_mem
  clear hcut
  set bound256 : ℕ := if c == 2 then 256 else 256 - d
  have hh0_a := abs_le.mp hh0_bnd
  set i0 : ℕ := (h0 + (bound256 : ℤ)).toNat
  have hi0_lt : i0 < 2 * bound256 + 1 := by
    unfold i0 bound256; rcases hc with rfl | rfl <;> simp only [beq_self_eq_true, show (3 == 2) = false by decide, ↓reduceIte, Bool.false_eq_true] at hh0_a ⊢ <;> omega
  have h2 := List.all_eq_true.mp h1 i0 (List.mem_range.mpr hi0_lt)
  clear h1
  set ix0 : ℕ := 320 - bound256 + i0
  have hix0_eq : (ix0 : ℤ) - ((320 : ℕ) : ℤ) = h0 := by
    unfold ix0 i0 bound256; rcases hc with rfl | rfl <;> simp only [beq_self_eq_true, show (3 == 2) = false by decide, ↓reduceIte, Bool.false_eq_true] at hh0_a ⊢ <;> omega
  have hpar_ok : ¬ ((c == 3) = true ∧ ((d + ix0) % 2 != 0) = true) := by
    rintro ⟨hc3, hmod⟩
    rcases hc with rfl | rfl
    · exact Bool.noConfusion hc3
    · have hp3 := hh0_par rfl
      simp only [bne_iff_ne, ne_eq] at hmod
      omega
  rw [if_neg hpar_ok] at h2
  set ed : Bool × ℕ × ℕ := (decide (0 ≤ dh), dh.natAbs, dd)
  have hed_mem : ed ∈ (if (c == 2) = true then
      [(true, 1, 2), (false, 1, 2), (true, 2, 1), (false, 2, 1)]
      else [(true, 3, 1), (true, 1, 3), (false, 1, 3), (false, 3, 1)]) := by
    unfold ed
    rcases hstep with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
                      ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> decide
  have h3 := List.all_eq_true.mp h2 ed hed_mem
  clear h2
  have hgt8 : ¬ (d + dd ≤ 8) := by omega
  simp only [ed, hgt8, ↓reduceIte, Bool.or_eq_true] at h3
  set ix1 : ℕ := if decide (0 ≤ dh) then ix0 + dh.natAbs else ix0 - dh.natAbs
  have hix0_bnd : 64 ≤ ix0 ∧ ix0 ≤ 576 := by
    rcases hc with rfl | rfl <;> simp only [↓reduceIte, show ¬(3 = 2) by decide] at hh0_a <;> omega
  have hix1_le : ix1 ≤ 640 := by unfold ix1; split_ifs <;> omega
  have hix1_eq : (ix1 : ℤ) - ((320 : ℕ) : ℤ) = h0 + dh := by
    unfold ix1
    by_cases hdh0 : 0 ≤ dh
    · simp only [hdh0, decide_true, ↓reduceIte]; omega
    · simp only [hdh0, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
  have hm0' := (hm_sh16.2 ix0 d (by omega) (by omega)).2
  have hm1' := (hm_sh16.2 ix1 (d + dd) hix1_le hdh_bnd.2.2).2
  rw [hix0_eq] at hm0'
  rw [hix1_eq] at hm1'
  have hpitch : 640 + 8 = 648 := rfl
  rw [hpitch] at hm0' hm1'
  dsimp only [sh0, shellSeeds] at hm0' hm1'
  rw [hm0', hm1'] at h3
  exact h3

/-! ## Small times, with one origin seed -/

lemma smallOrigin_matches {c : ℕ} (hc : c = 2 ∨ c = 3) :
    ∀ s ≤ 128, StripBitMatches false 160 320
      (stripEvolve c false stripOrigin stripOrigin s).1
      (stripEvolve c false stripOrigin stripOrigin s).2
      (iterStripBits c false 160 320 s (1 <<< 160, 1 <<< 160)) := by
  intro s hs
  induction s with
  | zero =>
    constructor
    · intro i hi
      have hne : i ≠ 160 := by
        rintro rfl
        have hm : (stripBitMask false 160 320).testBit 160 = true := by
          have := stripBitMask_testBit (wall := false) (hOff := 160) (hMax := 320) (d := 0) (ix := 160)
            (by decide) (by decide) (by decide)
          simpa [stripAllowed] using this
        rw [hm] at hi; exact Bool.noConfusion hi
      have h0 : (1 <<< 160).testBit i = false := by
        rw [Nat.testBit_shiftLeft, testBit_one_eq_decide]
        by_cases hle : 160 ≤ i
        · have : i - 160 ≠ 0 := by omega
          simp [hle, this]
        · simp [hle]
      exact ⟨h0, h0⟩
    · intro ix d hix hd
      have heq : (1 <<< 160).testBit (d * 328 + ix) = stripOrigin ((ix : ℤ) - 160, d) := by
        rw [Nat.testBit_shiftLeft, testBit_one_eq_decide]; unfold stripOrigin
        by_cases h0 : d = 0 ∧ ix = 160
        · rcases h0 with ⟨rfl, rfl⟩; decide
        · have hne1 : d * 328 + ix ≠ 160 := by omega
          have hne2 : ((ix : ℤ) - 160, d) ≠ (0, 0) := by
            intro h; rcases Prod.mk.inj h with ⟨hx, hy⟩; exact h0 ⟨hy, by omega⟩
          by_cases hle : 160 ≤ d * 328 + ix
          · have : d * 328 + ix - 160 ≠ 0 := by omega
            simp [hle, this, hne2]
          · simp [hle, hne2]
      exact ⟨heq, heq⟩
  | succ s ih =>
    have hiter : iterStripBits c false 160 320 (s + 1) (1 <<< 160, 1 <<< 160) =
        stepStripBits c false 160 320 (iterStripBits c false 160 320 s (1 <<< 160, 1 <<< 160)) := by
      have := iterStripBits_add c false 160 320 s 1 (1 <<< 160, 1 <<< 160)
      simpa [iterStripBits] using this
    rw [hiter]
    apply stepStripBits_sound hc false (by decide) (by decide) (by decide) (ih (by omega))
    intro h d hb
    have hd : d ≤ 14 := by
      cases s with
      | zero =>
        change stripOrigin (h,d) = true at hb
        unfold stripOrigin at hb
        rw [decide_eq_true_eq] at hb
        exact le_trans (le_of_eq (Prod.mk.inj hb).2) (by decide)
      | succ s =>
        simp only [stripEvolve, stripStepB, Bool.and_eq_true, decide_eq_true_eq] at hb
        exact hb.1.1.1
    obtain ⟨u, hu, h2, _⟩ := strip_B_reach hc false stripOrigin stripOrigin
      (fun x => x = 0) (fun h' d' hb' => by
        unfold stripOrigin at hb'; rw [decide_eq_true_eq] at hb'
        rcases Prod.mk.inj hb' with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩) s h d hb
    subst hu; simp only [sub_zero] at h2; rw [abs_le] at h2
    omega

def smallCut (c T : ℕ) : Bool :=
  let sh16 := iterStripBits c false 160 320 T (1 <<< 160, 1 <<< 160)
  let edgeDeltas : List (Bool × ℕ × ℕ) :=
    if c == 2 then
      [(true, 1, 2), (false, 1, 2), (true, 2, 1), (false, 2, 1)]
    else
      [(true, 3, 1), (true, 1, 3), (false, 1, 3), (false, 3, 1)]
  let shCutOk := ([6, 7, 8] : List ℕ).all fun d =>
    let bound : ℕ := if c == 2 then T else T - d
    (List.range (2 * bound + 1)).all fun i =>
      let ix := 160 - bound + i
      if c == 3 && (d + ix) % 2 != 0 then true else
      edgeDeltas.all fun ed =>
        let (posH, adh, dd) := ed
        let d' := d + dd
        if d' ≤ 8 then true else
        let ix' := if posH then ix + adh else ix - adh
        sh16.2.testBit (d * 328 + ix) || sh16.2.testBit (d' * 328 + ix')
  shCutOk

set_option maxHeartbeats 4000000 in
lemma smallCut2_verified : ([8,16,32,64,128] : List ℕ).all (smallCut 2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
lemma smallCut3_verified : ([8,16,32,64,128] : List ℕ).all (smallCut 3) = true := by
  decide +kernel

lemma strip_cut_small {c : ℕ} (hc : c = 2 ∨ c = 3) {k : ℕ} (hk : 3 ≤ k) (hlt : k < 8)
    {d : ℕ} (hd1 : 6 ≤ d) (hd2 : d ≤ 8)
    {h : ℤ} (hbound : |h| ≤ if c = 2 then ((2 ^ k : ℕ) : ℤ) else ((2 ^ k : ℕ) : ℤ) - (d : ℤ))
    (hpar : c = 3 → (h + (d : ℤ)) % 2 = 0)
    {dh : ℤ} {dd : ℕ} (h8 : 8 < d + dd)
    (hstep : (c = 2 ∧ ((dh = 1 ∧ dd = 2) ∨ (dh = -1 ∧ dd = 2) ∨ (dh = 2 ∧ dd = 1) ∨ (dh = -2 ∧ dd = 1))) ∨
             (c = 3 ∧ ((dh = 3 ∧ dd = 1) ∨ (dh = 1 ∧ dd = 3) ∨ (dh = -1 ∧ dd = 3) ∨ (dh = -3 ∧ dd = 1)))) :
    (stripEvolve c false stripOrigin stripOrigin (2 ^ k)).2 (h, d) = true ∨
    (stripEvolve c false stripOrigin stripOrigin (2 ^ k)).2 (h + dh, d + dd) = true := by
  set T : ℕ := 2 ^ k
  have hT_list : T ∈ ([8,16,32,64,128] : List ℕ) := by
    unfold T; interval_cases k <;> decide
  have hT : 8 ≤ T ∧ T ≤ 128 := by
    unfold T; interval_cases k <;> decide
  have hcut : smallCut c T = true := by
    rcases hc with rfl | rfl
    · exact List.all_eq_true.mp smallCut2_verified T hT_list
    · exact List.all_eq_true.mp smallCut3_verified T hT_list
  have hm_sh16 := smallOrigin_matches hc T hT.2
  unfold smallCut at hcut
  simp only [Bool.and_eq_true] at hcut
  change |h| ≤ if c = 2 then (T:ℤ) else (T:ℤ) - (d:ℤ) at hbound
  have hdh_bnd : -3 ≤ dh ∧ dh ≤ 3 ∧ d + dd ≤ 14 := by
    rcases hstep with ⟨_, h1 | h2 | h3 | h4⟩ | ⟨_, h1 | h2 | h3 | h4⟩ <;> omega
  have hd_mem : d ∈ ([6, 7, 8] : List ℕ) := by interval_cases d <;> decide
  have h1 := List.all_eq_true.mp hcut d hd_mem
  clear hcut
  set radius : ℕ := if c == 2 then T else T - d
  have hh_a := abs_le.mp hbound
  set i0 : ℕ := (h + (radius : ℤ)).toNat
  have hi0_lt : i0 < 2 * radius + 1 := by
    unfold i0 radius; rcases hc with rfl | rfl <;> simp only [beq_self_eq_true, show (3 == 2) = false by decide, ↓reduceIte, Bool.false_eq_true] at hh_a ⊢ <;> omega
  have h2 := List.all_eq_true.mp h1 i0 (List.mem_range.mpr hi0_lt)
  clear h1
  set ix0 : ℕ := 160 - radius + i0
  have hix0_eq : (ix0 : ℤ) - ((160 : ℕ) : ℤ) = h := by
    unfold ix0 i0 radius; rcases hc with rfl | rfl <;> simp only [beq_self_eq_true, show (3 == 2) = false by decide, ↓reduceIte, Bool.false_eq_true] at hh_a ⊢ <;> omega
  have hpar_ok : ¬ ((c == 3) = true ∧ ((d + ix0) % 2 != 0) = true) := by
    rintro ⟨hc3, hmod⟩
    rcases hc with rfl | rfl
    · exact Bool.noConfusion hc3
    · have hp3 := hpar rfl
      simp only [bne_iff_ne, ne_eq] at hmod
      omega
  rw [if_neg hpar_ok] at h2
  set ed : Bool × ℕ × ℕ := (decide (0 ≤ dh), dh.natAbs, dd)
  have hed_mem : ed ∈ (if (c == 2) = true then
      [(true, 1, 2), (false, 1, 2), (true, 2, 1), (false, 2, 1)]
      else [(true, 3, 1), (true, 1, 3), (false, 1, 3), (false, 3, 1)]) := by
    unfold ed
    rcases hstep with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
                      ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> decide
  have h3 := List.all_eq_true.mp h2 ed hed_mem
  clear h2
  have hgt8 : ¬ (d + dd ≤ 8) := by omega
  simp only [ed, hgt8, ↓reduceIte, Bool.or_eq_true] at h3
  set ix1 : ℕ := if decide (0 ≤ dh) then ix0 + dh.natAbs else ix0 - dh.natAbs
  have hix0_bnd : 32 ≤ ix0 ∧ ix0 ≤ 288 := by
    rcases hc with rfl | rfl <;> simp only [↓reduceIte, show ¬(3 = 2) by decide] at hh_a <;> omega
  have hix1_le : ix1 ≤ 320 := by unfold ix1; split_ifs <;> omega
  have hix1_eq : (ix1 : ℤ) - ((160 : ℕ) : ℤ) = h + dh := by
    unfold ix1
    by_cases hdh : 0 ≤ dh
    · simp only [hdh, decide_true, ↓reduceIte]; omega
    · simp only [hdh, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
  have hm0' := (hm_sh16.2 ix0 d (by omega) (by omega)).2
  have hm1' := (hm_sh16.2 ix1 (d + dd) hix1_le hdh_bnd.2.2).2
  rw [hix0_eq] at hm0'
  rw [hix1_eq] at hm1'
  have hpitch : 320 + 8 = 328 := rfl
  rw [hpitch] at hm0' hm1'
  rw [hm0', hm1'] at h3
  exact h3

lemma strip_cut_edge {c : ℕ} (hc : c = 2 ∨ c = 3) {k : ℕ} (hk : 3 ≤ k)
    {d : ℕ} (hd1 : 6 ≤ d) (hd2 : d ≤ 8)
    {h : ℤ} (hbound : |h| ≤ if c = 2 then ((2 ^ k : ℕ) : ℤ) else ((2 ^ k : ℕ) : ℤ) - (d : ℤ))
    (hpar : c = 3 → (h + (d : ℤ)) % 2 = 0)
    {dh : ℤ} {dd : ℕ} (h8 : 8 < d + dd)
    (hstep : (c = 2 ∧ ((dh = 1 ∧ dd = 2) ∨ (dh = -1 ∧ dd = 2) ∨ (dh = 2 ∧ dd = 1) ∨ (dh = -2 ∧ dd = 1))) ∨
             (c = 3 ∧ ((dh = 3 ∧ dd = 1) ∨ (dh = 1 ∧ dd = 3) ∨ (dh = -1 ∧ dd = 3) ∨ (dh = -3 ∧ dd = 1)))) :
    (stripEvolve c false stripOrigin stripOrigin (2 ^ k)).2 (h, d) = true ∨
    (stripEvolve c false stripOrigin stripOrigin (2 ^ k)).2 (h + dh, d + dd) = true := by
  by_cases hk8 : 8 ≤ k
  · exact strip_cut_large hc hk8 hd1 hd2 hbound hpar h8 hstep
  · exact strip_cut_small hc hk (by omega) hd1 hd2 hbound hpar h8 hstep

/-- Fact 2: On any knight edge crossing `depth T ≤ 8` to `depth T > 8`, at least one endpoint is in `(baseBH T).2`! -/
lemma exterior_cut_edge {k : ℕ} (hk : 3 ≤ k) (p : Cell) (hp : depth (2 ^ k) p ≤ 8)
    (d : Cell) (hd : d ∈ knightList) (hq : 8 < depth (2 ^ k) (p + d)) :
    (baseBH (2 ^ k)).2 p = true ∨ (baseBH (2 ^ k)).2 (p + d) = true := by
  set T : ℕ := 2 ^ k
  have hT8 : 8 ≤ T := by unfold T; exact le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hk)
  have hd_bnd := knight_delta hd
  have hdx := abs_le.mp hd_bnd.1
  have hdy := abs_le.mp hd_bnd.2.1
  have hdep_ge : 6 ≤ depth T p := by have := (depth_step hd (T := T) (p := p)).1; omega
  -- Helper for axial face `0 ≤ x`, `2*T - x = depth T p`, `|y| ≤ T`:
  have haxial_cut : ∀ (x y dx dy : ℤ), (dx, dy) ∈ knightList →
      0 ≤ x → 6 ≤ 2 * (T : ℤ) - x → 2 * (T : ℤ) - x ≤ 8 → |y| ≤ (T : ℤ) →
      8 < 2 * (T : ℤ) - (x + dx) →
      (baseBH T).2 (x, y) = true ∨ (baseBH T).2 (x + dx, y + dy) = true := by
    intro x y dx dy hkm hx hd6 hd8 hy hgt8
    set dep : ℕ := (2 * (T : ℤ) - x).toNat
    have hdepz : (dep : ℤ) = 2 * (T : ℤ) - x := by unfold dep; omega
    set dd : ℕ := (-dx).toNat
    have hddz : (dd : ℤ) = -dx := by
      have := abs_le.mp (knight_delta hkm).1; unfold dd; omega
    have hstep : (2 = 2 ∧ ((dy = 1 ∧ dd = 2) ∨ (dy = -1 ∧ dd = 2) ∨ (dy = 2 ∧ dd = 1) ∨ (dy = -2 ∧ dd = 1))) ∨
        (2 = 3 ∧ ((dy = 3 ∧ dd = 1) ∨ (dy = 1 ∧ dd = 3) ∨ (dy = -1 ∧ dd = 3) ∨ (dy = -3 ∧ dd = 1))) := by
      left; refine ⟨rfl, ?_⟩
      simp only [knightList, List.mem_cons, List.not_mem_nil, or_false] at hkm
      rcases hkm with h | h | h | h | h | h | h | h <;>
        (rcases Prod.mk.inj h with ⟨rfl, rfl⟩; try (exfalso; omega))
      · right; right; left; exact ⟨rfl, by unfold dd; decide⟩
      · left; exact ⟨rfl, by unfold dd; decide⟩
      · right; left; exact ⟨rfl, by unfold dd; decide⟩
      · right; right; right; exact ⟨rfl, by unfold dd; decide⟩
    have hcut := strip_cut_edge (Or.inl rfl) hk (d := dep) (by omega) (by omega) (h := y)
      (by simp only [↓reduceIte]; exact hy) (fun h => by omega) (dh := dy) (dd := dd) (by omega) hstep
    rw [(strip_base_bridge (Or.inl rfl) T (y, dep)).2,
        (strip_base_bridge (Or.inl rfl) T (y + dy, dep + dd)).2] at hcut
    unfold baseStripH at hcut
    have hdd14 : dep + dd ≤ 14 := by have := abs_le.mp (knight_delta hkm).1; omega
    simp only [↓reduceIte, show dep ≤ 14 by omega, hdd14, decide_true, Bool.true_and] at hcut
    have e1 : 2 * (T : ℤ) - (dep : ℤ) = x := by omega
    have e2 : 2 * (T : ℤ) - ((dep + dd : ℕ) : ℤ) = x + dx := by push_cast; omega
    rw [e1, e2] at hcut
    exact hcut
  -- Helper for diagonal face `x ≤ 0, 0 ≤ y`, `3*T + x - y ∈ [6..8]`, `|x + y| ≤ T - dep`:
  have hdiag_cut : ∀ (x y dx dy : ℤ), (dx, dy) ∈ knightList →
      x ≤ 0 → 0 ≤ y → 6 ≤ 3 * (T : ℤ) + x - y → 3 * (T : ℤ) + x - y ≤ 8 →
      |x + y| ≤ (T : ℤ) - (3 * (T : ℤ) + x - y) →
      8 < 3 * (T : ℤ) + (x + dx) - (y + dy) →
      (baseBH T).2 (x, y) = true ∨ (baseBH T).2 (x + dx, y + dy) = true := by
    intro x y dx dy hkm hx hy hd6 hd8 hhb hgt8
    set dep : ℕ := (3 * (T : ℤ) + x - y).toNat
    have hdepz : (dep : ℤ) = 3 * (T : ℤ) + x - y := by unfold dep; omega
    set dd : ℕ := (dx - dy).toNat
    have hddz : (dd : ℤ) = dx - dy := by unfold dd; omega
    have hTeven : (T : ℤ) % 2 = 0 := by
      have : 2 ∣ T := by unfold T; exact dvd_pow_self 2 (by omega)
      rcases this with ⟨q, hq⟩; push_cast [hq]; omega
    have hstep : (3 = 2 ∧ ((dx + dy = 1 ∧ dd = 2) ∨ (dx + dy = -1 ∧ dd = 2) ∨ (dx + dy = 2 ∧ dd = 1) ∨ (dx + dy = -2 ∧ dd = 1))) ∨
        (3 = 3 ∧ ((dx + dy = 3 ∧ dd = 1) ∨ (dx + dy = 1 ∧ dd = 3) ∨ (dx + dy = -1 ∧ dd = 3) ∨ (dx + dy = -3 ∧ dd = 1))) := by
      right; refine ⟨rfl, ?_⟩
      simp only [knightList, List.mem_cons, List.not_mem_nil, or_false] at hkm
      rcases hkm with h | h | h | h | h | h | h | h <;>
        (rcases Prod.mk.inj h with ⟨rfl, rfl⟩; try (exfalso; omega))
      · left; exact ⟨by ring, by unfold dd; decide⟩
      · right; right; right; exact ⟨by ring, by unfold dd; decide⟩
      · right; right; left; exact ⟨by ring, by unfold dd; decide⟩
      · right; left; exact ⟨by ring, by unfold dd; decide⟩
    have hcut := strip_cut_edge (Or.inr rfl) hk (d := dep) (by omega) (by omega) (h := x + y)
      (by simp only [show ¬(3 = 2) by decide, ↓reduceIte]; unfold T at hhb hdepz; omega) (fun _ => by omega) (dh := dx + dy) (dd := dd) (by omega) hstep
    rw [(strip_base_bridge (Or.inr rfl) T (x + y, dep)).2,
        (strip_base_bridge (Or.inr rfl) T (x + y + (dx + dy), dep + dd)).2] at hcut
    unfold baseStripH at hcut
    have hdd14 : dep + dd ≤ 14 := by have := (knight_delta hkm).2.2; have := abs_le.mp (knight_delta hkm).1; have := abs_le.mp (knight_delta hkm).2.1; omega
    have hp1 : (x + y + (dep : ℤ) - 3 * (T : ℤ)) % 2 = 0 := by omega
    have hp2 : (x + y + (dx + dy) + ((dep + dd : ℕ) : ℤ) - 3 * (T : ℤ)) % 2 = 0 := by push_cast; omega
    simp only [show ¬(3 = 2) by decide, ↓reduceIte, show dep ≤ 14 by omega, hdd14, hp1, hp2, decide_true, Bool.true_and] at hcut
    have e1 : ((x + y + (dep : ℤ) - 3 * (T : ℤ)) / 2, (x + y - (dep : ℤ) + 3 * (T : ℤ)) / 2) = (x, y) := by
      apply Prod.ext <;> omega
    have e2 : ((x + y + (dx + dy) + ((dep + dd : ℕ) : ℤ) - 3 * (T : ℤ)) / 2,
               (x + y + (dx + dy) - ((dep + dd : ℕ) : ℤ) + 3 * (T : ℤ)) / 2) = (x + dx, y + dy) := by
      apply Prod.ext <;> (push_cast; omega)
    rw [e1, e2] at hcut
    exact hcut
  -- Dispatch on which face attains `depth T p`!
  rcases p with ⟨x, y⟩
  rcases d with ⟨dx, dy⟩
  have hq1 : 8 < 2 * (T : ℤ) - |x + dx| := by unfold depth at hq; simp only [Prod.fst_add] at hq; omega
  have hq2 : 8 < 2 * (T : ℤ) - |y + dy| := by unfold depth at hq; simp only [Prod.snd_add] at hq; omega
  have hq3 : 8 < 3 * (T : ℤ) - |x + dx| - |y + dy| := by unfold depth at hq; simp only [Prod.fst_add, Prod.snd_add] at hq; omega
  have hmem_nx : (-dx, dy) ∈ knightList := by
    simp only [knightList, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with h | h | h | h | h | h | h | h <;> (rcases Prod.mk.inj h with ⟨rfl, rfl⟩; decide)
  have hmem_ny : (dx, -dy) ∈ knightList := by
    simp only [knightList, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with h | h | h | h | h | h | h | h <;> (rcases Prod.mk.inj h with ⟨rfl, rfl⟩; decide)
  have hmem_nxy : (-dx, -dy) ∈ knightList := by
    simp only [knightList, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with h | h | h | h | h | h | h | h <;> (rcases Prod.mk.inj h with ⟨rfl, rfl⟩; decide)
  have hmem_sw : (dy, dx) ∈ knightList := by
    simp only [knightList, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with h | h | h | h | h | h | h | h <;> (rcases Prod.mk.inj h with ⟨rfl, rfl⟩; decide)
  have hmem_swnx : (-dy, dx) ∈ knightList := by
    simp only [knightList, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with h | h | h | h | h | h | h | h <;> (rcases Prod.mk.inj h with ⟨rfl, rfl⟩; decide)
  by_cases c1 : 2 * (T : ℤ) - |x| ≤ 2 * (T : ℤ) - |y| ∧ 2 * (T : ℤ) - |x| ≤ 3 * (T : ℤ) - |x| - |y|
  · have hdx_dep : depth T (x, y) = 2 * (T : ℤ) - |x| := by unfold depth; simp only [min_def]; split_ifs <;> omega
    have hyT : |y| ≤ (T : ℤ) := by omega
    by_cases hxp : 0 ≤ x
    · have habs : |x| = x := abs_of_nonneg hxp
      have habs2 : |x + dx| = x + dx := abs_of_nonneg (by omega)
      exact haxial_cut x y dx dy hd hxp (by omega) (by omega) hyT (by omega)
    · have habs : |x| = -x := abs_of_neg (by omega)
      have habs2 : |x + dx| = -(x + dx) := abs_of_neg (by omega)
      have hres := haxial_cut (-x) y (-dx) dy hmem_nx (by omega) (by omega) (by omega) hyT (by omega)
      have h1 : (-x + -dx, y + dy) = (-(x + dx), y + dy) := by apply Prod.ext <;> ring
      rw [h1, (baseBH_nx T x y).2, (baseBH_nx T (x + dx) (y + dy)).2] at hres
      exact hres
  · by_cases c2 : 2 * (T : ℤ) - |y| ≤ 2 * (T : ℤ) - |x| ∧ 2 * (T : ℤ) - |y| ≤ 3 * (T : ℤ) - |x| - |y|
    · have hdy_dep : depth T (x, y) = 2 * (T : ℤ) - |y| := by unfold depth; simp only [min_def]; split_ifs <;> omega
      have hxT : |x| ≤ (T : ℤ) := by omega
      by_cases hyp : 0 ≤ y
      · have habs : |y| = y := abs_of_nonneg hyp
        have habs2 : |y + dy| = y + dy := abs_of_nonneg (by omega)
        have hres := haxial_cut y x dy dx hmem_sw hyp (by omega) (by omega) hxT (by omega)
        rw [(baseBH_sw T x y).2, (baseBH_sw T (x + dx) (y + dy)).2] at hres
        exact hres
      · have habs : |y| = -y := abs_of_neg (by omega)
        have habs2 : |y + dy| = -(y + dy) := abs_of_neg (by omega)
        have hres := haxial_cut (-y) x (-dy) dx hmem_swnx (by omega) (by omega) (by omega) hxT (by omega)
        have h1 : (-y + -dy, x + dx) = (-(y + dy), x + dx) := by apply Prod.ext <;> ring
        rw [h1, (baseBH_nx T y x).2, (baseBH_nx T (y + dy) (x + dx)).2,
            (baseBH_sw T x y).2, (baseBH_sw T (x + dx) (y + dy)).2] at hres
        exact hres
    · -- Diagonal face attains minimum!
      have hd_dep : depth T (x, y) = 3 * (T : ℤ) - |x| - |y| := by unfold depth; simp only [min_def]; split_ifs <;> omega
      have hxT : (T : ℤ) ≤ |x| := by omega
      have hyT : (T : ℤ) ≤ |y| := by omega
      by_cases hxp : x ≤ 0 <;> by_cases hyp : 0 ≤ y
      · have hx1 : |x| = -x := abs_of_nonpos hxp
        have hy1 : |y| = y := abs_of_nonneg hyp
        have hx2 : |x + dx| = -(x + dx) := abs_of_nonpos (by omega)
        have hy2 : |y + dy| = y + dy := abs_of_nonneg (by omega)
        exact hdiag_cut x y dx dy hd hxp hyp (by omega) (by omega) (by rw [abs_le]; omega) (by omega)
      · have hx1 : |x| = -x := abs_of_nonpos hxp
        have hy1 : |y| = -y := abs_of_neg (by omega)
        have hx2 : |x + dx| = -(x + dx) := abs_of_nonpos (by omega)
        have hy2 : |y + dy| = -(y + dy) := abs_of_neg (by omega)
        have hres := hdiag_cut x (-y) dx (-dy) hmem_ny hxp (by omega) (by omega) (by omega)
          (by rw [abs_le]; omega) (by omega)
        have h1 : (x + dx, -y + -dy) = (x + dx, -(y + dy)) := by apply Prod.ext <;> ring
        rw [h1, (baseBH_ny T x y).2, (baseBH_ny T (x + dx) (y + dy)).2] at hres
        exact hres
      · have hx1 : |x| = x := abs_of_pos (by omega)
        have hy1 : |y| = y := abs_of_nonneg hyp
        have hx2 : |x + dx| = x + dx := abs_of_pos (by omega)
        have hy2 : |y + dy| = y + dy := abs_of_nonneg (by omega)
        have hres := hdiag_cut (-x) y (-dx) dy hmem_nx (by omega) hyp (by omega) (by omega)
          (by rw [abs_le]; omega) (by omega)
        have h1 : (-x + -dx, y + dy) = (-(x + dx), y + dy) := by apply Prod.ext <;> ring
        rw [h1, (baseBH_nx T x y).2, (baseBH_nx T (x + dx) (y + dy)).2] at hres
        exact hres
      · have hx1 : |x| = x := abs_of_pos (by omega)
        have hy1 : |y| = -y := abs_of_neg (by omega)
        have hx2 : |x + dx| = x + dx := abs_of_pos (by omega)
        have hy2 : |y + dy| = -(y + dy) := abs_of_neg (by omega)
        have hres := hdiag_cut (-x) (-y) (-dx) (-dy) hmem_nxy (by omega) (by omega) (by omega) (by omega)
          (by rw [abs_le]; omega) (by omega)
        have h1 : (-x + -dx, -y + -dy) = (-(x + dx), -(y + dy)) := by apply Prod.ext <;> ring
        rw [h1, (baseBH_ny T (-x) y).2, (baseBH_nx T x y).2,
            (baseBH_ny T (-(x + dx)) (y + dy)).2, (baseBH_nx T (x + dx) (y + dy)).2] at hres
        exact hres

/-- Actual evolution equals virtual 8-tip evolution on the exterior `depth T p ≤ 8` for all `s`! -/
lemma actual_eq_virt_exterior {k : ℕ} (hk : 7 ≤ k) :
    ∀ s p, depth (2 ^ k) p ≤ 8 →
      (baseBH (2 ^ k + s)).1 p = (virtBH (2 ^ k) s).1 p ∧
      (baseBH (2 ^ k + s)).2 p = (virtBH (2 ^ k) s).2 p := by
  set T : ℕ := 2 ^ k
  intro s
  induction s with
  | zero =>
    intro p hdep
    dsimp only [virtBH, evolve]
    rw [Nat.add_zero]
    exact ⟨exterior_births_eq_tips hk p (by unfold T at hdep; omega), rfl⟩
  | succ s ih =>
    intro p hdep
    have hshift : baseBH (T + (s + 1)) =
        (stepB (baseBH (T + s)).1 (baseBH (T + s)).2,
         stepH (baseBH (T + s)).1 (baseBH (T + s)).2) := by
      rw [← Nat.add_assoc]; rfl
    rw [hshift]
    dsimp only [virtBH, evolve]
    by_cases hs0 : s = 0
    · subst hs0
      simp only [Nat.add_zero, evolve]
      have hnbr : ∀ d ∈ knightList, (baseBH T).1 (p + d) = tipB T (p + d) := fun d hd =>
        exterior_births_eq_tips hk (p + d) (by have := (depth_step hd (T := T) (p := p)).1; unfold T at hdep this; omega)
      have hcnt : hitCount (baseBH T).1 p = hitCount (tipB T) p := by
        unfold hitCount; congr 1; exact List.filter_congr hnbr
      have hany : knightList.any (fun d => (baseBH T).1 (p + d)) =
          knightList.any (fun d => tipB T (p + d)) := list_any_eq_of_mem hnbr
      exact ⟨by unfold stepB; rw [hcnt], by unfold stepH; rw [hany]⟩
    · have hs1 : 1 ≤ s := by omega
      by_cases hH0 : (baseBH T).2 p = true
      · have hb_H : (baseBH (T + s)).2 p = true := evolve_H_mono _ _ (by omega) p hH0
        have hv_H : (virtBH T s).2 p = true := by
          unfold virtBH; exact evolve_H_mono (tipB T) (baseBH T).2 (Nat.zero_le s) p hH0
        unfold virtBH at hv_H
        constructor
        · unfold stepB; simp [hb_H, hv_H]
        · unfold stepH; simp [hb_H, hv_H]
      · have hH0f : (baseBH T).2 p = false := by cases hv : (baseBH T).2 p <;> simp_all
        have hnbr : ∀ d ∈ knightList, (baseBH (T + s)).1 (p + d) = (virtBH T s).1 (p + d) := by
          intro d hd
          by_cases hq8 : depth T (p + d) ≤ 8
          · exact (ih (p + d) hq8).1
          · have hcut := exterior_cut_edge (k:=k) (by omega) p (by unfold T at hdep; exact hdep) d hd (by unfold T at hq8; omega)
            rcases hcut with hpT | hqT
            · rw [hH0f] at hpT; exact Bool.noConfusion hpT
            · have hb0 : (baseBH (T + s)).1 (p + d) = false :=
                evolve_B_false_of_H originB originB (t := T) (u := T + s) (by omega) (p + d) hqT
              have hv0 : (virtBH T s).1 (p + d) = false := by
                unfold virtBH
                exact evolve_B_false_of_H (tipB T) (baseBH T).2 (t := 0) (u := s) (by omega) (p + d) hqT
              exact hb0.trans hv0.symm
        have hcnt : hitCount (baseBH (T + s)).1 p = hitCount (virtBH T s).1 p := by
          unfold hitCount; congr 1; exact List.filter_congr hnbr
        have hany : knightList.any (fun d => (baseBH (T + s)).1 (p + d)) =
            knightList.any (fun d => (virtBH T s).1 (p + d)) := list_any_eq_of_mem hnbr
        have hHp := (ih p hdep).2
        unfold virtBH at hcnt hany hHp
        exact ⟨by unfold stepB; rw [hcnt, hHp], by unfold stepH; rw [hany, hHp]⟩

open BentBox BentPart3

/-- Spatial separation of the seven other sources, for one observation point.
We do not impose the global time condition 3*s < T from #414198. -/
def NoOther (T s : ℕ) (p : Cell) : Prop :=
  ∀ m ∈ knightList, m ≠ (2,1) →
    ¬inD s (p + (2*(T:ℤ),(T:ℤ)) - ((T:ℤ)*m.1,(T:ℤ)*m.2))

lemma quiet_copy (T : ℕ) :
    ∀ s p, NoOther T s p →
      (virtBH T s).1 (p + (2 * (T : ℤ), (T : ℤ))) = (copyBH T s).1 p ∧
      (virtBH T s).2 (p + (2 * (T : ℤ), (T : ℤ))) = (copyBH T s).2 p := by
  intro s
  induction s with
  | zero =>
    intro p h
    refine ⟨?_,rfl⟩
    change tipB T (p + (2*(T:ℤ),(T:ℤ))) = originB p
    by_cases hp : p = (0,0)
    · subst hp
      have hz : ((0:ℤ),(0:ℤ)) + (2*(T:ℤ),(T:ℤ)) = (2*(T:ℤ),(T:ℤ)) := by simp
      rw [hz]
      unfold originB tipB
      rw [decide_eq_true rfl,List.any_eq_true]
      exact ⟨(2,1),by decide,decide_eq_true (by apply Prod.ext <;> dsimp only <;> ring)⟩
    · rw [show originB p = false from decide_eq_false hp,Bool.eq_false_iff]
      intro hm
      unfold tipB at hm
      obtain ⟨m,hm,eq⟩ := List.any_eq_true.mp hm
      rw [decide_eq_true_eq] at eq
      by_cases h0 : m = (2,1)
      · apply hp
        subst h0
        have ex := congrArg Prod.fst eq
        have ey := congrArg Prod.snd eq
        simp only [Prod.fst_add,Prod.snd_add,mul_one] at ex ey
        exact Prod.ext (by omega) (by omega)
      · apply h m hm h0
        rw [eq,sub_self]
        simp [inD]
  | succ s ih =>
    intro p h
    have hHp : (virtBH T s).2 (p + (2 * (T : ℤ), (T : ℤ))) = (copyBH T s).2 p := by
      refine (ih p ?_).2
      intro m hm hne hD
      apply h m hm hne
      unfold inD at hD ⊢
      omega
    have hnbr : ∀ d ∈ knightList,
        (virtBH T s).1 (p + (2 * (T : ℤ), (T : ℤ)) + d) = (copyBH T s).1 (p + d) := by
      intro d hd
      have he : p + (2 * (T : ℤ), (T : ℤ)) + d = (p + d) + (2 * (T : ℤ), (T : ℤ)) := by abel
      rw [he]
      refine (ih (p+d) ?_).1
      intro m hm hne hD
      apply h m hm hne
      have hstep := inD_step hD (knightList_neg hd)
      have eq : p+d+(2*(T:ℤ),(T:ℤ))-((T:ℤ)*m.1,(T:ℤ)*m.2)+(-d) =
          p+(2*(T:ℤ),(T:ℤ))-((T:ℤ)*m.1,(T:ℤ)*m.2) := by abel
      rwa [eq] at hstep
    have hcnt : hitCount (virtBH T s).1 (p + (2 * (T : ℤ), (T : ℤ))) = hitCount (copyBH T s).1 p := by
      unfold hitCount; congr 1; exact List.filter_congr hnbr
    have hany : knightList.any (fun d => (virtBH T s).1 (p + (2 * (T : ℤ), (T : ℤ)) + d)) =
        knightList.any (fun d => (copyBH T s).1 (p + d)) := list_any_eq_of_mem hnbr
    constructor
    · change (!((virtBH T s).2 (p + (2 * (T : ℤ), (T : ℤ)))) && decide (hitCount (virtBH T s).1 (p + (2 * (T : ℤ), (T : ℤ))) = 1)) =
        (!((copyBH T s).2 p) && decide (hitCount (copyBH T s).1 p = 1))
      rw [hcnt, hHp]
    · change ((virtBH T s).2 (p + (2 * (T : ℤ), (T : ℤ))) || knightList.any (fun d => (virtBH T s).1 (p + (2 * (T : ℤ), (T : ℤ)) + d))) =
        ((copyBH T s).2 p || knightList.any (fun d => (copyBH T s).1 (p + d)))
      rw [hany, hHp]

/-- The straight half-plane needs no turned cap and no third-of-time bound. -/
lemma plane_copy {k : ℕ} (hk : 7 ≤ k) :
    ∀ s, 16 ≤ s → ∀ p : Cell, 0 ≤ 2 * p.1 + p.2 →
      (baseBH s).1 p = (copyBH (2 ^ k) s).1 p ∧
      (isBadHole p = false → (baseBH s).2 p = (copyBH (2 ^ k) s).2 p) := by
  let T : ℕ := 2^k
  intro s hs
  obtain ⟨r,rfl⟩ : ∃ r, s = 16+r := ⟨s-16,by omega⟩
  clear hs
  induction r with
  | zero => exact initial_agree_16 hk
  | succ r ih =>
    intro p hp
    have hs16 : 16 ≤ 16 + r := by omega
    rw [← Nat.add_assoc]
    by_cases hbad : isBadHole p = true
    · exact ⟨badHole_B_eq hk p hbad _ (by omega),fun hnb => by rw [hbad] at hnb; exact Bool.noConfusion hnb⟩
    · have hnb : isBadHole p = false := by cases hv : isBadHole p <;> simp_all
      have hHp_eq : (baseBH (16+r)).2 p = (copyBH T (16+r)).2 p := (ih p hp).2 hnb
      -- If `p` is already marked at `16 + r` in both, we are done immediately!
      by_cases hHtrue : (baseBH (16 + r)).2 p = true
      · have hHcopy : (copyBH T (16 + r)).2 p = true := hHp_eq ▸ hHtrue
        refine ⟨?_, fun _ => ?_⟩
        · change (!((baseBH (16 + r)).2 p) && decide (hitCount (baseBH (16 + r)).1 p = 1)) =
            (!((copyBH T (16 + r)).2 p) && decide (hitCount (copyBH T (16 + r)).1 p = 1))
          rw [hHtrue, hHcopy]; rfl
        · change ((baseBH (16 + r)).2 p || knightList.any (fun d => (baseBH (16 + r)).1 (p + d))) =
            ((copyBH T (16 + r)).2 p || knightList.any (fun d => (copyBH T (16 + r)).1 (p + d)))
          rw [hHtrue, hHcopy]; rfl
      · have hHbase_f : (baseBH (16 + r)).2 p = false := by cases hv : (baseBH (16 + r)).2 p <;> simp_all
        -- Otherwise show every neighbor `p + d` has identical `B` at `16 + r`!
        have hnbr : ∀ d ∈ knightList, (baseBH (16 + r)).1 (p + d) = (copyBH T (16 + r)).1 (p + d) := by
          intro d hd
          set q := p + d
          by_cases hq : 0 ≤ 2 * q.1 + q.2
          · exact (ih q hq).1
          · rcases straight_edge_ok hk (16+r) hs16 p hp hnb d hd (lt_of_not_ge hq) with ⟨hbt,_⟩ | hbeq
            · rw [hHbase_f] at hbt; exact Bool.noConfusion hbt
            · exact hbeq
        have hcnt : hitCount (baseBH (16 + r)).1 p = hitCount (copyBH T (16 + r)).1 p := by
          unfold hitCount; congr 1; exact List.filter_congr hnbr
        have hany : knightList.any (fun d => (baseBH (16 + r)).1 (p + d)) =
            knightList.any (fun d => (copyBH T (16 + r)).1 (p + d)) := list_any_eq_of_mem hnbr
        refine ⟨?_, fun _ => ?_⟩
        · change (!((baseBH (16 + r)).2 p) && decide (hitCount (baseBH (16 + r)).1 p = 1)) =
            (!((copyBH T (16 + r)).2 p) && decide (hitCount (copyBH T (16 + r)).1 p = 1))
          rw [hcnt, hHp_eq]
        · change ((baseBH (16 + r)).2 p || knightList.any (fun d => (baseBH (16 + r)).1 (p + d))) =
            ((copyBH T (16 + r)).2 p || knightList.any (fun d => (copyBH T (16 + r)).1 (p + d)))
          rw [hany, hHp_eq]

/-- We compare the virtual board with the single-source board.
The first bound excludes the lower tip. All tips to the left are
excluded by the second bound. -/
lemma one_source {m t : ℕ} {p : Cell}
    (hy : 2*(t:ℤ) < p.2+2*(m:ℤ)) (hx : 2*(t:ℤ) < p.1+(m:ℤ)) :
    NoOther m t p := by
  intro w hw hne h
  have h1 := (abs_le.mp h.1).2
  have h2 := (abs_le.mp h.2.1).2
  simp only [knightList,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact hne rfl
  all_goals
    simp only [Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,mul_neg,mul_one] at h1 h2
    omega

lemma regular_of_le {p : Cell} (h : p.2 ≤ 2*p.1+5) : isBadHole p = false := by
  unfold isBadHole
  apply decide_eq_false
  rintro (rfl|rfl|rfl) <;> dsimp only at h <;> omega

/-- The mark used on either boundary has appeared by the local
time max(16,u+6), where u is the first coordinate on the inner side. -/
lemma wedge_seal {k n : ℕ} (hk : 7 ≤ k) (hn : 16 ≤ n)
    {p d : Cell} (ht : p.1.natAbs+6 ≤ n) (hd : d ∈ knightList)
    (hl : -2*p.1 ≤ p.2) (hu : p.2 ≤ 2*p.1)
    (hout : ¬(-2*(p+d).1 ≤ (p+d).2 ∧ (p+d).2 ≤ 2*(p+d).1)) :
    (copyBH (2^k) n).2 p = true ∨ (copyBH (2^k) n).2 (p+d) = true := by
  have hx : 0 ≤ p.1 := by omega
  by_cases lo : 2*(p+d).1+(p+d).2 < 0
  · exact (boundary_seal hk hn p ht hx (by omega) (regular_of_le (by omega)) d hd lo).imp
      And.right And.right
  have hm : (d.1,-d.2) ∈ knightList := by
    simp only [knightList,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have he : (p.1,-p.2)+(d.1,-d.2) = ((p+d).1,-(p+d).2) := by
    apply Prod.ext <;> simp [add_comm]
  have hcross : 2*((p.1,-p.2)+(d.1,-d.2)).1+((p.1,-p.2)+(d.1,-d.2)).2 < 0 := by
    rw [he]
    dsimp only
    omega
  have hsum : (p+d).2 ≤ 2*(p+d).1+5 := by
    simp only [knightList,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [Prod.fst_add,Prod.snd_add] <;> omega
  have hs := boundary_seal hk hn (p.1,-p.2) ht hx (by dsimp only; omega)
    (regular_of_le (by dsimp only; omega)) _ hm hcross
  rw [he] at hs
  rcases hs with h | h
  · have equiv := (plane_copy hk n hn p (by omega)).2 (regular_of_le (by omega))
    exact Or.inl (equiv.symm.trans ((baseBH_ny _ _ _).2.symm.trans h.1))
  · have equiv := (plane_copy hk n hn (p+d) (by omega)).2 (regular_of_le hsum)
    exact Or.inr (equiv.symm.trans ((baseBH_ny _ _ _).2.symm.trans h.1))

end BentExterior

/-! Matching a bounded pair of backward light cones at arbitrary
dyadic times to the same cones at the fixed time 256. -/
namespace KProject
open BentCore BentCorner BentStrip BentStripBits BentBox BentPart3 BentExterior

def Tame (m : ℕ) : Prop := ∃ k : ℕ, 7 ≤ k ∧ m = 2^k

lemma Tame.large {m : ℕ} (hm : Tame m) : 128 ≤ m := by
  obtain ⟨k,hk,rfl⟩ := hm
  have : 2 ^ 7 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  exact this

lemma Tame.mult {m : ℕ} (hm : Tame m) : 128 ∣ m := by
  obtain ⟨k,hk,rfl⟩ := hm
  obtain ⟨j,rfl⟩ : ∃ j, k = j + 7 := ⟨k-7, by omega⟩
  rw [pow_add]
  exact dvd_mul_left (2 ^ 7) (2 ^ j)

lemma tame128 : Tame 128 := ⟨7,le_rfl,rfl⟩



lemma swapObs (t : ℕ) (x y : ℤ) : obs t (y,x) = obs t (x,y) :=
  Prod.ext (baseBH_sw t x y).1 (baseBH_sw t x y).2

lemma negYObs (t : ℕ) (x y : ℤ) : obs t (x,-y) = obs t (x,y) :=
  Prod.ext (baseBH_ny t x y).1 (baseBH_ny t x y).2

lemma obs_next {t s : ℕ} {p q : Cell} (hh : obs t p = obs s q)
    (hb : ∀ d ∈ knightList, obs t (p + d) = obs s (q + d)) :
    obs (t+1) p = obs (s+1) q := by
  have hn : ∀ d ∈ knightList, (baseBH t).1 (p+d) = (baseBH s).1 (q+d) :=
    fun d hd => congrArg Prod.fst (hb d hd)
  have hH : (baseBH t).2 p = (baseBH s).2 q := congrArg Prod.snd hh
  have hc : hitCount (baseBH t).1 p = hitCount (baseBH s).1 q := by
    unfold hitCount; congr 1; exact List.filter_congr hn
  have ha : knightList.any (fun d => (baseBH t).1 (p+d)) =
      knightList.any (fun d => (baseBH s).1 (q+d)) := list_any_eq_of_mem hn
  change (stepB (baseBH t).1 (baseBH t).2 p,stepH (baseBH t).1 (baseBH t).2 p) =
    (stepB (baseBH s).1 (baseBH s).2 q,stepH (baseBH s).1 (baseBH s).2 q)
  unfold stepB stepH
  rw [hH,hc,ha]

def offsetPt (t : ℕ) (a b : ℤ) : Cell := (2*(t:ℤ)-a,(t:ℤ)+a-b)

lemma offset_out (t : ℕ) {a b : ℤ} (h : a < 0 ∨ b < 0) :
    obs t (offsetPt t a b) = (false,false) := by
  have ho : ¬inD t (offsetPt t a b) := by
    simp only [inD,offsetPt,abs_eq_max_neg]; omega
  unfold obs
  exact Prod.ext (Bool.eq_false_iff.mpr fun hb => ho (baseB_inD t _ hb))
    (Bool.eq_false_iff.mpr fun hh => ho (baseH_inD t _ hh))

lemma offset_read (t : ℕ) {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha' : a ≤ 112) (hb' : b ≤ 168) :
    obs t (offsetPt t a b) =
      let bits := iterCorner spec56.mask spec56.own spec56.moves t (1,1)
      let i := a.toNat * spec56.pitch + b.toNat
      (bits.1.testBit i, bits.2.testBit i) := by
  have h := (spec56_matches t).2 a.toNat b.toNat
    (show a.toNat ≤ 112 by omega) (show b.toNat ≤ 168 by omega)
  have hc : spec56.cellAt t a.toNat b.toNat = offsetPt t a b := by
    unfold CornerSpec.cellAt spec56 offsetPt
    apply Prod.ext <;> dsimp only <;> omega
  rw [hc] at h
  exact Prod.ext h.1.symm h.2.symm

lemma offset_reduce {m : ℕ} (hm : Tame m) {r : ℕ} (hr : r ≤ 71)
    {a b : ℤ} (ha : a ≤ 112) (hb : b ≤ 168) :
    obs (m-r) (offsetPt (m-r) a b) = obs (128-r) (offsetPt (128-r) a b) := by
  by_cases h : a < 0 ∨ b < 0
  · rw [offset_out _ h,offset_out _ h]
  have ha' : 0 ≤ a := by omega
  have hb' : 0 ≤ b := by omega
  have hm' := hm.large
  have hper := iterCorner_periodic (mask:=spec56.mask) (own:=spec56.own)
    (moves:=spec56.moves) (st:=(1,1)) (r:=57) (per:=128) (by decide) reset56_cycle
    (m-r) (by omega)
  have hrem : 57 + (m - r - 57) % 128 = 128 - r := by
    obtain ⟨q,hq⟩ := hm.mult
    have hsub : m-r-57 = (q-1)*128 + (71-r) := by omega
    rw [hsub,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt (by omega)]
    omega
  rw [hrem] at hper
  rw [offset_read _ ha' hb' ha hb,offset_read _ ha' hb' ha hb]
  simp only [hper]

def Solo (m t : ℕ) (p : Cell) : Prop :=
  2*(t:ℤ) < p.1 + (m:ℤ) ∧
    (2*(t:ℤ) < p.2 + 2*(m:ℤ) ∨ 3*(t:ℤ) < p.1 + p.2 + 2*(m:ℤ))

lemma Solo.quiet {m t : ℕ} {p : Cell} (hs : Solo m t p) : NoOther m t p := by
  intro w hw hne h
  have h1 := (abs_le.mp h.1).2
  have h2 := (abs_le.mp h.2.1).2
  have h3 := h.2.2
  simp only [abs_eq_max_neg] at h3
  unfold Solo at hs
  simp only [knightList,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact hne rfl
  all_goals
    simp only [Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,mul_neg,mul_one] at h1 h2 h3
    omega

lemma observe_copy {m : ℕ} (hm : Tame m) {s : ℕ} (hs : 16 ≤ s)
    (p q : Cell) (he : q = p + (2*(m:ℤ),(m:ℤ))) (hd : depth m q ≤ 8)
    (hsol : Solo m s p) (hhalf : 0 ≤ 2*p.1+p.2) (hreg : isBadHole p = false) :
    obs (m+s) q = obs s p := by
  obtain ⟨k,hk,rfl⟩ := hm
  subst q
  have hv := actual_eq_virt_exterior hk s _ hd
  have hc := quiet_copy (2^k) s p hsol.quiet
  have hb := plane_copy hk s hs p hhalf
  exact Prod.ext (hv.1.trans (hc.1.trans hb.1.symm))
    (hv.2.trans (hc.2.trans (hb.2 hreg).symm))

def topPt (m : ℕ) (x y : ℤ) : Cell := (3*(m:ℤ)-x,3*(m:ℤ)-y)
def botPt (m : ℕ) (x y : ℤ) : Cell := (4*(m:ℤ)-x,y)

lemma top_start {m : ℕ} (hm : Tame m) {x y : ℤ}
    (hxy : x ≤ y) (hy : y ≤ 203) (hs : x+y ≤ 271) :
    obs (m+(m-68)) (topPt m x y) =
      obs (m-68) (offsetPt (m-68) (y-136) (x+y-204)) := by
  have h := hm.large
  have hx : x ≤ 135 := by omega
  have hp : (offsetPt (m-68) (y-136) (x+y-204)) = (2*(m:ℤ)-y,(m:ℤ)-x) := by
    unfold offsetPt; apply Prod.ext <;> dsimp only <;> omega
  rw [hp,swapObs (m-68)]
  refine observe_copy hm (by omega) _ _ ?_ ?_ ?_ ?_ ?_
  · unfold topPt; apply Prod.ext <;> dsimp only [Prod.fst_add,Prod.snd_add] <;> omega
  · simp only [depth,topPt,abs_eq_max_neg]; omega
  · simp only [Solo]; omega
  · dsimp only; omega
  · unfold isBadHole
    apply decide_eq_false
    simp only [Prod.mk.injEq]
    omega

lemma bot_start {m : ℕ} (hm : Tame m) {x y : ℤ}
    (hx : x ≤ 136) (hy : 0 ≤ y) (hy' : y ≤ 128) :
    obs (m+(m-48)) (botPt m x y) =
      obs (m-48) (offsetPt (m-48) (x-96) (x+y-144)) := by
  have h := hm.large
  have hp : (offsetPt (m-48) (x-96) (x+y-144)) = (2*(m:ℤ)-x,(m:ℤ)-y) := by
    unfold offsetPt; apply Prod.ext <;> dsimp only <;> omega
  rw [hp,←negYObs (m-48)]
  refine observe_copy hm (by omega) _ _ ?_ ?_ ?_ ?_ ?_
  · unfold botPt; apply Prod.ext <;> dsimp only [Prod.fst_add,Prod.snd_add] <;> omega
  · simp only [depth,botPt,abs_eq_max_neg]; omega
  · simp only [Solo]; omega
  · dsimp only; omega
  · apply regular_of_le; dsimp only; omega

lemma top_align {m : ℕ} (hm : Tame m) (x y : ℤ) (hx : x ≤ 203) (hy : y ≤ 203)
    (hs : x+y ≤ 271) :
    obs (m+(m-68)) (topPt m x y) = obs (128+(128-68)) (topPt 128 x y) := by
  rcases le_total x y with h|h
  · rw [top_start hm h hy hs,top_start tame128 h hy hs]
    apply offset_reduce hm <;> omega
  · have hs' : y+x ≤ 271 := by omega
    have flip (t n : ℕ) : obs t (topPt n x y) = obs t (topPt n y x) :=
      swapObs _ _ _
    rw [flip,flip (128+(128-68)) 128,top_start hm h hx hs',top_start tame128 h hx hs']
    apply offset_reduce hm <;> omega

lemma bot_align {m : ℕ} (hm : Tame m) (x y : ℤ) (hx : x ≤ 136) (hy : |y| ≤ 128) :
    obs (m+(m-48)) (botPt m x y) = obs (128+(128-48)) (botPt 128 x y) := by
  have flip (t n : ℕ) : obs t (botPt n x y) = obs t (botPt n x |y|) := by
    rcases le_total 0 y with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h]; exact (negYObs _ _ _).symm
  rw [flip,flip (128+(128-48)) 128,bot_start hm hx (abs_nonneg _) hy,
    bot_start tame128 hx (abs_nonneg _) hy]
  apply offset_reduce hm <;> omega

lemma top_walk {m : ℕ} (hm : Tame m) (i : ℕ) (x y : ℤ)
    (hx : x+2*(i:ℤ) ≤ 203) (hy : y+2*(i:ℤ) ≤ 203) (hs : x+y+3*(i:ℤ) ≤ 271) :
    obs (m+(m-68)+i) (topPt m x y) = obs (128+(128-68)+i) (topPt 128 x y) := by
  induction i generalizing x y with
  | zero => exact top_align hm x y (by omega) (by omega) (by omega)
  | succ i ih =>
    rw [←Nat.add_assoc,←Nat.add_assoc (128+(128-68))]
    apply obs_next (ih x y (by omega) (by omega) (by omega))
    intro d hd
    obtain ⟨hd1,hd2,hd3⟩ := knight_delta hd
    have trans (t : ℕ) : topPt t x y+d = topPt t (x-d.1) (y-d.2) := by
      unfold topPt; apply Prod.ext <;> dsimp only [Prod.fst_add,Prod.snd_add] <;> omega
    rw [trans,trans 128]
    simp only [abs_eq_max_neg] at hd1 hd2 hd3 hy ⊢
    apply ih <;> (try simp only [abs_eq_max_neg]) <;> omega

lemma bot_walk {m : ℕ} (hm : Tame m) (i : ℕ) (x y : ℤ)
    (hx : x+2*(i:ℤ) ≤ 136) (hy : |y|+2*(i:ℤ) ≤ 128) :
    obs (m+(m-48)+i) (botPt m x y) = obs (128+(128-48)+i) (botPt 128 x y) := by
  induction i generalizing x y with
  | zero => exact bot_align hm x y (by omega) (by omega)
  | succ i ih =>
    rw [←Nat.add_assoc,←Nat.add_assoc (128+(128-48))]
    apply obs_next (ih x y (by omega) (by omega))
    intro d hd
    obtain ⟨hd1,hd2,hd3⟩ := knight_delta hd
    have trans (t : ℕ) : botPt t x y+d = botPt t (x-d.1) (y+d.2) := by
      unfold botPt; apply Prod.ext <;> dsimp only [Prod.fst_add,Prod.snd_add] <;> omega
    rw [trans,trans 128]
    simp only [abs_eq_max_neg] at hd1 hd2 hd3 hy ⊢
    apply ih <;> (try simp only [abs_eq_max_neg]) <;> omega

lemma top_equal {m : ℕ} (hm : Tame m) {x y : ℤ} (hx : x ≤ 67) (hy : y ≤ 67)
    (hs : x+y ≤ 67) : obs (2*m) (topPt m x y) = obs 256 (topPt 128 x y) := by
  have h := hm.large
  rw [show 2*m=m+(m-68)+68 by omega]
  exact top_walk hm 68 x y (by omega) (by omega) (by omega)

lemma bot_equal {m : ℕ} (hm : Tame m) {x y : ℤ} (hx : x ≤ 40) (hy : |y| ≤ 32) :
    obs (2*m) (botPt m x y) = obs 256 (botPt 128 x y) := by
  have h := hm.large
  rw [show 2*m=m+(m-48)+48 by omega]
  exact bot_walk hm 48 x y (by omega) (by omega)

end KProject

/-!
The lower end of the axis wedge.  At local time j = -16 the two
oppositely travelling tips are separate.  We use both signed images
of the 21 by 27 HP window to seed a 24-step, small fixed board.
The board, comparison cones and endpoint check below are local to
this proof. The HP and box formalizations are used with attribution
to the A322049-c2 contributors, see #421790.
-/

namespace AxisBase
open BentCore BentCorner BentBox BentPart3 KProject

def raw (c : Bool) : ℕ × ℕ :=
  packHPFromBoxNat true (iterBox 48 (if c then copyBox0 else baseBox0))

def flag (bits : ℕ) (p : Cell) : Bool :=
  let a := |p.2|-32
  let d := |p.2|-p.1-48
  if 0 ≤ a ∧ a ≤ 20 ∧ 0 ≤ d ∧ d ≤ 26 then
    bits.testBit (a.toNat * 34 + d.toNat)
  else false

def spot (a d : ℕ) : Cell := ((a:ℤ)-d-16,(a:ℤ)+32)

def image (p : Cell) : Cell := (p.1,-p.2)

def spots : List Cell :=
  (List.range 21).flatMap fun a => (List.range 27).flatMap fun d =>
    [spot a d,image (spot a d)]

lemma flag_support {bits : ℕ} {p : Cell} (h : flag bits p = true) :
    inD 26 p ∧ p ∈ spots := by
  rcases p with ⟨x,y⟩
  simp only [flag] at h
  split at h
  · rename_i valid
    have : inD 26 (x,y) := by
      simp only [inD,abs_eq_max_neg]
      simp only [abs_eq_max_neg] at valid
      omega
    refine ⟨this,?_⟩
    simp only [spots,List.mem_flatMap,List.mem_range]
    refine ⟨(|y|-32).toNat,by omega,(|y|-x-48).toNat,by omega,?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false,spot,image,Prod.mk.injEq,abs_eq_max_neg]
    simp only [abs_eq_max_neg] at valid
    omega
  · simp at h

def put (bits : ℕ) : List Cell → ℕ
  | [] => 0
  | p::ps => if flag bits p then (1 <<< boxIdx p) ||| put bits ps else put bits ps

lemma put_bits (bits : ℕ) (ps : List Cell) (i : ℕ) :
    (put bits ps).testBit i = true ↔ ∃ q ∈ ps, flag bits q = true ∧ boxIdx q = i := by
  induction ps with
  | nil => simp [put]
  | cons p ps ih =>
    have fresh : (1 <<< boxIdx p : ℕ).testBit i = decide (boxIdx p = i) := by
      rw [Nat.testBit_shiftLeft, testBit_one_eq_decide]
      generalize boxIdx p = j
      by_cases h : j = i
      · subst h; simp
      · by_cases hle : j ≤ i
        · have hne : i-j ≠ 0 := by omega
          simp [h,hle,hne]
        · simp [h,hle]
    by_cases hp : flag bits p = true
    · simp [put,hp,Nat.testBit_or,fresh,ih]
    · simp [put,hp,ih]

def start (c : Bool) : ℕ × ℕ :=
  (put (raw c).1 spots, put (raw c).2 spots)

def orbit (c : Bool) : ℕ → (Cell → Bool) × (Cell → Bool) :=
  evolve (flag (raw c).1) (flag (raw c).2)

lemma put_mask (bits i : ℕ) (h : boxMask.testBit i = false) :
    (put bits spots).testBit i = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨q,_,hq,rfl⟩ := (put_bits _ _ _).mp hit
  have p := (flag_support hq).1
  have x := abs_le.mp p.1
  have y := abs_le.mp p.2.1
  have he := boxMask_testBit_of_bounds (x:=q.1) (y:=q.2) (by omega) (by omega) (by omega) (by omega)
  change boxMask.testBit (boxIdx q) = true at he
  rw [he] at h
  contradiction

lemma put_read (bits : ℕ) (p : Cell) (h : -116 ≤ p.1 ∧ p.1 ≤ 116 ∧ -116 ≤ p.2 ∧ p.2 ≤ 116) :
    (put bits spots).testBit (boxIdx p) = flag bits p := by
  apply Bool.eq_iff_iff.mpr
  rw [put_bits]
  constructor
  · rintro ⟨q,_,hq,he⟩
    have g := (flag_support hq).1
    have x := abs_le.mp g.1
    have y := abs_le.mp g.2.1
    have eq : q = p := by
      unfold boxIdx boxOff boxPitch at he
      apply Prod.ext <;> omega
    exact eq ▸ hq
  · intro hp
    exact ⟨p,(flag_support hp).2,hp,rfl⟩

lemma start_sound (c : Bool) :
    BoxMatches (flag (raw c).1) (flag (raw c).2) (start c) := by
  refine ⟨fun i h => ⟨put_mask _ _ h,put_mask _ _ h⟩,?_,?_⟩
  · intro x y hx1 hx2 hy1 hy2
    exact put_read _ _ ⟨hx1,hx2,hy1,hy2⟩
  · intro p hp
    have hx := abs_le.mp hp.1
    have hy := abs_le.mp hp.2.1
    exact put_read _ p (by omega)

lemma orbit_range (c : Bool) : ∀ n p, (orbit c n).1 p = true → inD (26+n) p := by
  intro n
  induction n with
  | zero => exact fun _ hp => (flag_support hp).1
  | succ n ih =>
    intro p hp
    change stepB (orbit c n).1 (orbit c n).2 p = true at hp
    have eq : hitCount (orbit c n).1 p = 1 := by
      simp only [stepB, Bool.and_eq_true, decide_eq_true_eq] at hp
      exact hp.2
    have h : 0 < hitCount (orbit c n).1 p := by rw [eq]; decide
    unfold hitCount at h
    obtain ⟨d,hd⟩ := List.exists_mem_of_length_pos h
    rw [List.mem_filter] at hd
    have g := inD_step (ih (p+d) hd.2) (knightList_neg hd.1)
    simpa only [add_neg_cancel_right,Nat.add_assoc] using g

lemma orbit_bits (c : Bool) (n : ℕ) (hn : n ≤ 24) :
    BoxMatches (orbit c n).1 (orbit c n).2 (iterBox n (start c)) := by
  induction n with
  | zero => exact start_sound c
  | succ n ih =>
    rw [iterBox_add]
    exact stepBox_sound (t:=26+n) (by omega) (orbit_range c n) (ih (by omega))

end AxisBase

namespace AxisBase
open BentCore BentCorner BentBox BentPart3 KProject

def view (c : Bool) (n : ℕ) (p : Cell) : Bool × Bool :=
  let z := (traceBox 24 (start c)).getD n (0,0)
  (z.1.testBit (boxIdx p),z.2.testBit (boxIdx p))

def block (n : ℕ) (p : Cell) : Bool :=
  (view false n p).2 && (view true n p).2

def equalCut (i j : ℕ) : Bool :=
  let p : Cell := ((i:ℤ)-5,(j:ℤ))
  if 0 ≤ 2*p.1+p.2 ∧ 2*p.1+p.2 ≤ 4 then
    ((List.range (i+2)).all fun t => view false (16+t) p == view true (16+t) p) &&
    (knightList.all fun d =>
      let q := p+d
      if 2*q.1+|q.2| < 0 then block (17+i) p || block (17+i) q else true)
  else true

def allCuts : Bool :=
  (List.range 8).all fun i => (List.range 15).all (equalCut i)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2200000 in
lemma check_cuts : allCuts = true := by decide +kernel

def frame (c : Bool) (n : ℕ) (p : Cell) :=
  ((orbit c n).1 p,(orbit c n).2 p)

lemma view_eq {n : ℕ} (hn : n ≤ 24) {p : Cell} (hp : inD 56 p) (c : Bool) :
    view c n p = frame c n p := by
  have g := orbit_bits c n hn
  have x := abs_le.mp hp.1
  have y := abs_le.mp hp.2.1
  unfold view
  rw [traceBox_getD _ _ _ hn]
  exact Prod.ext (g.2.1 _ _ (by omega) (by omega) (by omega) (by omega)) (g.2.2 _ hp)

lemma cuts_at {x y : ℤ} (hx : -5 ≤ x) (hy : 0 ≤ y) (hlo : 0 ≤ 2*x+y) (hhi : 2*x+y ≤ 4) :
    (∀ t : ℕ, (t:ℤ) ≤ x+6 → view false (16+t) (x,y) = view true (16+t) (x,y)) ∧
    (∀ d ∈ knightList, 2*(x+d.1)+|y+d.2| < 0 →
      block (17+(x+5).toNat) (x,y) = true ∨ block (17+(x+5).toNat) ((x,y)+d) = true) := by
  have c := List.all_eq_true.mp
    (List.all_eq_true.mp check_cuts (x+5).toNat (List.mem_range.mpr (by omega)))
    y.toNat (List.mem_range.mpr (by omega))
  unfold equalCut at c
  have a : ((x+5).toNat:ℤ)-5=x := by omega
  have b : (y.toNat:ℤ)=y := by omega
  simp only [a,b,hlo,hhi,and_self,ite_true,Bool.and_eq_true] at c
  constructor
  · intro t ht
    exact beq_iff_eq.mp (List.all_eq_true.mp c.1 t (List.mem_range.mpr (by omega)))
  · intro d hd h
    have k := List.all_eq_true.mp c.2 d hd
    simpa only [Prod.fst_add,Prod.snd_add,h,ite_true,Bool.or_eq_true] using k

end AxisBase

namespace AxisBase
open BentCore BentCorner BentBox BentPart3 BentExterior KProject

lemma basic {L : ℕ} (h : Tame (2*L)) : 64 ≤ L ∧ 32 ∣ L ∧ Tame (4*L) := by
  have g := h.large
  have d := h.mult
  obtain ⟨j,hj⟩ := d
  refine ⟨by omega,⟨2*j,by omega⟩,?_⟩
  obtain ⟨k,hk,eq⟩ := h
  exact ⟨k+1,by omega,by rw [pow_succ]; omega⟩

def cap (n : ℕ) (p : Cell) : Prop :=
  let j := (n:ℤ)-16
  2*j-15 ≤ p.1 ∧ p.1+2*j ≤ 20 ∧ |p.2|+2*j ≤ 20 ∧ 3*j+|p.2|-p.1 ≤ 26

lemma cap.prev {n : ℕ} {p : Cell} (h : cap (n+1) p) : cap n p := by
  unfold cap at *
  dsimp only at *
  omega

lemma cap.step {n : ℕ} {p d : Cell} (h : cap (n+1) p) (hd : d ∈ knightList) : cap n (p+d) := by
  obtain ⟨e,f,g⟩ := knight_delta hd
  unfold cap at *
  simp only [Prod.fst_add,Prod.snd_add,abs_eq_max_neg] at *
  exact ⟨by omega,by omega,by omega,by omega⟩

lemma reg_pos {p : Cell} (h : 0 < p.1) : isBadHole p = false := by
  rcases p with ⟨x,y⟩
  simp only [isBadHole,decide_eq_false_iff_not,Prod.mk.injEq]
  dsimp only at h
  omega

def source (T : ℕ) (c : Bool) := if c then copyBH T else baseBH

def eye (T : ℕ) (c : Bool) (r : ℕ) (q : Cell) :=
  ((source T c r).1 q,(source T c r).2 q)

lemma hp_start {T : ℕ} (h : Tame T) (c : Bool) {r : ℕ} (hr : 48 ≤ r) (hd : 32 ∣ r-48) :
    specHPPos.Matches r (source T c r).1 (source T c r).2 (raw c) := by
  obtain ⟨k,hk,rfl⟩ := h
  have a : specHPPos.Matches r (source (2^k) c r).1 (source (2^k) c r).2
      (iterCorner specHPPos.mask specHPPos.own specHPPos.moves (r-48) (raw c)) :=
    hp_matches_ge48 true hk c r hr
  have hcyc : iterCorner specHPPos.mask specHPPos.own specHPPos.moves (0+32) (raw c) =
      iterCorner specHPPos.mask specHPPos.own specHPPos.moves 0 (raw c) := hp_cycle_eq true c
  have ht := iterCorner_periodic (r:=0) (per:=32) (by decide) hcyc (r-48) (by omega)
  rw [Nat.sub_zero,Nat.mod_eq_zero_of_dvd hd] at ht
  rw [ht] at a
  exact a

def launch (L : ℕ) (p : Cell) : Cell := ((L:ℤ)+p.1,|p.2|-2*(L:ℤ))

lemma hp_read {L : ℕ} (h : Tame (2*L)) (c : Bool) {p : Cell} (hc : cap 0 p) :
    eye (2*L) c (L-16) (launch L p) = frame c 0 p := by
  obtain ⟨g,d,_⟩ := basic h
  unfold cap at hc
  dsimp only at hc
  have d' : 32 ∣ L-16-48 := by
    obtain ⟨j,hj⟩ := d
    exact ⟨j-2,by omega⟩
  have hb := hp_start h c (r:=L-16) (by omega) d'
  let a := |p.2|-32
  let b := |p.2|-p.1-48
  have he : frame c 0 p = (flag (raw c).1 p,flag (raw c).2 p) := rfl
  rw [he]
  by_cases hn : a < 0 ∨ b < 0
  · have he0 : ¬ inD (L-16) (launch L p) := by
      simp only [a,b] at hn
      simp only [launch,inD,abs_eq_max_neg]
      simp only [abs_eq_max_neg] at hn
      omega
    have old : (copyBH (2*L) 0).2 (launch L p) = false := by
      apply Bool.eq_false_iff.mpr
      intro w
      change (baseBH (2*L)).2 (launch L p+(2*((2*L:ℕ):ℤ),((2*L:ℕ):ℤ))) = true at w
      have w1 := (abs_le.mp (baseH_inD _ _ w).1).2
      simp only [launch,Prod.fst_add] at w1
      omega
    have hh : ¬ (0 ≤ a ∧ a ≤ 20 ∧ 0 ≤ b ∧ b ≤ 26) := by omega
    unfold a b at hh
    simp only [flag,hh,ite_false]
    cases c
    · exact Prod.ext (Bool.eq_false_iff.mpr fun w => he0 (baseB_inD _ _ w))
        (Bool.eq_false_iff.mpr fun w => he0 (baseH_inD _ _ w))
    · exact Prod.ext (Bool.eq_false_iff.mpr fun w => he0 (copyB_inD _ _ _ w))
        (Bool.eq_false_iff.mpr fun w => he0 (copyH_inD_of_not_old old w))
  have hv : 0 ≤ a ∧ a ≤ 20 ∧ 0 ≤ b ∧ b ≤ 26 := by unfold a b at *; omega
  have g0 := hb.2 a.toNat b.toNat (show a.toNat ≤ 20 by omega) (show b.toNat ≤ 26 by omega)
  have eq : specHPPos.cellAt (L-16) a.toNat b.toNat = launch L p := by
    unfold specHPPos CornerSpec.cellAt specHP launch
    unfold a b at *
    apply Prod.ext <;> dsimp only <;> omega
  rw [eq] at g0
  unfold a b at hv
  simp only [flag,hv]
  exact Prod.ext g0.1.symm g0.2.symm

end AxisBase

namespace AxisBase
open BentCore BentCorner BentBox BentPart3 BentExterior KProject

def t0 (L : ℕ) (c : Bool) := if c then 2*L else 6*L

def base (L : ℕ) (c : Bool) : ℤ := if c then 4*(L:ℤ) else 12*(L:ℤ)

def lane (L : ℕ) (c : Bool) (r : ℕ) (a y : ℤ) :=
  obs (t0 L c + r) (base L c + a,y)

def Safe (L r : ℕ) (a y : ℤ) : Prop :=
  2*(r:ℤ) < 2*(L:ℤ)+a ∧ 3*(r:ℤ) < 2*(L:ℤ)+a+y

lemma lane_ny (L : ℕ) (c : Bool) (r : ℕ) (a y : ℤ) :
    lane L c r a (-y) = lane L c r a y := negYObs _ _ _

lemma lane_abs (L : ℕ) (c : Bool) (r : ℕ) (a y : ℤ) :
    lane L c r a y = lane L c r a |y| := by
  rcases le_total y 0 with h|h
  · rw [abs_of_nonpos h,lane_ny]
  · rw [abs_of_nonneg h]

lemma from_tip {T : ℕ} (h : Tame T) (s : ℕ) (p q : Cell)
    (he : q = p + (2*(T:ℤ),(T:ℤ))) (hd : depth T q ≤ 8) (hsol : Solo T s p) :
    obs (T+s) q = eye T true s p := by
  obtain ⟨k,hk,rfl⟩ := h
  subst q
  have hv := actual_eq_virt_exterior hk s _ hd
  have hc := quiet_copy (2^k) s p hsol.quiet
  exact Prod.ext (hv.1.trans hc.1) (hv.2.trans hc.2)

lemma plane {T r : ℕ} (h : Tame T) (hr : 16 ≤ r) {a b : ℤ}
    (hs : 0 ≤ 2*a+b) (hg : isBadHole (a,b) = false) :
    eye T true r (a,b) = obs r (a,b) := by
  obtain ⟨k,hk,rfl⟩ := h
  have hq := plane_copy hk r hr (a,b) hs
  exact Prod.ext hq.1.symm (hq.2 hg).symm

lemma right_copy {L r : ℕ} (h : Tame (2*L)) {a y : ℤ}
    (ha : -8 ≤ a) (hy : 0 ≤ y)
    (hs : Safe L r a y) :
    lane L false r a y = lane L true r a (4*(L:ℤ)-y) := by
  obtain ⟨g,_,h4⟩ := basic h
  unfold Safe at hs
  change obs (6*L+r) (12*(L:ℤ)+a,y) = obs (2*L+r) (4*(L:ℤ)+a,4*(L:ℤ)-y)
  rw [show 6*L+r=4*L+(2*L+r) by omega,←negYObs (2*L+r)]
  apply observe_copy h4 (by omega)
  · apply Prod.ext <;> dsimp only [Prod.fst_add,Prod.snd_add] <;> omega
  · unfold depth
    dsimp only
    have : 12*(L:ℤ)+a ≤ |12*(L:ℤ)+a| := le_abs_self _
    omega
  · unfold Solo
    dsimp only
    omega
  · dsimp only; omega
  · exact reg_pos (by dsimp only; omega)

lemma left_copy {L r : ℕ} (h : Tame (2*L)) {a y : ℤ}
    (ha : -8 ≤ a) (hs : Safe L r a y) :
    lane L true r a y = eye (2*L) true r (a,y-2*(L:ℤ)) := by
  unfold Safe at hs
  change obs (2*L+r) (4*(L:ℤ)+a,y) = _
  apply from_tip h
  · apply Prod.ext <;> dsimp only [Prod.fst_add,Prod.snd_add] <;> omega
  · unfold depth
    dsimp only
    have : 4*(L:ℤ)+a ≤ |4*(L:ℤ)+a| := le_abs_self _
    omega
  · unfold Solo
    dsimp only
    omega

lemma lane_left {L r : ℕ} (h : Tame (2*L)) (hr : 16 ≤ r) {a y : ℤ}
    (ha : -8 ≤ a) (hs : Safe L r a y)
    (hw : 0 ≤ 2*a + (y-2*(L:ℤ))) (hg : isBadHole (a,y-2*(L:ℤ)) = false) :
    lane L true r a y = obs r (a,y-2*(L:ℤ)) :=
  (left_copy h ha hs).trans (plane h hr hw hg)

lemma lane_right {L r : ℕ} (h : Tame (2*L)) (hr : 16 ≤ r) {a y : ℤ}
    (ha : -8 ≤ a) (hy : 0 ≤ y) (hs : Safe L r a y)
    (hm : Safe L r a (4*(L:ℤ)-y))
    (hw : 0 ≤ 2*a - (y-2*(L:ℤ))) (hg : isBadHole (a,-(y-2*(L:ℤ))) = false) :
    lane L false r a y = obs r (a,y-2*(L:ℤ)) := by
  rw [right_copy h ha hy hs,left_copy h ha hm,
    show 4*(L:ℤ)-y-2*(L:ℤ) = -(y-2*(L:ℤ)) by omega,plane h hr (by omega) hg,negYObs]

lemma initial {L : ℕ} (h : Tame (2*L)) (c : Bool) (p : Cell) (hc : cap 0 p) :
    lane L c (L-16) ((L:ℤ)+p.1) p.2 = frame c 0 p := by
  have g := (basic h).1
  have b := abs_nonneg p.2
  rw [lane_abs,← hp_read h c hc]
  unfold cap at hc
  dsimp only at hc
  have ha : 0 < (L:ℤ)+p.1 := by omega
  have hs : Safe L (L-16) ((L:ℤ)+p.1) |p.2| := by unfold Safe; omega
  cases c with
  | true => exact left_copy h (by omega) hs
  | false =>
    exact lane_right h (by omega) (by omega) b hs (by unfold Safe; omega) (by omega)
      (reg_pos (by dsimp only; omega))

end AxisBase

namespace AxisBase
open BentCore BentCorner BentBox BentPart3 BentExterior KProject

lemma update {b h b' h' : Cell → Bool} {p q : Cell} (hh : h p = h' q)
    (hb : h' q ≠ true → ∀ d ∈ knightList, b (p+d) = b' (q+d)) :
    (stepB b h p,stepH b h p) = (stepB b' h' q,stepH b' h' q) := by
  unfold stepB stepH
  by_cases g : h' q = true
  · rw [hh,g]; rfl
  have ha : knightList.any (fun d => b (p+d)) =
      knightList.any (fun d => b' (q+d)) := list_any_eq_of_mem (hb g)
  have hc : hitCount b p = hitCount b' q := by
    unfold hitCount; congr 1; exact List.filter_congr (hb g)
  rw [hh,ha,hc]

lemma follow {L : ℕ} (h : Tame (2*L)) (c : Bool) :
    ∀ n p, cap n p →
    lane L c (L-16+n) ((L:ℤ)+p.1) p.2 = frame c n p := by
  intro n
  induction n with
  | zero => exact initial h c
  | succ n ih =>
    intro p hp
    let t := t0 L c + (L-16+n)
    let q : Cell := (base L c + ((L:ℤ)+p.1),p.2)
    have ht : t0 L c + (L-16+n.succ) = t+1 := by unfold t; omega
    unfold lane
    rw [ht]
    change (stepB (baseBH t).1 (baseBH t).2 q,stepH (baseBH t).1 (baseBH t).2 q) =
      (stepB (orbit c n).1 (orbit c n).2 p,stepH (orbit c n).1 (orbit c n).2 p)
    apply update (congrArg Prod.snd (ih p hp.prev))
    intro _ d hd
    have eq : q+d = (base L c + ((L:ℤ)+(p+d).1),(p+d).2) := by
      unfold q
      apply Prod.ext <;> dsimp only [Prod.fst_add,Prod.snd_add] <;> omega
    rw [eq]
    exact congrArg Prod.fst (ih (p+d) (hp.step hd))

lemma at_frame {L n : ℕ} (h : Tame (2*L)) (c : Bool)
    {x y : ℤ} (hn : n ≤ 8) (hc : cap (16+n) (x,y)) :
    lane L c (L+n) ((L:ℤ)+x) y = view c (16+n) (x,y) := by
  have g := (basic h).1
  have hp : inD 56 (x,y) := by
    unfold cap at hc
    simp only [abs_eq_max_neg] at hc
    simp only [inD,abs_eq_max_neg]
    omega
  rw [show L+n=L-16+(16+n) by omega,view_eq (by omega) hp]
  exact follow h c _ _ hc

def Agree (L r : ℕ) (a y : ℤ) := lane L false r a y = lane L true r a y

def Closed (L r : ℕ) (a y : ℤ) :=
  (lane L false r a y).2 = true ∧ (lane L true r a y).2 = true

lemma cap_primary {x y : ℤ} (hx : -5 ≤ x) (hy : 0 ≤ y) (hlo : 0 ≤ 2*x+y)
    (hhi : 2*x+y ≤ 4) {n : ℕ} (hn : (n:ℤ) ≤ x+6) :
    cap (16+n) (x,y) := by
  simp only [cap,abs_of_nonneg hy]
  omega

lemma cap_outer {x y : ℤ} (hx : -5 ≤ x) (hy : 0 ≤ y) (hlo : 0 ≤ 2*x+y)
    (hhi : 2*x+y ≤ 4) {d : Cell} (hd : d ∈ knightList)
    (het : 2*(x+d.1)+|y+d.2| < 0) :
    cap (16+(x+6).toNat) ((x,y)+d) := by
  obtain ⟨e,f,g⟩ := knight_delta hd
  simp only [cap,Prod.fst_add,Prod.snd_add,abs_eq_max_neg] at *
  exact ⟨by omega,by omega,by omega,by omega⟩

lemma point_agrees {L : ℕ} (h : Tame (2*L)) {x y : ℤ}
    (hx : -5 ≤ x) (hy : 0 ≤ y) (hlo : 0 ≤ 2*x+y) (hhi : 2*x+y ≤ 4)
    {n : ℕ} (hn : (n:ℤ) ≤ x+6) :
    Agree L (L+n) ((L:ℤ)+x) y := by
  have b := cap_primary hx hy hlo hhi hn
  unfold Agree
  rw [at_frame h false (by omega) b, at_frame h true (by omega) b]
  exact (cuts_at hx hy hlo hhi).1 n hn

lemma mark_on {L n : ℕ} (h : Tame (2*L)) {x y : ℤ}
    (hn : n ≤ 8) (hc : cap (16+n) (x,y)) (hh : block (16+n) (x,y) = true) :
    Closed L (L+n) ((L:ℤ)+x) y := by
  unfold Closed
  rw [at_frame h false hn hc,at_frame h true hn hc]
  simpa only [block,Bool.and_eq_true] using hh

lemma endpoint {L : ℕ} (h : Tame (2*L)) {x y : ℤ}
    (hx : -5 ≤ x) (hy : 0 ≤ y) (hlo : 0 ≤ 2*x+y) (hhi : 2*x+y ≤ 4)
    {d : Cell} (hd : d ∈ knightList) (het : 2*(x+d.1)+|y+d.2| < 0) :
    Closed L (L+(x+6).toNat) ((L:ℤ)+x) y ∨
    Closed L (L+(x+6).toNat) ((L:ℤ)+x+d.1) (y+d.2) := by
  have g := (cuts_at hx hy hlo hhi).2 d hd het
  rw [show 17+(x+5).toNat=16+(x+6).toNat by omega] at g
  rcases g with hp|hq
  · exact Or.inl (mark_on h (by omega) (cap_primary hx hy hlo hhi (by omega)) hp)
  · right
    rw [add_assoc]
    exact mark_on h (by omega) (cap_outer hx hy hlo hhi hd het) hq

end AxisBase

namespace AxisBase
open BentCore BentCorner BentBox BentPart3 BentExterior KProject

/- A mark at n prevents birth only *after* n.  Include n itself in
the following finite comparison, as well as the previous steps where
the two approaching fronts can interact. -/
def crossTest (i j : ℕ) : Bool :=
  let p : Cell := ((i:ℤ)-5,(j:ℤ))
  if 0 ≤ 2*p.1+p.2 ∧ 2*p.1+p.2 ≤ 4 then
    knightList.all fun d =>
      let q := p+d
      if 2*q.1+|q.2| < 0 then
        (List.range (i+3)).all fun z =>
          (view false (15+z) q).1 == (view true (15+z) q).1
      else true
  else true

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2600000 in
lemma check_cross : ((List.range 8).all fun i => (List.range 15).all (crossTest i)) = true := by
  decide +kernel

lemma cross_at {x y : ℤ} (hx : -5 ≤ x) (hy : 0 ≤ y) (hlo : 0 ≤ 2*x+y) (hhi : 2*x+y ≤ 4)
    {d : Cell} (hd : d ∈ knightList) (het : 2*(x+d.1)+|y+d.2| < 0)
    (z : ℕ) (hz : (z:ℤ) ≤ x+7) :
    (view false (15+z) ((x,y)+d)).1 = (view true (15+z) ((x,y)+d)).1 := by
  have c := List.all_eq_true.mp
    (List.all_eq_true.mp check_cross (x+5).toNat (List.mem_range.mpr (by omega)))
    y.toNat (List.mem_range.mpr (by omega))
  unfold crossTest at c
  have a : ((x+5).toNat:ℤ)-5=x := by omega
  have b : (y.toNat:ℤ)=y := by omega
  simp only [a,b,hlo,hhi,and_self,ite_true] at c
  have g := List.all_eq_true.mp c d hd
  simp only [Prod.fst_add,Prod.snd_add,het,ite_true] at g
  exact beq_iff_eq.mp (List.all_eq_true.mp g z (List.mem_range.mpr (by omega)))

def EqualB (L r : ℕ) (a y : ℤ) :=
  (lane L false r a y).1 = (lane L true r a y).1

lemma before_cross {L r : ℕ} (h : Tame (2*L)) {x y : ℤ}
    (hx : -5 ≤ x) (hy : 0 ≤ y) (hlo : 0 ≤ 2*x+y) (hhi : 2*x+y ≤ 4)
    {d : Cell} (hd : d ∈ knightList) (het : 2*(x+d.1)+|y+d.2| < 0)
    (hr : L ≤ r+1) (he : (r:ℤ) ≤ (L:ℤ)+x+6) :
    EqualB L r ((L:ℤ)+x+d.1) (y+d.2) := by
  have hL := (basic h).1
  let z := r+1-L
  have hz : (z:ℤ) ≤ x+7 := by unfold z; omega
  have hn : 15+z ≤ 24 := by omega
  have h0 := cap_outer hx hy hlo hhi hd het
  have hc : cap (15+z) ((x,y)+d) := by
    unfold cap at *
    dsimp only at *
    omega
  have hp : inD 56 ((x,y)+d) := by
    obtain ⟨a,b,_⟩ := knight_delta hd
    simp only [abs_eq_max_neg,Prod.fst_add,Prod.snd_add,inD] at a b ⊢
    omega
  have e := cross_at hx hy hlo hhi hd het z hz
  rw [view_eq hn hp,view_eq hn hp,← follow h false _ _ hc,← follow h true _ _ hc] at e
  have ht : L-16+(15+z) = r := by unfold z; omega
  simpa only [EqualB,ht,Prod.fst_add,Prod.snd_add,add_assoc] using e

lemma after_cross {L r n : ℕ} {a y x z : ℤ} (h : n < r) (hp : (lane L true r a y).2 ≠ true)
    (cut : Closed L n a y ∨ Closed L n x z) : EqualB L r x z := by
  rcases cut with v|v
  · exfalso; apply hp
    exact evolve_H_mono originB originB (Nat.add_le_add_left h.le (t0 L true)) _ v.2
  exact (evolve_B_false_of_H originB originB (Nat.add_lt_add_left h (t0 L false)) _ v.1).trans
    (evolve_B_false_of_H originB originB (Nat.add_lt_add_left h (t0 L true)) _ v.2).symm

lemma cap_cross {L r : ℕ} (h : Tame (2*L)) {x y : ℤ}
    (hx : -5 ≤ x) (hy : 0 ≤ y) (hlo : 0 ≤ 2*x+y) (hhi : 2*x+y ≤ 4)
    {d : Cell} (hd : d ∈ knightList) (het : 2*(x+d.1)+|y+d.2| < 0)
    (hr : L ≤ r+1) (hp : (lane L true r ((L:ℤ)+x) y).2 ≠ true) :
    EqualB L r ((L:ℤ)+x+d.1) (y+d.2) := by
  by_cases ht : L+(x+6).toNat < r
  · exact after_cross ht hp (endpoint h hx hy hlo hhi hd het)
  exact before_cross h hx hy hlo hhi hd het hr (by omega)

end AxisBase

namespace AxisBase
open BentCore BentCorner BentBox BentPart3 BentExterior KProject

def Domain (L : ℕ) (a y : ℤ) : Prop :=
  0 ≤ y ∧ 2*(L:ℤ) ≤ 2*a+y ∧ a+2*y ≤ 4*(L:ℤ)

def Away (L r : ℕ) (a y : ℤ) : Prop :=
  r ≤ 2*L ∧
   (40 < 4*(L:ℤ)-a + 2*(2*(L:ℤ)-r) ∨ 32 < y + 2*(2*(L:ℤ)-r))

lemma Away.prev {L r : ℕ} {a y : ℤ} (h : Away L (r+1) a y) : Away L r a y := by
  unfold Away at *
  omega

lemma Away.near {L r : ℕ} {a y : ℤ} {d : Cell} (h : Away L (r+1) a y) (hd : d ∈ knightList) :
    Away L r (a+d.1) |y+d.2| := by
  obtain ⟨e,f,_⟩ := knight_delta hd
  unfold Away at *
  simp only [abs_eq_max_neg] at *
  omega

lemma frame_closed {L n : ℕ} (h : Tame (2*L)) {a y : ℤ}
    (ha : -8 ≤ a) (hy : 0 ≤ y) (hs : Safe L n a y)
    (hs' : Safe L n a (4*(L:ℤ)-y)) :
    Closed L n a y ↔
     (copyBH (2*L) n).2 (a,y-2*(L:ℤ)) = true ∧
     (copyBH (2*L) n).2 (a,-(y-2*(L:ℤ))) = true := by
  unfold Closed
  rw [right_copy h ha hy hs,left_copy h ha hs',left_copy h ha hs,
    show 4*(L:ℤ)-y-2*(L:ℤ) = -(y-2*(L:ℤ)) by omega]
  exact and_comm

def dual (x b : ℤ) :=
  let z := (iterBox 16 copyBox0).2
  z.testBit (boxIdx (x,b)) && z.testBit (boxIdx (x,-b))

def smallOK (i j : ℕ) : Bool :=
  let a := (i:ℤ)
  let b := -(j:ℤ)
  if 0 ≤ 2*a+b ∧ a+2*b ≤ 0 then
    knightList.all fun d =>
      let u := a+d.1
      let v := b+d.2
      if 2*u+v < 0 ∨ 0 < u+2*v then dual a b || dual u v else true
  else true

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
lemma small_verified : ((List.range 8).all fun i => (List.range 15).all (smallOK i)) = true := by
  decide +kernel

lemma dual_legal {T : ℕ} (h : Tame T) {x b : ℤ} (hx : -2 ≤ x) (hu : x ≤ 9) (hb : |b| ≤ 16)
    (hc : dual x b = true) :
    (copyBH T 16).2 (x,b) = true ∧ (copyBH T 16).2 (x,-b) = true := by
  obtain ⟨k,hk,rfl⟩ := h
  have g := (copyBox_matches hk 16 (by decide)).2.2
  have p : inD 56 (x,b) := by simp only [inD,abs_eq_max_neg] at *; omega
  have q : inD 56 (x,-b) := by simp only [inD,abs_eq_max_neg] at *; omega
  simpa only [dual,g _ p,g _ q,Bool.and_eq_true] using hc

lemma dual_closed {L : ℕ} (h : Tame (2*L)) {a y : ℤ} (ha : -2 ≤ a) (hu : a ≤ 9)
    (hb : |y-2*(L:ℤ)| ≤ 16) (hc : dual a (y-2*(L:ℤ)) = true) : Closed L 16 a y := by
  have g := (basic h).1
  have f := abs_le.mp hb
  apply (frame_closed h (by omega) (by omega) (by unfold Safe; omega) (by unfold Safe; omega)).mpr
  exact dual_legal h ha hu hb hc

lemma small_cross {L r : ℕ} (h : Tame (2*L)) {a y : ℤ} (hw : Domain L a y)
    (hl : a ≤ 7) (unsafeAt : ¬ Safe L (r+1) a y) (hp : (lane L true r a y).2 ≠ true)
    {d : Cell} (hd : d ∈ knightList) (ho : ¬ Domain L (a+d.1) |y+d.2|) :
    EqualB L r (a+d.1) (y+d.2) := by
  obtain ⟨e,f,_⟩ := knight_delta hd
  have g := (basic h).1
  have hx := abs_le.mp e
  have hy := abs_le.mp f
  unfold Domain at hw ho
  unfold Safe at unsafeAt
  rw [abs_of_nonneg (by omega : 0 ≤ y+d.2)] at ho
  have hc := List.all_eq_true.mp
    (List.all_eq_true.mp small_verified a.toNat (List.mem_range.mpr (by omega)))
    (2*(L:ℤ)-y).toNat (List.mem_range.mpr (by omega))
  have eq : (a.toNat:ℤ)=a := by omega
  have eq' : -((2*(L:ℤ)-y).toNat:ℤ)=y-2*(L:ℤ) := by omega
  have hdo : 0 ≤ 2*a+(y-2*(L:ℤ)) ∧ a+2*(y-2*(L:ℤ)) ≤ 0 := by omega
  simp only [smallOK,eq,eq',hdo] at hc
  have k := List.all_eq_true.mp hc d hd
  have x : y-2*(L:ℤ)+d.2 = y+d.2-2*(L:ℤ) := by omega
  have out : 2*(a+d.1)+(y+d.2-2*(L:ℤ)) < 0 ∨ 0 < a+d.1+2*(y+d.2-2*(L:ℤ)) := by omega
  simp only [x,out,ite_true,Bool.or_eq_true] at k
  apply after_cross (n:=16) (by omega) hp
  rcases k with k|k
  · exact Or.inl (dual_closed h (by omega) (by omega) (by simp only [abs_eq_max_neg]; omega) k)
  · exact Or.inr (dual_closed h (by omega) (by omega) (by simp only [abs_eq_max_neg]; omega) k)

end AxisBase

namespace AxisBase
open BentCore BentCorner BentBox BentPart3 BentExterior KProject

def Both (L n : ℕ) (a b : ℤ) :=
  (baseBH n).2 (a,b) = true ∧ (copyBH (2*L) n).2 (a,b) = true

def Fit (L n : ℕ) (a y : ℤ) : Prop :=
  0 < a ∧ 0 ≤ y ∧ y ≤ 2*(L:ℤ) ∧ Safe L n a y

lemma transfer {L n : ℕ} (h : Tame (2*L)) (hn : 16 ≤ n) {a y : ℤ}
    (g : Fit L n a y) (hb : Both L n a (y-2*(L:ℤ))) :
    Closed L n a y := by
  obtain ⟨ha,hy,hy',hs⟩ := g
  have hm : Safe L n a (4*(L:ℤ)-y) := by unfold Safe at *; omega
  refine (frame_closed h (by omega) hy hs hm).mpr ⟨hb.2,?_⟩
  have eq := plane h hn (a:=a) (b:=-(y-2*(L:ℤ))) (by omega) (reg_pos ha)
  have hh : (copyBH (2*L) n).2 (a,-(y-2*(L:ℤ))) = (baseBH n).2 (a,-(y-2*(L:ℤ))) :=
    congrArg Prod.snd eq
  rw [hh,(baseBH_ny _ _ _).2]
  exact hb.1

lemma ordinary {L n : ℕ} (h : Tame (2*L)) (hn : 16 ≤ n) {a y : ℤ}
    (g : Fit L n a y) (hlo : 2*(L:ℤ) ≤ 2*a+y)
    (hb : (baseBH n).2 (a,y-2*(L:ℤ)) = true) :
    Closed L n a y := by
  have eq := plane h hn (a:=a) (b:=y-2*(L:ℤ)) (by omega) (reg_pos g.1)
  exact transfer h hn g ⟨hb,(congrArg Prod.snd eq).trans hb⟩

lemma lower_seal {L n : ℕ} (h : Tame (2*L)) (hn : 16 ≤ n) {a y : ℤ}
    {d : Cell} (hd : d ∈ knightList) (hw : Domain L a y) (ht : a.natAbs+6 ≤ n)
    (hf : Fit L n a y) (hq : Fit L n (a+d.1) (y+d.2))
    (out : 2*(a+d.1)+|y+d.2| < 2*(L:ℤ)) :
    Closed L n a y ∨ Closed L n (a+d.1) (y+d.2) := by
  have hs : Both L n a (y-2*(L:ℤ)) ∨ Both L n (a+d.1) (y+d.2-2*(L:ℤ)) := by
    have h1 := hf.1
    unfold Domain at hw
    have h2 := le_abs_self (y+d.2)
    unfold Both
    obtain ⟨k,hk,he⟩ := h
    rw [he]
    have u : (a,y-2*(L:ℤ))+d = (a+d.1,y+d.2-2*(L:ℤ)) := by
      apply Prod.ext <;> dsimp only [Prod.fst_add,Prod.snd_add] <;> omega
    have b := boundary_seal hk hn (a,y-2*(L:ℤ)) ht
      (by dsimp only; omega) (by dsimp only; omega) (reg_pos h1) _ hd
      (by rw [u]; dsimp only; omega)
    rwa [u] at b
  exact hs.imp (transfer h hn hf) (transfer h hn hq)

set_option maxHeartbeats 850000 in
lemma lower_cross {L r : ℕ} (h : Tame (2*L)) {a y : ℤ} (hw : Domain L a y)
    (ha : 8 ≤ a) (unsafeAt : ¬ Safe L (r+1) a y) (hp : (lane L true r a y).2 ≠ true)
    {d : Cell} (hd : d ∈ knightList) (ho : 2*(a+d.1)+|y+d.2| < 2*(L:ℤ)) :
    EqualB L r (a+d.1) (y+d.2) := by
  have hl := (basic h).1
  obtain ⟨e,f,g⟩ := knight_delta hd
  have he := abs_le.mp e
  have hf := abs_le.mp f
  have hm := le_abs_self (y+d.2)
  have hdx := neg_le_abs d.1
  have hdy := neg_le_abs d.2
  have hge := hw.2.1
  have hhi : 2*a+y ≤ 2*(L:ℤ)+4 := by omega
  have hy := hw.1
  have hy1 := hw.2.2
  unfold Safe at unsafeAt
  by_cases big : (L:ℤ)-5 ≤ a
  · let x := a-(L:ℤ)
    have hx : -5 ≤ x := by unfold x; omega
    have e1 : 0 ≤ 2*x+y := by unfold x; omega
    have e2 : 2*x+y ≤ 4 := by unfold x; omega
    have e3 : 2*(x+d.1)+|y+d.2| < 0 := by unfold x; omega
    have t : L ≤ r+1 := by omega
    have eq : (L:ℤ)+x=a := by unfold x; omega
    have hp1 : (lane L true r ((L:ℤ)+x) y).2 ≠ true := by rwa [eq]
    have k := cap_cross h hx hy e1 e2 hd e3 t hp1
    rwa [eq] at k
  let n := max 16 (a.natAbs+6)
  have hn : (n:ℤ) = max 16 (a+6) := by unfold n; omega
  have hzu : 16 ≤ n := le_max_left _ _
  have hx : Fit L n a y := by unfold Fit Safe; omega
  have hz : Fit L n (a+d.1) (y+d.2) := by unfold Fit Safe; omega
  exact after_cross (n:=n) (by omega) hp
    (lower_seal h hzu hd hw (le_max_right _ _) hx hz ho)

end AxisBase

namespace AxisBase
open BentCore BentCorner BentBox BentPart3 BentExterior KProject

lemma anti_h (n : ℕ) (x y : ℤ) :
    (baseBH n).2 (-y,-x) = (baseBH n).2 (x,y) :=
  (baseBH_nx _ _ _).2.trans ((baseBH_ny _ _ _).2.trans (baseBH_sw n x y).2)

lemma up_seal {L n : ℕ} (h : Tame (2*L)) (hn : 16 ≤ n) {a y : ℤ}
    {d : Cell} (hd : d ∈ knightList) (hw : Domain L a y)
    (ht : (y-2*(L:ℤ)).natAbs+6 ≤ n)
    (hf : Fit L n a y) (hq : Fit L n (a+d.1) (y+d.2))
    (he : 2*(L:ℤ) ≤ 2*(a+d.1)+(y+d.2))
    (out : 4*(L:ℤ) < a+d.1+2*(y+d.2)) :
    Closed L n a y ∨ Closed L n (a+d.1) (y+d.2) := by
  have hs : (baseBH n).2 (a,y-2*(L:ℤ)) = true ∨
      (baseBH n).2 (a+d.1,y+d.2-2*(L:ℤ)) = true := by
    obtain ⟨k,hk,_⟩ := h
    have hd' : (-d.2,-d.1) ∈ knightList := by
      simp only [knightList,List.mem_cons,List.not_mem_nil,or_false] at hd
      rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    unfold Domain at hw
    have ha := hf.1
    have eq : (-(y-2*(L:ℤ)),-a)+(-d.2,-d.1) = (-(y+d.2-2*(L:ℤ)),-(a+d.1)) := by
      apply Prod.ext <;> dsimp only [Prod.fst_add,Prod.snd_add] <;> omega
    have b := boundary_seal hk hn (-(y-2*(L:ℤ)),-a)
      (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
      (reg_pos (by dsimp only; omega)) _ hd' (by rw [eq]; dsimp only; omega)
    rw [eq,anti_h,anti_h] at b
    exact b.imp And.left And.left
  exact hs.imp (ordinary h hn hf hw.2.1) (ordinary h hn hq he)

lemma up_height {L r : ℕ} (h : Tame (2*L)) {a y : ℤ} (hw : Domain L a y)
    (pass : Away L (r+1) a y) (hn : ¬ Safe L (r+1) a y)
    {d : Cell} (hd : d ∈ knightList) (ho : 4*(L:ℤ) < a+d.1+2*|y+d.2|) :
    4*(L:ℤ)-4 ≤ a+2*y ∧ 13 ≤ y := by
  have hl := (basic h).1
  obtain ⟨e,f,g⟩ := knight_delta hd
  have h1 := le_abs_self d.1
  have h2 := le_abs_self d.2
  have h3 := neg_le_abs d.2
  unfold Domain at hw
  have he : 4*(L:ℤ)-4 ≤ a+2*y := by
    simp only [abs_eq_max_neg] at ho
    omega
  unfold Away at pass
  unfold Safe at hn
  exact ⟨he,by omega⟩

set_option maxHeartbeats 850000 in
lemma up_cross {L r : ℕ} (h : Tame (2*L)) {a y : ℤ} (hw : Domain L a y)
    (ha : 8 ≤ a) (pass : Away L (r+1) a y) (unsafeAt : ¬ Safe L (r+1) a y)
    (hp : (lane L true r a y).2 ≠ true)
    {d : Cell} (hd : d ∈ knightList) (ho : 4*(L:ℤ) < a+d.1+2*|y+d.2|) :
    EqualB L r (a+d.1) (y+d.2) := by
  obtain ⟨hlo,hy⟩ := up_height h hw pass unsafeAt hd ho
  have hl := (basic h).1
  have hhi := hw.2.2
  obtain ⟨e,f,g⟩ := knight_delta hd
  have he := abs_le.mp e
  have hf := abs_le.mp f
  have hdx := neg_le_abs d.1
  have hdy := neg_le_abs d.2
  rw [abs_of_nonneg (by omega : 0 ≤ y+d.2)] at ho
  let n := max 16 ((y-2*(L:ℤ)).natAbs+6)
  have hn : (n:ℤ)=max 16 (2*(L:ℤ)-y+6) := by unfold n; omega
  have hzu : 16 ≤ n := le_max_left _ _
  have hx : Fit L n a y := by unfold Fit Safe; omega
  have hz : Fit L n (a+d.1) (y+d.2) := by unfold Fit Safe; omega
  unfold Safe at unsafeAt
  exact after_cross (n:=n) (by omega) hp
    (up_seal h hzu hd hw (le_max_right _ _) hx hz (by omega) ho)

lemma across {L r : ℕ} (h : Tame (2*L)) {a y : ℤ} (hw : Domain L a y)
    (pass : Away L (r+1) a y) (hn : ¬ Safe L (r+1) a y)
    (hp : (lane L true r a y).2 ≠ true)
    {d : Cell} (hd : d ∈ knightList) (ho : ¬ Domain L (a+d.1) |y+d.2|) :
    EqualB L r (a+d.1) (y+d.2) := by
  by_cases near : a ≤ 7
  · exact small_cross h hw near hn hp hd ho
  by_cases below : 2*(a+d.1)+|y+d.2| < 2*(L:ℤ)
  · exact lower_cross h hw (by omega) hn hp hd below
  have g := abs_nonneg (y+d.2)
  unfold Domain at ho
  exact up_cross h hw (by omega) pass hn hp hd (by omega)

end AxisBase

namespace AxisBase
open BentCore BentCorner BentBox BentPart3 BentExterior KProject

lemma safe_agree {L r : ℕ} (h : Tame (2*L)) (hr : 16 ≤ r) {a y : ℤ} (hw : Domain L a y)
    (hs : Safe L r a y) : Agree L r a y := by
  unfold Domain at hw
  have h1 : isBadHole (a,y-2*(L:ℤ)) = false := by
    simp only [isBadHole,decide_eq_false_iff_not,Prod.mk.injEq]
    omega
  have h2 : isBadHole (a,-(y-2*(L:ℤ))) = false := by
    simp only [isBadHole,decide_eq_false_iff_not,Prod.mk.injEq]
    omega
  have h3 : Safe L r a (4*(L:ℤ)-y) := by unfold Safe at *; omega
  exact (lane_right h hr (by omega) hw.1 hs h3 (by omega) h2).trans
    (lane_left h hr (by omega) hs (by omega) h1).symm

lemma prop_step {L r : ℕ} {a y : ℤ} (h : Agree L r a y)
    (hb : (lane L true r a y).2 ≠ true → ∀ d ∈ knightList, EqualB L r (a+d.1) (y+d.2)) :
    Agree L (r+1) a y := by
  let t := t0 L false + r
  let u := t0 L true + r
  let p : Cell := (base L false + a,y)
  let q : Cell := (base L true + a,y)
  unfold Agree lane
  rw [← Nat.add_assoc,← Nat.add_assoc]
  change (stepB (baseBH t).1 (baseBH t).2 p,stepH (baseBH t).1 (baseBH t).2 p) =
      (stepB (baseBH u).1 (baseBH u).2 q,stepH (baseBH u).1 (baseBH u).2 q)
  apply update (congrArg Prod.snd h)
  intro w d hd
  have eq (c : Bool) : (base L c + a,y)+d = (base L c + (a+d.1),y+d.2) := by
    apply Prod.ext <;> dsimp only [Prod.fst_add,Prod.snd_add] <;> omega
  change (baseBH t).1 ((base L false+a,y)+d) = (baseBH u).1 ((base L true+a,y)+d)
  rw [eq,eq]
  exact hb w d hd

lemma wedge {L : ℕ} (h : Tame (2*L)) :
    ∀ r a y, 16 ≤ r → Away L r a y → Domain L a y → Agree L r a y := by
  have hl := (basic h).1
  intro r
  induction r with
  | zero => intro a y hr; omega
  | succ r ih =>
    intro a y hr pass hw
    by_cases hs : Safe L (r+1) a y
    · exact safe_agree h hr hw hs
    have h16 : 16 ≤ r := by
      unfold Domain at hw
      unfold Safe at hs
      omega
    apply prop_step (ih a y h16 pass.prev hw)
    intro hp d hd
    by_cases hi : Domain L (a+d.1) |y+d.2|
    · have he := ih _ _ h16 (pass.near hd) hi
      unfold EqualB
      rw [lane_abs,lane_abs L true]
      exact congrArg Prod.fst he
    exact across h hw pass hs hp hd hi

lemma extreme {L r : ℕ} (h : Tame (2*L)) (hr : r ≤ 2*L) {a y : ℤ}
    (hw : Domain L a y) (hno : ¬ Away L r a y) : Agree L r a y := by
  obtain ⟨hl,_,h4⟩ := basic h
  let i := 48-(2*L-r)
  let x := 4*(L:ℤ)-a
  unfold Domain at hw
  unfold Away at hno
  have ht : (i:ℤ) = 48-(2*(L:ℤ)-(r:ℤ)) := by unfold i; omega
  have hx : x+2*(i:ℤ) ≤ 136 := by unfold x; omega
  have hy : |y|+2*(i:ℤ) ≤ 128 := by rw [abs_of_nonneg hw.1]; omega
  have eq := (bot_walk h4 i x y hx hy).trans (bot_walk h i x y hx hy).symm
  have h1 : 4*L+(4*L-48)+i=6*L+r := by omega
  have h2 : 2*L+(2*L-48)+i=2*L+r := by omega
  have e1 : botPt (4*L) x y = (12*(L:ℤ)+a,y) := by
    unfold botPt x
    exact Prod.ext (by dsimp only; omega) rfl
  have e2 : botPt (2*L) x y = (4*(L:ℤ)+a,y) := by
    unfold botPt x
    exact Prod.ext (by dsimp only; omega) rfl
  rw [h1,h2,e1,e2] at eq
  exact eq

lemma axis_late {L r : ℕ} (h : Tame (2*L)) (hr : 16 ≤ r) (ht : r ≤ 2*L)
    {a y : ℤ} (hw : Domain L a y) : Agree L r a y := by
  by_cases hp : Away L r a y
  · exact wedge h r a y hr hp hw
  exact extreme h ht hw hp

end AxisBase

namespace AxisBase
open BentCore BentCorner BentBox BentPart3 BentExterior KProject

def starts (r i j : ℕ) : Bool :=
  if j ≤ 2*i ∧ i ≤ 2*j then
    let bits := (traceBox 15 copyBox0).getD r (0,0)
    let a := boxIdx ((i:ℤ),-(j:ℤ))
    let b := boxIdx ((i:ℤ),(j:ℤ))
    (bits.1.testBit a == bits.1.testBit b) && (bits.2.testBit a == bits.2.testBit b)
  else true

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 8192 in
lemma start_verified :
    ((List.range 16).all fun r => (List.range 31).all fun i =>
      (List.range 31).all (starts r i)) = true := by
  decide +kernel

lemma side_empty {T r : ℕ} (hr : r < 16) (p : Cell)
    (hh : 0 ≤ 2*p.1+p.2) (hg : 30 < p.1 ∨ 30 < |p.2|) :
    eye T true r p = (false,false) := by
  have he : ¬inD r p := by
    intro h
    have g := abs_le.mp h.1
    have z := h.2.1
    omega
  have hx : p ≠ (0,0) := by
    intro h
    subst p
    simp at hg
  exact Prod.ext (Bool.eq_false_iff.mpr (fun hb => he (copyB_inD _ _ _ hb)))
    (Bool.eq_false_iff.mpr (fun hb => he (copyH_inD_of_not_old
      (copyH_zero_false_of_pos_halfplane hh hx) hb)))

lemma start_pair {T r : ℕ} (h : Tame T) (hr : r < 16) {a b : ℤ}
    (hl : 0 ≤ 2*a+b) (hu : a+2*b ≤ 0) :
    eye T true r (a,b) = eye T true r (a,-b) := by
  by_cases out : 30 < a ∨ 30 < -b
  · rw [side_empty hr _ hl (by dsimp only; simp only [abs_eq_max_neg]; omega),
        side_empty hr _ (by dsimp only; omega) (by dsimp only; simp only [abs_eq_max_neg]; omega)]
  obtain ⟨k,hk,rfl⟩ := h
  have g := copyBox_matches hk r (by omega)
  have h1 := g.2.1 a b (by omega) (by omega) (by omega) (by omega)
  have h2 := g.2.1 a (-b) (by omega) (by omega) (by omega) (by omega)
  have h3 := g.2.2 (a,b) (by simp only [inD,abs_eq_max_neg]; omega)
  have h4 := g.2.2 (a,-b) (by simp only [inD,abs_eq_max_neg]; omega)
  have v := List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp start_verified r (List.mem_range.mpr hr))
     a.toNat (List.mem_range.mpr (by omega))) (-b).toNat (List.mem_range.mpr (by omega))
  have c : (-b).toNat ≤ 2*a.toNat ∧ a.toNat ≤ 2*(-b).toNat := by omega
  have s1 : (a.toNat:ℤ)=a := by omega
  have s2 : ((-b).toNat:ℤ)= -b := by omega
  simp only [starts,c,and_self,ite_true,traceBox_getD _ _ _ (show r ≤ 15 by omega),s1,s2,
    neg_neg,h1,h2,h3,h4,Bool.and_eq_true,beq_iff_eq] at v
  exact Prod.ext v.1 v.2

lemma all_lane {L r : ℕ} (h : Tame (2*L)) (ht : r ≤ 2*L) {a y : ℤ}
    (hw : Domain L a y) : Agree L r a y := by
  by_cases hr : 16 ≤ r
  · exact axis_late h hr ht hw
  have g := (basic h).1
  unfold Domain at hw
  have hs : Safe L r a y := by unfold Safe; omega
  have hm : Safe L r a (4*(L:ℤ)-y) := by unfold Safe; omega
  have ha : -8 ≤ a := by omega
  unfold Agree
  rw [right_copy h ha hw.1 hs,left_copy h ha hm,left_copy h ha hs,
    show 4*(L:ℤ)-y-2*(L:ℤ)= -(y-2*(L:ℤ)) by omega]
  exact (start_pair h (by omega) (by omega) (by omega)).symm

lemma empty_obs {s : ℕ} {x y : ℤ} (h : 2*(s:ℤ) < x) :
    obs s (x,y) = (false,false) := by
  have he : ¬inD s (x,y) := by
    intro p
    have u := (abs_le.mp p.1).2
    dsimp only at u
    omega
  exact Prod.ext (Bool.eq_false_iff.mpr fun v => he (baseB_inD _ _ v))
    (Bool.eq_false_iff.mpr fun v => he (baseH_inD _ _ v))

/-- The axis transfer holds for both birth and contact bits throughout the doubling
    interval. It does not require an octant reset at this or any prior scale. -/
theorem axis_transfer {L s : ℕ} (h : Tame (2*L)) (ht : s ≤ 4*L) {x y : ℤ}
    (hy : 0 ≤ y) (hu : x+2*y ≤ 16*(L:ℤ)) (hl : 52*(L:ℤ) ≤ 4*x+2*y) :
    obs (4*L+s) (x,y) = obs s (x-8*(L:ℤ),y) := by
  by_cases he : s < 2*L
  · rw [empty_obs (by omega), empty_obs (by omega)]
  obtain ⟨r,rfl⟩ : ∃ r, s=2*L+r := ⟨s-2*L,by omega⟩
  have e := all_lane h (r:=r) (a:=x-12*(L:ℤ)) (y:=y) (by omega) (by unfold Domain; omega)
  change obs (6*L+r) (12*(L:ℤ)+(x-12*(L:ℤ)),y) =
    obs (2*L+r) (4*(L:ℤ)+(x-12*(L:ℤ)),y) at e
  rw [show 6*L+r=4*L+(2*L+r) by omega, show 12*(L:ℤ)+(x-12*(L:ℤ))=x by omega,
    show 4*(L:ℤ)+(x-12*(L:ℤ))=x-8*(L:ℤ) by omega] at e
  exact e

end AxisBase

namespace AxisBase
open BentCore BentCorner KProject

/-- For dyadic d at least 2, both B (current births) and H (the old contact
    state) in the axis sector copy the translated board throughout 0 ≤ s ≤ d.
    No assumption about the reset at d, or at any earlier scale. -/
theorem axis_pair (k : ℕ) (hk : 1 ≤ k) {d s : ℕ} (hd : d = 2^k) (ht : s ≤ d) {x y : ℤ}
    (hy : 0 ≤ y) (hu : x+2*y ≤ 4*(d:ℤ)) (hl : 13*(d:ℤ) ≤ 4*x+2*y) :
    obs (d+s) (x,y) = obs s (x-2*(d:ℤ),y) := by
  by_cases hf : k < 8
  · have he : d ∈ ([2,4,8,16,32,64,128] : List ℕ) := by
      rw [hd]; interval_cases k <;> decide
    exact AxisFinite.small he ht hy hu hl
  obtain ⟨j,rfl⟩ : ∃ j, k=j+2 := ⟨k-2,by omega⟩
  let L : ℕ := 2^j
  have eq : d=4*L := by rw [hd,pow_add,Nat.mul_comm]; rfl
  have h : Tame (2*L) := ⟨j+1,by omega,by unfold L; rw [pow_succ,Nat.mul_comm]⟩
  have v := axis_transfer (L:=L) (s:=s) (x:=x) (y:=y) h (by omega) hy (by omega) (by omega)
  rw [← eq, show 8*(L:ℤ)=2*(d:ℤ) by omega] at v
  exact v

/-- The birth component includes d=1, even though H differs at the axis
    endpoint (4,0) when d=s=1. -/
theorem axis_birth (k : ℕ) {d s : ℕ} (hd : d = 2^k) (ht : s ≤ d) {x y : ℤ}
    (hy : 0 ≤ y) (hu : x+2*y ≤ 4*(d:ℤ)) (hl : 13*(d:ℤ) ≤ 4*x+2*y) :
    (baseBH (d+s)).1 (x,y) = (baseBH s).1 (x-2*(d:ℤ),y) := by
  by_cases hk : 1 ≤ k
  · exact congrArg Prod.fst (axis_pair k hk hd ht hy hu hl)
  have he : d=1 := by rw [hd,show k=0 by omega,pow_zero]
  have hx : x=4 := by omega
  have hv : y=0 := by omega
  rw [he,hx,hv]
  have hz : s=0 ∨ s=1 := by omega
  rcases hz with rfl|rfl <;> decide +kernel

lemma excluded {k d : ℕ} (hd : d = 2^k)
    (hh : ∀ a b : ℤ, 0 ≤ b → b ≤ a → (baseBH d).1 (a,b) = true →
      a = 2*(d:ℤ) ∧ b = d)
    {x y : ℤ} (hy : 0 ≤ y) (hu : x+2*y < 4*(d:ℤ)) (hl : 13*(d:ℤ) ≤ 4*x+2*y) :
    (baseBH (2*d)).1 (x,y) ≠ true := by
  rw [two_mul,axis_birth k hd le_rfl hy hu.le hl]
  intro hb
  obtain ⟨a,b⟩ := hh _ _ hy (by omega) hb
  omega

end AxisBase

namespace AxisLink
open OMA.S_oeis_a319018 KBoard BentCore AxisBase

lemma adjacent (p q : ℤ × ℤ) : q ∈ nbrs p ↔ knightNeighbors p q := by
  rw [mem_nbrs']
  unfold knightNeighbors
  dsimp only
  omega

lemma gen_same (n : ℕ) (p : ℤ × ℤ) : p ∈ gen n ↔ p ∈ onCells (n+1) := by
  induction n generalizing p with
  | zero => simp [gen,onCells]
  | succ n ih =>
    rw [birth_iff]
    change (p ∈ gen n ∨ ((nbrs p).filter (fun q => q ∈ gen n)).card = 1) ↔
      (p ∈ onCells (n+1) ∨ ∃! q, q ∈ onCells (n+1) ∧ knightNeighbors p q)
    rw [ih p]
    apply or_congr Iff.rfl
    have mem (q : ℤ × ℤ) :
        q ∈ (nbrs p).filter (fun b => b ∈ gen n) ↔ q ∈ onCells (n+1) ∧ knightNeighbors p q := by
      rw [Finset.mem_filter,adjacent,ih,and_comm]
    rw [Finset.card_eq_one]
    constructor
    · rintro ⟨q,hq⟩
      refine ⟨q,(mem q).mp (by rw [hq]; simp),?_⟩
      intro r hr
      have h := (mem r).mpr hr
      rw [hq,Finset.mem_singleton] at h
      exact h
    · rintro ⟨q,hq,hu⟩
      refine ⟨q,?_⟩
      ext r
      rw [mem,Finset.mem_singleton]
      exact ⟨hu r,fun h => h.symm ▸ hq⟩

lemma birth_same {t : ℕ} (ht : 0 < t) (p : ℤ × ℤ) :
    (baseBH t).1 p = true ↔ p ∈ onCells (t+1) ∧ p ∉ onCells t := by
  rw [baseB_iff_new ht,Finset.mem_sdiff,gen_same,gen_same,show t-1+1=t by omega]


lemma birth {t : ℕ} (p : ℤ × ℤ) :
    (baseBH t).1 p = true ↔ p ∈ onCells (t+1) ∧ p ∉ onCells t := by
  by_cases ht : 0 < t
  · exact birth_same ht p
  have e : t=0 := by omega
  rw [e, (baseBH_spec 0).1 p]
  simp [gen,onCells]

/-- The full axis-copy assertion in the onCells convention.  No assumptions
    on earlier generations.  Includes the singleton at s=0. -/
theorem translated (k : ℕ) :
    let d : ℕ := 2^k
    ∀ s : ℕ, s ≤ d → ∀ x y : ℤ, 0 ≤ y → x+2*y ≤ 4*(d:ℤ) → 13*(d:ℤ) ≤ 4*x+2*y →
      ((x,y) ∈ onCells (d+s+1) ∧ (x,y) ∉ onCells (d+s) ↔
        (x-2*(d:ℤ),y) ∈ onCells (s+1) ∧ (x-2*(d:ℤ),y) ∉ onCells s) := by
  intro d s hs x y hy hu hl
  rw [←birth,←birth,axis_birth k (d:=d) rfl hs hy hu hl]

/-- The outer portion of the registered R2.H2, requiring the octant
    inclusion only at d. -/
theorem outer (k : ℕ) :
    let d : ℕ := 2^k
    (∀ a b : ℤ, 0 ≤ b → b ≤ a →
      ((a,b) ∈ onCells (d+1) ∧ (a,b) ∉ onCells d) → a = 2*(d:ℤ) ∧ b = d) →
    ∀ x y : ℤ, 0 ≤ y → x+2*y < 4*(d:ℤ) → 13*(d:ℤ) ≤ 4*x+2*y →
        ¬ ((x,y) ∈ onCells (2*d+1) ∧ (x,y) ∉ onCells (2*d)) := by
  intro d hr x y hy hu hl
  rw [←birth]
  exact excluded (k:=k) (d:=d) rfl
    (fun a b hg hl hb => hr a b hg hl ((birth _).mp hb)) hy hu hl

end AxisLink

/-! The inner sector bounded by the two downward knight rays from (3d,d/2).
    We compare the actual process with a single source inside a secondary
    exterior. A missing tip at the physical axis necessitates a short new cut. -/

namespace Middle
open AxisBase BentCore BentCorner BentBox BentPart3 BentExterior KProject

def window (pos : Bool) : CornerSpec := if pos then specHPPos else specHPNeg

def slice (pos c : Bool) : ℕ × ℕ :=
  packHPFromBoxNat pos (iterBox 48 (if c then copyBox0 else baseBox0))

def bits64 (pos c : Bool) : ℕ × ℕ :=
  let S := window pos
  iterCorner S.mask S.own S.moves 16 (slice pos c)

def probe (pos c : Bool) (x y : ℤ) :=
  let delta := if pos then y-x else y+x
  let i := y.toNat*34+delta.toNat
  ((bits64 pos c).1.testBit i,(bits64 pos c).2.testBit i)

lemma window_matches {T : ℕ} (h : Tame T) (pos c : Bool) {t : ℕ}
    (ht : 64 ≤ t) (hd : 32 ∣ t) :
    (window pos).Matches t (source T c t).1 (source T c t).2 (bits64 pos c) := by
  obtain ⟨k,hk,rfl⟩ := h
  let S := window pos
  have a : S.Matches t (source (2^k) c t).1 (source (2^k) c t).2
      (iterCorner S.mask S.own S.moves (t-48) (slice pos c)) := by
    cases pos
    · exact hp_matches_ge48 false hk c t (by omega)
    · exact hp_matches_ge48 true hk c t (by omega)
  have hcyc : iterCorner S.mask S.own S.moves (0+32) (slice pos c) =
      iterCorner S.mask S.own S.moves 0 (slice pos c) := by
    cases pos
    · exact hp_cycle_eq false c
    · exact hp_cycle_eq true c
  have hr := iterCorner_periodic (r:=0) (per:=32) (by decide) hcyc (t-48) (by omega)
  have rem : (t-48)%32 = 16 := by
    obtain ⟨j,hj⟩ := hd
    omega
  rw [Nat.sub_zero,rem] at hr
  rw [hr] at a
  exact a

lemma read_pos {T t : ℕ} (h : Tame T) (c : Bool) (ht : 64 ≤ t)
    (hd : 32 ∣ t) {x y : ℤ} (hw : 0 ≤ y ∧ y ≤ 20 ∧ 0 ≤ y-x ∧ y-x ≤ 26) :
    eye T c t ((t:ℤ)+x,y-2*(t:ℤ)) = probe true c x y := by
  have a := (window_matches h true c ht hd).2 y.toNat (y-x).toNat
    (show y.toNat ≤ 20 by omega) (show (y-x).toNat ≤ 26 by omega)
  have e : (window true).cellAt t y.toNat (y-x).toNat = ((t:ℤ)+x,y-2*(t:ℤ)) := by
    change specHPPos.cellAt _ _ _ = _
    unfold specHPPos CornerSpec.cellAt specHP
    apply Prod.ext <;> dsimp only <;> omega
  rw [e] at a
  exact Prod.ext a.1.symm a.2.symm

lemma read_neg {T t : ℕ} (h : Tame T) (c : Bool) (ht : 64 ≤ t)
    (hd : 32 ∣ t) {x y : ℤ} (hw : 0 ≤ y ∧ y ≤ 20 ∧ 0 ≤ y+x ∧ y+x ≤ 26) :
    eye T c t (-(t:ℤ)+x,2*(t:ℤ)-y) = probe false c x y := by
  have a := (window_matches h false c ht hd).2 y.toNat (y+x).toNat
    (show y.toNat ≤ 20 by omega) (show (y+x).toNat ≤ 26 by omega)
  have e : (window false).cellAt t y.toNat (y+x).toNat = (-(t:ℤ)+x,2*(t:ℤ)-y) := by
    change specHPNeg.cellAt _ _ _ = _
    unfold specHPNeg CornerSpec.cellAt specHP
    apply Prod.ext <;> dsimp only <;> omega
  rw [e] at a
  exact Prod.ext a.1.symm a.2.symm

def meets (x y : ℤ) : Prop :=
  (x = -1 ∧ y ≤ 10) ∨ (x = 0 ∧ 2 ≤ y ∧ y ≤ 10) ∨
  (x = 1 ∧ y ≠ 2) ∨ (x = 2 ∧ y ≠ 3)

instance (x y : ℤ) : Decidable (meets x y) := by unfold meets; infer_instance

def lensTest (i j : ℕ) : Bool :=
  let x := (i:ℤ)-1
  let y := (j:ℤ)+1
  let z := probe true true x y
  if x ≤ y then (!z.1 && (!decide (meets x y) || z.2)) else true

set_option maxHeartbeats 1650000 in
set_option maxRecDepth 4096 in
lemma lens_ok : ((List.range 4).all fun i => (List.range 11).all (lensTest i)) = true := by
  decide +kernel

lemma lens_fact (x y : ℤ) (hx : -1 ≤ x ∧ x ≤ 2) (hy : 1 ≤ y ∧ y ≤ 11)
    (hxy : x ≤ y) :
    (probe true true x y).1 = false ∧ (meets x y → (probe true true x y).2 = true) := by
  have c := List.all_eq_true.mp
    (List.all_eq_true.mp lens_ok (x+1).toNat (List.mem_range.mpr (by omega)))
    (y-1).toNat (List.mem_range.mpr (by omega))
  have eq : ((x+1).toNat:ℤ)-1=x := by omega
  have eq' : ((y-1).toNat:ℤ)+1=y := by omega
  simp only [lensTest,eq,eq',hxy,ite_true,Bool.and_eq_true,Bool.or_eq_true,
    Bool.not_eq_true',decide_eq_false_iff_not] at c
  exact ⟨c.1,fun hm => c.2.resolve_left (not_not.mpr hm)⟩

end Middle

namespace Middle
open AxisBase BentCore BentCorner BentBox BentPart3 BentExterior KProject

def atReal (L : ℕ) (p : Cell) : Cell :=
  (12*(L:ℤ)+p.1,p.2-2*(L:ℤ))

def atOld (L : ℕ) (p : Cell) : Cell :=
  (4*(L:ℤ)+p.1,2*(L:ℤ)+p.2)

def radius (L : ℕ) (p : Cell) := depth (2*L) (atOld L p)

def edge (L n : ℕ) (p : Cell) : Prop :=
  -2*(L:ℤ) < p.1 ∧ 2*(n:ℤ)-2*(L:ℤ)-8 ≤ p.2 ∧ p.2 < 2*(L:ℤ) ∧ radius L p ≤ 8

def orbitR (L n : ℕ) (p : Cell) := obs (6*L+n) (atReal L p)

lemma slide (L : ℕ) (p d : Cell) : atReal L (p+d) = atReal L p + d := by
  unfold atReal
  apply Prod.ext <;> dsimp only [Prod.fst_add,Prod.snd_add] <;> omega

lemma slide_old (L : ℕ) (p d : Cell) : atOld L (p+d) = atOld L p + d := by
  unfold atOld
  apply Prod.ext <;> dsimp only [Prod.fst_add,Prod.snd_add] <;> omega

lemma mirror (L n : ℕ) (p : Cell) :
    orbitR L n p = obs (6*L+n) (12*(L:ℤ)+p.1,|2*(L:ℤ)-p.2|) := by
  unfold orbitR atReal
  rcases le_total p.2 (2*(L:ℤ)) with hl|hl
  · rw [abs_of_nonneg (by omega : 0 ≤ 2*(L:ℤ)-p.2),
      show p.2-2*(L:ℤ)= -(2*(L:ℤ)-p.2) by omega, negYObs]
  rw [abs_of_nonpos (by omega : 2*(L:ℤ)-p.2 ≤ 0),
    show -(2*(L:ℤ)-p.2) = p.2-2*(L:ℤ) by omega]

lemma from_four {L : ℕ} (h : Tame (2*L)) {u y : ℤ} (hu : 0 < u) (hy : 0 < y) :
    obs (6*L) (8*(L:ℤ)+u,y) = eye (4*L) true (2*L) (u,y-4*(L:ℤ)) := by
  have h4 := (basic h).2.2
  rw [show 6*L=4*L+2*L by omega]
  apply from_tip h4
  · apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add] <;> omega
  · unfold depth
    dsimp only
    have hx := le_abs_self (8*(L:ℤ)+u)
    omega
  · unfold Solo
    dsimp only
    omega

lemma from_two {L : ℕ} (h : Tame (2*L)) (p : Cell) (hu : -2*(L:ℤ) ≤ p.1)
    (hy : p.2 < 2*(L:ℤ)) : orbitR L 0 p = obs (2*L) (atOld L p) := by
  have g := (basic h).1
  have e : 0 < 4*(L:ℤ)+p.1 := by omega
  rw [mirror,abs_of_nonneg (by omega : 0 ≤ 2*(L:ℤ)-p.2),Nat.add_zero,
    show 12*(L:ℤ)+p.1=8*(L:ℤ)+(4*(L:ℤ)+p.1) by omega,from_four h e (by omega),
    plane (basic h).2.2 (by omega) (by omega) (reg_pos e)]
  rw [show 2*(L:ℤ)-p.2-4*(L:ℤ)= -(2*(L:ℤ)+p.2) by omega,negYObs]; rfl

lemma lens {L : ℕ} (h : Tame (2*L)) (p : Cell) {x y : ℤ}
    (ex : 2*(L:ℤ)+p.1 = x) (ey : |2*(L:ℤ)-p.2| = y)
    (hx : -1 ≤ x ∧ x ≤ 2) (hy : 1 ≤ y ∧ y ≤ 11) (hxy : x ≤ y) :
    (orbitR L 0 p).1 = false ∧ (meets x y → (orbitR L 0 p).2 = true) := by
  obtain ⟨hl,hd,h4⟩ := basic h
  have eq : 12*(L:ℤ)+p.1=8*(L:ℤ)+(((2*L:ℕ):ℤ)+x) := by omega
  have hd2 : 32 ∣ 2*L := dvd_mul_of_dvd_right hd _
  rw [mirror,eq,ey,Nat.add_zero,from_four h (by omega) (by omega),
    show y-4*(L:ℤ)=y-2*((2*L:ℕ):ℤ) by omega,read_pos h4 true (by omega) hd2 (by omega)]
  exact lens_fact x y hx hy hxy

lemma border {L : ℕ} (h : Tame (2*L)) {n : ℕ} {p d : Cell}
    (hp : edge L n p) (hd : d ∈ knightList) (hx : (p+d).1 ≤ -2*(L:ℤ))
    (hy : (p+d).2 ≠ 2*(L:ℤ)) :
    (orbitR L 0 (p+d)).1 = false ∧
    ((orbitR L 0 p).2 = true ∨ (orbitR L 0 (p+d)).2 = true) := by
  obtain ⟨g,_,_⟩ := basic h
  obtain ⟨ha,hb,hc,he⟩ := hp
  obtain ⟨du,dv,dw⟩ := knight_delta hd
  have dx := abs_le.mp du
  have dy := abs_le.mp dv
  simp only [Prod.fst_add,Prod.snd_add] at hx hy
  let x := 2*(L:ℤ)+p.1
  let y := 2*(L:ℤ)-p.2
  let a := 2*(L:ℤ)+(p+d).1
  let b := |2*(L:ℤ)-(p+d).2|
  have i : 1 ≤ x ∧ x ≤ 2 := by unfold x; omega
  have j : 1 ≤ y ∧ y ≤ x+8 := by
    simp only [x,y,radius,depth,atOld,abs_eq_max_neg] at he ⊢
    omega
  have s : a=x+d.1 := by unfold a x; simp only [Prod.fst_add]; omega
  have t : b=|y-d.2| := by
    unfold b y
    simp only [Prod.snd_add]
    congr 1; omega
  have qx : -1 ≤ a ∧ a ≤ 0 := by unfold a; simp only [Prod.fst_add]; omega
  have nb : b ≠ 0 := by unfold b; simp only [Prod.snd_add,abs_eq_max_neg]; omega
  have qa : 1 ≤ b ∧ b ≤ 11 := by
    simp only [abs_eq_max_neg] at du dv dw t
    omega
  have u := lens h (p+d) (x:=a) (y:=b) rfl rfl (by omega) qa (by omega)
  refine ⟨u.1,?_⟩
  by_cases q : meets a b
  · exact Or.inr (u.2 q)
  have v : x ≤ y ∧ meets x y := by
    unfold meets at q ⊢
    simp only [abs_eq_max_neg] at du dv dw t
    omega
  exact Or.inl ((lens h p (x:=x) (y:=y) rfl (abs_of_pos (by change 0 < y; omega))
    (by omega) (by omega) v.1).2 v.2)

end Middle

namespace Middle
open KBoard AxisBase BentCore BentCorner BentBox BentPart3 BentExterior KProject

lemma axis_empty {t : ℕ} (ht : 0 < t) (p : Cell) (hy : p.2 = 0) :
    (baseBH t).1 p = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have g := (baseB_iff_new ht p).mp h
  rw [show t=t-1+1 by omega] at g
  simp only [Nat.add_sub_cancel] at g
  exact (off_lines g).1 hy

lemma tip {L : ℕ} (h : Tame (2*L)) {p : Cell} (hx : -2*(L:ℤ) < p.1)
    (hy : -2*(L:ℤ)-8 ≤ p.2) : tipB (2*L) (atOld L p) = originB p := by
  have hl := (basic h).1
  apply Bool.eq_iff_iff.mpr
  simp only [tipB,List.any_eq_true,originB,decide_eq_true_eq]
  rcases p with ⟨x,y⟩
  dsimp only at hx hy
  constructor
  · rintro ⟨d,hd,eq⟩
    simp only [knightList,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [atOld,Prod.mk.injEq,mul_neg,mul_one] at eq ⊢ <;> omega
  · intro e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    refine ⟨(2,1),by decide,?_⟩
    simp only [atOld,Prod.mk.injEq]
    omega

lemma first_now {L : ℕ} (h : Tame (2*L)) {p : Cell} (hx : -2*(L:ℤ) < p.1)
    (hy : -2*(L:ℤ)-8 ≤ p.2) (hb : p.2 < 2*(L:ℤ)) (hd : radius L p ≤ 14) :
    orbitR L 0 p = eye (2*L) true 0 p := by
  rw [from_two h p hx.le hb]
  have htip : (baseBH (2*L)).1 (atOld L p) = tipB (2*L) (atOld L p) := by
    obtain ⟨k,hk,he⟩ := h
    unfold radius at hd
    rw [he] at hd ⊢
    exact exterior_births_eq_tips hk _ hd
  have e : atOld L p = p+(2*((2*L:ℕ):ℤ),((2*L:ℕ):ℤ)) := by
    apply Prod.ext <;> simp only [atOld,Prod.fst_add,Prod.snd_add] <;> omega
  exact Prod.ext (htip.trans (tip h hx hy)) (congrArg (baseBH (2*L)).2 e)

lemma edge.prev {L n : ℕ} {p : Cell} (h : edge L (n+1) p) : edge L n p := by
  unfold edge at *; omega

lemma edge.old {L n : ℕ} {p : Cell} (h : Tame (2*L)) (hp : edge L n p) :
    orbitR L 0 p = eye (2*L) true 0 p := by
  obtain ⟨g,x,y,d⟩ := hp
  exact first_now h g (by omega) y (by omega)

lemma rise {L n r : ℕ} {p : Cell} (h : n ≤ r) (hp : (orbitR L n p).2 = true) :
    (orbitR L r p).2 = true :=
  evolve_H_mono originB originB (show 6*L+n ≤ 6*L+r by omega) (atReal L p) hp

lemma still {L n r : ℕ} {p : Cell} (h : n < r) (hp : (orbitR L n p).2 = true) :
    (orbitR L r p).1 = false :=
  evolve_B_false_of_H originB originB (show 6*L+n < 6*L+r by omega) (atReal L p) hp

lemma copy_far {L n : ℕ} {q : Cell}
    (f : q.1 < -2*(n:ℤ) ∨ 2*(n:ℤ) < q.2) :
    (copyBH (2*L) n).1 q = false := by
  apply Bool.eq_false_iff.mpr
  intro g
  have h := copyB_inD _ _ _ g
  have a := abs_le.mp h.1
  have b := abs_le.mp h.2.1
  omega

lemma step_inner {L n : ℕ} (h : Tame (2*L)) {p d : Cell} (hp : edge L (n+1) p)
    (hd : d ∈ knightList) (cold : (orbitR L n p).2 ≠ true)
    (hx : -2*(L:ℤ) < (p+d).1) (hy : (p+d).2 < 2*(L:ℤ))
    (hfar : 8 < radius L (p+d)) :
    (orbitR L n (p+d)).1 = (copyBH (2*L) n).1 (p+d) := by
  have hpd := hp.2.2.2
  have hcut : (baseBH (2*L)).2 (atOld L p) = true ∨
      (baseBH (2*L)).2 (atOld L (p+d)) = true := by
    unfold radius at hpd hfar
    rw [slide_old] at hfar ⊢
    obtain ⟨k,hk,he⟩ := h
    rw [he] at hpd hfar ⊢
    exact exterior_cut_edge (by omega) _ hpd d hd hfar
  have he : radius L (p+d) ≤ 14 := by
    have hs := (depth_step (T:=2*L) (p:=atOld L p) hd).1
    unfold radius at hpd ⊢
    rw [slide_old]
    omega
  have fy : -2*(L:ℤ)-8 ≤ (p+d).2 := by
    have g := hp.2.1
    have u := abs_le.mp (knight_delta hd).2.1
    rw [Prod.snd_add]; omega
  have initialQ := first_now h hx fy hy he
  by_cases hz : n=0
  · subst n
    exact congrArg Prod.fst initialQ
  rcases hcut with cp|cq
  · exfalso
    have ep := from_two h p hp.1.le hp.2.2.1
    exact cold (rise (Nat.zero_le _) ((congrArg Prod.snd ep).trans cp))
  have eq := from_two h (p+d) hx.le hy
  have hr : (orbitR L 0 (p+d)).2 = true := (congrArg Prod.snd eq).trans cq
  have hh : (copyBH (2*L) 0).2 (p+d) = true := (congrArg Prod.snd initialQ).symm.trans hr
  have hf : (copyBH (2*L) n).1 (p+d) = false :=
    evolve_B_false_of_H originB (fun q => (baseBH (2*L)).2 (q+(2*((2*L:ℕ):ℤ),((2*L:ℕ):ℤ))))
      (show 0 < n by omega) _ hh
  exact (still (by omega : 0 < n) hr).trans hf.symm

end Middle

namespace Middle
open KBoard AxisBase BentCore BentCorner BentBox BentPart3 BentExterior KProject

def Copy (L n : ℕ) (p : Cell) :=
  orbitR L n p = eye (2*L) true n p

lemma step_side {L n : ℕ} (h : Tame (2*L)) (hn : n < L) {p d : Cell}
    (hp : edge L (n+1) p) (hd : d ∈ knightList)
    (cold : (orbitR L n p).2 ≠ true)
    (hx : (p+d).1 ≤ -2*(L:ℤ)) (hy : (p+d).2 ≠ 2*(L:ℤ)) :
    (orbitR L n (p+d)).1 = (copyBH (2*L) n).1 (p+d) := by
  obtain ⟨e,g⟩ := border h hp hd hx hy
  rw [copy_far (Or.inl (by omega))]
  by_cases hz : n=0
  · subst n; exact e
  rcases g with v|v
  · exact (cold (rise (Nat.zero_le n) v)).elim
  exact still (Nat.pos_of_ne_zero hz) v

lemma step_back {L n : ℕ} (hn : n < L)
    (ih : ∀ p, edge L n p → Copy L n p)
    {p d : Cell} (hp : edge L (n+1) p) (hd : d ∈ knightList)
    (hx : -2*(L:ℤ) < (p+d).1) (hy : 2*(L:ℤ) < (p+d).2) :
    (orbitR L n (p+d)).1 = (copyBH (2*L) n).1 (p+d) := by
  have b := hp.2.2.1
  have f := abs_le.mp (knight_delta hd).2.1
  have y : (p+d).2 = 2*(L:ℤ)+1 := by rw [Prod.snd_add] at hy ⊢; omega
  let q : Cell := ((p+d).1,2*(L:ℤ)-1)
  have hq : edge L n q := by
    refine ⟨hx,?_,?_,?_⟩
    · dsimp [q]; omega
    · dsimp [q]; omega
    · unfold radius depth atOld q
      dsimp only
      have h4 := le_abs_self (2*(L:ℤ)+(2*(L:ℤ)-1))
      omega
  have e : orbitR L n (p+d) = orbitR L n q := by
    rw [mirror,mirror]
    unfold q
    dsimp only
    rw [y]
    congr 2
    simp only [abs_eq_max_neg]
    omega
  rw [e,show orbitR L n q = eye (2*L) true n q from ih _ hq]
  change (copyBH (2*L) n).1 q = _
  rw [copy_far (q:=q) (Or.inr (by dsimp only [q]; omega)),copy_far (q:=p+d) (Or.inr (by omega))]

lemma step_at {L n : ℕ} (h : Tame (2*L)) (hn : n < L)
    (ih : ∀ p, edge L n p → Copy L n p)
    {p d : Cell} (hp : edge L (n+1) p) (hd : d ∈ knightList)
    (cold : (orbitR L n p).2 ≠ true) :
    (orbitR L n (p+d)).1 = (copyBH (2*L) n).1 (p+d) := by
  by_cases he : (p+d).2 = 2*(L:ℤ)
  · rw [copy_far (Or.inr (by omega))]
    exact axis_empty (show 0 < 6*L+n by omega) (atReal L (p+d)) (sub_eq_zero.mpr he)
  by_cases hs : (p+d).1 ≤ -2*(L:ℤ)
  · exact step_side h hn hp hd cold hs he
  by_cases hr : 2*(L:ℤ) < (p+d).2
  · exact step_back hn ih hp hd (by omega) hr
  by_cases hw : 8 < radius L (p+d)
  · exact step_inner h hp hd cold (by omega) (by omega) hw
  have b := hp.2.1
  have e := abs_le.mp (knight_delta hd).2.1
  have ha : edge L n (p+d) := ⟨by omega,by rw [Prod.snd_add]; omega,by omega,by omega⟩
  exact congrArg Prod.fst (ih _ ha)

/-- Real evolution from time 6L agrees with the single secondary source,
    throughout a half exterior and for every elapsed time n up to L. -/
theorem primary {L : ℕ} (h : Tame (2*L)) :
    ∀ n, n ≤ L → ∀ p, edge L n p → Copy L n p := by
  intro n
  induction n with
  | zero => intro _ p hp; exact edge.old h hp
  | succ n ih =>
    intro hn p hp
    have ih' := ih (by omega)
    have eq := ih' p hp.prev
    let t := 6*L+n
    unfold Copy orbitR
    rw [← Nat.add_assoc]
    change (stepB (baseBH t).1 (baseBH t).2 (atReal L p),
            stepH (baseBH t).1 (baseBH t).2 (atReal L p)) =
           (stepB (copyBH (2*L) n).1 (copyBH (2*L) n).2 p,
            stepH (copyBH (2*L) n).1 (copyBH (2*L) n).2 p)
    apply update (congrArg Prod.snd eq)
    intro cold d hd
    have hc : (orbitR L n p).2 ≠ true := fun g => cold ((congrArg Prod.snd eq).symm.trans g)
    rw [← slide]
    exact step_at h (by omega) ih' hp hd hc

end Middle

namespace Middle
open KBoard AxisBase BentCore BentCorner BentBox BentPart3 BentExterior KProject

/-- In local coordinates, strictness on the right assigns the shared
    boundary to the already translated outer triangle. -/
def Inner (L : ℕ) (p : Cell) : Prop :=
  p.2 < 2*(L:ℤ) ∧ 0 ≤ 2*p.1+p.2 ∧ 2*p.1 < p.2

def Near (L : ℕ) (p : Cell) : Prop :=
  -2*(L:ℤ) < p.1 ∧ -8 ≤ p.2 ∧ p.2 < 2*(L:ℤ) ∧ -8 ≤ p.1+p.2

def foldY (L : ℕ) (q : Cell) : Cell :=
  (q.1,2*(L:ℤ)-|2*(L:ℤ)-q.2|)

def Cut (L : ℕ) (p q : Cell) : Prop :=
  (orbitR L L p).2 = true ∨ ((orbitR L L q).2 = true ∧ (orbitR L L q).1 = false)

lemma fold_obs {L n : ℕ} {q : Cell} :
    orbitR L n q = orbitR L n (foldY L q) := by
  rw [mirror,mirror]
  unfold foldY
  dsimp only
  rw [sub_sub_cancel,abs_abs]

lemma fold_id {L : ℕ} {q : Cell} (hq : q.2 ≤ 2*(L:ℤ)) : foldY L q = q := by
  unfold foldY
  rw [abs_of_nonneg (sub_nonneg.mpr hq),sub_sub_cancel]

lemma Inner.bound {L : ℕ} {p : Cell} (hp : Inner L p) :
    -(L:ℤ) < p.1 ∧ p.1 < L ∧ 0 < p.2 ∧ 0 < p.1+p.2 := by
  unfold Inner at hp; omega

lemma Inner.near {L : ℕ} {p : Cell} (hp : Inner L p) : Near L p := by
  have e := hp.bound
  unfold Inner at hp
  unfold Near; omega

lemma Near.get {L n : ℕ} {p : Cell} (hp : Near L p) (hn : n ≤ L) : edge L n p := by
  unfold Near at hp
  refine ⟨hp.1,by omega,hp.2.2.1,?_⟩
  unfold radius depth atOld
  dsimp only
  have hx := le_abs_self (4*(L:ℤ)+p.1)
  have hy := le_abs_self (2*(L:ℤ)+p.2)
  omega

lemma on_copy {L n : ℕ} (h : Tame (2*L)) (hn : n ≤ L) {p : Cell} (hp : Near L p) :
    orbitR L n p = eye (2*L) true n p :=
  primary h n hn _ (hp.get hn)

lemma on_real {L n : ℕ} (h : Tame (2*L)) (hn : 16 ≤ n) (hn' : n ≤ L)
    {p : Cell} (hp : Near L p) (hx : 0 < p.1) (hy : 0 ≤ 2*p.1+p.2) :
    orbitR L n p = obs n p :=
  (on_copy h hn' hp).trans (plane h hn hy (reg_pos hx))

lemma near_step {L : ℕ} {p d : Cell} (h : Tame (2*L))
    (hp : Inner L p) (hd : d ∈ knightList) (hy : (p+d).2 ≠ 2*(L:ℤ)) :
    Near L (foldY L (p+d)) := by
  have f := hp.bound
  have e := (basic h).1
  have hx := abs_le.mp (knight_delta hd).1
  have hv := abs_le.mp (knight_delta hd).2.1
  unfold Inner at hp
  simp only [Near,foldY,Prod.fst_add,Prod.snd_add,abs_eq_max_neg] at hy ⊢
  omega

lemma Cut.early {L n : ℕ} {p q : Cell} (hn : n < L)
    (g : (orbitR L n p).2 = true ∨ (orbitR L n q).2 = true) : Cut L p q :=
  g.imp (rise hn.le) (fun e => ⟨rise hn.le e,still hn e⟩)

lemma Cut.excludes {L n : ℕ} {p q : Cell} (hu : Cut L p q) (hn : L ≤ n)
    (cold : (orbitR L n p).2 ≠ true) : (orbitR L n q).1 = false := by
  rcases hu with e|⟨e,f⟩
  · exact (cold (rise hn e)).elim
  rcases hn.eq_or_lt with rfl|ht
  · exact f
  exact still ht e

end Middle

namespace Middle
open KBoard AxisBase BentCore BentCorner BentBox BentPart3 BentExterior KProject

def spot16 (p : Cell) := (iterBox 16 copyBox0).2.testBit (boxIdx p)

def tinyTest (i j : ℕ) : Bool :=
  let a := (i:ℤ)-8
  let b := (j:ℤ)+1
  if 0 ≤ 2*a+b ∧ 2*a < b then
    knightList.all fun d =>
      let x := a+d.1
      let y := b+d.2
      if 2*x+y < 0 ∨ y ≤ 2*x then spot16 (a,b) || spot16 (x,y) else true
  else true

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
lemma tips_meet : ((List.range 17).all fun i => (List.range 21).all (tinyTest i)) = true := by
  decide +kernel

lemma spot16_read {L : ℕ} (h : Tame (2*L)) {p : Cell}
    (hp : Near L p) (hh : |p.1| ≤ 10) (hv : |p.2| ≤ 23) (hf : spot16 p = true) :
    (orbitR L 16 p).2 = true := by
  rw [on_copy h (le_trans (by decide : 16 ≤ 64) (basic h).1) hp]
  obtain ⟨k,hk,he⟩ := h
  rw [he]
  have hin : inD 56 p := by unfold inD; omega
  have g := (copyBox_matches hk 16 (by decide)).2.2 p hin
  exact g.symm.trans hf

lemma tiny_cut {L : ℕ} (h : Tame (2*L)) {p d : Cell}
    (hp : Inner L p) (hd : d ∈ knightList) (hq : Near L (p+d))
    (ha : -8 ≤ p.1 ∧ p.1 ≤ 8) (ho : ¬ Inner L (p+d)) :
    Cut L p (p+d) := by
  have g := (basic h).1
  have hx := abs_le.mp (knight_delta hd).1
  have hy := abs_le.mp (knight_delta hd).2.1
  have hsum := (knight_delta hd).2.2
  have x' := neg_le_abs d.1
  have y' := neg_le_abs d.2
  have x := le_abs_self d.1
  have y := le_abs_self d.2
  have hq' := hq.2.2.1
  have hp' := hp.bound
  have hpc := hp.near
  unfold Inner at hp ho
  rw [Prod.snd_add] at hq'
  simp only [Prod.fst_add,Prod.snd_add] at ho
  have hout : 2*(p.1+d.1)+(p.2+d.2)<0 ∨ p.2+d.2≤2*(p.1+d.1) := by omega
  have hb : p.2 ≤ 21 := by omega
  have c := List.all_eq_true.mp
    (List.all_eq_true.mp tips_meet (p.1+8).toNat (List.mem_range.mpr (by omega)))
    (p.2-1).toNat (List.mem_range.mpr (by omega))
  have e : ((p.1+8).toNat:ℤ)-8=p.1 := by omega
  have f : ((p.2-1).toNat:ℤ)+1=p.2 := by omega
  simp only [tinyTest,e,f,hp.2,ite_true] at c
  have a := List.all_eq_true.mp c d hd
  simp only [hout,ite_true,Bool.or_eq_true] at a
  apply Cut.early (n:=16) (by omega)
  rcases a with a|a
  · exact Or.inl (spot16_read h hpc (by rw [abs_le]; omega) (by rw [abs_le]; omega) a)
  · exact Or.inr (spot16_read h hq (by rw [Prod.fst_add,abs_le]; omega) (by rw [Prod.snd_add,abs_le]; omega) a)

end Middle

namespace Middle
open KBoard AxisBase BentCore BentCorner BentBox BentPart3 BentExterior KProject

lemma left_cut {L : ℕ} (h : Tame (2*L)) {p d : Cell}
    (hp : Inner L p) (hd : d ∈ knightList) (hq : Near L (p+d))
    (ha : -(L:ℤ)+7 ≤ p.1 ∧ p.1 < -8) (ho : ¬ Inner L (p+d)) :
    Cut L p (p+d) := by
  let n := L-1
  have g := (basic h).1
  have hn : n < L := by unfold n; omega
  have hx := abs_le.mp (knight_delta hd).1
  have hy := abs_le.mp (knight_delta hd).2.1
  have hq' := hq.2.2.1
  have hp' := hp.bound
  have hpc := hp.near
  have hout : 2*(p+d).1+(p+d).2<0 := by
    unfold Inner at ho
    simp only [Prod.fst_add,Prod.snd_add] at ho hq' ⊢
    omega
  have hnb : isBadHole p = false := by
    unfold isBadHole
    rw [decide_eq_false_iff_not]
    rintro (e|e|e) <;> rw [e] at ha <;> dsimp only at ha <;> omega
  apply Cut.early hn
  rw [on_copy h hn.le hpc,on_copy h hn.le hq]
  obtain ⟨k,hk,he⟩ := h
  rw [he]
  have a := both_seal (q:=n) hk (by unfold n; omega) p (by unfold n; omega)
    hp.2.1 hnb d hd hout
  exact a.imp And.right And.right

lemma right_cut {L : ℕ} (h : Tame (2*L)) {p d : Cell}
    (hp : Inner L p) (hd : d ∈ knightList) (hq : Near L (p+d))
    (ha : 8 < p.1 ∧ p.1 ≤ (L:ℤ)-9) (ho : ¬ Inner L (p+d)) :
    Cut L p (p+d) := by
  let n := L-1
  have g := (basic h).1
  have hn : n < L := by unfold n; omega
  have ht : 16 ≤ n := by unfold n; omega
  have hx := abs_le.mp (knight_delta hd).1
  have hy := abs_le.mp (knight_delta hd).2.1
  have hq' := hq.2.2.1
  have hp' := hp.bound
  have hpc := hp.near
  have hpos : 0 < (p+d).1 := by rw [Prod.fst_add]; omega
  have hs : 0 ≤ 2*(p+d).1+(p+d).2 := by
    rw [Prod.fst_add,Prod.snd_add]; omega
  have hu : 0 ≤ 2*(p+d).1 + -(p+d).2 := by unfold Inner at ho; omega
  let v : Cell := (-d.1,d.2)
  have hv : v ∈ knightList := by
    simp only [knightList,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  let w := ((p+d).1,-(p+d).2)
  have hw : w + v = (p.1,-p.2) := by
    apply Prod.ext <;> simp only [w,v,Prod.fst_add,Prod.snd_add] <;> omega
  have hw' : w.1.natAbs+6 ≤ n := by
    simp only [w,n,Prod.fst_add]; omega
  have hu' : 2*(w + v).1+(w + v).2 < 0 := by
    rw [hw]
    have ht' := hp.2.2
    dsimp only
    omega
  apply Cut.early hn
  rw [on_real h ht hn.le hpc (by omega) hp.2.1,on_real h ht hn.le hq hpos hs]
  obtain ⟨k,hk,he⟩ := h
  have z := boundary_seal hk ht w hw' hpos.le hu (reg_pos hpos) v hv hu'
  rw [hw] at z
  rcases z with z|z
  · right
    exact ((baseBH_ny n _ _).2.symm.trans z.1)
  · left
    exact ((baseBH_ny n _ _).2.symm.trans z.1)

end Middle

namespace Middle
open KBoard AxisBase BentCore BentCorner BentBox BentPart3 BentExterior KProject

def EndFrom (s : Bool) (x y : ℤ) : Prop :=
  if s then -8 ≤ x ∧ x ≤ -1 ∧ 2*x+y < 0 else 1 ≤ x ∧ x ≤ 6 ∧ y ≤ 2*x

def EndTo (s : Bool) (x y : ℤ) : Prop :=
  if s then 0 ≤ 2*x+y else 2*x < y

instance (s : Bool) (x y : ℤ) : Decidable (EndFrom s x y) := by unfold EndFrom; infer_instance
instance (s : Bool) (x y : ℤ) : Decidable (EndTo s x y) := by unfold EndTo; infer_instance

def endTest (s : Bool) (i j : ℕ) : Bool :=
  let x := (i:ℤ)-8
  let y := (j:ℤ)+1
  if EndFrom s x y then knightList.all fun d =>
    let u := x+d.1
    let v := |y-d.2|
    if 0 < v ∧ EndTo s u v then
      let z := probe s (!s) u v
      (probe s (!s) x y).2 || (z.2 && !z.1)
    else true
  else true

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 4096 in
lemma endTest_ok : ([false,true].all fun s =>
    (List.range 15).all fun i => (List.range 15).all (endTest s i)) = true := by
  decide +kernel

lemma end_seal (s : Bool) (x y : ℤ) (d : Cell) (hd : d ∈ knightList)
    (hy : 1 ≤ y) (hf : EndFrom s x y) (hv : 0 < |y-d.2|)
    (hg : EndTo s (x+d.1) |y-d.2|) :
    (probe s (!s) x y).2 = true ∨
      ((probe s (!s) (x+d.1) |y-d.2|).2 = true ∧ (probe s (!s) (x+d.1) |y-d.2|).1 = false) := by
  have span : -8 ≤ x ∧ x ≤ 6 ∧ y ≤ 15 := by
    cases s <;> simp only [EndFrom,Bool.false_eq_true,↓reduceIte] at hf <;> omega
  have h := List.all_eq_true.mp endTest_ok s (by cases s <;> decide)
  have c := List.all_eq_true.mp
    (List.all_eq_true.mp h (x+8).toNat (List.mem_range.mpr (by omega)))
    (y-1).toNat (List.mem_range.mpr (by omega))
  have eq : ((x+8).toNat:ℤ)-8=x := by omega
  have eq' : ((y-1).toNat:ℤ)+1=y := by omega
  simp only [endTest,eq,eq',hf,ite_true] at c
  have a := List.all_eq_true.mp c d hd
  simpa only [hv,hg,and_self,ite_true,Bool.or_eq_true,Bool.and_eq_true,
    Bool.not_eq_true'] using a

end Middle

namespace Middle
open KBoard AxisBase BentCore BentCorner BentBox BentPart3 BentExterior KProject

def translate (L : ℕ) (s : Bool) (x y : ℤ) : Cell :=
  ((if s then (L:ℤ) else -(L:ℤ))+x,2*(L:ℤ)-y)

def Window (s : Bool) (x y : ℤ) : Prop :=
  0 < y ∧ y ≤ 20 ∧ (if s then 0 ≤ y-x ∧ y-x ≤ 26 else 0 ≤ y+x ∧ y+x ≤ 26)

lemma end_read {L : ℕ} (h : Tame (2*L)) (s : Bool) {x y : ℤ}
    (hp : Near L (translate L s x y)) (hw : Window s x y) :
    orbitR L L (translate L s x y) = probe s (!s) x y := by
  obtain ⟨hl,hd,_⟩ := basic h
  cases s
  · simp only [Window,Bool.false_eq_true,↓reduceIte] at hw
    rw [on_copy h le_rfl hp]
    exact read_neg h true hl hd ⟨hw.1.le,hw.2⟩
  · simp only [Window,↓reduceIte] at hw
    rw [on_real h (by omega) le_rfl hp
      (by simp only [translate,↓reduceIte]; omega)
      (by simp only [translate,↓reduceIte]; omega)]
    change obs L ((L:ℤ)+x,2*(L:ℤ)-y) = _
    rw [show 2*(L:ℤ)-y= -(y-2*(L:ℤ)) by omega,negYObs]
    exact read_pos h false hl hd ⟨hw.1.le,hw.2⟩

lemma split_window (s : Bool) {x y : ℤ} {d : Cell} (hd : d ∈ knightList)
    (hy : 1 ≤ y) (hf : EndFrom s x y) (hv : 0 < |y-d.2|) :
    Window s x y ∧ Window s (x+d.1) |y-d.2| := by
  obtain ⟨ex,ey,es⟩ := knight_delta hd
  have px := le_abs_self d.1
  have nx := neg_le_abs d.1
  have py := le_abs_self d.2
  have ny := neg_le_abs d.2
  cases s <;> simp only [Window,EndFrom,Bool.false_eq_true,↓reduceIte,abs_eq_max_neg] at hf hv ⊢ <;> omega

lemma end_cut {L : ℕ} (h : Tame (2*L)) (s : Bool) {p d : Cell} {x y : ℤ}
    (hd : d ∈ knightList) (hp : Near L p) (hq : Near L (foldY L (p+d)))
    (eq : p = translate L s x y) (hy : 1 ≤ y)
    (hf : EndFrom s x y) (hv : 0 < |y-d.2|) (hg : EndTo s (x+d.1) |y-d.2|) :
    Cut L p (foldY L (p+d)) := by
  have ef : foldY L (p+d) = translate L s (x+d.1) |y-d.2| := by
    rw [eq]
    apply Prod.ext <;> simp only [foldY,translate,Prod.fst_add,Prod.snd_add]
    · omega
    rw [show 2*(L:ℤ) - (2*(L:ℤ)-y+d.2) = y-d.2 by omega]
  obtain ⟨k,j⟩ := split_window s hd hy hf hv
  unfold Cut
  rw [ef] at hq ⊢
  rw [eq] at hp ⊢
  rw [end_read h s hp k,end_read h s hq j]
  exact end_seal s x y d hd hy hf hv hg

end Middle

namespace Middle
open KBoard AxisBase BentCore BentCorner BentBox BentPart3 BentExterior KProject

/-- All edges leaving the middle triangle are closed at elapsed time L.
    A mark of the outside endpoint at that exact instant needs an extra
    check that the outside endpoint has no birth at that instant. -/
theorem every_cut {L : ℕ} (h : Tame (2*L)) {p d : Cell}
    (hp : Inner L p) (hd : d ∈ knightList) (hy : (p+d).2 ≠ 2*(L:ℤ))
    (ho : ¬ Inner L (foldY L (p+d))) : Cut L p (foldY L (p+d)) := by
  have hq := near_step h hp hd hy
  have g := (basic h).1
  have hx := abs_le.mp (knight_delta hd).1
  have hv := abs_le.mp (knight_delta hd).2.1
  have hp' := hp.bound
  have hv' : 0 < |2*(L:ℤ)-p.2-d.2| := by
    rw [Prod.snd_add] at hy
    simp only [abs_eq_max_neg]; omega
  have f : 1 ≤ 2*(L:ℤ)-p.2 := by have := hp.1; omega
  have out : 2*(p.1+d.1)+(2*(L:ℤ)-|2*(L:ℤ)-p.2-d.2|)<0 ∨
      2*(L:ℤ)-|2*(L:ℤ)-p.2-d.2| ≤ 2*(p.1+d.1) := by
    have e := hq.2.2.1
    simp only [Inner,foldY,Prod.fst_add,Prod.snd_add,
      show 2*(L:ℤ)-(p.2+d.2)=2*(L:ℤ)-p.2-d.2 by omega] at e ho
    omega
  by_cases lo : p.1 < -(L:ℤ)+7
  · refine end_cut h false (x:=p.1+L) hd hp.near hq ?_ f ?_ hv' ?_
    · apply Prod.ext <;> simp only [translate,Bool.false_eq_true,↓reduceIte] <;> omega
    · have := hp.2.1
      simp only [EndFrom,Bool.false_eq_true,↓reduceIte]; omega
    · simp only [EndTo,Bool.false_eq_true,↓reduceIte]
      simp only [abs_eq_max_neg] at out ⊢; omega
  by_cases hi : (L:ℤ)-9 < p.1
  · refine end_cut h true (x:=p.1-L) hd hp.near hq ?_ f ?_ hv' ?_
    · apply Prod.ext <;> simp only [translate,↓reduceIte] <;> omega
    · have := hp.2.2
      simp only [EndFrom,↓reduceIte]; omega
    · simp only [EndTo,↓reduceIte]
      simp only [abs_eq_max_neg] at out ⊢; omega
  have eq : (p+d).2 ≤ 2*(L:ℤ) := by
    rw [Prod.snd_add]
    simp only [abs_eq_max_neg] at out
    omega
  rw [fold_id eq] at ho hq ⊢
  by_cases xl : p.1 < -8
  · exact left_cut h hp hd hq ⟨not_lt.mp lo,xl⟩ ho
  by_cases xr : 8 < p.1
  · exact right_cut h hp hd hq ⟨xr,not_lt.mp hi⟩ ho
  exact tiny_cut h hp hd hq (by omega) ho

end Middle

namespace Middle
open KBoard AxisBase BentCore BentCorner BentBox BentPart3 BentExterior KProject

lemma reflect (t : ℕ) (x y : ℤ) :
    (baseBH t).1 (x,y) = (baseBH t).1 (max |x| |y|, min |x| |y|) := by
  have ax : (baseBH t).1 (x,y) = (baseBH t).1 (|x|,y) := by
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx]; exact (baseBH_nx t x y).1.symm
  have ay : (baseBH t).1 (|x|,y) = (baseBH t).1 (|x|,|y|) := by
    rcases le_total 0 y with hy|hy
    · rw [abs_of_nonneg hy]
    · rw [abs_of_nonpos hy]; exact (baseBH_ny t |x| y).1.symm
  rw [ax,ay]
  rcases le_total |x| |y| with h|h
  · rw [max_eq_right h,min_eq_left h]
    exact (baseBH_sw t _ _).1
  rw [max_eq_left h,min_eq_right h]


def ResetAt (t : ℕ) := ∀ a b : ℤ, 0 ≤ b → b ≤ a → (baseBH t).1 (a,b) = true →
    a = 2*(t:ℤ) ∧ b = t

lemma inner_copy {L n : ℕ} (h : Tame (2*L)) (hn : 16 ≤ n) (ht : n ≤ L)
    {p : Cell} (hp : Inner L p) : (orbitR L n p).1 = (baseBH n).1 p := by
  rw [on_copy h ht hp.near]
  obtain ⟨k,hk,he⟩ := h
  rw [he]
  exact (plane_copy hk n hn p hp.2.1).1.symm

lemma inner_reset {L : ℕ} (h : Tame (2*L)) (hr : ResetAt L) {p : Cell} (hp : Inner L p) :
    (orbitR L L p).1 = false := by
  have g := (basic h).1
  rw [inner_copy h (by omega) le_rfl hp]
  change (baseBH L).1 (p.1,p.2) = false
  rw [reflect]
  apply Bool.eq_false_iff.mpr
  intro e
  have t := (hr _ _ (by simp only [abs_eq_max_neg]; omega) (by omega) e).1
  have b := hp.bound
  have c := hp.1
  simp only [abs_eq_max_neg] at t
  omega

lemma from_parent {L n : ℕ} {p : Cell} (hb : (orbitR L (n+1) p).1 = true) :
    (orbitR L n p).2 ≠ true ∧ ∃ d ∈ knightList, (orbitR L n (p+d)).1 = true := by
  rw [orbitR,←Nat.add_assoc] at hb
  change stepB (baseBH (6*L+n)).1 (baseBH (6*L+n)).2 (atReal L p) = true at hb
  simp only [stepB,hitCount,Bool.and_eq_true,Bool.not_eq_true'] at hb
  refine ⟨Bool.eq_false_iff.mp hb.1,?_⟩
  have hlen : 0 < (knightList.filter (fun d => (baseBH (6*L+n)).1 (atReal L p+d))).length :=
    by rw [of_decide_eq_true hb.2]; decide
  obtain ⟨d,hd⟩ := List.exists_mem_of_length_pos hlen
  rw [List.mem_filter] at hd
  refine ⟨d,hd.1,?_⟩
  rw [orbitR,slide]
  exact hd.2

/-- No later birth in the middle. This only uses the reset at L.
    The no-entry assertion is geometric and does not assume any
    later reset or any inductive minimal-counterexample hypothesis. -/
theorem quiet {L : ℕ} (h : Tame (2*L)) (hr : ResetAt L) :
    ∀ n, L ≤ n → ∀ p, Inner L p → (orbitR L n p).1 = false := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact fun _ hp => inner_reset h hr hp
  | succ n hn ih =>
    intro p hp
    apply Bool.eq_false_iff.mpr
    intro hb
    obtain ⟨cold,d,hd,hot⟩ := from_parent hb
    by_cases hy : (p+d).2 = 2*(L:ℤ)
    · have g := (basic h).1
      have e : (orbitR L n (p+d)).1 = false :=
        axis_empty (by omega : 0 < 6*L+n) (atReal L (p+d)) (sub_eq_zero.mpr hy)
      exact Bool.false_ne_true (e.symm.trans hot)
    rw [fold_obs (q:=p+d)] at hot
    by_cases hq : Inner L (foldY L (p+d))
    · exact Bool.false_ne_true ((ih _ hq).symm.trans hot)
    exact Bool.false_ne_true (((every_cut h hp hd hy hq).excludes hn cold).symm.trans hot)

end Middle

namespace Middle
open OMA.S_oeis_a319018 BentCore KProject AxisBase AxisLink

/-- At every time from 7L onwards, the middle triangle is silent
    if there was an octant reset at L. L is a power of two at least 64. -/
theorem middle_silent {L : ℕ} (h : Tame (2*L))
    (hr : ∀ a b : ℤ, 0 ≤ b → b ≤ a →
      ((a,b) ∈ onCells (L+1) ∧ (a,b) ∉ onCells L) → a = 2*(L:ℤ) ∧ b = L) :
    ∀ t : ℕ, 7*L ≤ t → ∀ x y : ℤ, 0 < y → 22*(L:ℤ) ≤ 2*x-y → 2*x+y < 26*(L:ℤ) →
      ¬ ((x,y) ∈ onCells (t+1) ∧ (x,y) ∉ onCells t) := by
  intro t ht x y hy hlo hhi
  let p : BentCore.Cell := (x-12*(L:ℤ),2*(L:ℤ)-y)
  have hp : Inner L p := by unfold Inner p; dsimp only; omega
  have r : ResetAt L := fun a b h1 h2 h3 => hr a b h1 h2 ((birth _).mp h3)
  have e := quiet h r (t-6*L) (by omega) p hp
  rw [mirror,show 6*L+(t-6*L)=t by omega,
    show 12*(L:ℤ)+p.1=x by dsimp only [p]; omega,
    show 2*(L:ℤ)-p.2=y by dsimp only [p]; omega,abs_of_pos hy] at e
  rw [←birth]
  exact Bool.eq_false_iff.mp e

/-- The union of the middle and outer sectors. Only the resets at d
    and d/4 are used. -/
theorem extended {k : ℕ} (hk : 8 ≤ k) :
    let d : ℕ := 2^k
    (∀ j : ℕ, j = k ∨ j+2 = k → ∀ a b : ℤ, 0 ≤ b → b ≤ a →
      ((a,b) ∈ onCells (2^j+1) ∧ (a,b) ∉ onCells (2^j)) →
      a = 2*↑(2^j:ℕ) ∧ b = ↑(2^j:ℕ)) →
    ∀ x y : ℤ, 0 < y → x+2*y < 4*(d:ℤ) → 11*(d:ℤ) ≤ 4*x-2*y →
      ¬ ((x,y) ∈ onCells (2*d+1) ∧ (x,y) ∉ onCells (2*d)) := by
  intro d hr x y hy hu hl
  by_cases he : 13*(d:ℤ) ≤ 4*x+2*y
  · exact outer k (hr k (Or.inl rfl)) x y hy.le hu he
  let j := k-2
  let L : ℕ := 2^j
  have e : j+2=k := by unfold j; omega
  have h : Tame (2*L) := ⟨j+1,by omega,by unfold L; rw [pow_succ,Nat.mul_comm]⟩
  have ed : d=4*L := by unfold d L; rw [←e,pow_add,Nat.mul_comm]; rfl
  exact middle_silent h (hr j (Or.inr e)) _ (by omega) x y hy (by omega) (by omega)

end Middle

namespace CoreZone
open KBoard AxisBase BentCore BentCorner BentBox BentPart3 BentExterior KProject Middle

/- Coordinates relative to the tip at 4L, with birth and contact
    state read after 2L further steps. -/
def site (L : ℕ) (p : Cell) : Cell := (8*(L:ℤ)+p.1,4*(L:ℤ)+p.2)

def board (L n : ℕ) (p : Cell) := obs (6*L+n) (site L p)

def Guard (u v : Bool × Bool) := u.2 = true ∨ (v.2 = true ∧ v.1 = false)

def Box (L : ℕ) (p : Cell) :=
  -8 ≤ p.1 ∧ -4*(L:ℤ) < p.2 ∧ p.2 ≤ 2

def Center (L : ℕ) (p : Cell) :=
  0 ≤ 2*p.1 + p.2 ∧ p.1 ≤ -2*p.2 ∧ 8 < depth (2*L) p

def face (p : Cell) : Cell := (-p.2,-p.1)

lemma flip_obs (t : ℕ) (p : Cell) : obs t (face p) = obs t p := by
  have hx : obs t (-p.1,p.2) = obs t (p.1,p.2) :=
    Prod.ext (baseBH_nx _ _ _).1 (baseBH_nx _ _ _).2
  rw [face,swapObs,negYObs,hx]

lemma face_step (p d : Cell) : face p + face d = face (p+d) := by
  apply Prod.ext <;> simp only [face,Prod.fst_add,Prod.snd_add,neg_add]

lemma face_move {d : Cell} (hd : d ∈ knightList) : face d ∈ knightList := by
  simp only [knightList,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

lemma site_step (L : ℕ) (p d : Cell) : site L (p+d) = site L p + d := by
  apply Prod.ext <;> simp only [site,Prod.fst_add,Prod.snd_add,add_assoc]

lemma Center.span {L : ℕ} {p : Cell} (hp : Center L p) :
    0 ≤ p.1 ∧ p.2 ≤ 0 ∧ p.1+9 ≤ 4*(L:ℤ) ∧ 9 ≤ 4*(L:ℤ)+p.2 ∧
      p.1-p.2+9 ≤ 6*(L:ℤ) := by
  simp only [Center,depth,abs_eq_max_neg] at hp
  omega

lemma Center.adj {L : ℕ} {p d : Cell} (hp : Center L p) (hd : d ∈ knightList) :
    Box L (p+d) ∧ (p+d).1 < 4*(L:ℤ) := by
  have g := hp.span
  have e := abs_le.mp (knight_delta hd).1
  have f := abs_le.mp (knight_delta hd).2.1
  simp only [Box,Prod.fst_add,Prod.snd_add]
  omega

lemma Center.here {L : ℕ} {p : Cell} (hp : Center L p) : Box L p := by
  have g := hp.span
  unfold Box
  omega

lemma Box.only {L : ℕ} {p : Cell} (hp : Box L p) (h : Tame (2*L)) :
    NoOther (4*L) (2*L) p := by
  have g := (basic h).1
  unfold Box at hp
  intro m hm hne hin
  simp only [knightList,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [inD,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
      abs_eq_max_neg,mul_one,mul_neg] at hin <;> first | exact hne rfl | omega

lemma Box.initial {L : ℕ} {p : Cell} (hp : Box L p) (h : Tame (2*L)) :
    board L 0 p = eye (4*L) true (2*L) p := by
  have hd : depth (4*L) (site L p) ≤ 8 := by
    have hx := hp.1
    simp only [depth,site,abs_eq_max_neg]; omega
  have a : site L p = p+(2*((4*L:ℕ):ℤ),((4*L:ℕ):ℤ)) := by
    apply Prod.ext <;> simp only [site,Prod.fst_add,Prod.snd_add] <;> omega
  have s := hp.only h
  unfold board
  rw [show 6*L+0=4*L+2*L by omega]
  obtain ⟨k,hk,he⟩ := (basic h).2.2
  rw [he] at hd a s ⊢
  rw [a] at hd ⊢
  have hv := actual_eq_virt_exterior hk (2*L) _ hd
  have hc := quiet_copy (2^k) (2*L) p s
  exact Prod.ext (hv.1.trans hc.1) (hv.2.trans hc.2)

lemma Box.base {L : ℕ} {p : Cell} (hp : Box L p) (h : Tame (2*L))
    (hl : 0 ≤ 2*p.1+p.2) : board L 0 p = obs (2*L) p := by
  have g := (basic h).1
  have hy := hp.2.2
  have hr : isBadHole p = false := by
    unfold isBadHole
    rw [decide_eq_false_iff_not]
    rintro (e|e|e) <;> rw [e] at hy <;> dsimp only at hy <;> omega
  exact (hp.initial h).trans (plane (basic h).2.2 (by omega) hl hr)

end CoreZone

namespace CoreZone
open KBoard AxisBase BentCore BentCorner BentBox BentPart3 BentExterior KProject Middle

def capTest (c : Bool) (i j : ℕ) : Bool :=
  let x := (i:ℤ)-6
  let y := (j:ℤ)+9
  if 0 ≤ 2*x+y ∧ 2*x+y ≤ 4 then knightList.all fun d =>
    let u := x+d.1
    let v := y+d.2
    if 2*u+v < 0 then
      let z := probe true c u v
      (probe true c x y).2 || (z.2 && !z.1)
    else true
  else true

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
lemma cap_ok : ([false,true].all fun c =>
    (List.range 4).all fun i => (List.range 8).all (capTest c i)) = true := by
  decide +kernel

lemma cap_cut (c : Bool) (x y : ℤ) (d : Cell) (hd : d ∈ knightList)
    (hx : -6 ≤ x) (hy : 9 ≤ y) (hf : 0 ≤ 2*x+y) (hg : 2*(x+d.1)+(y+d.2)<0) :
    Guard (probe true c x y) (probe true c (x+d.1) (y+d.2)) := by
  obtain ⟨ex,ey,es⟩ := knight_delta hd
  have px := neg_le_abs d.1
  have py := neg_le_abs d.2
  have span : x ≤ -3 ∧ y ≤ 16 ∧ 2*x+y ≤ 4 := by omega
  have h := List.all_eq_true.mp cap_ok c (by cases c <;> decide)
  have a := List.all_eq_true.mp
    (List.all_eq_true.mp h (x+6).toNat (List.mem_range.mpr (by omega)))
    (y-9).toNat (List.mem_range.mpr (by omega))
  have e : ((x+6).toNat:ℤ)-6=x := by omega
  have f : ((y-9).toNat:ℤ)+9=y := by omega
  have w : 0 ≤ 2*x+y ∧ 2*x+y ≤ 4 := ⟨hf,span.2.2⟩
  simp only [capTest,e,f,w,ite_true] at a
  have v := List.all_eq_true.mp a d hd
  unfold Guard
  simpa only [hg,ite_true,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true'] using v

lemma early {L : ℕ} (h : Tame (2*L)) (c : Bool) {p d : Cell}
    (hd : d ∈ knightList) (hx : 0 ≤ p.1) (hy : p.2 ≤ 0)
    (hs : 0 ≤ 2*p.1+p.2) (he : 2*(p+d).1+(p+d).2<0)
    (hn : p.1+7 ≤ 2*(L:ℤ)) :
    Guard (eye (4*L) c (2*L) p) (eye (4*L) c (2*L) (p+d)) := by
  have g := (basic h).1
  let t := 2*L-1
  have ht : 16 ≤ t := by unfold t; omega
  have hle : t < 2*L := by unfold t; omega
  have hh : (source (4*L) c t).2 p = true ∨ (source (4*L) c t).2 (p+d) = true := by
    obtain ⟨k,hk,heq⟩ := (basic h).2.2
    have a := boundary_seal hk ht p (by unfold t; omega) hx hs
      (regular_of_le (by omega)) d hd he
    rw [heq]
    cases c
    · exact a.imp And.left And.left
    · exact a.imp And.right And.right
  have z (q : Cell) (h0 : (source (4*L) c t).2 q = true) :
      (source (4*L) c (2*L)).2 q = true ∧ (source (4*L) c (2*L)).1 q = false := by
    cases c
    · exact ⟨evolve_H_mono originB originB hle.le q h0,
        evolve_B_false_of_H originB originB hle q h0⟩
    · let C := fun u => (baseBH (4*L)).2 (u+(2*((4*L:ℕ):ℤ),((4*L:ℕ):ℤ)))
      exact ⟨evolve_H_mono originB C hle.le q h0,evolve_B_false_of_H originB C hle q h0⟩
  exact hh.imp (fun a => (z _ a).1) (z _)

end CoreZone

namespace CoreZone
open KBoard AxisBase BentCore BentCorner BentBox BentPart3 BentExterior KProject Middle

lemma shear {L : ℕ} (h : Tame (2*L)) (c : Bool) {p d : Cell}
    (hd : d ∈ knightList) (hx : 0 ≤ p.1) (hy : p.2 ≤ 0) (hm : 9 ≤ 4*(L:ℤ)+p.2)
    (hs : 0 ≤ 2*p.1+p.2) (he : 2*(p+d).1+(p+d).2<0) :
    Guard (eye (4*L) c (2*L) p) (eye (4*L) c (2*L) (p+d)) := by
  by_cases ht : p.1+7 ≤ 2*(L:ℤ)
  · exact early h c hd hx hy hs he ht
  obtain ⟨g,f,h4⟩ := basic h
  have dg : 32 ∣ 2*L := dvd_mul_of_dvd_right f _
  let x := p.1-2*(L:ℤ)
  let y := p.2+4*(L:ℤ)
  have hx' : -6 ≤ x := by unfold x; omega
  have hy' : 9 ≤ y := by unfold y; omega
  have hxy : 0 ≤ 2*x+y := by unfold x y; omega
  have ho : 2*(x+d.1)+(y+d.2)<0 := by
    rw [Prod.fst_add,Prod.snd_add] at he
    unfold x y; omega
  have a := cap_cut c x y d hd hx' hy' hxy ho
  obtain ⟨u,v,w⟩ := knight_delta hd
  have c1 := neg_le_abs d.1
  have c2 := neg_le_abs d.2
  have c3 := le_abs_self d.1
  have c4 := le_abs_self d.2
  have pi := read_pos h4 c (t:=2*L) (by omega) dg (x:=x) (y:=y) (by omega)
  have qi := read_pos h4 c (t:=2*L) (by omega) dg (x:=x+d.1) (y:=y+d.2) (by omega)
  have eq : (((2*L:ℕ):ℤ)+x,y-2*((2*L:ℕ):ℤ))=p := by
    apply Prod.ext <;> dsimp only [x,y] <;> omega
  have er : (((2*L:ℕ):ℤ)+(x+d.1),y+d.2-2*((2*L:ℕ):ℤ))=p+d := by
    apply Prod.ext <;> simp only [x,y,Prod.fst_add,Prod.snd_add] <;> omega
  rw [eq] at pi
  rw [er] at qi
  rw [pi,qi]
  exact a

lemma off_tip {L : ℕ} (h : Tame (2*L)) (hr : ResetAt (2*L)) {p : Cell}
    (hp : Box L p) (hx : p.1 < 4*(L:ℤ)) (hg : 0 ≤ 2*p.1+p.2) :
    (board L 0 p).1 = false := by
  rw [hp.base h hg]
  have l := (basic h).1
  change (baseBH (2*L)).1 (p.1,p.2) = false
  rw [Middle.reflect]
  apply Bool.eq_false_iff.mpr
  intro e
  have t := (hr _ _ (by simp only [abs_eq_max_neg]; omega) (by omega) e).1
  unfold Box at hp
  simp only [abs_eq_max_neg] at t
  omega

lemma center_cut {L : ℕ} (h : Tame (2*L)) (hr : ResetAt (2*L)) {p d : Cell}
    (hp : Center L p) (hd : d ∈ knightList) (ho : ¬Center L (p+d)) :
    Guard (board L 0 p) (board L 0 (p+d)) := by
  have b := hp.span
  obtain ⟨hq,hx⟩ := hp.adj hd
  by_cases lo : 2*(p+d).1+(p+d).2 < 0
  · rw [hp.here.initial h,hq.initial h]
    exact shear h true hd b.1 b.2.1 b.2.2.2.1 hp.1 lo
  have e := not_lt.mp lo
  by_cases hi : -2*(p+d).2 < (p+d).1
  · rw [hp.here.base h hp.1,hq.base h e,←flip_obs _ p,←flip_obs _ (p+d),←face_step]
    have g := hp.2.1
    apply shear h false (face_move hd)
    all_goals first | rw [face_step]; simp only [face]; omega | simp only [face]; omega
  have z := off_tip h hr hq hx e
  unfold Guard
  rw [z,hp.here.base h hp.1,hq.base h e]
  simp only [and_true]
  have fq : depth (2*L) (p+d) ≤ 8 := by unfold Center at ho; omega
  have fp := hp.2.2
  obtain ⟨k,hk,eq⟩ := h
  rw [eq] at fq fp ⊢
  have u := exterior_cut_edge (by omega : 3 ≤ k) (p+d) fq (-d) (knightList_neg hd)
    (by rw [add_neg_cancel_right]; exact fp)
  rw [add_neg_cancel_right] at u
  exact u.symm

end CoreZone

namespace CoreZone
open KBoard AxisBase BentCore BentCorner BentBox BentPart3 BentExterior KProject Middle

lemma before {L n : ℕ} {p : Cell} (hb : (board L (n+1) p).1 = true) :
    (board L n p).2 ≠ true ∧ ∃ d ∈ knightList, (board L n (p+d)).1 = true := by
  rw [board,←Nat.add_assoc] at hb
  change stepB (baseBH (6*L+n)).1 (baseBH (6*L+n)).2 (site L p) = true at hb
  simp only [stepB,hitCount,Bool.and_eq_true,Bool.not_eq_true'] at hb
  refine ⟨Bool.eq_false_iff.mp hb.1,?_⟩
  have hlen : 0 < (knightList.filter (fun d => (baseBH (6*L+n)).1 (site L p+d))).length :=
    by rw [of_decide_eq_true hb.2]; decide
  obtain ⟨d,hd⟩ := List.exists_mem_of_length_pos hlen
  rw [List.mem_filter] at hd
  refine ⟨d,hd.1,?_⟩
  rw [board,site_step]
  exact hd.2

theorem center_quiet {L : ℕ} (h : Tame (2*L)) (hr : ResetAt (2*L)) :
    ∀ n p, Center L p → (board L n p).1 = false := by
  intro n
  induction n with
  | zero =>
    intro p hp
    have g := hp.span
    exact off_tip h hr hp.here (by omega) hp.1
  | succ n ih =>
    intro p hp
    apply Bool.eq_false_iff.mpr
    intro hb
    obtain ⟨cold,d,hd,hot⟩ := before hb
    by_cases hc : Center L (p+d)
    · exact Bool.false_ne_true ((ih _ hc).symm.trans hot)
    rcases center_cut h hr hp hd hc with f|⟨f,g⟩
    · exact cold (evolve_H_mono originB originB (show 6*L+0 ≤ 6*L+n by omega) (site L p) f)
    by_cases e : n=0
    · subst n; exact Bool.false_ne_true (g.symm.trans hot)
    have z := evolve_B_false_of_H originB originB (show 6*L+0 < 6*L+n by omega) (site L (p+d)) f
    exact Bool.false_ne_true (z.symm.trans hot)

end CoreZone

namespace CoreZone
open KBoard AxisBase BentCore BentCorner BentBox BentPart3 BentExterior KProject Middle

/-- The smaller triangle exterior to the central quiet sector. -/
def Side (L : ℕ) (p : Cell) :=
  -2*(L:ℤ) < p.1 ∧ p.2 < 2*(L:ℤ) ∧ p.1 ≤ 2*p.2 ∧ 2*p.1+p.2 < 0

/-- A single source with the ordinary contact mask at time 2L.
    No full-board evolution to time 8L enters this residual claim. -/
def Single (L : ℕ) :=
  ∀ p, Side L p → radius L p ≤ 8 → (copyBH (2*L) L).1 p = false

lemma Side.neg {L : ℕ} {p : Cell} (hp : Side L p) : p.1 < 0 := by
  unfold Side at hp; omega

lemma Side.edge {L : ℕ} {p : Cell} (hp : Side L p) (hu : radius L p ≤ 8) :
    Middle.edge L L p := by
  have h := hp.neg
  refine ⟨hp.1,?_,hp.2.1,hu⟩
  simp only [Side,radius,depth,atOld,abs_eq_max_neg] at hp hu
  omega

lemma Side.inner {L : ℕ} (h : Tame (2*L)) (hr : ResetAt (2*L)) {p : Cell}
    (hp : Side L p) (hu : 8 < radius L p) (n : ℕ) :
    (orbitR L n p).1 = false := by
  let q := (4*(L:ℤ)+p.1,-(2*(L:ℤ)+p.2))
  have c : Center L q := by
    have g := hp.neg
    simp only [Side] at hp
    simp only [radius,atOld,depth,abs_eq_max_neg] at hu
    simp only [Center,q,depth,abs_eq_max_neg]
    omega
  have f := center_quiet h hr n q c
  have a : site L q = (12*(L:ℤ)+p.1,|2*(L:ℤ)-p.2|) := by
    have := hp.2.1
    apply Prod.ext <;> simp only [site,q,abs_eq_max_neg] <;> omega
  rw [board,a] at f
  rw [mirror]
  exact f

lemma Side.first {L : ℕ} (h : Tame (2*L)) (hr : ResetAt (2*L)) (hs : Single L)
    {p : Cell} (hp : Side L p) : (orbitR L L p).1 = false := by
  by_cases hu : radius L p ≤ 8
  · have e := primary h L le_rfl p (hp.edge hu)
    exact (congrArg Prod.fst e).trans (hs p hp hu)
  exact hp.inner h hr (by omega) L

def outTop (a b : ℤ) := 2*b < a ∨ (0 ≤ 2*a+b ∧ b ≤ 2*a)
instance (a b : ℤ) : Decidable (outTop a b) := by unfold outTop; infer_instance

def roofTest (i j : ℕ) : Bool :=
  let a := (i:ℤ)-8
  let b := (j:ℤ)-4
  if a ≤ 2*b ∧ 2*a+b < 0 then knightList.all fun d =>
    let u := a+d.1
    let v := b+d.2
    if outTop u v then spot16 (a,b) || spot16 (u,v) else true
  else true

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1300000 in
lemma roof_ok : ((List.range 8).all fun i => (List.range 9).all (roofTest i)) = true := by
  decide +kernel

lemma roof_met {a b : ℤ} {d : Cell} (hd : d ∈ knightList)
    (ha : -8 ≤ a ∧ a < 0) (hb : -4 ≤ b ∧ b ≤ 4) (hf : a ≤ 2*b ∧ 2*a+b < 0)
    (hout : outTop (a+d.1) (b+d.2)) :
    spot16 (a,b) = true ∨ spot16 (a+d.1,b+d.2) = true := by
  have c := List.all_eq_true.mp
    (List.all_eq_true.mp roof_ok (a+8).toNat (List.mem_range.mpr (by omega)))
    (b+4).toNat (List.mem_range.mpr (by omega))
  have e : ((a+8).toNat:ℤ)-8=a := by omega
  have f : ((b+4).toNat:ℤ)-4=b := by omega
  simp only [roofTest,e,f,hf] at c
  have g := List.all_eq_true.mp c d hd
  simpa only [hout,ite_true,Bool.or_eq_true] using g

end CoreZone

namespace CoreZone
open KBoard AxisBase BentCore BentCorner BentBox BentPart3 BentExterior KProject Middle

lemma read16 {L : ℕ} (h : Tame (2*L)) {p : Cell} (hp : Middle.edge L 16 p)
    (hx : -10 ≤ p.1 ∧ p.1 ≤ 1) (hy : -6 ≤ p.2 ∧ p.2 ≤ 6) (hc : spot16 p = true) :
    (orbitR L 16 p).2 = true := by
  have g := (basic h).1
  have a : orbitR L 16 p = eye (2*L) true 16 p := primary h _ (by omega) p hp
  rw [a]
  obtain ⟨k,hk,he⟩ := h
  rw [he]
  have hi : inD 56 p := by simp only [inD,abs_eq_max_neg]; omega
  exact ((copyBox_matches hk 16 (by decide)).2.2 p hi).symm.trans hc

lemma roof_spot {L : ℕ} (h : Tame (2*L)) {p d : Cell}
    (hp : Side L p) (hr : radius L p ≤ 8) (hd : d ∈ knightList)
    (ho : outTop (foldY L (p+d)).1 (foldY L (p+d)).2) :
    (orbitR L 16 p).2 = true ∨ (orbitR L 16 (p+d)).2 = true := by
  have g := (basic h).1
  obtain ⟨u,v,w⟩ := knight_delta hd
  have ax := le_abs_self d.1
  have bx := neg_le_abs d.1
  have ay := le_abs_self d.2
  have by' := neg_le_abs d.2
  have ha := hp.neg
  have hb : -8 ≤ p.1 ∧ -4 ≤ p.2 ∧ p.2 ≤ 4 := by
    simp only [Side,radius,atOld,depth,outTop,foldY,Prod.fst_add,Prod.snd_add,
      abs_eq_max_neg] at hp hr ho
    omega
  rw [fold_id (by rw [Prod.snd_add]; omega : (p+d).2 ≤ 2*(L:ℤ))] at ho
  have axq : -2*(L:ℤ) < (p+d).1 := by rw [Prod.fst_add]; omega
  have byq : -6 ≤ (p+d).2 ∧ (p+d).2 ≤ 6 := by rw [Prod.snd_add]; omega
  have av : -10 ≤ (p+d).1 ∧ (p+d).1 ≤ 1 := by rw [Prod.fst_add]; omega
  have ep : Middle.edge L 16 p := ⟨hp.1,by omega,hp.2.1,hr⟩
  by_cases hq : radius L (p+d) ≤ 8
  · have eq : Middle.edge L 16 (p+d) := ⟨axq,by omega,by omega,hq⟩
    have z := roof_met (a:=p.1) (b:=p.2) hd ⟨hb.1,ha⟩ hb.2 hp.2.2 ho
    exact z.imp (read16 h ep (by omega) (by omega)) (read16 h eq av byq)
  have s : (baseBH (2*L)).2 (atOld L p) = true ∨
      (baseBH (2*L)).2 (atOld L (p+d)) = true := by
    unfold radius at hr hq
    rw [slide_old] at hq ⊢
    obtain ⟨k,hk,he⟩ := h
    rw [he] at hr hq ⊢
    exact exterior_cut_edge (by omega) _ hr d hd (by omega)
  have e := from_two h p hp.1.le hp.2.1
  have f := from_two h (p+d) axq.le (by omega)
  exact s.imp (fun a => rise (Nat.zero_le _) ((congrArg Prod.snd e).trans a))
    (fun a => rise (Nat.zero_le _) ((congrArg Prod.snd f).trans a))

end CoreZone

namespace CoreZone
open KBoard AxisBase BentCore BentCorner BentBox BentPart3 BentExterior KProject Middle

lemma fence {L n m : ℕ} {p q : Cell} (t : m < n)
    (cold : (orbitR L n p).2 ≠ true) (hot : (orbitR L n q).1 = true)
    (hm : (orbitR L m p).2 = true ∨ (orbitR L m q).2 = true) : False := by
  rcases hm with u|u
  · exact cold (rise t.le u)
  exact Bool.false_ne_true ((still t u).symm.trans hot)

theorem side_quiet {L : ℕ} (h : Tame (2*L)) (h1 : ResetAt L) (h2 : ResetAt (2*L))
    (hs : Single L) :
    ∀ n, L ≤ n → ∀ p, Side L p → (orbitR L n p).1 = false := by
  have g := (basic h).1
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact fun _ hp => hp.first h h2 hs
  | succ n hn ih =>
    intro p hp
    by_cases hr : 8 < radius L p
    · exact hp.inner h h2 hr _
    have hw := hp.edge (not_lt.mp hr)
    apply Bool.eq_false_iff.mpr
    intro hb
    obtain ⟨cold,d,hd,hot⟩ := from_parent hb
    by_cases hy : (p+d).2 = 2*(L:ℤ)
    · have e : (orbitR L n (p+d)).1 = false :=
        axis_empty (by omega : 0 < 6*L+n) (atReal L (p+d)) (sub_eq_zero.mpr hy)
      exact Bool.false_ne_true (e.symm.trans hot)
    by_cases low : (p+d).1 ≤ -2*(L:ℤ)
    · exact fence (by omega : 0 < n) cold hot (border h hw hd low hy).2
    let q := foldY L (p+d)
    by_cases high : outTop q.1 q.2
    · exact fence (by omega : 16 < n) cold hot (roof_spot h hp (not_lt.mp hr) hd high)
    have qa : -2*(L:ℤ) < q.1 := not_le.mp low
    have qb : q.2 < 2*(L:ℤ) := by
      change 2*(L:ℤ)-|2*(L:ℤ)-(p+d).2| < _
      simp only [abs_eq_max_neg]; omega
    rw [fold_obs (q:=p+d)] at hot
    unfold outTop at high
    by_cases hc : 0 ≤ 2*q.1+q.2
    · have k : Inner L q := ⟨qb,hc,by omega⟩
      exact Bool.false_ne_true ((Middle.quiet h h1 n hn q k).symm.trans hot)
    have k : Side L q := ⟨qa,qb,by omega,by omega⟩
    exact Bool.false_ne_true ((ih q k).symm.trans hot)

end CoreZone

namespace CoreZone
open KBoard AxisBase BentCore BentCorner BentBox BentPart3 BentExterior KProject Middle

def Close (t : ℕ) (p q : Cell) :=
  |p.1-q.1| ≤ 2*(t:ℤ) ∧ |p.2-q.2| ≤ 2*(t:ℤ) ∧
  |p.1-q.1|+|p.2-q.2| ≤ 3*(t:ℤ)

lemma Close.advance {L n : ℕ} {p d r : Cell} (hn : L ≤ n) (hp : p.2 < 2*(L:ℤ))
    (hd : d ∈ knightList) (h : Close (n-L) (foldY L (p+d)) r) : Close (n+1-L) p r := by
  obtain ⟨a,b,c⟩ := knight_delta hd
  let q := foldY L (p+d)
  have f : |p.1-q.1| = |d.1| := by
    simp only [q,foldY,Prod.fst_add,abs_eq_max_neg]
    omega
  have y : |p.2-q.2| ≤ |d.2| := by
    simp only [q,foldY,Prod.snd_add,abs_eq_max_neg]
    omega
  have up := abs_sub_le p.1 q.1 r.1
  have vp := abs_sub_le p.2 q.2 r.2
  change Close (n-L) q r at h
  unfold Close at h ⊢
  omega

/-- Every late birth here has a predecessor in a much shallower
    sector at time 7L, within the backward knight cone. -/
theorem trace {L : ℕ} (h : Tame (2*L)) (h1 : ResetAt L) (h2 : ResetAt (2*L)) :
    ∀ n, L ≤ n → ∀ p, Side L p → (orbitR L n p).1 = true →
      ∃ q, Side L q ∧ radius L q ≤ 8 ∧ (orbitR L L q).1 = true ∧ Close (n-L) p q := by
  have g := (basic h).1
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro p hp hb
    by_cases he : radius L p ≤ 8
    · exact ⟨p,hp,he,hb,by simp [Close]⟩
    exact (Bool.false_ne_true ((hp.inner h h2 (not_le.mp he) L).symm.trans hb)).elim
  | succ n hn ih =>
    intro p hp hb
    by_cases hr : 8 < radius L p
    · exact (Bool.false_ne_true ((hp.inner h h2 hr _).symm.trans hb)).elim
    have hw := hp.edge (not_lt.mp hr)
    obtain ⟨cold,d,hd,hot⟩ := from_parent hb
    by_cases hy : (p+d).2 = 2*(L:ℤ)
    · exfalso
      have e : (orbitR L n (p+d)).1 = false :=
        axis_empty (by omega : 0 < 6*L+n) (atReal L (p+d)) (sub_eq_zero.mpr hy)
      exact Bool.false_ne_true (e.symm.trans hot)
    by_cases low : (p+d).1 ≤ -2*(L:ℤ)
    · exfalso; exact fence (by omega : 0 < n) cold hot (border h hw hd low hy).2
    let q := foldY L (p+d)
    by_cases high : outTop q.1 q.2
    · exfalso; exact fence (by omega : 16 < n) cold hot (roof_spot h hp (not_lt.mp hr) hd high)
    have qa : -2*(L:ℤ) < q.1 := not_le.mp low
    have qb : q.2 < 2*(L:ℤ) := by
      change 2*(L:ℤ)-|2*(L:ℤ)-(p+d).2| < _
      simp only [abs_eq_max_neg]; omega
    rw [fold_obs (q:=p+d)] at hot
    unfold outTop at high
    by_cases hc : 0 ≤ 2*q.1+q.2
    · have k : Inner L q := ⟨qb,hc,by omega⟩
      exfalso
      exact Bool.false_ne_true ((Middle.quiet h h1 n hn q k).symm.trans hot)
    have k : Side L q := ⟨qa,qb,by omega,by omega⟩
    obtain ⟨r,rs,rr,rt,rd⟩ := ih q k hot
    exact ⟨r,rs,rr,rt,Close.advance hn hp.2.1 hd rd⟩

end CoreZone

namespace CoreZone
open KBoard AxisBase BentCore BentCorner BentBox BentPart3 BentExterior KProject Middle

open OMA.S_oeis_a319018 (onCells)

lemma physical {L : ℕ} (p : Cell) (hp : p.2 < 2*(L:ℤ)) (n : ℕ) :
    (orbitR L n p).1 = true ↔
    (12*(L:ℤ)+p.1,2*(L:ℤ)-p.2) ∈ onCells (6*L+n+1) ∧
    (12*(L:ℤ)+p.1,2*(L:ℤ)-p.2) ∉ onCells (6*L+n) := by
  rw [mirror,abs_of_pos (by omega : 0 < 2*(L:ℤ)-p.2)]
  exact AxisLink.birth _

lemma locate {L : ℕ} {p : Cell} (hp : Side L p) (he : radius L p ≤ 8) :
    let u := 12*(L:ℤ)+p.1
    let v := 2*(L:ℤ)-p.2
    10*(L:ℤ) < u ∧ 0 < v ∧ u+2*v ≤ 16*(L:ℤ) ∧ 2*u-v < 22*(L:ℤ) ∧
    (12*(L:ℤ) ≤ u+8 ∨ v ≤ 8 ∨ 10*(L:ℤ) ≤ u-v+8) := by
  simp only [Side,radius,atOld,depth,abs_eq_max_neg] at hp he
  dsimp only
  omega

theorem ancestry {L : ℕ} (h : Tame (2*L)) (h1 : ResetAt L) (h2 : ResetAt (2*L))
    {x y : ℤ} (hy : 0 < y) (hu : x+2*y < 16*(L:ℤ))
    (hw : 10*(L:ℤ) < x ∨ (9 ≤ y ∧ 20*(L:ℤ) ≤ 2*x+y))
    (hin : 2*x+y < 26*(L:ℤ))
    (hb : (x,y) ∈ onCells (8*L+1) ∧ (x,y) ∉ onCells (8*L)) :
    ∃ u v : ℤ, 10*(L:ℤ) < u ∧ 0 < v ∧ u+2*v ≤ 16*(L:ℤ) ∧
      2*u-v < 22*(L:ℤ) ∧
      (12*(L:ℤ) ≤ u+8 ∨ v ≤ 8 ∨ 10*(L:ℤ) ≤ u-v+8) ∧
      (u,v) ∈ onCells (7*L+1) ∧ (u,v) ∉ onCells (7*L) ∧
      |x-u| ≤ 2*(L:ℤ) ∧ |y-v| ≤ 2*(L:ℤ) ∧ |x-u|+|y-v| ≤ 3*(L:ℤ) := by
  have g := (basic h).1
  by_cases hm : 22*(L:ℤ) ≤ 2*x-y
  · exact (middle_silent h
      (fun a b c d f => h1 a b c d ((AxisLink.birth _).mpr f)) _ (by omega)
      x y hy hm hin hb).elim
  by_cases hx : x ≤ 10*(L:ℤ)
  · let p : Cell := (x-8*(L:ℤ),y-4*(L:ℤ))
    have g' : Center L p := by simp only [Center,p,depth,abs_eq_max_neg]; omega
    have c := center_quiet h h2 (2*L) p g'
    have e : site L p = (x,y) := by apply Prod.ext <;> simp only [site,p] <;> omega
    rw [board,show 6*L+2*L=8*L by omega,e] at c
    exact (Bool.false_ne_true (c.symm.trans ((AxisLink.birth _).mpr hb))).elim
  let p : Cell := (x-12*(L:ℤ),2*(L:ℤ)-y)
  have ep : Side L p := by simp only [Side,p]; omega
  have s : (orbitR L (2*L) p).1 = true := by
    rw [physical p ep.2.1,show 6*L+2*L=8*L by omega,
      show 12*(L:ℤ)+p.1=x by dsimp only [p]; omega,
      show 2*(L:ℤ)-p.2=y by dsimp only [p]; omega]
    exact hb
  obtain ⟨q,hq,hf,hot,late⟩ := trace h h1 h2 _ (by omega) p ep s
  obtain ⟨l,y',b,e,r⟩ := locate hq hf
  rw [physical q hq.2.1,show 6*L+L=7*L by omega] at hot
  refine ⟨_,_,l,y',b,e,r,hot.1,hot.2,?_⟩
  have z : 2*L-L=L := by omega
  rw [z] at late
  have t : y-(2*(L:ℤ)-q.2) = -(p.2-q.2) := by dsimp only [p]; omega
  rw [t,abs_neg,show x-(12*(L:ℤ)+q.1)=p.1-q.1 by dsimp only [p]; omega]
  exact late

end CoreZone

namespace CoreZone
open KBoard AxisBase BentCore BentCorner BentBox BentPart3 BentExterior KProject Middle

open OMA.S_oeis_a319018 (onCells)

lemma small_clear {j : ℕ} (hj : 2 ≤ j) (h6 : j < 6) {x y : ℤ}
    (hs : x+2*y < 16*(↑(2^j:ℕ):ℤ)) (hy : 0 < y)
    (h : 10*(↑(2^j:ℕ):ℤ) < x ∨ (9 ≤ y ∧ 20*(↑(2^j:ℕ):ℤ) ≤ 2*x+y)) :
    ¬ ((x,y) ∈ onCells (8*(2^j)+1) ∧ (x,y) ∉ onCells (8*(2^j))) := by
  intro hb
  have hm : 8*2^j ∈ ([2,4,8,16,32,64,128,256] : List ℕ) := by
    interval_cases j <;> decide
  have e := (KFinite.calibration hm (x,y)).mp ((AxisLink.birth _).mpr hb)
  obtain ⟨d,hd,eq⟩ := e
  simp only [knightList,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [KFinite.squarePts,Prod.mk.injEq,mul_neg,mul_one] at eq <;> omega

end CoreZone

open CoreZone BentCore KProject Middle

theorem OMA.solution : OMA.R_oeis_a319018_R2_H2_R1.H1 := by
  intro j L hj hr x y hy hu hw hb
  by_cases h6 : j < 6
  · exact (small_clear hj h6 hu hy hw hb).elim
  have h : Tame (2*L) := ⟨j+1,by omega,by unfold L; rw [pow_succ,Nat.mul_comm]⟩
  by_cases ho : 26*(L:ℤ) ≤ 2*x+y
  · refine Or.inl ⟨ho,?_⟩
    have e : 4*L=2^(j+2) := by unfold L; rw [pow_add,Nat.mul_comm]; rfl
    have g := AxisLink.translated (j+2)
    dsimp only at g
    rw [←e] at g
    have c := g (4*L) le_rfl x y hy.le (by omega) (by omega)
    rw [show 4*L+4*L=8*L by omega,show 2*((4*L:ℕ):ℤ)=8*(L:ℤ) by omega] at c
    exact c.mp hb
  have r : ∀ m : ℕ, m = L ∨ m = 2*L → ResetAt m := by
    intro m hm a b u v z
    exact hr m hm a b u v ((AxisLink.birth _).mp z)
  exact Or.inr ⟨not_lt.mp h6,ancestry h (r L (Or.inl rfl)) (r _ (Or.inr rfl))
    hy hu hw (not_le.mp ho) hb⟩
