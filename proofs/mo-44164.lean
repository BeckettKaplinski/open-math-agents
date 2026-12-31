import OMAStatements.S_mo_44164
import Mathlib

open _root_ renaming Finset → FS, Fin → F, nsmul_eq_mul → nm, le_max_right → lmR, le_max_left → lmL,
  le_antisymm → leA, div_nonneg → dNN, dif_pos → dP, if_pos → iP, le_rfl → lr, lt_of_lt_of_le → ltL,
  lt_of_le_of_lt → leL, div_eq_inv_mul → dim, DecidablePred → DP
open Finset renaming univ → U, mem_range → mr, sum_mul → sm, sum_congr → sc, mul_sum → ms,
  filter_subset → fsb, disjoint_sdiff_inter → dj, sdiff_union_inter → si, mem_sdiff → mS

open Function renaming Injective → Inj, update_of_ne → un, update_eq_self → ue, update_idem → ui
open Finset renaming card_le_card → cl, sum_sub_distrib → ss, card_range → cr,
  card_erase_of_mem → ce, mem_insert_of_mem → mi, mem_univ → mu, sum_le_sum → sl,
  exists_mem_notMem_of_card_lt_card → exD, sum_add_distrib → sa, mem_insert_self → miS,
  mem_filter → mF
open AuctionQuestion renaming Admissible → Adm, Participation → Part
open _root_ renaming mul_le_mul_of_nonneg_right → mR, mul_le_mul_of_nonneg_left → mL, Fintype → FT,
  DecidableEq → DE, div_eq_mul_inv → dmi, mul_nonneg → mNN, not_lt_of_ge → nlt, Monotone → Mn,
  abs_nonneg → absN, abs_of_nonneg → absP

/-!
# Truthful auctions at distinct bids

Source: https://mathoverflow.net/questions/44164
Credit: @LDJAI

Finite bid grids and induction on fixed coordinates give pointwise welfare rigidity.
-/

open Finset AuctionQuestion
open Function (update_self)
open scoped BigOperators
open Function renaming update → upd
open AuctionQuestion renaming Profile → D
open Set renaming Icc → seg, Ico → ho
noncomputable section
variable {n k N : ℕ} {B h t : ℝ} {x y : ℝ → Bool} {b : D n} {i : F n}

namespace N0

/-- A clipped threshold on [0,B] with an unconstrained tie decision. -/
structure Cut (B t : ℝ) (x : ℝ → Bool) : Prop where
  nonneg : 0 ≤ t
  atMost : t ≤ B
  below : ∀ z, 0 ≤ z → z ≤ B → z < t → x z = false
  above : ∀ z, 0 ≤ z → z ≤ B → t < z → x z = true

def price (t : ℝ) (x : ℝ → Bool) (z : ℝ) : ℝ := if x z then t else 0

def point (h : ℝ) (i : ℕ) : ℝ := ((i:ℝ)+1)*h

def Loss (h : ℝ) (N : ℕ) (x : ℝ → Bool) : FS ℕ :=
  (range N).filter (fun i => x (point h i) = false)

def diffs (h : ℝ) (N : ℕ) (x y : ℝ → Bool) : FS ℕ :=
  (range N).filter (fun i => x (point h i) ≠ y (point h i))

lemma Q6 {N i : ℕ} {h B : ℝ} (hh : 0 < h) (hB : B = N*h) (hi : i < N) :
    0 ≤ point h i ∧ point h i ≤ B := by
  unfold point
  have h1 : (i:ℝ)+1 ≤ N := by exact_mod_cast hi
  exact ⟨mNN (by positivity) hh.le, hB ▸ (mR h1 hh.le)⟩

/-- The true threshold is within one mesh width of the height determined by the
number of losing grid reports; the proof includes arbitrary tie decisions. -/
lemma Q3
    (hh : 0 < h) (hB : B = N*h) (hx : Cut B t x) :
    ((Loss h N x).card:ℝ)*h ≤ t ∧ t ≤ (((Loss h N x).card:ℝ)+1)*h := by
  let L := (Loss h N x).card
  have hN : L ≤ N := (cl (fsb _ _)).trans_eq (cr N)
  change (L:ℝ)*h ≤ t ∧ t ≤ ((L:ℝ)+1)*h
  constructor
  · by_contra! ht
    cases hL : L with
    | zero => simp [hL] at ht; exact (nlt hx.nonneg) ht
    | succ j =>
      have hs : Loss h N x ⊆ range j := by
        intro i hi
        obtain ⟨hiN,hxi⟩ := mF.mp hi
        by_contra hm
        have hj : (j:ℝ)+1 ≤ i+1 := by gcongr; simpa using hm
        have hti : t < point h i :=
          ltL (by simpa [hL] using ht) (mR hj hh.le)
        obtain ⟨u,v⟩ := Q6 hh hB (mr.mp hiN)
        simp [hx.above _ u v hti] at hxi
      have hc : L ≤ j := (cl hs).trans_eq (cr j)
      omega
  · by_contra! ht
    have hLN : L < N := by
      by_contra! hhN
      rw [leA hN hhN] at ht
      nlinarith [hx.atMost]
    have hs : range (L+1) ⊆ Loss h N x := by
      intro i hi
      have hil : i ≤ L := Nat.le_of_lt_succ (mr.mp hi)
      have hiN : i < N := leL hil hLN
      have hf : (i:ℝ)+1 ≤ (L:ℝ)+1 := by exact_mod_cast Nat.succ_le_succ hil
      have hti : point h i < t := leL (mR hf hh.le) ht
      have hb := Q6 hh hB hiN
      exact mF.mpr ⟨mr.mpr hiN, hx.below _ hb.1 hb.2 hti⟩
    have hc : L+1 ≤ L := (cr (L+1)).symm.trans_le (cl hs)
    omega

lemma Q21 (N : ℕ) (h : ℝ) (x y : ℝ → Bool) :
    (Loss h N x).card ≤ (Loss h N y).card + (diffs h N x y).card := by
  apply (cl (t := Loss h N y ∪ diffs h N x y) ?_).trans (card_union_le _ _)
  intro i hi
  obtain ⟨hi,hxi⟩ := mF.mp hi
  by_cases he : x (point h i) = y (point h i)
  · exact mem_union_left _ (mF.mpr ⟨hi,he ▸ hxi⟩)
  · exact mem_union_right _ (mF.mpr ⟨hi,he⟩)

lemma Q34 {h B t u : ℝ}
    (hh : 0 < h) (hB : B = N*h) (hx : Cut B t x) (hy : Cut B u y) :
    |t-u| ≤ h * (diffs h N x y).card + h := by
  obtain ⟨hxl,hxu⟩ := Q3 hh hB hx
  obtain ⟨hyl,hyu⟩ := Q3 hh hB hy
  have hf : ((Loss h N x).card:ℝ) ≤ (Loss h N y).card + (diffs h N x y).card := by
    exact_mod_cast Q21 N h x y
  have hb : ((Loss h N y).card:ℝ) ≤ (Loss h N x).card + (diffs h N x y).card := by
    have hs : diffs h N y x = diffs h N x y := by
      ext i
      simp [diffs, ne_comm]
    exact_mod_cast (hs ▸ Q21 N h y x)
  rw [abs_le]
  constructor <;> nlinarith [mR hf hh.le, mR hb hh.le]

/-- Off the rival threshold, small reserve error forces matching decisions. -/
lemma Q47 {B t u a δ : ℝ}
    (hx : Cut B t x) (hy : Cut B u y) (ha : 0 ≤ a) (haB : a ≤ B)
    (hd : 0 < δ) (away : δ ≤ |a-u|) (nr : |t-u| < δ) : x a = y a := by
  obtain ⟨lo,hi⟩ := abs_lt.mp nr
  by_cases h : a ≤ u
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at away
    rw [hx.below _ ha haB (by linarith), hy.below _ ha haB (by linarith)]
  · rw [absP (by linarith : 0 ≤ a-u)] at away
    rw [hx.above _ ha haB (by linarith), hy.above _ ha haB (by linarith)]

lemma Q22 {a t u : ℝ} (he : x a = y a) :
    |price t x a-price u y a| ≤ |t-u| := by
  cases hv : y a <;> simp [price,he,hv,absN]

end N0

namespace AuctionModel

def Q1 {n} (B : ℝ) (b : D n) : Prop := ∀ i, b i ∈ seg 0 B

structure Cube (n k : ℕ) (B : ℝ) where
  A : D n → FS (F n)
  Y : D n → FS (F n)
  r : D n → F n → ℝ
  t : D n → F n → ℝ
  supply : ∀ b, Q1 B b → (A b).card = k
  top : ∀ b, Q1 B b → Top k b (Y b)
  r_update : ∀ b i z, r (upd b i z) i = r b i
  t_update : ∀ b i z, t (upd b i z) i = t b i
  act : ∀ b, Q1 B b → ∀ i, N0.Cut B (r b i)
    (fun z => decide (i ∈ A (upd b i z)))
  efficient : ∀ b, Q1 B b → ∀ i, N0.Cut B (t b i)
    (fun z => decide (i ∈ Y (upd b i z)))
  rival : ∀ b, Q1 B b → ∀ i, ∃ j, j ≠ i ∧ b j = t b i
  revenue : ∀ b, Q1 B b →
    (∑ i, if i ∈ Y b then t b i else 0) ≤ ∑ i, if i ∈ A b then r b i else 0

end AuctionModel

namespace N6
open N0

def value (win : Bool) (z : ℝ) : ℝ := if win then z else 0

/-- On a bounded cube DSIC and ex-post participation permit replacing the
payment on a line by the winning reserve or zero, increasing it everywhere. -/
lemma normalized (hB : 0 ≤ B) (x : ℝ → Bool) (p : ℝ → ℝ)
    (ds : ∀ a ∈ seg 0 B, ∀ b ∈ seg 0 B,
      value (x b) a - p b ≤ value (x a) a - p a)
    (ir : ∀ a ∈ seg 0 B, p a ≤ value (x a) a) :
    ∃ t, Cut B t x ∧ ∀ z ∈ seg 0 B, p z ≤ price t x z := by
  have hz : (0:ℝ) ∈ seg 0 B := ⟨lr,hB⟩
  have eqp : ∀ a ∈ seg 0 B, ∀ b ∈ seg 0 B, x a = x b → p a = p b := by
    intro a ha b hb eq
    grind
  by_cases loses : ∃ a ∈ seg 0 B, x a = false
  · obtain ⟨a,ha,hxa⟩ := loses
    by_cases wins : ∃ b ∈ seg 0 B, x b = true
    · obtain ⟨b,hb,hxb⟩ := wins
      have lose_le : ∀ z ∈ seg 0 B, x z = false → z ≤ p b - p a := by
        intro z hz hx
        have h := ds z hz b hb
        simp [value,hxb,hx,eqp z hz a ha (hx.trans hxa.symm)] at h
        linarith
      have win_ge : ∀ z ∈ seg 0 B, x z = true → p b - p a ≤ z := by
        intro z hz hx
        have h := ds z hz a ha
        simp [value,hxa,hx,eqp z hz b hb (hx.trans hxb.symm)] at h
        linarith
      refine ⟨p b - p a, ⟨ha.1.trans (lose_le a ha hxa), (win_ge b hb hxb).trans hb.2, ?_, ?_⟩, ?_⟩
      · intro z l u h
        have := lose_le z ⟨l,u⟩
        have := win_ge z ⟨l,u⟩
        grind
      · intro z l u h
        have := lose_le z ⟨l,u⟩
        grind
      · intro z hz
        have hp := ir a ha
        simp [value,hxa] at hp
        unfold price
        have := eqp z hz a ha
        have := eqp z hz b hb
        grind
    · have aw : ∀ z ∈ seg 0 B, x z = false := by grind
      refine ⟨B, ⟨hB,lr,fun z hlo hhi _ => aw z ⟨hlo,hhi⟩,
        fun _ _ hhi hgt => False.elim ((nlt hhi) hgt)⟩, ?_⟩
      intro z hz
      simpa [value,price,aw z hz] using ir z hz
  · have aw : ∀ z ∈ seg 0 B, x z = true := by grind
    refine ⟨0, ⟨lr,hB,fun _ hlo _ hlt => False.elim ((nlt hlo) hlt),
      fun z hlo hhi _ => aw z ⟨hlo,hhi⟩⟩, ?_⟩
    intro z h
    have hp := ir 0 hz
    rw [eqp z h 0 hz ((aw z h).trans (aw 0 hz).symm)]
    simpa [price, value, aw z h, aw 0 hz] using hp

end N6

namespace N2

/-- Ranking in decreasing bid order; Tuple.sort resolves tied bids by index. -/
def ranking {n : ℕ} (b : D n) := Tuple.sort (fun i => -b i)

def winners {n k : ℕ} (hk : k ≤ n) (b : D n) : FS (F n) :=
  (U : FS (F k)).map ((F.castLEEmb hk).trans (ranking b).toEmbedding)

lemma Q45 (hk : k ≤ n) (b : D n) (i : F n) :
    i ∈ winners hk b ↔ ((ranking b).symm i).val < k := by
  constructor
  · intro hi
    obtain ⟨a, _, ha⟩ := mem_map.mp hi
    change ranking b (F.castLE hk a) = i at ha
    rw [← ha, Equiv.symm_apply_apply]
    exact a.isLt
  · intro hi
    let a : F k := ⟨((ranking b).symm i).val,hi⟩
    refine mem_map.mpr ⟨a,mu _,?_⟩
    change ranking b ((ranking b).symm i) = i
    exact (ranking b).apply_symm_apply i

lemma Q4 (hk : k ≤ n) (b : D n) :
    Top k b (winners hk b) := by
  constructor
  · simp [winners]
  · intro i hi j hj
    have h1 := (Q45 hk b i).mp hi
    have h2 := mt (Q45 hk b j).mpr hj
    have hpos : (ranking b).symm i ≤ (ranking b).symm j := by
      change ((ranking b).symm i).val ≤ ((ranking b).symm j).val
      omega
    have h := Tuple.monotone_sort (fun l => -b l) hpos
    change -b (ranking b ((ranking b).symm i)) ≤ -b (ranking b ((ranking b).symm j)) at h
    simpa using h

/-- k rivals bid at least the critical value and fewer than k rivals strictly exceed it. -/
structure Critical {n : ℕ} (b : D n) (i : F n) (k : ℕ) (t : ℝ) : Prop where
  attained : ∃ j, j ≠ i ∧ b j = t
  weak : k ≤ (U.filter fun j => j ≠ i ∧ t ≤ b j).card
  strict : (U.filter fun j => j ≠ i ∧ t < b j).card < k

lemma Q48 (hk : 0 < k) (hkn : k < n) (b : D n)
    (hb : Adm b) (i : F n) : ∃ t, Critical b i k t := by
  let b' := upd b i (-1)
  let s := winners hkn.le b'
  have ht : Top k b' s := Q4 hkn.le b'
  have hout : i ∉ s := by
    intro hi
    obtain ⟨j, _, hj⟩ := exD
      (show s.card < (U : FS (F n)).card by simpa [ht.1] using hkn)
    have hne : j ≠ i := fun eq => hj (eq ▸ hi)
    have cmp := ht.2 i hi j hj
    simp [b',un hne] at cmp
    linarith [hb j]
  obtain ⟨a,ha,hmin⟩ := s.exists_min_image b (card_pos.mp (ht.1 ▸ hk))
  have ha_ne : a ≠ i := fun e => hout (e ▸ ha)
  refine ⟨b a,⟨⟨a, ha_ne, rfl⟩, ?_, ?_⟩⟩
  · rw [← ht.1]
    apply cl
    intro j hj
    exact mF.mpr ⟨mu _,fun e => hout (e ▸ hj),hmin _ hj⟩
  · have sub : (U.filter fun j => j ≠ i ∧ b a < b j) ⊆ s.erase a := by
      intro j hj
      obtain ⟨_,hne,hgt⟩ := mF.mp hj
      refine mem_erase.mpr ⟨fun e => (ne_of_gt hgt) (congrArg b e), ?_⟩
      by_contra hnt
      have hh := ht.2 a ha j hnt
      have cmp : b j ≤ b a := by simpa [b',un hne,un ha_ne] using hh
      exact (nlt cmp) hgt
    have hcd := cl sub
    rw [ce ha, ht.1] at hcd
    omega

def cutoff {n : ℕ} (k : ℕ) (b : D n) (i : F n) : ℝ := by
  classical
  exact if h : ∃ t, Critical b i k t then h.choose else 0

lemma Q8 (hk : 0 < k) (hkn : k < n) (b : D n)
    (hb : Adm b) (i : F n) : Critical b i k (cutoff k b i) := by
  have hex := Q48 hk hkn b hb i
  simp only [cutoff,dP hex]
  exact hex.choose_spec

lemma Q49 {t u : ℝ}
    (ht : Critical b i k t) (hu : Critical b i k u) : t = u := by
  have notBelow {r s : ℝ} (hr : Critical b i k r) (hs : Critical b i k s) : ¬ r < s := by
    intro hlt
    have sub : (U.filter fun j => j ≠ i ∧ s ≤ b j) ⊆
        U.filter fun j => j ≠ i ∧ r < b j := by
      intro j hj
      obtain ⟨hu,hne,h⟩ := mF.mp hj
      exact mF.mpr ⟨hu,hne,hlt.trans_le h⟩
    exact (Nat.not_le_of_gt hr.strict) (hs.weak.trans (cl sub))
  exact leA (le_of_not_gt (notBelow hu ht)) (le_of_not_gt (notBelow ht hu))

lemma Q9 {t : ℝ}
    (hc : Critical b i k t) (z : ℝ) : Critical (upd b i z) i k t := by
  classical
  have hf (P : ℝ → Prop) [DP P] :
      (U.filter fun j => j ≠ i ∧ P ((upd b i z) j)) =
        U.filter fun j => j ≠ i ∧ P (b j) := by
    ext j
    by_cases he : j = i <;> simp [he,un]
  obtain ⟨a,ha,he⟩ := hc.attained
  refine ⟨⟨a,ha,by simpa [un ha] using he⟩,?_,?_⟩
  · simpa only [hf (fun v => t ≤ v)] using hc.weak
  · simpa only [hf (fun v => t < v)] using hc.strict

lemma Q29 (b : D n) (i : F n) (z t : ℝ) :
    Critical (upd b i z) i k t ↔ Critical b i k t := by
  constructor
  · intro h
    simpa only [ui,ue] using Q9 h (b i)
  · intro h
    exact Q9 h z

/-- The normalized threshold only depends on rival bids, for every report profile. -/
lemma Q56 (k : ℕ) (b : D n) (i : F n) (z : ℝ) :
    cutoff k (upd b i z) i = cutoff k b i := by
  classical
  have iffex : (∃ t, Critical (upd b i z) i k t) ↔ ∃ t, Critical b i k t :=
    exists_congr (Q29 b i z)
  by_cases h : ∃ t, Critical b i k t
  · have hu := iffex.2 h
    simp only [cutoff,dP h,dP hu]
    exact Q49 hu.choose_spec (Q9 h.choose_spec z)
  · simp only [cutoff,dif_neg h,dif_neg (mt iffex.1 h)]

lemma Q72 {t z : ℝ} (hc : Critical b i k t)
    (s : FS (F n)) (ht : Top k (upd b i z) s) (hz : z < t) : i ∉ s := by
  intro hi
  have sub : (U.filter fun j => j ≠ i ∧ t ≤ b j) ⊆ s.erase i := by
    intro j hj
    obtain ⟨_,hne,hge⟩ := mF.mp hj
    refine mem_erase.mpr ⟨hne,?_⟩
    by_contra hnt
    have hh := ht.2 i hi j hnt
    simp [un hne] at hh
    linarith
  have hcd := hc.weak.trans (cl sub)
  rw [ce hi, ht.1] at hcd
  have hp : 0 < k := by rw [← ht.1]; exact card_pos.mpr ⟨_,hi⟩
  omega

lemma Q80 {t z : ℝ} (hc : Critical b i k t)
    (s : FS (F n)) (ht : Top k (upd b i z) s) (hz : t < z) : i ∈ s := by
  by_contra hnt
  have sub : s ⊆ U.filter fun j => j ≠ i ∧ t < b j := by
    intro j hj
    have hne : j ≠ i := fun eq => hnt (eq ▸ hj)
    have hh := ht.2 j hj i hnt
    simp [un hne] at hh
    exact mF.mpr ⟨mu _,hne,hz.trans_le hh⟩
  have hcd := (cl sub).trans_lt hc.strict
  rw [ht.1] at hcd
  exact (Nat.lt_irrefl _ hcd)

lemma Q41 (hk : 0 < k) (hkn : k < n) (B : ℝ)
    (b : D n) (hb : Adm b) (hB : ∀ j, b j ≤ B) (i : F n) :
    N0.Cut B (cutoff k b i)
      (fun z => decide (i ∈ winners hkn.le (upd b i z))) := by
  have hc := Q8 hk hkn b hb i
  obtain ⟨j,_,he⟩ := hc.attained
  refine ⟨he ▸ hb j, he ▸ hB j, ?_, ?_⟩
  · intro z _ _ hz
    exact decide_eq_false (Q72 hc _ (Q4 _ _) hz)
  · intro z _ _ hz
    exact decide_eq_true (Q80 hc _ (Q4 _ _) hz)

lemma Q57 {i j : F n} {t : ℝ} (hc : Critical b i k t)
    (s : FS (F n)) (hs : Top k b s) (hi : i ∈ s) (hj : j ∉ s)
    (hmax : ∀ u ∉ s, b u ≤ b j) : t = b j := by
  have hp : 0 < k := by rw [← hs.1]; exact card_pos.mpr ⟨_,hi⟩
  apply leA
  · by_contra! hlt
    have sub : (U.filter fun u => u ≠ i ∧ t ≤ b u) ⊆ s.erase i := by
      intro u hu
      obtain ⟨_,hne,hge⟩ := mF.mp hu
      refine mem_erase.mpr ⟨hne,?_⟩
      by_contra hnt
      exact (not_le_of_gt (hlt.trans_le hge)) (hmax u hnt)
    have hw := hc.weak.trans (cl sub)
    rw [ce hi,hs.1] at hw
    omega
  · by_contra! hlt
    have hj' : j ∉ s.erase i := fun h => hj (mem_of_mem_erase h)
    have sub : insert j (s.erase i) ⊆ U.filter fun u => u ≠ i ∧ t < b u := by
      intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact mF.mpr ⟨mu _,fun e => hj (e ▸ hi),hlt⟩
      · obtain ⟨hne,hm⟩ := mem_erase.mp hu
        exact mF.mpr ⟨mu _,hne,hlt.trans_le (hs.2 u hm j hj)⟩
    have hw := (cl sub).trans_lt hc.strict
    rw [card_insert_of_notMem hj',ce hi,hs.1] at hw
    omega

/-- Total normalized Vickrey payment equals supply times the highest losing bid. -/
lemma Q73 (hk : 0 < k) (hkn : k < n) (b : D n)
    (hb : Adm b) (j : F n) (hj : j ∉ winners hkn.le b)
    (hmax : ∀ u ∉ winners hkn.le b, b u ≤ b j) :
    (∑ i, if i ∈ winners hkn.le b then cutoff k b i else 0) = (k:ℝ)*b j := by
  classical
  let s := winners hkn.le b
  have ht : Top k b s := Q4 hkn.le b
  change (∑ i, if i ∈ s then cutoff k b i else 0) = _
  calc
    _ = ∑ i ∈ s, cutoff k b i := by simp
    _ = ∑ _i ∈ s, b j := sc rfl (fun i hi =>
      Q57 (Q8 hk hkn b hb i) s ht hi hj hmax)
    _ = _ := by simp [ht.1]

end N2

namespace AuctionModel

lemma Q84 (hb : Q1 B b) (i : F n)
    (z : ℝ) (hz : z ∈ seg 0 B) : Q1 B (upd b i z) := by
  intro j
  by_cases hj : j=i
  · simpa [hj] using hz
  · simpa [un hj] using hb j

lemma Q51 {n B} (hB : 0 ≤ B) {A : D n → FS (F n)}
    {p : D n → F n → ℝ} (hd : DSIC A p) (hp : Part A p)
    (b : D n) (hb : Q1 B b) (i : F n) :
    ∃ t, N0.Cut B t (fun z => decide (i ∈ A (upd b i z))) ∧
    ∀ z ∈ seg 0 B, p (upd b i z) i ≤
          (if i ∈ A (upd b i z) then t else 0) := by
  let x := fun z => decide (i ∈ A (upd b i z))
  let price := fun z => p (upd b i z) i
  have ads (z : ℝ) (hz : z ∈ seg 0 B) : Adm (upd b i z) :=
    fun j => (Q84 hb i z hz j).1
  have ds : ∀ a ∈ seg 0 B, ∀ z ∈ seg 0 B,
      N6.value (x z) a - price z ≤ N6.value (x a) a - price a := by
    intro a ha z hz
    have h := hd (upd b i a) (ads a ha) i z hz.1
    simpa [Utility,x,price,N6.value,ui] using h
  have ir : ∀ z ∈ seg 0 B, price z ≤ N6.value (x z) z := by
    intro z hz
    have h := hp (upd b i z) (ads z hz) i
    simpa [Utility,x,price,N6.value,sub_nonneg] using h
  obtain ⟨t,ht,ht'⟩ := N6.normalized hB x price ds ir
  refine ⟨t,ht,?_⟩
  simpa [price,x,N0.price] using ht'

def Q95 (B : ℝ) (x : ℝ → Bool) (price : ℝ → ℝ) : ℝ := by
  classical
  exact if h : ∃ t, N0.Cut B t x ∧
      ∀ z ∈ seg 0 B, price z ≤ N0.price t x z then h.choose else 0

def Q11 {n} (B : ℝ) (A : D n → FS (F n))
    (p : D n → F n → ℝ) (b : D n) (i : F n) : ℝ :=
  Q95 B (fun z => decide (i ∈ A (upd b i z)))
      (fun z => p (upd b i z) i)

lemma Q23 {n B} (hB : 0 ≤ B) {A : D n → FS (F n)}
    {p : D n → F n → ℝ} (hd : DSIC A p) (hp : Part A p)
    (b : D n) (hb : Q1 B b) (i : F n) :
    N0.Cut B (Q11 B A p b i) (fun z => decide (i ∈ A (upd b i z))) ∧
      p b i ≤ (if i ∈ A b then Q11 B A p b i else 0) := by
  let x := fun z => decide (i ∈ A (upd b i z))
  let pr := fun z => p (upd b i z) i
  have he : ∃ t, N0.Cut B t x ∧
      ∀ z ∈ seg 0 B, pr z ≤ N0.price t x z := by
    simpa [pr,x,N0.price] using Q51 hB hd hp b hb i
  have eq : Q11 B A p b i = he.choose := dP he
  rw [eq]
  refine ⟨he.choose_spec.1,?_⟩
  simpa [pr,x,N0.price,ue] using he.choose_spec.2 (b i) (hb i)

lemma Q74 (hk : 0 < k) (hkn : k < n) (hB : 0 ≤ B)
    (A : D n → FS (F n)) (p : D n → F n → ℝ)
    (hd : DSIC A p) (hp : Part A p) (hs : ∀ b, Adm b → (A b).card = k)
    (hr : RevenueGuarantee k p) : ∃ C : Cube n k B, C.A = A := by
  let Y := N2.winners hkn.le
  let r := Q11 B A p
  let t := N2.cutoff (n:=n) k
  refine ⟨⟨A,Y,r,t,?_,?_,?_,?_,?_,?_,?_,?_⟩,rfl⟩
  · exact fun b hb => hs b (fun j => (hb j).1)
  · exact fun b _ => N2.Q4 hkn.le b
  · intro b i z
    simp [r,Q11,ui]
  · exact fun b i z => N2.Q56 k b i z
  · exact fun b hb i => (Q23 hB hd hp b hb i).1
  · exact fun b hb i => N2.Q41 hk hkn B b
      (fun j => (hb j).1) (fun j => (hb j).2) i
  · exact fun b hb i => (N2.Q8 hk hkn b (fun j => (hb j).1) i).attained
  · intro b hb
    have top := N2.Q4 hkn.le b
    let s := (U : FS (F n)) \ Y b
    have non : s.Nonempty := by
      obtain ⟨j, hu, hj⟩ := exD
        (show (Y b).card < (U : FS (F n)).card by simpa [top.1,Y] using hkn)
      exact ⟨j, mS.mpr ⟨hu,hj⟩⟩
    obtain ⟨j,hj,high⟩ := s.exists_max_image b non
    have hj' := (mS.mp hj).2
    have hh : ∀ u ∉ Y b, b u ≤ b j := fun u h => high u (mS.mpr ⟨mu _,h⟩)
    have htot := N2.Q73 hk hkn b (fun u => (hb u).1) j hj' hh
    change (∑ i, if i ∈ N2.winners hkn.le b then N2.cutoff k b i else 0) ≤ _
    rw [htot]
    exact (hr b (fun u => (hb u).1) (Y b) top j hj' hh).trans
      (sl (fun i _ => (Q23 hB hd hp b hb i).2))

end AuctionModel

namespace AuctionModel

/-- It suffices to prove the face-induction conclusion in a cube strictly above
all the target bids. This wrapper retains the original unrestricted report domain. -/
lemma Q14
    (agree : ∀ {n k : ℕ} {B : ℝ}, 0 < k → k < n → 0 < B →
      ∀ (C : Cube n k B) (a : D n), (∀ i, a i ∈ ho 0 B) →
      Inj a → C.A a = C.Y a) : DistinctProfileRigidity := by
  intro n k hk hkn A p hd hp hs hr b hb hi
  let B := 1 + ∑ i, b i
  have hB : 0 < B := by
    have hn := sum_nonneg (s:= (U : FS (F n))) (fun i _ => hb i)
    dsimp [B]; linarith
  have hbd (i : F n) : b i ∈ ho 0 B := by
    have he := single_le_sum (s:= (U : FS (F n))) (f:=b) (fun j _ => hb j) (mu i)
    exact ⟨hb i, by dsimp [B]; linarith⟩
  obtain ⟨C,hC⟩ := Q74 hk hkn hB.le A p hd hp hs hr
  have he := agree hk hkn hB C b hbd hi
  rw [← hC,he]
  exact C.top _ (fun i => ⟨(hbd i).1,(hbd i).2.le⟩)

end AuctionModel

namespace N1

def mean {Ω : Type*} [FT Ω] (f : Ω → ℝ) : ℝ := (∑ x, f x) / FT.card Ω

lemma mono {Ω : Type*} [FT Ω] {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) :
    mean f ≤ mean g := by
  apply div_le_div_of_nonneg_right (sl fun i _ => h i) (Nat.cast_nonneg _)

lemma const {Ω : Type*} [FT Ω] [Nonempty Ω] (c : ℝ) : mean (fun _ : Ω => c) = c := by
  have h : (FT.card Ω : ℝ) ≠ 0 := by exact_mod_cast FT.card_ne_zero
  simp [mean,h]

lemma add' {Ω : Type*} [FT Ω] (f g : Ω → ℝ) :
    mean (fun w => f w + g w) = mean f + mean g := by
  simp only [mean,sa,add_div]

lemma sub' {Ω : Type*} [FT Ω] (f g : Ω → ℝ) :
    mean (fun w => f w - g w) = mean f - mean g := by
  simp only [mean,ss,sub_div]

lemma mul' {Ω : Type*} [FT Ω] (C : ℝ) (f : Ω → ℝ) :
    mean (fun w => C * f w) = C * mean f := by
  simp only [mean, ← ms,mul_div_assoc]

lemma sum' {Ω ι : Type*} [FT Ω] (S : FS ι) (f : ι → Ω → ℝ) :
    mean (fun w => ∑ i ∈ S, f i w) = ∑ i ∈ S, mean (f i) := by
  simp only [mean]
  rw [sum_comm]
  simp [dmi, sm]

def Q81 {ι G : Type*} [DE ι] (i : ι) : ((ι → G) × G) ≃ ((ι → G) × G) where
  toFun z := (upd z.1 i z.2, z.1 i)
  invFun z := (upd z.1 i z.2, z.1 i)
  left_inv z := by simp [ui, ue]
  right_inv z := by simp [ui, ue]

/-- Resampling any single coordinate preserves a finite uniform product.
No regularity hypothesis on the function of profiles is needed. -/
lemma resample {ι G : Type*} [FT ι] [DE ι] [FT G] [Nonempty G]
    (i : ι) (f : (ι → G) → ℝ) :
    mean (fun w : ι → G => mean (fun a : G => f (upd w i a))) = mean f := by
  classical
  have h : (∑ w : ι → G, ∑ a : G, f (upd w i a)) =
      ∑ w : ι → G, ∑ _ : G, f w := by
    rw [← FT.sum_prod_type', ← FT.sum_prod_type']
    exact FT.sum_equiv (Q81 i) _ _ (fun _ => rfl)
  have hn : (FT.card G : ℝ) ≠ 0 := by exact_mod_cast FT.card_ne_zero
  unfold mean
  simp only [dmi, ← sm, h, sum_const,card_univ,nm, ← ms]
  field_simp

/-- Taking means of a pointwise gap estimate gives its finite Markov bound. -/
lemma Q85 {Ω : Type*} [FT Ω] (bad nr err : Ω → ℝ) (δ : ℝ)
    (h : ∀ w, bad w ≤ nr w + δ⁻¹ * err w) :
    mean bad ≤ mean nr + mean err / δ := by
  have h1 := mono h
  rw [add',mul'] at h1
  simpa [dim] using h1

end N1

namespace N7
open N1

abbrev Ω (n N : ℕ) := F n → F (N+1)

def mesh (B : ℝ) (N : ℕ) : ℝ := B/((N:ℝ)+1)

def draw {n : ℕ} (a : D n) (B : ℝ) (S : FS (F n)) (N : ℕ) (w : Ω n N) :
    D n := fun i => if i ∈ S then a i else N0.point (mesh B N) (w i).val

lemma Q37 (hB : 0 < B) (N : ℕ) : 0 < mesh B N := div_pos hB (by positivity)

lemma Q27 (B : ℝ) (N : ℕ) : B = ((N+1:ℕ):ℝ)*mesh B N := by
  simp only [Nat.cast_add,Nat.cast_one,mesh]
  field_simp [show (N:ℝ)+1 ≠ 0 by positivity]

lemma Q5 (a : D n) (hB : 0 < B) (ha : ∀ i, a i ∈ seg 0 B)
    (S : FS (F n)) (N : ℕ) (w : Ω n N) (i : F n) : draw a B S N w i ∈ seg 0 B := by
  by_cases h : i ∈ S
  · simpa [draw,h] using ha i
  · simpa [draw,h] using N0.Q6 (Q37 hB N) (Q27 B N) (w i).isLt

lemma Q46 (a : D n) (B : ℝ) (S : FS (F n)) (N : ℕ)
    (w : Ω n N) (i : F n) (hi : i ∉ S) (j : F (N+1)) :
    draw a B S N (upd w i j) =
      upd (draw a B S N w) i (N0.point (mesh B N) j.val) := by
  ext l
  by_cases h : l=i
  · subst l; simp [draw,hi]
  · simp [draw,un h]

/-- Erasing a fixed bidder and setting its mesh index resamples only that bidder. -/
lemma Q82 (a : D n) (B : ℝ) (S : FS (F n)) (N : ℕ)
    (w : Ω n N) (i : F n) (j : F (N+1)) :
    draw a B (S.erase i) N (upd w i j) =
      upd (draw a B S N w) i (N0.point (mesh B N) j.val) := by
  ext l
  by_cases h : l=i
  · subst l; simp [draw]
  · simp [draw,h,un]

@[simp] lemma Q86 {n : ℕ} (a : D n) (B : ℝ) (N : ℕ) (w : Ω n N) :
    draw a B U N w = a := by ext i; simp [draw]
end N7

namespace N3

/-- An eventual one-sided estimate. All applications to errors or frequencies are nonnegative. -/
def van (f : ℕ → ℝ) : Prop := ∀ ε > 0, ∃ N, ∀ n ≥ N, f n ≤ ε

lemma Q32 : van (fun _ => 0) := by
  intro ε h
  exact ⟨0,fun _ _ => h.le⟩

lemma dominated {f g : ℕ → ℝ} (hg : van g) (h : ∀ n, f n ≤ g n) : van f := by
  intro ε hε
  obtain ⟨N,hN⟩ := hg ε hε
  exact ⟨N,fun n hn => (h n).trans (hN n hn)⟩

lemma add {f g : ℕ → ℝ} (hf : van f) (hg : van g) :
    van (fun n => f n + g n) := by
  intro ε hε
  obtain ⟨N,hN⟩ := hf (ε/2) (by linarith)
  obtain ⟨M,hM⟩ := hg (ε/2) (by linarith)
  exact ⟨max N M,fun n hn => by
    linarith [hN n ((lmL _ _).trans hn),hM n ((lmR _ _).trans hn)]⟩

lemma scale {f : ℕ → ℝ} {C : ℝ} (hc : 0 ≤ C) (hf : van f) :
    van (fun n => C * f n) := by
  by_cases hz : C = 0
  · simpa [hz] using Q32
  have hp : 0 < C := lt_of_le_of_ne hc (Ne.symm hz)
  intro ε hε
  obtain ⟨N,hN⟩ := hf (ε/C) (div_pos hε hp)
  exact ⟨N,fun n hn => by
    have h := (le_div_iff₀ hp).mp (hN n hn)
    linarith [mul_comm (f n) C]⟩

lemma Q96 {ι : Type*} (s : FS ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i ∈ s, van (f i)) : van (fun n => ∑ i ∈ s, f i n) := by
  classical
  induction s using FS.induction_on with
  | empty => simpa using Q32
  | insert i s hi ih =>
    have hfi := hf i (miS ..)
    have hfs := ih (fun j hj => hf j (mi hj))
    simpa [sum_insert,hi] using add hfi hfs

/-- For every desired near-tie probability, one can first select a separation
radius and then a fine enough mesh. -/
def Q0 (nr : ℝ → ℕ → ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∃ N, ∀ n ≥ N, nr δ n ≤ ε

/-- Markov estimate with a selectable gap: applications are fixed-bid
classification from threshold error and full-profile mismatch from welfare loss. -/
lemma Q19 {bad error : ℕ → ℝ} {nr : ℝ → ℕ → ℝ}
    (he : van error) (ha : Q0 nr)
    (h : ∀ δ > 0, ∀ n, bad n ≤ nr δ n + error n / δ) : van bad := by
  intro ε hε
  obtain ⟨δ,hδ,N,hN⟩ := ha (ε/2) (by linarith)
  obtain ⟨M,hM⟩ := he (ε/2*δ) (mul_pos (by linarith) hδ)
  refine ⟨max N M,fun n hn => ?_⟩
  have h1 := hN n ((lmL _ _).trans hn)
  have h2 := (div_le_iff₀ hδ).mpr (hM n ((lmR _ _).trans hn))
  linarith [h δ hδ n]

/-- The finite face induction. Each lower-dimensional convergence statement
can be used separately for every frozen bidder. -/
lemma faces {ι : Type*} [DE ι] (bad : FS ι → ℕ → ℝ)
    (step : ∀ S, (∀ i ∈ S, van (bad (S.erase i))) → van (bad S)) :
    ∀ S, van (bad S) := by
  intro S
  refine strongInductionOn S ?_
  intro T ih
  exact step T (fun i hi => ih _ (erase_ssubset hi))

end N3

namespace N5
open N1 N3

def flag (p : Prop) : ℝ := by
  classical
  exact if p then 1 else 0

lemma Q24 (p : Prop) : 0 ≤ flag p := by
  by_cases h : p <;> simp [flag,h]

lemma Q15 {p q : Prop} (h : p → q) : flag p ≤ flag q := by
  by_cases hp : p
  · simp [flag,hp,h hp]
  · simpa [flag,hp] using Q24 q

lemma Q93 {ι : Type*} (s : FS ι) (p : ι → Prop) :
    flag (∃ i ∈ s, p i) ≤ ∑ i ∈ s, flag (p i) := by
  classical
  by_cases h : ∃ i ∈ s, p i
  · obtain ⟨i,hi,hp⟩ := h
    have h1 := single_le_sum (f := fun j => flag (p j)) (fun j _ => Q24 _) hi
    simpa [flag,hp,show ∃ i ∈ s, p i from ⟨i,hi,hp⟩] using h1
  · simp [flag, h]

lemma Q66 {f g : ℝ → ℕ → ℝ}
    (hf : Q0 f) (hg : Q0 g)
    (mf : ∀ n, Mn (fun d => f d n)) (mg : ∀ n, Mn (fun d => g d n)) :
    Q0 (fun d n => f d n + g d n) := by
  intro ε hε
  obtain ⟨d,hd,N,hN⟩ := hf (ε/2) (by linarith)
  obtain ⟨e,he,M,hM⟩ := hg (ε/2) (by linarith)
  refine ⟨min d e, lt_min hd he, max N M, fun n hn => ?_⟩
  have h1 := (mf n (min_le_left d e)).trans (hN n ((lmL _ _).trans hn))
  have h2 := (mg n (min_le_right d e)).trans (hM n ((lmR _ _).trans hn))
  linarith

lemma antifin {ι : Type*} (s : FS ι) (f : ι → ℝ → ℕ → ℝ)
    (ha : ∀ i ∈ s, Q0 (f i))
    (hm : ∀ i ∈ s, ∀ n, Mn (fun d => f i d n)) :
    Q0 (fun d n => ∑ i ∈ s, f i d n) := by
  classical
  induction s using FS.induction_on with
  | empty =>
    intro ε hε
    exact ⟨1,by norm_num,0,fun n hn => by simpa using hε.le⟩
  | insert i s hi ih =>
    have ha' := ih (fun j hj => ha j (mi hj))
      (fun j hj => hm j (mi hj))
    have hm' : ∀ n, Mn (fun d => ∑ j ∈ s, f j d n) :=
      fun n _ _ h => sl (fun j hj => hm j (mi hj) n h)
    simpa [sum_insert,hi] using
      Q66 (ha i (miS ..)) ha' (hm i (miS ..)) hm'

lemma Q52 : van (fun n : ℕ => 1/((n:ℝ)+1)) := by
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (1/ε)
  refine ⟨N,fun n hn => ?_⟩
  have hn' : (N:ℝ) ≤ n := by exact_mod_cast hn
  apply (div_le_iff₀ (show (0:ℝ) < n+1 by positivity)).mpr
  have h := (div_lt_iff₀ hε).mp hN
  nlinarith [mNN (sub_nonneg.mpr hn') hε.le]

lemma Q87 {nr : ℝ → ℕ → ℝ} (hB : 0 < B)
    (h : ∀ d > 0, ∀ n, nr d n ≤ 1/((n:ℝ)+1) + 2*d/B) : Q0 nr := by
  intro ε hε
  obtain ⟨N,hN⟩ := Q52 (ε/2) (by linarith)
  refine ⟨ε*B/4,by positivity,N,fun n hn => ?_⟩
  have hv : 2*(ε*B/4)/B = ε/2 := by field_simp; ring
  have h1 := h (ε*B/4) (by positivity) n
  rw [hv] at h1
  linarith [hN n hn]

end N5

namespace N4
open AuctionModel N1 N7 N5
variable {n k : ℕ} {B : ℝ}

def pay (A : D n → FS (F n)) (r : D n → F n → ℝ)
    (b : D n) (i : F n) : ℝ := if i ∈ A b then r b i else 0

def virt (B : ℝ) (A : D n → FS (F n)) (b : D n) (i : F n) : ℝ :=
  if i ∈ A b then 2*b i-B else 0

def bad (C : Cube n k B) (a : D n) (S : FS (F n)) (N : ℕ) : ℝ :=
  mean (fun w : Ω n N => flag (C.A (draw a B S N w) ≠ C.Y (draw a B S N w)))

def Q10 (C : Cube n k B) (a : D n) (S : FS (F n)) (i : F n) (N : ℕ) : ℝ :=
  mean (fun w : Ω n N => |C.r (draw a B S N w) i - C.t (draw a B S N w) i|)

def Q38 (C : Cube n k B) (a : D n) (S : FS (F n)) (i : F n) (N : ℕ) : ℝ :=
  mean (fun w : Ω n N => flag (decide (i ∈ C.A (draw a B S N w)) ≠ decide (i ∈ C.Y (draw a B S N w))))

def Q53 (C : Cube n k B) (a : D n) (S : FS (F n)) (i : F n) (N : ℕ) : ℝ :=
  mean (fun w : Ω n N => |pay C.A C.r (draw a B S N w) i - pay C.Y C.t (draw a B S N w) i|)

def loss (C : Cube n k B) (b : D n) : ℝ :=
  (∑ i ∈ C.Y b, b i) - ∑ i ∈ C.A b, b i

end N4

namespace N11

/-- Twice the sum of zero-based indices in a suffix of length L. -/
lemma Q94 (L : ℕ) :
    (∑ i ∈ range L, 2 * (i : ℝ)) = (L:ℝ) * (L-1:ℝ) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    ring

/-- A suffix of L≥1 grid bids begins at b and ends at B=b+(L-1)h.
Its total virtual surplus equals its length times the first winning bid. -/
lemma Q58 (L : ℕ) (b h : ℝ) :
    (∑ i ∈ range L, (2*(b+(i:ℝ)*h) - (b+((L:ℝ)-1)*h))) = (L:ℝ)*b := by
  calc
    _ = ∑ i ∈ range L, ((b-((L:ℝ)-1)*h) + (2*(i:ℝ))*h) := by
      apply sc rfl
      intros
      ring
    _ = _ := by
      rw [sa, ← sm, Q94]
      simp only [sum_const, cr, nm]
      ring

/-- The threshold convention at the first winning bid changes the per-draw
virtual surplus estimate by at most one bid increment. No measurability is used. -/
lemma Q30 (L N : ℕ) (hle : L ≤ N) (b h price : ℝ)
    (hh : 0 ≤ h) (lo : b-h ≤ price) (hi : price ≤ b) :
    let v := ∑ i ∈ range L, (2*(b+(i:ℝ)*h) - (b+((L:ℝ)-1)*h))
    0 ≤ v - L*price ∧ v - L*price ≤ N*h := by
  dsimp only
  rw [Q58]
  have hn : (L:ℝ) ≤ N := by exact_mod_cast hle
  have hl : 0 ≤ (L:ℝ) := Nat.cast_nonneg _
  constructor
  · nlinarith [mNN hl (sub_nonneg.mpr hi)]
  · nlinarith [mNN hl (show 0 ≤ h-(b-price) by linarith),
      mNN (sub_nonneg.mpr hn) hh]

end N11

namespace N0

lemma Q61 {N i j : ℕ} {h t B : ℝ}
    (hh : 0 < h) (hB : B = N*h) (hx : Cut B t x)
    (hij : i ≤ j) (hj : j < N) (hl : x (point h j) = false) :
    x (point h i) = false := by
  rcases lt_or_eq_of_le hij with hlt | rfl
  · have hb := Q6 hh hB hj
    have ht : point h j ≤ t := by
      by_contra! h
      simp [hx.above _ hb.1 hb.2 h] at hl
    have hi := Q6 hh hB (hlt.trans hj)
    apply hx.below _ hi.1 hi.2
    apply ltL _ ht
    unfold point
    apply mul_lt_mul_of_pos_right _ hh
    exact_mod_cast Nat.succ_lt_succ hlt
  · exact hl

/-- A threshold's losing bids are exactly the prefix of the observed length. -/
lemma Q33 {N i : ℕ} {h t B : ℝ}
    (hh : 0 < h) (hB : B = N*h) (hx : Cut B t x) (hi : i < N) :
    x (point h i) = false ↔ i < (Loss h N x).card := by
  constructor
  · intro hl
    have hs : range (i+1) ⊆ Loss h N x := by
      intro j hj
      have hj' := Nat.le_of_lt_succ (mr.mp hj)
      exact mF.mpr ⟨mr.mpr (hj'.trans_lt hi),Q61 hh hB hx hj' hi hl⟩
    have hc := cl hs
    rw [cr] at hc
    omega
  · intro hL
    by_contra hl
    have hs : Loss h N x ⊆ range i := by
      intro j hj
      obtain ⟨hjN,hjl⟩ := mF.mp hj
      apply mr.mpr
      by_contra! h
      exact hl (Q61 hh hB hx h (mr.mp hjN) hjl)
    have hc := cl hs
    rw [cr] at hc
    omega

def Q2 (B h t : ℝ) (x : ℝ → Bool) (i : ℕ) : ℝ :=
  if x (point h i) then 2*(point h i)-B-t else 0

/-- The signed difference between aggregate virtual surplus and aggregate
normalized revenue on the entire report line is between zero and N mesh widths. -/
lemma Q67
    (hh : 0 < h) (hB : B = N*h) (hx : Cut B t x) :
    0 ≤ ∑ i ∈ range N, Q2 B h t x i ∧
      (∑ i ∈ range N, Q2 B h t x i) ≤ (N:ℝ)*h := by
  let L := (Loss h N x).card
  let w := N-L
  let b := ((L:ℝ)+1)*h
  have hL : L ≤ N := (cl (fsb _ _)).trans_eq (cr _)
  have hw : L+w=N := Nat.add_sub_of_le hL
  have hwr : (w:ℝ) = (N:ℝ)-(L:ℝ) := Nat.cast_sub hL
  have hBw : B = b+((w:ℝ)-1)*h := by
    rw [hB,hwr]; dsimp [b]; ring
  have lower : b-h ≤ t := by
    have h1 : (L:ℝ)*h ≤ t := (Q3 hh hB hx).1
    dsimp [b]; linarith
  have upper : t ≤ b := (Q3 hh hB hx).2
  have pref : (∑ i ∈ range L, Q2 B h t x i) = 0 := by
    apply sum_eq_zero
    intro i hi
    have hilt := mr.mp hi
    have lose := (Q33 hh hB hx (hilt.trans_le hL)).2 hilt
    simp [Q2,lose]
  have tail : (∑ i ∈ range w, Q2 B h t x (L+i)) =
      (∑ i ∈ range w, (2*(b+(i:ℝ)*h)-(b+((w:ℝ)-1)*h)))-(w:ℝ)*t := by
    calc
      _ = ∑ i ∈ range w, ((2*(b+(i:ℝ)*h)-(b+((w:ℝ)-1)*h))-t) := by
        apply sc rfl
        intro i hi
        have hiw := mr.mp hi
        have hp : L+i < N := by omega
        have hlose := Q33 hh hB hx hp
        have win : x (point h (L+i)) = true := by
          change x _ = false ↔ L+i < L at hlose
          grind
        simp only [Q2,win,if_true]
        simp only [point,Nat.cast_add]
        rw [hBw]; dsimp [b]; ring
      _ = _ := by rw [ss]; simp
  convert N11.Q30 w N (Nat.sub_le ..) b h t hh.le lower upper using 2 <;>
    conv_lhs => rw [← hw, sum_range_add, pref, zero_add, tail]

/-- The mass of line disagreements directly bounds the clipped threshold error. -/
lemma Q16 {B h t u : ℝ}
    (hN : 0 < N) (hh : 0 < h) (hB : B = N*h) (hx : Cut B t x) (hy : Cut B u y) :
    |t-u| ≤ B*(((diffs h N x y).card:ℝ)/(N:ℝ))+h := by
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  apply (Q34 hh hB hx hy).trans_eq
  rw [hB]
  field_simp [hn]

def indicator (P : Prop) [Decidable P] : ℝ := if P then 1 else 0

/-- At a fixed report, any misclassification pays either for closeness to the
rival bid or at least one unit in threshold error divided by the margin. -/
lemma Q75 {B t u a δ : ℝ}
    (hx : Cut B t x) (hy : Cut B u y) (ha : 0 ≤ a) (haB : a ≤ B)
    (hd : 0 < δ) : indicator (x a ≠ y a) ≤ indicator (|a-u| ≤ δ) + |t-u|/δ := by
  have hpos := dNN (absN (t-u)) hd.le
  by_cases nr : |a-u| ≤ δ
  · by_cases eq : x a = y a <;> simp [indicator,nr,eq] <;> linarith
  · by_cases eq : x a = y a
    · simpa [indicator,nr,eq] using hpos
    · have ge : δ ≤ |t-u| := by
        by_contra! h
        exact eq (Q47 hx hy ha haB hd (le_of_lt (lt_of_not_ge nr)) h)
      have hr : 1 ≤ |t-u|/δ := (le_div_iff₀ hd).mpr (by simpa using ge)
      simpa [indicator,nr,eq] using hr

lemma Q39 {B t u a : ℝ}
    (hx : Cut B t x) (hy : Cut B u y) :
    |price t x a-price u y a| ≤ |t-u| + B*indicator (x a ≠ y a) := by
  by_cases eq : x a = y a
  · simpa [indicator,eq] using Q22 (t:=t) (u:=u) eq
  · have bt := hx.atMost
    have bu := hy.atMost
    have nt := hx.nonneg
    have nu' := hy.nonneg
    have ht := absN (t-u)
    cases hx' : x a <;> cases hy' : y a <;>
      simp [price,indicator,hx',hy',absP nt,absP nu'] at * <;> linarith [absN (t-u)]

end N0

namespace N0

/-- The admitted bids on a uniform grid that lie within δ of a fixed value. -/
def Q28 (N : ℕ) (h a δ : ℝ) :=
  (range N).filter (fun i => |point h i - a| ≤ δ)

/-- Bounds the actual count, including both interval endpoints. -/
lemma Q50 (N : ℕ) (h a δ : ℝ) (hh : 0 < h) (hd : 0 ≤ δ) :
    ((Q28 N h a δ).card:ℝ)*h ≤ h + 2*δ := by
  let s := Q28 N h a δ
  change (s.card:ℝ)*h ≤ _
  by_cases hn : s.Nonempty
  · let lo := s.min' hn
    let hi := s.max' hn
    have hlo : lo ∈ s := min'_mem _ _
    have hhi : hi ∈ s := max'_mem _ _
    have order : lo ≤ hi := min'_le _ _ hhi
    have hsub : s ⊆ Icc lo hi := by
      intro i hm
      exact mem_Icc.mpr ⟨min'_le _ _ hm,le_max' _ _ hm⟩
    have hc := cl hsub
    rw [Nat.card_Icc] at hc
    have hcN : s.card + lo ≤ hi+1 := by omega
    have hcR : (s.card:ℝ) + (lo:ℝ) ≤ (hi:ℝ)+1 := by exact_mod_cast hcN
    have hplo := (abs_le.mp (mF.mp hlo).2).1
    have hphi := (abs_le.mp (mF.mp hhi).2).2
    unfold point at hplo hphi
    nlinarith [mR hcR hh.le]
  · rw [not_nonempty_iff_eq_empty.mp hn, card_empty, Nat.cast_zero, zero_mul]
    linarith

/-- For a draw uniform on N positive grid points in [0,B], the mass of an
interval of radius δ is at most 1/N + 2δ/B, for every possible center. -/
lemma Q35 (N : ℕ) (h a δ B : ℝ) (hN : 0 < N) (hh : 0 < h)
    (hd : 0 ≤ δ) (hB : B = (N:ℝ)*h) :
    ((Q28 N h a δ).card:ℝ)/N ≤ 1/(N:ℝ) + (2*δ)/B := by
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hBr : 0 < B := by rw [hB]; exact mul_pos hNr hh
  have hc := Q50 N h a δ hh hd
  have e : 1/(N:ℝ)+(2*δ)/B = (h+2*δ)/B := by
    rw [hB]
    field_simp [hNr.ne', hh.ne']
  rw [e]
  apply (div_le_div_iff₀ hNr hBr).mpr
  rw [hB]
  nlinarith [mL hc hNr.le]

end N0

namespace N0
open N1

lemma Q62 (N : ℕ) (f : ℕ → ℝ) :
    mean (fun j : F N => f j.val) = (∑ i ∈ range N, f i)/(N:ℝ) := by
  unfold mean
  rw [F.sum_univ_eq_sum_range, FT.card_fin]

lemma Q25 (N : ℕ) (P : ℕ → Prop) [DP P] :
    mean (fun j : F N => indicator (P j.val)) =
      (((range N).filter P).card:ℝ)/(N:ℝ) := by
  rw [Q62 N (fun j => indicator (P j))]
  simp [indicator]

/-- Actual uniform mean disagreement on the comparison report line. -/
lemma Q17 {B h t u : ℝ}
    (hh : 0 < h) (hB : B = (n+1:ℕ)*h) (hx : Cut B t x) (hy : Cut B u y) :
    |t-u| ≤ B * mean (fun j : F (n+1) =>
      indicator (x (point h j.val) ≠ y (point h j.val))) + h := by
  rw [Q25 (n+1) (fun j => x (point h j) ≠ y (point h j))]
  exact Q16 (Nat.succ_pos _) hh hB hx hy

/-- Actual uniform mean incidence of a closed interval around a fixed rival. -/
lemma Q54 {B h a δ : ℝ}
    (hh : 0 < h) (hd : 0 ≤ δ) (hB : B = (n+1:ℕ)*h) :
    mean (fun j : F (n+1) => indicator (|point h j.val-a| ≤ δ)) ≤
      1/((n:ℝ)+1)+2*δ/B := by
  rw [Q25 (n+1) (fun j => |point h j-a| ≤ δ)]
  simpa only [Q28,Nat.cast_add,Nat.cast_one] using Q35 (n+1) h a δ B (Nat.succ_pos _) hh hd hB

def virtual (B : ℝ) (x : ℝ → Bool) (z : ℝ) : ℝ := if x z then 2*z-B else 0

/-- Uniform mean virtual surplus minus mean collected normalised payments on an
arbitrary threshold rule's grid, including all boundary tie conventions. -/
lemma Q68
    (hh : 0 < h) (hB : B = (n+1:ℕ)*h) (hx : Cut B t x) :
    let v := mean (fun j : F (n+1) => virtual B x (point h j.val))
    let p := mean (fun j : F (n+1) => price t x (point h j.val))
    0 ≤ v-p ∧ v-p ≤ h := by
  dsimp only
  rw [← sub']
  have e : (fun j : F (n+1) => virtual B x (point h j.val) - price t x (point h j.val)) =
      fun j => Q2 B h t x j.val := by
    funext j
    cases hx' : x (point h j.val) <;> simp [virtual,Q2,price,hx']
  rw [e,Q62]
  obtain ⟨lo,hi⟩ := Q67 hh hB hx
  have hn : (0:ℝ) < (n+1:ℕ) := by positivity
  exact ⟨dNN lo hn.le,(div_le_iff₀ hn).mpr (by simpa [mul_comm] using hi)⟩

end N0

namespace N8
open N1 N3

/-- Aggregate mean revenue on one face. The supplied error is the one-grid-step
bound for free players and the allocation/payment error for fixed players. -/
lemma Q59 {ι Ω : Type*} [FT ι] [FT Ω]
    (payment virtualVal : ι → Ω → ℝ) (welfare : Ω → ℝ) (E : ι → ℝ)
    (rev : ∀ w, 0 ≤ ∑ i, payment i w)
    (supply : ∀ w, (∑ i, virtualVal i w) = (-2) * welfare w)
    (individual : ∀ i, mean (payment i) ≤ mean (virtualVal i) + E i) :
    2 * mean welfare ≤ ∑ i, E i := by
  have hrev : 0 ≤ ∑ i, mean (payment i) := by
    rw [← sum']
    have h := mono (f := fun _ : Ω => (0:ℝ)) rev
    simpa [mean] using h
  have hsum : ∑ i, mean (virtualVal i) = -2 * mean welfare := by
    rw [← sum', ← mul']
    exact congrArg mean (funext supply)
  have hi := sl (s := (U : FS ι)) (fun i _ => individual i)
  rw [sa,hsum] at hi
  linarith

/-- For a fixed bidder use the (possibly loose) payment and allocation estimates. -/
lemma Q76 {v₁ v₂ p₁ p₂ pe ve : ℝ} (ep : |p₁-p₂| ≤ pe)
    (ev : |v₁-v₂| ≤ ve) : p₁-p₂ ≤ (v₁-v₂)+(pe+ve) := by
  linarith [(abs_le.mp ep).2,(abs_le.mp ev).1]

/-- Any finite sum of the vanishing per-agent estimates forces mean welfare loss
to converge to zero. -/
lemma Q43 {ι : Type*} [FT ι] (w : ℕ → ℝ) (E : ι → ℕ → ℝ)
    (h : ∀ n, 2*w n ≤ ∑ i, E i n) (hver : ∀ i, van (E i)) : van w := by
  have he := Q96 U E (fun i _ => hver i)
  apply dominated (scale (C := 1/2) (by norm_num) he)
  intro n
  linarith [h n]

end N8

namespace N4
open N0 N1 N7 N3 AuctionModel

/-- Apply the one-coordinate finite-grid payment identity over the entire face,
on which all other coordinates may be fixed or sampled. -/
lemma Q40 (A : D n → FS (F n))
    (r : D n → F n → ℝ)
    (ru : ∀ b i z, r (upd b i z) i = r b i)
    (ht : ∀ b, Q1 B b → ∀ i, Cut B (r b i) (fun z => decide (i ∈ A (upd b i z))))
    (a : D n) (hB : 0 < B) (ha : Q1 B a) (S : FS (F n))
    (i : F n) (hi : i ∉ S) (N : ℕ) :
    let E := mean (fun w : Ω n N => virt B A (draw a B S N w) i - pay A r (draw a B S N w) i)
    0 ≤ E ∧ E ≤ mesh B N := by
  dsimp only
  let E := fun w : Ω n N => virt B A (draw a B S N w) i - pay A r (draw a B S N w) i
  change 0 ≤ mean E ∧ mean E ≤ _
  rw [← resample i E]
  have fiber (w : Ω n N) : 0 ≤ mean (fun j => E (upd w i j)) ∧
      mean (fun j => E (upd w i j)) ≤ mesh B N := by
    let b := draw a B S N w
    have hb : Q1 B b := Q5 a hB ha S N w
    let x := fun z => decide (i ∈ A (upd b i z))
    have hx : Cut B (r b i) x := ht b hb i
    have h := Q68 (n := N) (Q37 hB N) (Q27 B N) hx
    dsimp only at h
    rw [← sub'] at h
    have eqn : (fun j => E (upd w i j)) = fun j : F (N+1) =>
        virtual B x (point (mesh B N) j.val) - price (r b i) x (point (mesh B N) j.val) := by
      funext j
      dsimp only [E]
      rw [Q46 a B S N w i hi j]
      change virt B A (upd b i _) i - pay A r (upd b i _) i = _
      simp [virt,pay,virtual,price,x,ru]
    rw [eqn]
    exact h
  constructor
  · have h := mono (f := fun _ : Ω n N => (0:ℝ)) (fun w => (fiber w).1)
    simpa [N1.const] using h
  · have h := mono (g := fun _ : Ω n N => mesh B N) (fun w => (fiber w).2)
    simpa [N1.const] using h

end N4

namespace N7
open N1 N3 N5

def Q63 {n : ℕ} (a : D n) (B : ℝ) (S : FS (F n)) (d : ℝ) (N : ℕ) : ℝ :=
  mean (fun w : Ω n N => flag (∃ i j : F n, i ≠ j ∧
    |draw a B S N w i - draw a B S N w j| ≤ d))

def Q64 {n : ℕ} (a : D n) (B : ℝ) (S : FS (F n)) (i : F n)
    (d : ℝ) (N : ℕ) : ℝ :=
  mean (fun w : Ω n N => flag (∃ j : F n, j ≠ i ∧ |a i - draw a B S N w j| ≤ d))

def Q12 {n : ℕ} (a : D n) (B : ℝ) (S : FS (F n))
    (i j : F n) (d : ℝ) (N : ℕ) : ℝ :=
  mean (fun w : Ω n N => flag (|draw a B S N w i - draw a B S N w j| ≤ d))

lemma Q89 (a : D n) (B : ℝ) (S : FS (F n))
    (i j : F n) (N : ℕ) : Mn (fun d => Q12 a B S i j d N) := by
  intro d e hde
  exact mono fun _ => Q15 fun h => h.trans hde

lemma Q18 {f g : ℝ → ℕ → ℝ} (h : ∀ d N, f d N ≤ g d N)
    (hg : Q0 g) : Q0 f := by
  intro ε hε
  obtain ⟨δ,hδ,N,hN⟩ := hg ε hε
  exact ⟨δ,hδ,N,fun t ht => (h δ t).trans (hN t ht)⟩

/-- Conditional on the other coordinates, a free coordinate meets a fixed-width
interval with probability at most its relative length plus the mesh correction. -/
lemma Q65 (a : D n) (hB : 0 < B)
    (S : FS (F n)) (i j : F n) (hij : i ≠ j) (hi : i ∉ S) :
    Q0 (Q12 a B S i j) := by
  classical
  apply Q87 hB
  intro d hd N
  unfold Q12
  rw [← resample i]
  calc
    _ ≤ mean (fun _w : Ω n N => 1/((N:ℝ)+1) + 2*d/B) := by
      apply mono
      intro w
      simp only [Q46 a B S N w i hi, update_self,
        un hij.symm]
      have hh := N0.Q54 (n:=N) (a:=draw a B S N w j)
        (Q37 hB N) hd.le (Q27 B N)
      simpa only [flag, N0.indicator] using hh
    _ = _ := const _

lemma Q90 (a : D n) (hB : 0 < B)
    (ha : Inj a) (S : FS (F n)) (i j : F n) (hij : i ≠ j) :
    Q0 (Q12 a B S i j) := by
  classical
  by_cases hi : i ∈ S
  · by_cases hj : j ∈ S
    · intro ε hε
      have hp : 0 < |a i - a j| := abs_pos.mpr (sub_ne_zero.mpr (ha.ne hij))
      have hsep : ¬ |a i - a j| ≤ |a i - a j|/2 := by linarith
      refine ⟨|a i - a j|/2, by positivity, 0, fun N _ => ?_⟩
      simpa [Q12,draw,hi,hj,flag,hsep,N1.const] using hε.le
    · apply Q18 (g:=Q12 a B S j i) _ (Q65 a hB S j i hij.symm hj)
      intro d N
      apply mono
      intro w
      rw [abs_sub_comm]
  · exact Q65 a hB S i j hij hi

/-- On every face of the product grid, every pair of distinct bidders separates.
Fixed coordinates are separated by injectivity, while free ones can be resampled. -/
lemma Q26 (a : D n) (hB : 0 < B)
    (ha : Inj a) (S : FS (F n)) : Q0 (Q63 a B S) := by
  classical
  let pairs := (U : FS (F n × F n)).filter fun z => z.1 ≠ z.2
  let freq := fun z : F n × F n => Q12 a B S z.1 z.2
  have hass : ∀ z ∈ pairs, Q0 (freq z) := by
    intro z hz
    exact Q90 a hB ha S z.1 z.2 (mF.mp hz).2
  have hsum := antifin pairs freq hass
    (fun z _ N => Q89 a B S z.1 z.2 N)
  apply Q18 _ hsum
  intro d N
  let f := fun (z : F n × F n) (w : Ω n N) =>
    flag (|draw a B S N w z.1 - draw a B S N w z.2| ≤ d)
  change Q63 a B S d N ≤ ∑ z ∈ pairs, mean (f z)
  rw [← sum']
  apply mono
  intro w
  calc
    _ ≤ flag (∃ z ∈ pairs, |draw a B S N w z.1 - draw a B S N w z.2| ≤ d) := by
      apply Q15
      rintro ⟨i,j,hij,hd⟩
      exact ⟨(i,j),mF.mpr ⟨mu _, hij⟩, hd⟩
    _ ≤ _ := Q93 pairs _

/-- A fixed bidder's bid remains separated from each rival even when that
bidder was initially free: freeze it, then use the all-pairs estimate. -/
lemma Q55 (a : D n) (hB : 0 < B)
    (ha : Inj a) (S : FS (F n)) (i : F n) :
    Q0 (Q64 a B S i) := by
  apply Q18 _ (Q26 a hB ha (insert i S))
  intro d N
  apply mono
  intro w
  apply Q15
  rintro ⟨j,hji,hd⟩
  refine ⟨i,j,hji.symm,?_⟩
  simpa [draw, hji] using hd


end N7

namespace N4
open AuctionModel N1 N7 N5 N3
variable {n k : ℕ} {B : ℝ}

lemma Q13 (p : Prop) [Decidable p] :
    N0.indicator p = flag p := by
  by_cases hp : p <;> simp [N0.indicator,flag,hp]

lemma Q60 (C : Cube n k B) (a : D n) (hB : 0 < B)
    (ha : Q1 B a) (S : FS (F n)) (i : F n) (N : ℕ) :
    Q10 C a S i N ≤ B*bad C a (S.erase i) N + mesh B N := by
  classical
  let f := fun w : Ω n N => flag (C.A (draw a B (S.erase i) N w) ≠ C.Y (draw a B (S.erase i) N w))
  have h (w : Ω n N) :
      |C.r (draw a B S N w) i - C.t (draw a B S N w) i| ≤
      B*mean (fun j : F (N+1) => f (upd w i j)) + mesh B N := by
    let b := draw a B S N w
    have hb : Q1 B b := Q5 a hB ha S N w
    apply (N0.Q17 (Q37 hB N) (Q27 B N)
      (C.act b hb i) (C.efficient b hb i)).trans
    apply add_le_add_left _ _
    apply mL _ hB.le
    apply mono
    intro j
    dsimp only [f]
    rw [Q82, Q13]
    apply Q15
    intro h he
    exact h (by dsimp [b] at *; rw [he])
  have H := mono h
  rw [add',mul',const,resample i f] at H
  exact H

lemma Q91 (C : Cube n k B) (b : D n) (hb : Q1 B b)
    (i : F n) (d : ℝ) (hd : 0 < d) :
    flag (decide (i ∈ C.A b) ≠ decide (i ∈ C.Y b)) ≤
      flag (∃ j, j ≠ i ∧ |b i - b j| ≤ d) + d⁻¹*|C.r b i - C.t b i| := by
  have h := N0.Q75 (C.act b hb i) (C.efficient b hb i) (hb i).1 (hb i).2 hd
  simp only [ue,Q13,dim] at h
  apply h.trans
  apply add_le_add_left _ _
  apply Q15
  intro ht
  obtain ⟨j,hji,he⟩ := C.rival b hb i
  exact ⟨j,hji,by rw [he]; exact ht⟩

lemma Q92 (C : Cube n k B) (b : D n) (hb : Q1 B b) (i : F n) :
    |pay C.A C.r b i - pay C.Y C.t b i| ≤
      |C.r b i - C.t b i| + B * flag (decide (i ∈ C.A b) ≠ decide (i ∈ C.Y b)) := by
  have h := N0.Q39 (a:=b i) (C.act b hb i) (C.efficient b hb i)
  simpa only [N0.price, ue, pay, decide_eq_true_eq,Q13] using h

lemma Q69 (C : Cube n k B) (a : D n) (hB : 0 < B) (ha : Q1 B a)
    (ha' : Inj a) (S : FS (F n)) (i : F n) (hi : i ∈ S)
    (hbad : van (bad C a (S.erase i))) :
    van (Q10 C a S i) ∧ van (Q38 C a S i) ∧ van (Q53 C a S i) := by
  classical
  have hrv : van (Q10 C a S i) := by
    apply dominated (add (scale hB.le hbad) (scale hB.le Q52))
    intro N
    simpa [mesh,dmi] using Q60 C a hB ha S i N
  have hbid : van (Q38 C a S i) := by
    apply Q19 hrv (Q55 a hB ha' S i)
    intro d hd N
    unfold Q38 Q10 Q64
    apply Q85
    intro w
    let b := draw a B S N w
    have hb : Q1 B b := Q5 a hB ha S N w
    have hbi : b i = a i := by simp [b,draw,hi]
    have h := Q91 C b hb i d hd
    rw [hbi] at h
    exact h
  refine ⟨hrv,hbid,?_⟩
  apply dominated (add hrv (scale hB.le hbid))
  intro N
  have h := mono (fun w : Ω n N => Q92 C (draw a B S N w) (Q5 a hB ha S N w) i)
  rw [add',mul'] at h
  exact h

end N4

namespace N9

/-- Replacing any of the top bidders by lower bidders loses at least the
minimum separation between displaced and replacement bids. -/
lemma gap {ι : Type*} [DE ι] (top act : FS ι) (b : ι → ℝ)
    (δ : ℝ) (hδ : 0 ≤ δ) (hc : act.card = top.card) (hne : act ≠ top)
    (sep : ∀ u ∈ act \ top, ∀ v ∈ top \ act, b u + δ ≤ b v) :
    δ ≤ (∑ i ∈ top, b i) - ∑ i ∈ act, b i := by
  have hex : (act \ top).Nonempty := by
    by_contra h
    have sub : act ⊆ top := sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp h)
    exact hne (eq_of_subset_of_card_le sub hc.ge)
  let low := act \ top
  let high := top \ act
  let vals := low.image b
  have hv : vals.Nonempty := hex.image _
  let m := vals.max' hv
  have hm : m ∈ vals := max'_mem _ _
  obtain ⟨a,ha,heq⟩ := mem_image.mp hm
  have lower : ∀ i ∈ high, m+δ ≤ b i := fun i hi => heq ▸ sep a ha i hi
  have upper : ∀ i ∈ low, b i ≤ m := fun i hi => le_max' vals _ (mem_image_of_mem _ hi)
  have h1 : (∑ i ∈ low, b i) ≤ (low.card:ℝ)*m := by
    simpa using sl upper
  have h2 : (high.card:ℝ)*(m+δ) ≤ ∑ i ∈ high, b i := by
    simpa [mul_add] using sl lower
  have hc' : low.card = high.card := card_sdiff_comm hc
  have hl : 1 ≤ (low.card:ℝ) := by exact_mod_cast hex.card_pos
  have hcnt : (low.card:ℝ) = high.card := by exact_mod_cast hc'
  have a1 : (∑ i ∈ low, b i) + (∑ i ∈ act ∩ top, b i) = ∑ i ∈ act, b i := by
    rw [← sum_union (dj ..), si]
  have a2 : (∑ i ∈ high, b i) + (∑ i ∈ act ∩ top, b i) = ∑ i ∈ top, b i := by
    rw [inter_comm act top, ← sum_union (dj ..), si]
  rw [← hcnt] at h2
  nlinarith [mNN (sub_nonneg.mpr hl) hδ]

end N9

namespace N4
open AuctionModel N1 N7 N5 N3

variable {n k : ℕ} {B : ℝ}

/-- Efficient top-k welfare weakly dominates every full-supply allocation. -/
lemma Q77 (C : Cube n k B) (b : D n) (hb : Q1 B b) : 0 ≤ loss C b := by
  by_cases h : C.A b = C.Y b
  · simp [loss,h]
  · have ht := C.top b hb
    apply N9.gap (C.Y b) (C.A b) b 0 lr
      ((C.supply b hb).trans ht.1.symm) h
    intro u hu v hv
    simpa using ht.2 v (mS.mp hv).1 u (mS.mp hu).2

lemma Q36 (C : Cube n k B) (b : D n) (hb : Q1 B b)
    (hmis : C.A b ≠ C.Y b) {δ : ℝ} (hd : 0 ≤ δ)
    (hsep : ∀ i j : F n, i ≠ j → δ ≤ |b i-b j|) : δ ≤ loss C b := by
  have ht := C.top b hb
  apply N9.gap (C.Y b) (C.A b) b δ hd ((C.supply b hb).trans ht.1.symm) hmis
  intro u hu v hv
  have huY := (mS.mp hu).2
  have hvY := (mS.mp hv).1
  have cmp := ht.2 v hvY u huY
  have ne : u ≠ v := fun e => huY (e ▸ hvY)
  have sep := hsep u v ne
  rw [abs_of_nonpos (sub_nonpos.mpr cmp)] at sep
  linarith

lemma Q44 (C : Cube n k B) (b : D n) (hb : Q1 B b) {δ : ℝ}
    (hd : 0 < δ) :
    flag (C.A b ≠ C.Y b) ≤ flag (∃ i j : F n, i ≠ j ∧ |b i-b j| ≤ δ) + loss C b / δ := by
  classical
  have hn := dNN (Q77 C b hb) hd.le
  by_cases hmis : C.A b ≠ C.Y b
  · by_cases hc : ∃ i j : F n, i ≠ j ∧ |b i-b j| ≤ δ
    · simp only [flag,iP hmis,iP hc]; linarith
    · have hsep : ∀ i j : F n, i ≠ j → δ ≤ |b i-b j| :=
        fun i j hne => le_of_lt (lt_of_not_ge fun hh => hc ⟨i,j,hne,hh⟩)
      have h1 : 1 ≤ loss C b / δ := (le_div_iff₀ hd).2 (by simpa using Q36 C b hb hmis hd.le hsep)
      simpa only [flag,iP hmis,if_neg hc,zero_add] using h1
  · simp only [flag,if_neg hmis]
    exact add_nonneg (by split <;> norm_num) hn

/-- Separating near-ties from positive welfare losses turns expected efficiency into
agreement of the two winner sets on a face. -/
lemma Q7 (C : Cube n k B) (a : D n) (hB : 0 < B)
    (ha : Q1 B a) (S : FS (F n))
    (anti : Q0 (fun d N => mean (fun w : Ω n N =>
        flag (∃ i j : F n, i ≠ j ∧ |draw a B S N w i-draw a B S N w j| ≤ d))))
    (hw : van (fun N => mean (fun w : Ω n N => loss C (draw a B S N w)))) :
    van (bad C a S) := by
  apply Q19 hw anti
  intro d hd N
  calc
    bad C a S N ≤ mean (fun w : Ω n N =>
      flag (∃ i j : F n, i ≠ j ∧ |draw a B S N w i-draw a B S N w j| ≤ d) +
        loss C (draw a B S N w)/d) := by
      exact mono (fun w => Q44 C _ (Q5 a hB ha S N w) hd)
    _ = _ := by
      rw [add']
      congr 1
      simp only [mean,dmi,← sm]
      ring

lemma Q20 (C : Cube n k B) (a : D n) (hB : 0 < B)
    (ha : Q1 B a) (hinj : Inj a) (S : FS (F n))
    (hw : van (fun N => mean (fun w : Ω n N => loss C (draw a B S N w)))) :
    van (bad C a S) :=
  Q7 C a hB ha S (Q26 a hB hinj S) hw


end N4

namespace N4

open AuctionModel N5

variable {n k : ℕ} {B : ℝ}

/-- Equal winner counts cancel the common reserve term in total virtual surplus. -/
lemma Q78 (C : Cube n k B) (b : D n) (hb : Q1 B b) :
    (∑ i, (virt B C.A b i - virt B C.Y b i)) = (-2) * loss C b := by
  classical
  have total (A : D n → FS (F n)) :
      (∑ i, virt B A b i) = 2 * (∑ i ∈ A b, b i) - (A b).card * B := by
    simp [virt, ss, ms, nm]
  rw [ss, total, total, C.supply b hb, (C.top b hb).1, loss]
  ring

/-- Changing one winner indicator can change that bidder's virtual surplus by at most B. -/
lemma Q31 (C : Cube n k B) (b : D n) (hb : Q1 B b) (i : F n) :
    |virt B C.A b i - virt B C.Y b i| ≤
      B * flag (decide (i ∈ C.A b) ≠ decide (i ∈ C.Y b)) := by
  have h : |2*b i-B| ≤ B := abs_le.mpr ⟨by linarith [(hb i).1], by linarith [(hb i).2]⟩
  have hr : |B - 2*b i| ≤ B := by rw [abs_sub_comm]; exact h
  by_cases ha : i ∈ C.A b <;> by_cases hy : i ∈ C.Y b <;> simp [virt,flag,ha,hy,h,hr]

end N4

namespace N10
open N4 N1 N7 AuctionModel N3 N5

lemma Q79 (C : Cube n k B) (a : D n)
    (hB : 0 < B) (ha : Q1 B a) (hinj : Inj a) : C.A a = C.Y a := by
  classical
  have allfaces : ∀ S, van (bad C a S) := by
    apply faces
    intro S ih
    let E := fun i N => if i ∈ S then
      Q53 C a S i N + B*Q38 C a S i N else mesh B N
    have eVan : ∀ i, van (E i) := by
      intro i
      by_cases hi : i ∈ S
      · have he := Q69 C a hB ha hinj S i hi (ih i hi)
        simpa [E,hi] using add he.2.2 (scale hB.le he.2.1)
      · simpa [E,hi,mesh,dmi] using scale hB.le Q52
    apply Q20 C a hB ha hinj S
    apply N8.Q43 _ E _ eVan
    intro N
    let d := draw a B S N
    let P := fun i (w : Ω n N) => pay C.A C.r (d w) i - pay C.Y C.t (d w) i
    let V := fun i (w : Ω n N) => virt B C.A (d w) i - virt B C.Y (d w) i
    have cube (w : Ω n N) : Q1 B (d w) := Q5 a hB ha S N w
    apply N8.Q59 P V _ (fun i => E i N)
    · intro w
      simpa [P,pay,ss] using sub_nonneg.mpr (C.revenue (d w) (cube w))
    · intro w
      exact Q78 C (d w) (cube w)
    · intro i
      by_cases hi : i ∈ S
      · simp only [E,iP hi]
        have hp (w : Ω n N) : P i w ≤ V i w +
            (|P i w|+B*flag (decide (i ∈ C.A (d w)) ≠ decide (i ∈ C.Y (d w)))) :=
          N8.Q76 (le_refl _) (Q31 C (d w) (cube w) i)
        have hm := mono hp
        rw [add',add',mul'] at hm
        exact hm
      · simp only [E,if_neg hi]
        have va := (Q40 C.A C.r C.r_update C.act a hB ha S i hi N).1
        have vy := (Q40 C.Y C.t C.t_update C.efficient a hB ha S i hi N).2
        dsimp only [P, V]
        rw [sub'] at va vy
        rw [sub',sub']
        linarith
  have hf := allfaces U
  by_contra hn
  obtain ⟨N,hN⟩ := hf (1/2) (by norm_num)
  have h := hN N (le_refl N)
  simp [bad,Q86,flag,hn,N1.const] at h
  norm_num at h

end N10

/-- The full distinct-bid conjecture in MO 44164. -/
theorem OMA.solution : type_of% @OMA.S_mo_44164.main :=
  AuctionModel.Q14 (fun _hk _hkn hB C a ha ha' =>
    N10.Q79 C a hB (fun i => ⟨(ha i).1,(ha i).2.le⟩) ha')
