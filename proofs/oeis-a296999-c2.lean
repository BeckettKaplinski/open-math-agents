import OMAStatements.S_oeis_a296999_c2
import Mathlib

namespace OMA.S_oeis_a296999_c2
open Finset
open scoped Classical
noncomputable section

def stable (g : Pt → Pt) (s : Finset Pt) : Prop := ∀ p ∈ s, g p ∈ s

def fixedSets (g : Pt → Pt) (u : Finset Pt) (k : ℕ) : Finset (Finset Pt) :=
  (powersetCard k u).filter (stable g)

def ways (n : ℕ) (g : Pt → Pt) : ℚ :=
  ((fixedSets g (grid n) 4).filter (fun s => ¬rowAP s ∧ ¬rowAP (s.image Prod.swap))).card

def turn (n : ℕ) (p : Pt) : Pt := (n - 1 - p.2, p.1)

/- 每个对称先计算不变四点集总数，再减去含有行、列禁形的集合。
   最后证明轨道计数与这个固定点平均相等。 -/
def average (n : ℕ) : ℚ :=
  (ways n (axes n false false) + ways n (axes n true true) +
    2 * ways n (axes n true false) + 2 * ways n Prod.swap + 2 * ways n (turn n)) / 8

variable {g : Pt → Pt} {u v t s : Finset Pt} {p : Pt} {n k : ℕ}

@[simp] lemma mem_grid : p ∈ grid n ↔ p.1 < n ∧ p.2 < n := by simp [grid]
@[simp] lemma grid_card : (grid n).card = n*n := by simp [grid]

@[simp] lemma mem_fs : s ∈ fixedSets g u k ↔ s ⊆ u ∧ s.card = k ∧ stable g s := by
  simp [fixedSets, and_assoc]

/- 逐个移除非平凡循环，同时计算稳定的二元和四元子集数。 -/
def cycleOf (g : Pt → Pt) (t : Finset Pt) : Prop :=
  stable g t ∧ ∀ s, stable g s → ∀ x ∈ t, x ∈ s → t ⊆ s

set_option maxHeartbeats 1800000 in
lemma cycle_split (ht : t ⊆ u) (hc : cycleOf g t) (hv : stable g (u \ t))
    (hp : p ∈ t) (k : ℕ) :
    (fixedSets g u k).card = (fixedSets g (u \ t) k).card +
      if t.card ≤ k then (fixedSets g (u \ t) (k-t.card)).card else 0 := by
  let F := fixedSets g u k
  have h₀ : F.filter (fun s => p ∉ s) = fixedSets g (u \ t) k := by
    ext s
    simp only [F, mem_filter, mem_fs]
    constructor
    · rintro ⟨⟨hs, hk, hg⟩, hn⟩
      exact ⟨fun x hx => mem_sdiff.mpr ⟨hs hx, fun h => hn (hc.2 s hg x h hx hp)⟩, hk, hg⟩
    · rintro ⟨hs, hk, hg⟩
      exact ⟨⟨fun x hx => (mem_sdiff.mp (hs hx)).1, hk, hg⟩,
        fun h => (mem_sdiff.mp (hs h)).2 hp⟩
  rw [← h₀, add_comm, ← card_filter_add_card_filter_not (s := F) (fun s => p ∈ s)]
  congr 1
  split_ifs with h
  · refine card_bij (fun s _ => s \ t) ?_ ?_ ?_
    · intro s hs
      obtain ⟨⟨hsu,hk,hg⟩,hps⟩ := (show (s ⊆ u ∧ s.card = k ∧ stable g s) ∧ p ∈ s from
        by simpa only [F, mem_filter, mem_fs] using hs)
      refine mem_fs.mpr ⟨fun _ hx => mem_sdiff.mpr ⟨hsu (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩, ?_, ?_⟩
      · rw [card_sdiff_of_subset (hc.2 s hg p hp hps), hk]
      · intro x hx
        obtain ⟨hxs,hxt⟩ := mem_sdiff.mp hx
        exact mem_sdiff.mpr ⟨hg _ hxs,(mem_sdiff.mp (hv _ (mem_sdiff.mpr ⟨hsu hxs,hxt⟩))).2⟩
    · intro s hs w hw e
      simp only [F, mem_filter, mem_fs] at hs hw
      rw [← sdiff_union_of_subset (hc.2 s hs.1.2.2 p hp hs.2),
          ← sdiff_union_of_subset (hc.2 w hw.1.2.2 p hp hw.2), e]
    · intro s hs
      obtain ⟨hs, hk, hg⟩ := mem_fs.mp hs
      have hd : Disjoint s t := disjoint_left.mpr fun _ hx => (mem_sdiff.mp (hs hx)).2
      refine ⟨s ∪ t, mem_filter.mpr ⟨mem_fs.mpr ⟨?_, ?_, ?_⟩, mem_union_right _ hp⟩, ?_⟩
      · exact union_subset (Subset.trans hs sdiff_subset) ht
      · rw [card_union_of_disjoint hd, hk, Nat.sub_add_cancel h]
      · intro x hx
        exact mem_union.mpr ((mem_union.mp hx).imp (hg x) (hc.1 x))
      · ext x
        simp only [mem_sdiff, mem_union]
        have hx : x ∈ s → x ∉ t := fun h => (mem_sdiff.mp (hs h)).2
        tauto
  · apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro s hs
    simp only [F, mem_filter, mem_fs] at hs
    exact h (hs.1.2.1 ▸ card_le_card (hc.2 s hs.1.2.2 p hp hs.2) : t.card ≤ k)

def pins (g : Pt → Pt) (u : Finset Pt) := u.filter fun x => g x = x
def c₂ (f : ℚ) := f * (f-1) / 2
def c₄ (f : ℚ) := f * (f-1) * (f-2) * (f-3) / 24
def tot (d : ℕ) (N f : ℚ) :=
  c₄ f + if d = 2 then c₂ f * ((N-f)/2) + c₂ ((N-f)/2) else (N-f)/4

lemma cast_four (m : ℕ) : (m.choose 4 : ℚ) = c₄ m := by
  by_cases h : 4 ≤ m
  · have e := congrArg (Nat.cast : ℕ → ℚ) (Nat.descFactorial_eq_factorial_mul_choose m 4)
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.cast_mul,
      Nat.cast_sub (show 3 ≤ m by omega), Nat.cast_sub (show 2 ≤ m by omega),
      Nat.cast_sub (show 1 ≤ m by omega), Nat.sub_zero] at e
    norm_num [Nat.factorial] at e
    unfold c₄
    linarith
  · have : m ≤ 3 := by omega
    interval_cases m <;> norm_num [c₄, Nat.choose]

set_option maxHeartbeats 1800000 in
lemma count_cycles {d : ℕ} (hd : d = 2 ∨ d = 4)
    (hu : stable g u)
    (ha : ∀ x ∈ u, g x ≠ x → ∃ t, x ∈ t ∧ t.card = d ∧ cycleOf g t) :
    ((fixedSets g u 2).card : ℚ) =
      c₂ (pins g u).card + (if d = 2 then ((u.card : ℚ) - (pins g u).card)/2 else 0) ∧
    ((fixedSets g u 4).card : ℚ) = tot d u.card (pins g u).card := by
  induction u using Finset.strongInductionOn with
  | _ u ih =>
    by_cases h : ∀ x ∈ u, g x = x
    · have he (k : ℕ) : fixedSets g u k = powersetCard k u := by
        ext w
        simp only [mem_fs, mem_powersetCard]
        exact ⟨fun e => ⟨e.1,e.2.1⟩, fun e => ⟨e.1,e.2, fun y hy => by rwa [h y (e.1 hy)]⟩⟩
      have hp : pins g u = u := filter_true_of_mem h
      simp [hp, he, card_powersetCard, tot, cast_four, Nat.cast_choose_two, c₂]
    push Not at h
    obtain ⟨x,hx,hx'⟩ := h
    obtain ⟨w,hxw,hw,hc⟩ := ha x hx hx'
    have hw' := hc.2 u hu x hxw hx
    have hv : stable g (u \ w) := by
      intro z hz
      obtain ⟨hz,hn⟩ := mem_sdiff.mp hz
      refine mem_sdiff.mpr ⟨hu _ hz, fun he => hn ?_⟩
      by_cases h : g z = z
      · rwa [h] at he
      obtain ⟨b,hb,_,hb'⟩ := ha z hz h
      exact hb'.2 w hc.1 _ (hb'.1 _ hb) he hb
    have hp : pins g u = pins g (u \ w) := by
      ext z
      simp only [pins, mem_filter, mem_sdiff]
      refine ⟨fun ⟨hz,e⟩ => ⟨⟨hz, fun hzw => ?_⟩,e⟩,fun h => ⟨h.1.1,h.2⟩⟩
      have hz' : stable g {z} := by simp [stable,e]
      have : x = z := mem_singleton.mp (hc.2 {z} hz' z hzw (mem_singleton_self z) hxw)
      subst z
      exact hx' e
    have hlt : u \ w ⊂ u :=
      ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hx)).2 hxw⟩
    obtain ⟨i₂,i₄⟩ := ih _ hlt hv (fun y hy => ha y (mem_sdiff.mp hy).1)
    have h₀ : (fixedSets g (u \ w) 0).card = 1 := by
      apply card_eq_one.mpr
      refine ⟨∅,?_⟩
      ext s
      simp only [mem_fs, card_eq_zero,mem_singleton]
      exact ⟨fun e => e.2.1, by rintro rfl; simp [stable]⟩
    have hN : (u.card : ℚ) = ((u \ w).card : ℚ) + d := by
      exact_mod_cast (hw ▸ card_sdiff_add_card_eq_card hw').symm
    have hS := cycle_split hw' hc hv hxw
    rw [hp, hS 2, hS 4, hw, hN]
    rcases hd with rfl | rfl <;>
      norm_num [h₀,tot] at i₂ i₄ ⊢ <;>
      constructor <;> unfold c₂ at * <;> linarith

lemma inv_count (hu : stable g u) (hi : ∀ x ∈ u, g (g x) = x) :
    ((fixedSets g u 4).card : ℚ) = tot 2 u.card (pins g u).card := by
  refine (count_cycles (Or.inl rfl) hu ?_).2
  intro x hx h
  have e := hi x hx
  refine ⟨{g x,x}, by simp, by simp [h], ?_, ?_⟩
  · simp [stable,e]
  · intro w hw y hy hyw
    simp only [mem_insert, mem_singleton] at hy
    have hxy : x ∈ w := by rcases hy with rfl | rfl; exact e ▸ hw _ hyw; exact hyw
    exact insert_subset (hw _ hxy) (singleton_subset_iff.mpr hxy)

def line (n : ℕ) (b : Bool) := (range n).filter fun x => flipCoord n b x = x

lemma line_mem {b : Bool} {x : ℕ} : x ∈ line n b ↔ x < n ∧ flipCoord n b x = x := by
  simp [line]

lemma line_card (n : ℕ) (b : Bool) : (line n b).card = if b then n%2 else n := by
  cases b
  · simp [line,flipCoord]
  · have h : line n true = if n%2 = 1 then {n/2} else ∅ := by
      ext x
      split <;> simp [line_mem,flipCoord] <;> omega
    rw [h]
    split <;> simp <;> omega

lemma axis_stable (n : ℕ) (b c : Bool) : stable (axes n b c) (grid n) := by
  intro x hx
  simp only [mem_grid,axes,flipCoord] at *
  split_ifs <;> omega

lemma axis_count (n : ℕ) (b c : Bool) :
    ((fixedSets (axes n b c) (grid n) 4).card : ℚ) =
      tot 2 (n*n) ((line n b).card * (line n c).card) := by
  have h : pins (axes n b c) (grid n) = line n b ×ˢ line n c := by
    ext ⟨x,y⟩
    unfold pins
    rw [mem_filter,mem_product,mem_grid, line_mem,line_mem]
    simp only [axes,Prod.mk.injEq]
    tauto
  rw [inv_count (axis_stable n b c), h, grid_card,card_product,Nat.cast_mul,Nat.cast_mul]
  intro ⟨x,y⟩ hx
  simp only [mem_grid,axes,flipCoord,Prod.mk.injEq] at *
  split_ifs <;> omega

lemma swap_count (n : ℕ) :
    ((fixedSets Prod.swap (grid n) 4).card : ℚ) = tot 2 (n*n) n := by
  have h : pins Prod.swap (grid n) = (range n).image fun x => (x,x) := by
    ext ⟨x,y⟩
    simp [pins,Prod.swap]
    grind
  have hg : stable Prod.swap (grid n) := by
    intro x hx
    exact mem_grid.mpr (mem_grid.mp hx).symm
  rw [inv_count hg (by simp), h, grid_card, card_image_of_injective _ (by
    intro x y e; exact (Prod.mk.inj e).1),card_range,Nat.cast_mul]

lemma cycle_four (a b c d : Pt) (h₁ : g a = b) (h₂ : g b = c) (h₃ : g c = d)
    (h₄ : g d = a) : cycleOf g {a,b,c,d} := by
  constructor
  · intro x hx
    simp only [mem_insert,mem_singleton] at *
    grind
  · intro w hw y hy hyw z hz
    have ha : a ∈ w → b ∈ w := fun h => h₁ ▸ hw _ h
    have hb : b ∈ w → c ∈ w := fun h => h₂ ▸ hw _ h
    have hc : c ∈ w → d ∈ w := fun h => h₃ ▸ hw _ h
    have hd : d ∈ w → a ∈ w := fun h => h₄ ▸ hw _ h
    simp only [mem_insert,mem_singleton] at *
    grind

set_option maxHeartbeats 1800000 in
lemma turn_count (n : ℕ) :
    ((fixedSets (turn n) (grid n) 4).card : ℚ) = tot 4 (n*n) (n%2 : ℕ) := by
  have h : pins (turn n) (grid n) = (line n true).image fun x => (x,x) := by
    ext ⟨x,y⟩
    unfold pins
    rw [mem_filter,mem_grid,mem_image]
    simp only [turn,line_mem,flipCoord,ite_true,Prod.mk.injEq]
    constructor
    · intro h; exact ⟨x, by omega⟩
    · rintro ⟨z,hz⟩; omega
  have hg : stable (turn n) (grid n) := by
    intro x hx
    simp only [mem_grid, turn] at *
    omega
  suffices ∀ x ∈ grid n, turn n x ≠ x → ∃ t, x ∈ t ∧ t.card = 4 ∧ cycleOf (turn n) t by
    rw [(count_cycles (Or.inr rfl) hg this).2, h, grid_card, card_image_of_injective _ (by
      intro x y e; exact (Prod.mk.inj e).1),line_card,Nat.cast_mul]
    rfl
  rintro ⟨x,y⟩ hx hn
  simp only [mem_grid,turn,Ne,Prod.mk.injEq] at hx hn
  refine ⟨{(x,y),(n-1-y,x),(n-1-x,n-1-y),(y,n-1-x)}, by simp, ?_, ?_⟩
  · rw [card_insert_of_notMem,card_insert_of_notMem,card_insert_of_notMem,card_singleton] <;>
      simp only [mem_insert,mem_singleton,Prod.mk.injEq] <;> omega
  · apply cycle_four <;> apply Prod.ext <;> simp [turn] <;> omega

/- 把含水平禁形的四点集写成等差三点加一个点。若有两种写法，
   在连续四项中保留左边的三项，在间距比为 1:1:2 或 2:1:1 时保留长步长。 -/
def shape (r x d : ℕ) (p : Pt) : Finset Pt :=
  {p,(x,r),(x+d,r),(x+2*d,r)}

def clean (r x d : ℕ) (p : Pt) : Prop :=
  p.2 = r → p.1 ≠ x ∧ p.1 ≠ x+d ∧ p.1 ≠ x+2*d ∧
    p.1+d ≠ x ∧ p.1+2*d ≠ x ∧ p.1 ≠ x+4*d

variable {r x d y z i j : ℕ} {q : Pt}

lemma shape_card (hd : 0 < d) (hp : clean r x d p) :
    (shape r x d p).card = 4 := by
  unfold shape
  rw [card_insert_of_notMem, card_insert_of_notMem,card_insert_of_notMem,card_singleton] <;>
    simp only [mem_insert,mem_singleton,Prod.ext_iff,clean] at * <;> omega

set_option maxHeartbeats 1800000 in
lemma shape_eq (hd : 0 < d) (he : 0 < j) (hp : clean r x d p) (hq : clean i y j q)
    (eq : shape r x d p = shape i y j q) :
    r = i ∧ x = y ∧ d = j ∧ p = q := by
  have h₁ := eq.subset
  have h₂ := eq.symm.subset
  simp only [shape,insert_subset_iff,singleton_subset_iff,mem_insert,mem_singleton,
    Prod.ext_iff,clean] at h₁ h₂ hp hq ⊢
  grind (splits := 25)

set_option maxHeartbeats 1800000 in
lemma has_shape (hs : s.card = 4) (hr : rowAP s) :
    ∃ r x d p, 0 < d ∧ clean r x d p ∧ s = shape r x d p := by
  obtain ⟨r,x,d,hd,ha,hb,hc⟩ := hr
  let t : Finset Pt := {(x,r),(x+d,r),(x+2*d,r)}
  have hts : t ⊆ s := insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))
  have ht : t.card = 3 := by
    unfold t
    rw [card_insert_of_notMem,card_insert_of_notMem,card_singleton] <;> simp <;> omega
  obtain ⟨⟨z,w⟩,hz⟩ := card_eq_one.mp (show (s \ t).card = 1 by
    rw [card_sdiff_of_subset hts,hs,ht])
  have hout : (z,w) ∉ t := (mem_sdiff.mp (show (z,w) ∈ s \ t from hz.symm ▸ mem_singleton_self _)).2
  have h : s = shape r x d (z,w) := by
    rw [← sdiff_union_of_subset hts,hz,singleton_union]
    rfl
  simp only [t,mem_insert,mem_singleton,Prod.mk.injEq] at hout
  rw [h]
  by_cases hc : clean r x d (z,w)
  · exact ⟨r,x,d,_,hd,hc,rfl⟩
  simp only [clean] at hc
  have hw : w = r := by omega
  subst w
  have : z+d=x ∨ z+2*d=x ∨ z=x+4*d := by omega
  rcases this with h₁|h₂|h₃
  · refine ⟨r,z,d,(x+2*d,r),hd,by unfold clean; dsimp; omega,?_⟩
    ext ⟨a,b⟩
    simp only [shape,mem_insert,mem_singleton,Prod.mk.injEq]
    omega
  · refine ⟨r,z,2*d,(x+d,r),by omega,by unfold clean; dsimp; omega,?_⟩
    ext ⟨a,b⟩
    simp only [shape,mem_insert,mem_singleton,Prod.mk.injEq]
    omega
  · refine ⟨r,x,2*d,(x+d,r),by omega,by unfold clean; dsimp; omega,?_⟩
    ext ⟨a,b⟩
    simp only [shape,mem_insert,mem_singleton,Prod.mk.injEq]
    omega

lemma shape_bounds : shape r x d p ⊆ grid n ↔
    r < n ∧ x+2*d < n ∧ p ∈ grid n := by
  simp only [shape, insert_subset_iff, singleton_subset_iff, mem_grid]
  omega

lemma shape_row (hd : 0 < d) : rowAP (shape r x d p) :=
  ⟨r,x,d,hd,by simp [shape],by simp [shape],by simp [shape]⟩

set_option maxHeartbeats 1800000 in
lemma no_cross (hs : s.card = 4) (hr : rowAP s) (hv : rowAP (s.image Prod.swap)) : False := by
  obtain ⟨r,x,d,p,_,_,rfl⟩ := has_shape hs hr
  obtain ⟨i,y,j,hj,ha,hb,hc⟩ := hv
  simp only [shape,image_insert,image_singleton,Prod.swap,mem_insert,mem_singleton,
    Prod.mk.injEq] at ha hb hc
  omega

lemma swap_twice (s : Finset Pt) : (s.image Prod.swap).image Prod.swap = s := by
  simp [image_image,Function.comp_def]

lemma swap_card (s : Finset Pt) : (s.image Prod.swap).card = s.card :=
  card_image_of_injective _ (by intro a b h; exact Prod.swap_injective h)

lemma no_diagonal (hs : s.card = 4) (hg : stable Prod.swap s) : ¬rowAP s := by
  intro hr
  apply no_cross hs hr
  have he : s.image Prod.swap = s :=
    eq_of_subset_of_card_le (by intro x hx; obtain ⟨y,hy,rfl⟩ := mem_image.mp hx; exact hg y hy)
      (swap_card s).ge
  rwa [he]

lemma no_turn (hu : s ⊆ grid n) (hs : s.card = 4) (hg : stable (turn n) s) :
    ¬rowAP s ∧ ¬rowAP (s.image Prod.swap) := by
  constructor
  · intro hr
    apply no_cross hs hr
    obtain ⟨r,x,d,hd,ha,hb,hc⟩ := hr
    exact ⟨n-1-r,x,d,hd,mem_image_of_mem _ (hg _ ha),mem_image_of_mem _ (hg _ hb),
      mem_image_of_mem _ (hg _ hc)⟩
  · intro hv
    refine no_cross hs ?_ hv
    obtain ⟨r,x,d,hd,ha,hb,hc⟩ := hv
    have aux (a : ℕ) (h : (a,r) ∈ s.image Prod.swap) : (n-1-a,r) ∈ s ∧ a < n := by
      obtain ⟨⟨b,c⟩,hp,e⟩ := mem_image.mp h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact ⟨hg _ hp, (mem_grid.mp (hu hp)).2⟩
    have hl := (aux _ hc).2
    refine ⟨r,n-1-(x+2*d),d,hd,(aux _ hc).1,?_,?_⟩
    · rw [show n-1-(x+2*d)+d=n-1-(x+d) by omega]
      exact (aux _ hb).1
    · rw [show n-1-(x+2*d)+2*d=n-1-x by omega]
      exact (aux _ ha).1

lemma st_shape : stable g (shape r x d p) ↔
    g p ∈ shape r x d p ∧ g (x,r) ∈ shape r x d p ∧
      g (x+d,r) ∈ shape r x d p ∧ g (x+2*d,r) ∈ shape r x d p := by
  simp only [stable,shape,forall_mem_insert,mem_singleton,forall_eq]

set_option maxHeartbeats 1800000 in
lemma st_plain {c : Bool} (hr : r < n) (hb : p ∈ grid n) (hd : 0 < d) (hp : clean r x d p) :
    stable (axes n false c) (shape r x d p) ↔
      flipCoord n c r = r ∧ flipCoord n c p.2 = p.2 := by
  rw [st_shape]
  simp only [axes, shape, mem_insert,mem_singleton,Prod.ext_iff,clean] at hp ⊢
  simp only [mem_grid] at hb
  cases c <;> simp [flipCoord]
  grind (splits := 25)

set_option maxHeartbeats 1800000 in
lemma st_flip {c : Bool} (hr : r < n) (hd : 0 < d) (hx : x+2*d < n) (hb : p ∈ grid n)
    (hp : clean r x d p) :
    stable (axes n true c) (shape r x d p) ↔
      flipCoord n c r = r ∧
      ((p.2 = r ∧ p.1 = x+3*d ∧ 2*x+3*d+1 = n) ∨
       (p.2 ≠ r ∧ flipCoord n c p.2 = p.2 ∧ 2*p.1+1 = n ∧ 2*x+2*d+1 = n)) := by
  rw [st_shape]
  simp only [axes, shape, mem_insert, mem_singleton, Prod.ext_iff, clean] at hp ⊢
  simp only [mem_grid] at hb
  cases c <;> simp [flipCoord] <;> grind (splits := 25)

def bad (n : ℕ) (b c : Bool) :=
  (fixedSets (axes n b c) (grid n) 4).filter rowAP

lemma swap_axes {b c : Bool} (h : s ∈ fixedSets (axes n b c) (grid n) 4) :
    s.image Prod.swap ∈ fixedSets (axes n c b) (grid n) 4 := by
  obtain ⟨hu,hk,hg⟩ := mem_fs.mp h
  refine mem_fs.mpr ⟨?_,by rw [swap_card,hk],?_⟩
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact mem_grid.mpr (mem_grid.mp (hu hz)).symm
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact mem_image_of_mem Prod.swap (hg z hz)

set_option maxHeartbeats 1800000 in
lemma ways_axes (n : ℕ) (b c : Bool) :
    ways n (axes n b c) = tot 2 (n*n) ((line n b).card * (line n c).card)
      - (bad n b c).card - (bad n c b).card := by
  let F := fixedSets (axes n b c) (grid n) 4
  let G := F.filter (fun s => ¬rowAP s)
  have he : (G.filter (fun s => rowAP (s.image Prod.swap))).card = (bad n c b).card := by
    refine card_bij (fun s _ => s.image Prod.swap) ?_ ?_ ?_
    · intro s h
      obtain ⟨h,hr⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨swap_axes (mem_filter.mp h).1,hr⟩
    · intro s _ t _ h
      simpa only [swap_twice] using congrArg (fun w : Finset Pt => w.image Prod.swap) h
    · intro w h
      obtain ⟨h,hr⟩ := mem_filter.mp h
      refine ⟨w.image Prod.swap,mem_filter.mpr ⟨mem_filter.mpr ⟨swap_axes h,?_⟩,?_⟩,swap_twice w⟩
      · exact fun hv => no_cross (mem_fs.mp h).2.1 hr hv
      · rwa [swap_twice]
  have e₁ := card_filter_add_card_filter_not (s := F) rowAP
  have e₂ := card_filter_add_card_filter_not (s := G) (fun s => rowAP (s.image Prod.swap))
  rw [he] at e₂
  unfold G at e₂
  rw [filter_filter] at e₂
  rw [← axis_count]
  unfold ways bad
  unfold F at e₁ e₂
  have h₁ := congrArg (Nat.cast : ℕ → ℚ) e₁
  have h₂ := congrArg (Nat.cast : ℕ → ℚ) e₂
  simp only [Nat.cast_add] at h₁ h₂
  unfold bad at h₂
  linarith!

lemma ways_swap (n : ℕ) : ways n Prod.swap = tot 2 (n*n) n := by
  unfold ways
  rw [filter_true_of_mem,swap_count]
  intro s h
  obtain ⟨_,hs,hg⟩ := mem_fs.mp h
  have he : s.image Prod.swap = s :=
    eq_of_subset_of_card_le (by intro x hx; obtain ⟨y,hy,rfl⟩ := mem_image.mp hx; exact hg y hy)
      (swap_card s).ge
  rw [he]
  exact ⟨no_diagonal hs hg,no_diagonal hs hg⟩

lemma ways_turn (n : ℕ) : ways n (turn n) = tot 4 (n*n) (n%2 : ℕ) := by
  unfold ways
  rw [filter_true_of_mem,turn_count]
  intro s h
  obtain ⟨hu,hs,hg⟩ := mem_fs.mp h
  exact no_turn hu hs hg

/- 横坐标保持时，逐行、逐步长、逐起点选择第四点。 -/
def extras (n : ℕ) (c : Bool) (r x d : ℕ) :=
  ((range n) ×ˢ line n c).filter (clean r x d)

def params (n : ℕ) (c : Bool) :=
  (line n c).sigma fun r => (range n).sigma fun i =>
    (range (n-2*(i+1))).sigma fun x => extras n c r x (i+1)

lemma mem_params {c : Bool} :
    (⟨r,i,x,p⟩ : Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Pt) ∈ params n c ↔
    r < n ∧ flipCoord n c r = r ∧ x+2*(i+1) < n ∧ p ∈ grid n ∧
    flipCoord n c p.2 = p.2 ∧ clean r x (i+1) p := by
  simp only [params, extras, mem_sigma, mem_filter, mem_product, line_mem, mem_range, mem_grid]
  grind

set_option maxHeartbeats 1800000 in
lemma bad_plain_param (n : ℕ) (c : Bool) : (bad n false c).card = (params n c).card := by
  symm
  refine card_bij (fun a _ => shape a.1 a.2.2.1 (a.2.1+1) a.2.2.2) ?_ ?_ ?_
  · rintro ⟨r,i,x,p⟩ h
    obtain ⟨hr,hf,hx,hp,hg,hc⟩ := mem_params.mp h
    exact mem_filter.mpr ⟨mem_fs.mpr ⟨shape_bounds.mpr ⟨hr,hx,hp⟩,
      shape_card (by omega) hc,(st_plain hr hp (by omega) hc).mpr ⟨hf,hg⟩⟩,shape_row (by omega)⟩
  · rintro ⟨r,i,x,p⟩ h ⟨w,j,y,q⟩ h' e
    obtain ⟨_,_,_,_,_,hc⟩ := mem_params.mp h
    obtain ⟨_,_,_,_,_,hc'⟩ := mem_params.mp h'
    obtain ⟨rfl,rfl,e',rfl⟩ := shape_eq (by omega) (by omega) hc hc' e
    rw [Nat.succ.inj e']
  · intro s hs
    obtain ⟨h,hr⟩ := mem_filter.mp hs
    obtain ⟨hu,hk,hg⟩ := mem_fs.mp h
    obtain ⟨r,x,(_|i),p,hd,hc,rfl⟩ := has_shape hk hr
    · omega
    obtain ⟨hr,hx,hp⟩ := shape_bounds.mp hu
    obtain ⟨hf,hg⟩ := (st_plain hr hp hd hc).mp hg
    exact ⟨⟨r,i,x,p⟩,mem_params.mpr ⟨hr,hf,hx,hp,hg,hc⟩,rfl⟩

def addIf (P : Prop) [Decidable P] (a : Pt) (t : Finset Pt) :=
  if P then insert a t else t

lemma mem_addIf {P : Prop} [Decidable P] :
    p ∈ addIf P q t ↔ (P ∧ p = q) ∨ p ∈ t := by
  unfold addIf
  split <;> simp_all

lemma card_addIf (P : Prop) [Decidable P] (a : Pt) (t : Finset Pt)
    (h : P → a ∉ t) :
    ((addIf P a t).card : ℚ) = t.card + (if P then 1 else 0) := by
  unfold addIf
  split <;> simp_all

def barred (n r x d : ℕ) : Finset Pt :=
  addIf (d ≤ x) (x-d,r) (addIf (2*d ≤ x) (x-2*d,r)
    (addIf (x+4*d < n) (x+4*d,r) {(x,r),(x+d,r),(x+2*d,r)}))

set_option maxHeartbeats 1800000 in
lemma extras_card {c : Bool} (hr : r ∈ line n c) (hd : 0 < d) (hx : x+2*d < n) :
    ((extras n c r x d).card : ℚ) = (n * ((line n c).card : ℚ) - 3)
      - (if d ≤ x then 1 else 0) - (if 2*d ≤ x then 1 else 0) -
        (if x+4*d < n then 1 else 0) := by
  have he : extras n c r x d = (range n ×ˢ line n c) \ barred n r x d := by
    ext ⟨a,b⟩
    simp only [extras,mem_filter,mem_sdiff,barred,mem_addIf,mem_insert,mem_singleton,
      mem_product,mem_range,Prod.mk.injEq,clean]
    grind (splits := 20)
  have hsub : barred n r x d ⊆ range n ×ˢ line n c := by
    rintro ⟨a,b⟩ h
    simp only [barred,mem_addIf,mem_insert,mem_singleton,mem_product,mem_range,Prod.mk.injEq] at *
    grind
  have hc : ((barred n r x d).card : ℚ) =
      3 + (if x+4*d < n then 1 else 0) + (if 2*d ≤ x then 1 else 0) +
        (if d ≤ x then 1 else 0) := by
    unfold barred
    rw [card_addIf,card_addIf,card_addIf,card_insert_of_notMem,card_insert_of_notMem,
      card_singleton]
    · norm_num
    all_goals
      simp only [mem_addIf,mem_insert,mem_singleton,Prod.mk.injEq]
      omega
  have H := congrArg (Nat.cast : ℕ → ℚ) (card_sdiff_add_card_eq_card hsub)
  rw [Nat.cast_add,hc,card_product,card_range,Nat.cast_mul] at H
  rw [he]
  linarith

set_option maxHeartbeats 1800000 in
lemma sum_extra {c : Bool} (hr : r ∈ line n c) (hd : 0 < d) :
    (∑ x ∈ range (n-2*d), ((extras n c r x d).card : ℚ)) =
      (↑(n-2*d) : ℚ) * (n * ((line n c).card : ℚ) - 3) -
      ↑(n-3*d) - ↑(n-4*d) - ↑(n-4*d) := by
  have h₁ : ((range (n-2*d)).filter (fun x => d ≤ x)) = Ico d (n-2*d) := by
    ext; simp; omega
  have h₂ : ((range (n-2*d)).filter (fun x => 2*d ≤ x)) = Ico (2*d) (n-2*d) := by
    ext; simp; omega
  have h₃ : ((range (n-2*d)).filter (fun x => x+4*d < n)) = range (n-4*d) := by
    ext; simp; omega
  rw [sum_congr rfl (fun x hx => extras_card (x := x) hr hd (by
    simp only [mem_range] at hx; omega))]
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, sum_boole, h₁,h₂,h₃,card_range,
    Nat.card_Ico,show n-2*d-d=n-3*d by omega,show n-2*d-2*d=n-4*d by omega]
  ring

/- 对每个正步长 d，跨度为 k*d 的起点数为 n-k*d（自然数减法）。 -/
def spans (n k : ℕ) : ℚ :=
  (n/k : ℕ) * (n : ℚ) - k * ((n/k : ℕ) : ℚ) * (((n/k : ℕ) : ℚ) + 1) / 2

set_option maxHeartbeats 1800000 in
lemma sum_spans (n k : ℕ) (hk : 0 < k) :
    (∑ i ∈ range n, (↑(n-k*(i+1)) : ℚ)) = spans n k := by
  have h₀ : (∑ i ∈ range n, (↑(n-k*(i+1)) : ℚ)) =
      ∑ i ∈ range (n/k), (↑(n-k*(i+1)) : ℚ) := by
    symm
    apply sum_subset (range_mono (Nat.div_le_self n k))
    intro i _ hi
    rw [mem_range,not_lt] at hi
    have h := (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_of_le hi)
    rw [Nat.mul_comm, Nat.sub_eq_zero_of_le h.le, Nat.cast_zero]
  rw [h₀]
  have hh (i) (hi : i ∈ range (n/k)) :
      (↑(n-k*(i+1)) : ℚ) = n - (k:ℚ) * ((i:ℚ)+1) := by
    have h := (Nat.le_div_iff_mul_le hk).mp (show i+1 ≤ n/k from mem_range.mp hi)
    rw [Nat.mul_comm] at h
    rw [Nat.cast_sub h,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have hs (m : ℕ) : (∑ i ∈ range m, (i : ℚ)) = (m:ℚ) * (m-1) / 2 := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ,ih,Nat.cast_succ]; ring
  rw [sum_congr rfl hh, sum_sub_distrib, ← mul_sum, sum_add_distrib, hs]
  simp only [sum_const, card_range,nsmul_eq_mul,spans]
  ring

lemma bad_plain (n : ℕ) (c : Bool) :
    ((bad n false c).card : ℚ) =
      (line n c).card * (spans n 2 * (n * ((line n c).card : ℚ) - 3)
        - spans n 3 - spans n 4 - spans n 4) := by
  rw [bad_plain_param]
  simp only [params,card_sigma,Nat.cast_sum]
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro r hr
  rw [sum_congr rfl (fun i _ => sum_extra (d := i+1) hr (by omega))]
  simp only [sum_sub_distrib, ← sum_mul, sum_spans _ _ (by decide : 0 < 2),
    sum_spans _ _ (by decide : 0 < 3),sum_spans _ _ (by decide : 0 < 4)]

/- 横坐标反转时，同一行的四点构成居中的四项等差数列。
   若第四点在另一行，则三项等差数列居中，第四点也在中列上。 -/
def H (n : ℕ) := (n+2-2*(n%2))/6
def J (n : ℕ) := if n%2 = 1 then n/2 else 0

def mirror (n : ℕ) (c : Bool) (r : ℕ) :=
  (range (H n)).disjSum (range (J n) ×ˢ (line n c).erase r)

def code (n r : ℕ) : ℕ ⊕ (ℕ × ℕ) → ℕ × ℕ × Pt
  | .inl i =>
    let d := 2*i+1+n%2
    let x := (n-1-3*d)/2
    (x,d,(x+3*d,r))
  | .inr (i,w) => (n/2-(i+1),i+1,(n/2,w))

def good (n : ℕ) (c : Bool) (r : ℕ) (a : ℕ × ℕ × Pt) :=
  0 < a.2.1 ∧ clean r a.1 a.2.1 a.2.2 ∧
    shape r a.1 a.2.1 a.2.2 ∈ bad n true c

lemma mk_good {c : Bool} (hr : r ∈ line n c) (hd : 0 < d) (hx : x+2*d < n)
    (hp : p ∈ grid n) (hc : clean r x d p)
    (hv : (p.2 = r ∧ p.1 = x+3*d ∧ 2*x+3*d+1 = n) ∨
       (p.2 ≠ r ∧ flipCoord n c p.2 = p.2 ∧ 2*p.1+1 = n ∧ 2*x+2*d+1 = n)) :
    good n c r (x,d,p) := by
  obtain ⟨hr,e⟩ := line_mem.mp hr
  exact ⟨hd,hc,mem_filter.mpr ⟨mem_fs.mpr ⟨shape_bounds.mpr ⟨hr,hx,hp⟩,shape_card hd hc,
    (st_flip hr hd hx hp hc).mpr ⟨e,hv⟩⟩,shape_row hd⟩⟩

set_option maxHeartbeats 1800000 in
lemma code_good {c : Bool} {a : ℕ ⊕ (ℕ × ℕ)} (hr : r ∈ line n c)
    (h : a ∈ mirror n c r) : good n c r (code n r a) := by
  have hr' := (line_mem.mp hr).1
  rcases a with i|⟨i,w⟩
  · simp only [mirror,inl_mem_disjSum,mem_range,H] at h
    simp only [code]
    apply mk_good hr
    · omega
    · omega
    · rw [mem_grid]; dsimp; omega
    · simp only [clean]; omega
    · left; dsimp; omega
  · simp only [mirror,inr_mem_disjSum,mem_product,mem_range,mem_erase,line_mem,J] at h
    split_ifs at h <;> [skip; omega]
    simp only [code]
    apply mk_good hr
    · omega
    · omega
    · rw [mem_grid]; dsimp; omega
    · simp only [clean]; omega
    · right; exact ⟨h.2.1,h.2.2.2,by dsimp; omega,by omega⟩

set_option maxHeartbeats 1800000 in
lemma code_inj {c : Bool} {a b : ℕ ⊕ (ℕ × ℕ)}
    (ha : a ∈ mirror n c r) (hb : b ∈ mirror n c r) (e : code n r a = code n r b) :
    a = b := by
  rcases a with i|⟨i,w⟩ <;> rcases b with j|⟨j,v⟩ <;>
    simp only [mirror,inl_mem_disjSum,inr_mem_disjSum,mem_product,mem_erase,code,
      Prod.mk.injEq] at ha hb e <;> grind

set_option maxHeartbeats 1800000 in
lemma bad_flip_param (n : ℕ) (c : Bool) :
    (bad n true c).card = ((line n c).sigma (mirror n c)).card := by
  symm
  refine card_bij (fun a _ => let z := code n a.1 a.2; shape a.1 z.1 z.2.1 z.2.2) ?_ ?_ ?_
  · intro a h
    exact (code_good (mem_sigma.mp h).1 (mem_sigma.mp h).2).2.2
  · rintro ⟨r,a⟩ ha ⟨w,b⟩ hb e
    obtain ⟨hr,ha⟩ := mem_sigma.mp ha
    obtain ⟨hw,hb⟩ := mem_sigma.mp hb
    obtain ⟨hd,hc,_⟩ := code_good hr ha
    obtain ⟨hd',hc',_⟩ := code_good hw hb
    obtain ⟨rfl,ex,ed,ep⟩ := shape_eq hd hd' hc hc' e
    have E := code_inj ha hb (Prod.ext ex (Prod.ext ed ep))
    cases E
    rfl
  · intro s hs
    obtain ⟨h,hr⟩ := mem_filter.mp hs
    obtain ⟨hu,hk,hg⟩ := mem_fs.mp h
    obtain ⟨r,x,d,⟨z,w⟩,hd,hc,rfl⟩ := has_shape hk hr
    obtain ⟨hr,hx,hp⟩ := shape_bounds.mp hu
    obtain ⟨hf,hv⟩ := (st_flip hr hd hx hp hc).mp hg
    have hl := line_mem.mpr ⟨hr,hf⟩
    simp only [mem_grid] at hp
    rcases hv with ⟨hw,hz,he⟩|⟨hw,hw',hz,he⟩
    · have hm : n%2 = (d-1)%2 := by
        rw [show n = (d-1)+2*(x+d+1) by omega,Nat.add_mul_mod_self_left]
      have hd' : 2*((d-1)/2)+1+n%2 = d := by omega
      have hx' : (n-1-3*d)/2 = x := by omega
      refine ⟨⟨r,.inl ((d-1)/2)⟩,mem_sigma.mpr ⟨hl,?_⟩,?_⟩
      · simp only [mirror,inl_mem_disjSum,mem_range,H]
        omega
      · dsimp only [code]
        rw [hd',hx']
        congr 1
        apply Prod.ext <;> dsimp <;> omega
    · refine ⟨⟨r,.inr (d-1,w)⟩,mem_sigma.mpr ⟨hl,?_⟩,?_⟩
      · simp only [mirror,inr_mem_disjSum,mem_product,mem_range,mem_erase,line_mem,J]
        exact ⟨by split <;> omega,hw,hp.2,hw'⟩
      · dsimp only [code]
        congr 1 <;> first | omega | (apply Prod.ext <;> dsimp; omega)

lemma bad_flip (n : ℕ) (c : Bool) :
    ((bad n true c).card : ℚ) =
      (line n c).card * ((H n : ℚ) + J n * (((line n c).card : ℚ)-1)) := by
  rw [bad_flip_param,card_sigma,Nat.cast_sum,← nsmul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro r hr
  have hp := card_pos.mpr (show (line n c).Nonempty from ⟨r,hr⟩)
  rw [mirror,card_disjSum,card_product,card_range,card_range,card_erase_of_mem hr,
    Nat.cast_add,Nat.cast_mul,Nat.cast_sub hp,Nat.cast_one]


/- 在八个运动上右乘是置换。第一位记录是否交换坐标，后两位记录反转。 -/
def compM (m k : Motion) : Motion :=
  (m.1 ^^ k.1, m.2.1 ^^ (if m.1 then k.2.2 else k.2.1),
    m.2.2 ^^ (if m.1 then k.2.1 else k.2.2))

lemma right_perm (k : Motion) : Function.Bijective (fun m => compM m k) := by
  apply Finite.injective_iff_bijective.mp
  rintro ⟨a,b,c⟩ ⟨a',b',c'⟩ e
  have hi : ∀ u v w : Bool, (u ^^ w) = (v ^^ w) → u = v := by decide
  simp only [compM,Prod.mk.injEq] at e
  obtain ⟨e,f,g⟩ := e
  cases hi _ _ _ e
  cases hi _ _ _ f
  cases hi _ _ _ g
  rfl

lemma flip_twice (b c : Bool) (hx : x < n) :
    flipCoord n b (flipCoord n c x) = flipCoord n (b ^^ c) x := by
  cases b <;> cases c <;> simp [flipCoord]
  omega

lemma comp_motion (m k : Motion) (hp : p ∈ grid n) :
    motion n m (motion n k p) = motion n (compM m k) p := by
  obtain ⟨hx,hy⟩ := mem_grid.mp hp
  rcases m with ⟨_|_,b,c⟩ <;> rcases k with ⟨_|_,y,z⟩ <;>
    simp [motion,compM,axes,flip_twice _ _ hx,flip_twice _ _ hy]

lemma axis_inv (b c : Bool) (hp : p ∈ grid n) :
    axes n b c (axes n b c p) = p := by
  simp only [axes,flip_twice b b (mem_grid.mp hp).1,flip_twice c c (mem_grid.mp hp).2]
  simp [flipCoord]

lemma axis_image (b c : Bool) (hu : s ⊆ grid n) :
    (s.image (axes n b c)).image (axes n b c) = s := by
  rw [image_image]
  exact (image_congr (g := id) (fun _ hp => axis_inv b c (hu hp))).trans (image_id)

lemma axis_ap (b c : Bool) (hu : s ⊆ grid n) (h : rowAP s) :
    rowAP (s.image (axes n b c)) := by
  obtain ⟨r,x,d,hd,ha,hb,hc⟩ := h
  have hx : x+2*d < n := (mem_grid.mp (hu hc)).1
  cases b
  · exact ⟨flipCoord n c r,x,d,hd,mem_image_of_mem (axes n false c) ha,
      mem_image_of_mem (axes n false c) hb,mem_image_of_mem (axes n false c) hc⟩
  · refine ⟨flipCoord n c r,n-1-(x+2*d),d,hd,mem_image_of_mem (axes n true c) hc,?_,?_⟩
    · rw [show n-1-(x+2*d)+d=n-1-(x+d) by omega]
      exact mem_image_of_mem (axes n true c) hb
    · rw [show n-1-(x+2*d)+2*d=n-1-x by omega]
      exact mem_image_of_mem (axes n true c) ha

lemma no_axis_ap (b c : Bool) (hu : s ⊆ grid n) (h : ¬rowAP s) :
    ¬rowAP (s.image (axes n b c)) := by
  intro e
  have ev : s.image (axes n b c) ⊆ grid n := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact axis_stable n b c x (hu hx)
  have h' := axis_ap b c ev e
  rw [axis_image b c hu] at h'
  exact h h'

lemma mem_placed : s ∈ placements n ↔
    (s ⊆ grid n ∧ s.card = 4) ∧ ¬rowAP s ∧ ¬rowAP (s.image Prod.swap) := by
  simp only [placements,mem_filter,mem_powersetCard]

lemma swap_grid (hu : s ⊆ grid n) : s.image Prod.swap ⊆ grid n := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact mem_grid.mpr (mem_grid.mp (hu hy)).symm

lemma axes_placed (b c : Bool) (hs : s ∈ placements n) :
    s.image (axes n b c) ∈ placements n := by
  obtain ⟨⟨hu,hk⟩,hr,hv⟩ := mem_placed.mp hs
  have he : (s.image (axes n b c)).image Prod.swap =
      (s.image Prod.swap).image (axes n c b) := by rw [image_image,image_image]; rfl
  rw [mem_placed, he]
  refine ⟨⟨?_,?_⟩,no_axis_ap b c hu hr,no_axis_ap c b (swap_grid hu) hv⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact axis_stable n b c x (hu hx)
  · rw [← hk]
    exact le_antisymm card_image_le (by
      have h := card_image_le (s := s.image (axes n b c)) (f := axes n b c)
      rwa [axis_image b c hu] at h)

def act (n : ℕ) (m : Motion) (s : Finset Pt) := s.image (motion n m)

lemma act_placed (m : Motion) (hs : s ∈ placements n) : act n m s ∈ placements n := by
  rcases m with ⟨_|_,b,c⟩
  · exact axes_placed b c hs
  · have ht : s.image Prod.swap ∈ placements n := by
      obtain ⟨⟨hu,hk⟩,hr,hv⟩ := mem_placed.mp hs
      rw [mem_placed,swap_twice,swap_card]
      exact ⟨⟨swap_grid hu,hk⟩,hv,hr⟩
    have h := axes_placed b c ht
    rw [image_image] at h
    exact h

lemma act_comp (m k : Motion) (hs : s ∈ placements n) :
    act n m (act n k s) = act n (compM m k) s := by
  unfold act
  rw [image_image]
  exact image_congr fun _ hp => comp_motion m k ((mem_placed.mp hs).1.1 hp)


lemma mem_orbit : t ∈ orbitSet n s ↔ ∃ m, act n m s = t := by
  simp [orbitSet,act]

lemma act_id (s : Finset Pt) : act n (false,false,false) s = s := by
  change s.image id = s
  exact image_id

lemma orbit_move (k : Motion) (hs : s ∈ placements n) :
    orbitSet n (act n k s) = orbitSet n s := by
  ext t
  rw [mem_orbit,mem_orbit]
  constructor
  · rintro ⟨m,rfl⟩
    exact ⟨compM m k,(act_comp m k hs).symm⟩
  · rintro ⟨m,rfl⟩
    obtain ⟨l,rfl⟩ := (right_perm k).2 m
    exact ⟨l,act_comp l k hs⟩

lemma orbit_fiber (hs : s ∈ placements n) :
    (placements n).filter (fun t => orbitSet n t = orbitSet n s) = orbitSet n s := by
  ext t
  rw [mem_filter]
  constructor
  · rintro ⟨_,h⟩
    rw [← h,mem_orbit]
    exact ⟨_,act_id t⟩
  · intro h
    obtain ⟨k,rfl⟩ := mem_orbit.mp h
    exact ⟨act_placed k hs,orbit_move k hs⟩

def stabilizers (n : ℕ) (s : Finset Pt) :=
  (univ : Finset Motion).filter fun m => act n m s = s

lemma card_transporter (hs : s ∈ placements n) (ht : t ∈ orbitSet n s) :
    (stabilizers n t).card = ((univ : Finset Motion).filter fun m => act n m s = t).card := by
  obtain ⟨k,rfl⟩ := mem_orbit.mp ht
  refine card_bij (fun m _ => compM m k) ?_ ?_ ?_
  · intro m hm
    exact mem_filter.mpr ⟨mem_univ _,(act_comp m k hs).symm.trans (mem_filter.mp hm).2⟩
  · intro m _ l _ e
    exact (right_perm k).1 e
  · intro l hl
    obtain ⟨m,rfl⟩ := (right_perm k).2 l
    exact ⟨m,mem_filter.mpr ⟨mem_univ _,(act_comp m k hs).trans (mem_filter.mp hl).2⟩,rfl⟩

/- 沿一个轨道求稳定子大小的和。固定代表元后，送它到轨道内某点的
   运动数等于该点的稳定子大小。对所有目标点求和就数完了八个运动。 -/
lemma orbit_weight (hs : s ∈ placements n) :
    (∑ t ∈ orbitSet n s, (stabilizers n t).card) = 8 := by
  rw [sum_congr rfl (fun _ ht => card_transporter hs ht)]
  have h (m : Motion) (_ : m ∈ (univ : Finset Motion)) : act n m s ∈ orbitSet n s :=
    mem_orbit.mpr ⟨m,rfl⟩
  have e := sum_fiberwise_of_maps_to (g := fun m => act n m s) h (fun _ => (1:ℕ))
  simpa [Motion] using e

def numFixed (n : ℕ) (m : Motion) :=
  ((placements n).filter fun s => act n m s = s).card

lemma burnside (n : ℕ) : (∑ m : Motion, (numFixed n m : ℚ)) = 8 * a n := by
  have h (s) (hs : s ∈ placements n) : orbitSet n s ∈ (placements n).image (orbitSet n) :=
    mem_image_of_mem _ hs
  have h₁ : (∑ m : Motion, numFixed n m) =
      ∑ s ∈ placements n, (stabilizers n s).card := by
    have hf {α : Type} (S : Finset α) (p : α → Prop) [DecidablePred p] :
        (S.filter p).card = ∑ a ∈ S, if p a then 1 else 0 := by simp [sum_boole]
    simp only [numFixed,stabilizers,hf]
    rw [sum_comm]
  have h₂ : (∑ s ∈ placements n, (stabilizers n s).card) =
      ((placements n).image (orbitSet n)).card * 8 := by
    rw [← sum_fiberwise_of_maps_to (g := orbitSet n) h,← smul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro y hy
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hy
    rw [orbit_fiber hs,orbit_weight hs]
  rw [← Nat.cast_sum,h₁,h₂,Nat.cast_mul,a]
  norm_num [mul_comm]


lemma num_ways (n : ℕ) (m : Motion) :
    (numFixed n m : ℚ) = ways n (motion n m) := by
  have he : ((placements n).filter fun s => act n m s = s) =
      ((fixedSets (motion n m) (grid n) 4).filter
        fun s => ¬rowAP s ∧ ¬rowAP (s.image Prod.swap)) := by
    ext s
    rw [mem_filter,mem_filter,mem_fs]
    constructor
    · rintro ⟨hs,e⟩
      obtain ⟨⟨hu,hk⟩,hv⟩ := mem_placed.mp hs
      refine ⟨⟨hu,hk,?_⟩,hv⟩
      exact image_subset_iff.mp e.subset
    · rintro ⟨⟨hu,hk,hs⟩,hv⟩
      have hp := mem_placed.mpr ⟨⟨hu,hk⟩,hv⟩
      refine ⟨hp,eq_of_subset_of_card_le (image_subset_iff.mpr hs) ?_⟩
      exact (hk.trans (mem_placed.mp (act_placed m hp)).1.2.symm).le
  unfold numFixed ways
  rw [he]

lemma fixed_transport {m l k : Motion} (hc : compM l k = compM k m)
    (h : s ∈ (placements n).filter fun s => act n m s = s) :
    act n k s ∈ (placements n).filter fun s => act n l s = s := by
  obtain ⟨hs,h⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨act_placed k hs,?_⟩
  rw [act_comp l k hs,hc,← act_comp k m hs,h]

lemma conjugate (n : ℕ) (m l k : Motion)
    (hk : compM k k = (false,false,false)) (hc : compM l k = compM k m)
    (hd : compM m k = compM k l) : numFixed n m = numFixed n l := by
  unfold numFixed
  refine card_bij' (fun s _ => act n k s) (fun s _ => act n k s)
    (fun _ h => fixed_transport hc h) (fun _ h => fixed_transport hd h) ?_ ?_
  all_goals
    intro s hs
    rw [act_comp k k (mem_filter.mp hs).1,hk,act_id]

/- 八项依次配对为五个共轭类。 -/
lemma orbit_average (n : ℕ) : a n = average n := by
  have h := burnside n
  simp only [Motion,Fintype.sum_prod_type,Fintype.sum_bool] at h
  rw [conjugate n (false,false,true) (false,true,false) (true,false,false) rfl rfl rfl,
      conjugate n (true,true,true) (true,false,false) (false,true,false) rfl rfl rfl,
      conjugate n (true,false,true) (true,true,false) (true,false,false) rfl rfl rfl] at h
  simp only [num_ways] at h
  have h₁ (b c : Bool) : motion n (false,b,c) = axes n b c := rfl
  have h₂ : motion n (true,false,false) = Prod.swap := rfl
  have h₃ : motion n (true,true,false) = turn n := rfl
  simp only [h₁,h₂,h₃] at h
  unfold average
  linarith

/- 从上述计数推导 Ludwig 给出的准多项式。 -/
def formula (n : ℕ) : ℚ :=
  ((n : ℚ) ^ 8 - 6 * (n : ℚ) ^ 6 - 12 * (n : ℚ) ^ 5 + 64 * (n : ℚ) ^ 4 + 8 * (n : ℚ) ^ 3 -
      136 * (n : ℚ) ^ 2 +
      (if n % 2 = 1 then 14 * (n : ℚ) ^ 4 - 96 * (n : ℚ) ^ 3 + 162 * (n : ℚ) ^ 2 - 92 * (n : ℚ) + 93
        else 0)) / 192 +
    (if n % 6 = 2 then (n : ℚ) / 6 else 0) + (if n % 4 = 2 then (n : ℚ) / 4 else 0) +
    (if n % 6 = 5 then ((n : ℚ) + 1) / 6 else 0)

set_option maxHeartbeats 12000000 in
lemma count_formula (n : ℕ) : a n = formula n := by
  rw [orbit_average]
  simp only [average,ways_axes,ways_swap,ways_turn,bad_plain,bad_flip,line_card,Bool.false_eq_true,
    if_true,if_false,tot,c₂,c₄,spans,J,formula]
  obtain ⟨k,r,hr,rfl⟩ : ∃ k r, r < 12 ∧ n = 12*k+r := ⟨n/12,n%12,by omega,by omega⟩
  have h₂ : (12*k+r)/2 = 6*k+r/2 := by omega
  have h₃ : (12*k+r)/3 = 4*k+r/3 := by omega
  have h₄ : (12*k+r)/4 = 3*k+r/4 := by omega
  have hH : H (12*k+r) = 2*k + H r := by unfold H; omega
  have m₂ : (12*k+r)%2 = r%2 := by omega
  have m₄ : (12*k+r)%4 = r%4 := by omega
  have m₆ : (12*k+r)%6 = r%6 := by omega
  simp only [h₂,h₃,h₄,hH,m₂,m₄,m₆]
  interval_cases r <;> norm_num [H] <;> ring

/- 由已证的计数公式检验系数。以下代数部分改编自父版
   https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a296999.lean 。 -/
set_option maxHeartbeats 0 in
lemma Eall (m : ℕ) : (1 : ℚ) * formula (m + 24) + (-3 : ℚ) * formula (m + 23) + (1 : ℚ) * formula (m + 22) +
      (4 : ℚ) * formula (m + 21) + (-4 : ℚ) * formula (m + 20) + (4 : ℚ) * formula (m + 19) + (-5 : ℚ) * formula (m + 18) + (-1 : ℚ) * formula (m + 17) + (5 : ℚ) * formula (m + 16) + (-6 : ℚ) * formula (m + 15) +
      (10 : ℚ) * formula (m + 14) + (-8 : ℚ) * formula (m + 13) + (0 : ℚ) * formula (m + 12) + (8 : ℚ) * formula (m + 11) + (-10 : ℚ) * formula (m + 10) + (6 : ℚ) * formula (m + 9) + (-5 : ℚ) * formula (m + 8) +
      (1 : ℚ) * formula (m + 7) + (5 : ℚ) * formula (m + 6) + (-4 : ℚ) * formula (m + 5) + (4 : ℚ) * formula (m + 4) +
      (-4 : ℚ) * formula (m + 3) + (-1 : ℚ) * formula (m + 2) + (3 : ℚ) * formula (m + 1) + (-1 : ℚ) * formula (m + 0) = 0 := by
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 12 ∧ m = 12 * k + r := ⟨m / 12, m % 12, by omega, by omega⟩
  have h : ∀ c, (12*k+c)%2 = c%2 ∧ (12*k+c)%4 = c%4 ∧ (12*k+c)%6 = c%6 := fun c => ⟨by omega, by omega, by omega⟩
  interval_cases r <;> simp only [formula, add_assoc, h] <;> norm_num <;> ring

end
end OMA.S_oeis_a296999_c2

open OMA.S_oeis_a296999_c2 PowerSeries

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a296999_c2.main := by
  rw [show a = formula from funext count_formula]
  refine ⟨?_, ?_⟩
  · have hP : ((1 - X) ^ 9 * (1 + X) ^ 5 * (1 - X + X ^ 2) * (1 + X ^ 2) ^ 2 * (1 + X +
      X ^ 2) ^ 2 : PowerSeries ℚ) = X ^ 0 * C (1:ℚ) - X ^ 1 * C (3:ℚ) + X ^ 2 * C (1:ℚ) + X ^ 3 * C (4:ℚ) -
      X ^ 4 * C (4:ℚ) + X ^ 5 * C (4:ℚ) - X ^ 6 * C (5:ℚ) - X ^ 7 * C (1:ℚ) + X ^ 8 * C (5:ℚ) - X ^ 9 * C (6:ℚ) +
      X ^ 10 * C (10:ℚ) - X ^ 11 * C (8:ℚ) + X ^ 13 * C (8:ℚ) - X ^ 14 * C (10:ℚ) + X ^ 15 * C (6:ℚ) -
      X ^ 16 * C (5:ℚ) + X ^ 17 * C (1:ℚ) + X ^ 18 * C (5:ℚ) - X ^ 19 * C (4:ℚ) + X ^ 20 * C (4:ℚ) -
      X ^ 21 * C (4:ℚ) - X ^ 22 * C (1:ℚ) + X ^ 23 * C (3:ℚ) - X ^ 24 * C (1:ℚ) := by
      simp only [map_ofNat, map_one, pow_zero, pow_one, mul_one]
      ring
    have hR : (X ^ 2 * (1 + 14 * X + 176 * X ^ 2 + 893 * X ^ 3 + 2861 * X ^ 4 + 6847 * X ^ 5 + 12704 * X ^ 6 +
      20412 * X ^ 7 + 27052 * X ^ 8 + 33142 * X ^ 9 + 33910 * X ^ 10 + 33289 * X ^ 11 + 26586 * X ^ 12 +
      20709 * X ^ 13 + 12212 * X ^ 14 + 7178 * X ^ 15 + 2639 * X ^ 16 + 1094 * X ^ 17 + 134 * X ^ 18 + 68 * X ^ 19 -
      3 * X ^ 20 + 2 * X ^ 21) : PowerSeries ℚ) = C (1:ℚ) * X ^ 2 + C (14:ℚ) * X ^ 3 + C (176:ℚ) * X ^ 4 +
      C (893:ℚ) * X ^ 5 + C (2861:ℚ) * X ^ 6 + C (6847:ℚ) * X ^ 7 + C (12704:ℚ) * X ^ 8 + C (20412:ℚ) * X ^ 9 +
      C (27052:ℚ) * X ^ 10 + C (33142:ℚ) * X ^ 11 + C (33910:ℚ) * X ^ 12 + C (33289:ℚ) * X ^ 13 +
      C (26586:ℚ) * X ^ 14 + C (20709:ℚ) * X ^ 15 + C (12212:ℚ) * X ^ 16 + C (7178:ℚ) * X ^ 17 + C (2639:ℚ) * X ^ 18 +
      C (1094:ℚ) * X ^ 19 + C (134:ℚ) * X ^ 20 + C (68:ℚ) * X ^ 21 - C (3:ℚ) * X ^ 22 + C (2:ℚ) * X ^ 23 := by
      simp only [map_ofNat, map_one, pow_zero, pow_one, mul_one]
      ring
    rw [hP, hR]
    ext n
    conv_rhs => simp only [map_add, map_sub, coeff_C_mul_X_pow]
    simp only [mul_add, mul_sub, ← mul_assoc, coeff_mul_C, coeff_mul_X_pow', map_add, map_sub, coeff_mk]
    by_cases hn : 24 ≤ n
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 24 := ⟨n - 24, by omega⟩
      have h := Eall m
      simp only [Nat.reduceSubDiff, Nat.reduceEqDiff, le_add_iff_nonneg_left, zero_le, if_true, if_false, add_zero, sub_zero]
      simp only [add_zero] at h
      linarith [h]
    · interval_cases n <;> norm_num [formula]
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 24 := ⟨n - 24, by omega⟩
    have h := Eall m
    simp only [Nat.reduceSubDiff, add_zero] at h ⊢
    linarith
