import OMAStatements.S_opg_drawing_disconnected_graphs_on_surfaces
import Mathlib

-- Credit: @Qwert-ly

open OMA.S_opg_drawing_disconnected_graphs_on_surfaces
open Set

noncomputable section
open Classical

namespace Bands

/-! The size estimate works with a variable number of columns throughout. -/

abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

abbrev Code (n : ℕ) :=
  (Fin 3 → Fin (8 * n + 1)) × (Fin (64 * n) → Bool) ×
  (Fin (n / 2) → Fin (16 * n)) × (Fin (2 * n) → Fin 3) ×
  Fin 4 × (Fin (3 * n + 2) → Fin 3)

def totalCodes (n : ℕ) :=
  (8 * n + 1) ^ 3 * 2 ^ (64 * n) * (16 * n) ^ (n / 2) *
    3 ^ (2 * n) * 4 * 3 ^ (3 * n + 2)

theorem code_card (n : ℕ) : Fintype.card (Code n) = totalCodes n := by
  simp [Code, totalCodes, Fintype.card_fun, mul_assoc]

private lemma sizeFields (n : ℕ) (hn : 4 ≤ n) :
    (8 * n + 1) ^ 3 ≤ (2 : ℕ) ^ (6 * n) := by
  have h : 8 * n + 1 ≤ 2 ^ (2 * n) := calc
    _ ≤ 2 ^ 3 * 2 ^ n := by have := n.lt_two_pow_self; omega
    _ = 2 ^ (3 + n) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ (2 ^ (2 * n)) ^ 3 := Nat.pow_le_pow_left h _
    _ = _ := by rw [← pow_mul, show 2 * n * 3 = 6 * n by ring]

private lemma smallFields (n : ℕ) (hn : 4 ≤ n) :
    (8 * n + 1) ^ 3 * 2 ^ (64 * n) * 16 ^ (n / 2) *
      3 ^ (2 * n) * 4 * 3 ^ (3 * n + 2) ≤ 2 ^ (94 * n) := by
  calc
    _ ≤ 2 ^ (6 * n) * 2 ^ (64 * n) * (2 ^ 4) ^ (n / 2) *
        (2 ^ 2) ^ (2 * n) * 2 ^ 2 * (2 ^ 2) ^ (3 * n + 2) := by
      have h := sizeFields n hn
      have h3 : (3 : ℕ) ≤ 2 ^ 2 := by decide
      have h4 : (4 : ℕ) ≤ 2 ^ 2 := le_rfl
      have h16 : (16 : ℕ) ≤ 2 ^ 4 := le_rfl
      gcongr
    _ ≤ _ := by
      simp only [← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

private lemma codes_upper (n : ℕ) (hn : 4 ≤ n) (he : n = 2 ^ 512) :
    totalCodes n ≤ 2 ^ (350 * n) := by
  unfold totalCodes
  rw [mul_pow]
  calc
    _ = (8 * n + 1) ^ 3 * 2 ^ (64 * n) * 16 ^ (n / 2) *
        3 ^ (2 * n) * 4 * 3 ^ (3 * n + 2) * n ^ (n / 2) := by ring
    _ ≤ 2 ^ (94 * n) * (2 ^ 512) ^ (n / 2) :=
      Nat.mul_le_mul (smallFields n hn) (Nat.pow_le_pow_left he.le _)
    _ ≤ _ := by
      rw [← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

private lemma factorial_lower (m n : ℕ) (hm : 0 < m) (hn : n = 4 * m)
    (he : m = 2 ^ 510) : 2 ^ (350 * n) < n.factorial := by
  calc
    _ < 2 ^ (510 * (n - m)) := Nat.pow_lt_pow_right (by decide) (by omega)
    _ = m ^ (n - m) := by rw [pow_mul, ← he]
    _ ≤ m.factorial * m ^ (n - m) :=
      Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
    _ ≤ _ := Nat.factorial_mul_pow_sub_le_factorial (by omega : m ≤ n)

theorem code_gap (n : ℕ) (he : n = 2 ^ 512) :
    Fintype.card (Code n) < Fintype.card (Perm n) := by
  have hpow : (2 : ℕ) ^ 512 = 4 * 2 ^ 510 := by
    calc
      (2 : ℕ) ^ 512 = 2 ^ (2 + 510) := by
        rw [show (512 : ℕ) = 2 + 510 by norm_num]
      _ = 2 ^ 2 * 2 ^ 510 := pow_add _ _ _
      _ = 4 * 2 ^ 510 := by rw [show (2 : ℕ) ^ 2 = 4 by norm_num]
  have h : n = 4 * 2 ^ 510 := he.trans hpow
  have hm : 0 < (2 : ℕ) ^ 510 := pow_pos (by decide) _
  rw [code_card, Fintype.card_perm, Fintype.card_fin]
  exact lt_of_le_of_lt (codes_upper n (by omega) he) (factorial_lower _ n hm h rfl)

/-! Geometry. The horizontal sheets extend indefinitely. Between heights two
and six only the bands remain. At each end their collars have height tag zero. -/

abbrev E := ℝ × ℝ × ℝ

def flat (x y : ℝ) : E := (x, y, 0)

def xy (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

@[simp] lemma xy_zero (x y : ℝ) : xy x y 0 = x := rfl
@[simp] lemma xy_one (x y : ℝ) : xy x y 1 = y := rfl

lemma xy_ext {u v : Plane} (h₀ : u 0 = v 0) (h₁ : u 1 = v 1) : u = v := by
  ext i
  fin_cases i
  · exact h₀
  · exact h₁

lemma cont_xy {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => xy (f x) (g x)) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    (f := fun x => ![f x, g x]) ?_
  apply continuous_pi
  intro i
  fin_cases i
  · exact hf
  · exact hg

def mix (y : ℝ) : ℝ := min 1 (max 0 ((y - 2) / 4))

def bump (y : ℝ) : ℝ := max 0 (min (y - 2) (6 - y))

def outside (y : ℝ) : Prop := y < 2 ∨ 6 < y

variable {n : ℕ} (π : Perm n)

def base (i : Fin n) : ℝ := 4 * ((i.val : ℝ) + 1)

def center (i : Fin n) (y : ℝ) : ℝ :=
  (1 - mix y) * base i + mix y * base (π i)

def tag (i : Fin n) (y : ℝ) : ℝ := (i.val : ℝ) * bump y

def strip (i : Fin n) (s y : ℝ) : E := (center π i y + s, y, tag i y)

def lane (i : Fin n) (p : E) : Prop :=
  p.2.2 = tag i p.2.1 ∧ p.1 - center π i p.2.1 ∈ Ioo (-1) 2

def region : Set E :=
  {p | (outside p.2.1 ∧ p.2.2 = 0) ∨ ∃ i, lane π i p}

abbrev X := ↥(region π)

lemma center_lo (i : Fin n) {y : ℝ} (h : y ≤ 2) : center π i y = base i := by
  have hm : mix y = 0 := by
    unfold mix
    rw [max_eq_left (by linarith), min_eq_right (by norm_num)]
  simp [center, hm]

lemma center_hi (i : Fin n) {y : ℝ} (h : 6 ≤ y) : center π i y = base (π i) := by
  have hm : mix y = 1 := min_eq_left (le_max_of_le_right (by linarith))
  simp [center, hm]

lemma tag_zero (i : Fin n) {y : ℝ} (h : y ≤ 2 ∨ 6 ≤ y) : tag i y = 0 := by
  have hb : min (y - 2) (6 - y) ≤ 0 := by
    rcases h with h | h
    · exact min_le_of_left_le (by linarith)
    · exact min_le_of_right_le (by linarith)
  simp [tag, bump, max_eq_left hb]

lemma region_flat {p : E} (hp : p ∈ region π) (h : outside p.2.1) : p.2.2 = 0 := by
  rcases hp with hp | ⟨i, hi⟩
  · exact hp.2
  exact hi.1.trans (tag_zero i (h.imp le_of_lt le_of_lt))

lemma flat_mem (x : ℝ) {y : ℝ} (hy : outside y) : flat x y ∈ region π :=
  Or.inl ⟨hy, rfl⟩

lemma strip_lane (i : Fin n) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 2) (y : ℝ) :
    lane π i (strip π i s y) :=
  ⟨rfl, by simpa [strip] using hs⟩

lemma strip_mem (i : Fin n) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 2) (y : ℝ) :
    strip π i s y ∈ region π := Or.inr ⟨i, strip_lane π i hs y⟩

lemma lane_eq {p : E} {i : Fin n} (h : lane π i p) :
    strip π i (p.1 - center π i p.2.1) p.2.1 = p := by
  rcases p with ⟨x,y,z⟩
  change z = tag i y ∧ _ at h
  simp [strip, h.1]

lemma base_gap {i j : Fin n} (h : i < j) : base i + 4 ≤ base j := by
  have h' : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from h)
  unfold base
  linarith

lemma base_unique {i j : Fin n} {x : ℝ}
    (hi : x - base i ∈ Icc (-1 : ℝ) 2) (hj : x - base j ∈ Icc (-1 : ℝ) 2) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · linarith [hi.1, hj.1, hi.2, base_gap h]
  · exact h
  · linarith [hi.1, hj.2, base_gap h]

def closedLane (i : Fin n) : Set E :=
  {p | p.2.2 = tag i p.2.1 ∧ p.1 - center π i p.2.1 ∈ Icc (-1) 2}

lemma lane_closed {i : Fin n} {p : E} (h : lane π i p) : p ∈ closedLane π i :=
  ⟨h.1, Ioo_subset_Icc_self h.2⟩

lemma unique_lane {i j : Fin n} {p : E}
    (hi : p ∈ closedLane π i) (hj : p ∈ closedLane π j) : i = j := by
  have h₁ := hi.2
  have h₂ := hj.2
  by_cases hl : p.2.1 ≤ 2
  · rw [center_lo π i hl] at h₁
    rw [center_lo π j hl] at h₂
    exact base_unique h₁ h₂
  by_cases hu : 6 ≤ p.2.1
  · rw [center_hi π i hu] at h₁
    rw [center_hi π j hu] at h₂
    exact π.injective (base_unique h₁ h₂)
  have hb : 0 < bump p.2.1 :=
    lt_max_of_lt_right (lt_min (by linarith) (by linarith))
  have he : (i.val : ℝ) = j.val := mul_right_cancel₀ hb.ne' (hi.1.symm.trans hj.1)
  exact Fin.ext (by exact_mod_cast he)


lemma lane_open (i : Fin n) : IsOpen {p : X π | lane π i p.val} := by
  let bad := ⋃ j : {j : Fin n // j ≠ i}, closedLane π j.val
  have hc : IsClosed bad := by
    apply isClosed_iUnion_of_finite
    intro j
    exact (isClosed_eq (f := fun p : E => p.2.2)
      (g := fun p : E => tag j.val p.2.1) (by fun_prop) (by unfold tag bump; fun_prop)).inter
      (isClosed_Icc.preimage (f := fun p : E => p.1 - center π j.val p.2.1)
        (by unfold center mix; fun_prop))
  have he : {p : X π | lane π i p.val} =
      {p : X π | p.val.1 - center π i p.val.2.1 ∈ Ioo (-1) 2} \
        (Subtype.val ⁻¹' bad) := by
    ext p
    constructor
    · intro hp
      refine ⟨hp.2, ?_⟩
      intro hb
      obtain ⟨j,hj⟩ := mem_iUnion.mp (show p.val ∈ bad from hb)
      exact j.property (unique_lane π hj (lane_closed π hp))
    · rintro ⟨h,hn⟩
      rcases p.property with ⟨ho,hz⟩ | ⟨j,hj⟩
      · exact ⟨hz.trans (tag_zero i (ho.imp le_of_lt le_of_lt)).symm, h⟩
      · by_cases e : j = i
        · exact e ▸ hj
        · exact (hn (mem_iUnion.mpr ⟨⟨j,e⟩, lane_closed π hj⟩)).elim
  rw [he]
  exact (isOpen_Ioo.preimage (f := fun p : X π => p.val.1 - center π i p.val.2.1)
    (by unfold center mix; fun_prop)).sdiff (hc.preimage continuous_subtype_val)

def origin : X π := ⟨flat 0 0, flat_mem π _ (Or.inl (by norm_num))⟩

def liftPoint (p : E) : X π := if h : p ∈ region π then ⟨p,h⟩ else origin π

lemma lift_val {p : E} (hp : p ∈ region π) : (liftPoint π p).val = p := by
  simp [liftPoint, hp]

def patch (U : Set (X π)) (V : Set Plane) (f : X π → Plane) (g : Plane → E)
    (hu : IsOpen U) (hv : IsOpen V) (hf : Continuous f) (hg : Continuous g)
    (hl : ∀ p ∈ U, f p ∈ V ∧ g (f p) = p.val)
    (hr : ∀ q ∈ V, ∃ p ∈ U, p.val = g q ∧ f p = q) :
    OpenPartialHomeomorph (X π) Plane where
  source := U
  target := V
  toFun := f
  invFun := fun q => liftPoint π (g q)
  open_source := hu
  open_target := hv
  map_source' := fun p hp => (hl p hp).1
  map_target' := by
    intro q hq
    obtain ⟨p,hp,hv',_⟩ := hr q hq
    rw [← hv', show liftPoint π p.val = p from Subtype.ext (lift_val π p.property)]
    exact hp
  left_inv' := by
    intro p hp
    apply Subtype.ext
    rw [(hl p hp).2]
    exact lift_val π p.property
  right_inv' := by
    intro q hq
    obtain ⟨p,_,hv',hf'⟩ := hr q hq
    rw [← hv', show liftPoint π p.val = p from Subtype.ext (lift_val π p.property)]
    exact hf'
  continuousOn_toFun := hf.continuousOn
  continuousOn_invFun := by
    apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    apply hg.continuousOn.congr
    intro q hq
    obtain ⟨p,_,hv',_⟩ := hr q hq
    have hgq : g q ∈ region π := by rw [← hv']; exact p.property
    exact lift_val π hgq

def stripChart (i : Fin n) : OpenPartialHomeomorph (X π) Plane :=
  patch π {p | lane π i p.val} {q | q 0 ∈ Ioo (-1) 2}
    (fun p => xy (p.val.1 - center π i p.val.2.1) p.val.2.1)
    (fun q => strip π i (q 0) (q 1))
    (lane_open π i) (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0))
    (cont_xy (by unfold center mix; fun_prop) (by fun_prop))
    (by unfold strip center tag mix bump; fun_prop)
    (fun _ hp => ⟨hp.2, lane_eq π hp⟩)
    (by
      intro q hq
      refine ⟨⟨_,strip_mem π i hq (q 1)⟩, strip_lane π i hq _, rfl, ?_⟩
      exact xy_ext (by simp [strip]) rfl)

def outsideChart : OpenPartialHomeomorph (X π) Plane :=
  patch π {p | outside p.val.2.1} {q | outside (q 1)}
    (fun p => xy p.val.1 p.val.2.1) (fun q => flat (q 0) (q 1))
    (by
      have h : Continuous (fun p : X π => p.val.2.1) := by fun_prop
      exact (isOpen_lt h (continuous_const (y := (2 : ℝ)))).union
        (isOpen_lt (continuous_const (y := (6 : ℝ))) h))
    (by
      have h := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1
      exact (isOpen_lt h (continuous_const (y := (2 : ℝ)))).union
        (isOpen_lt (continuous_const (y := (6 : ℝ))) h))
    (cont_xy (by fun_prop) (by fun_prop))
    (by unfold flat; fun_prop)
    (fun p hp => ⟨hp, Prod.ext rfl (Prod.ext rfl (region_flat π p.property hp).symm)⟩)
    (fun q hq => ⟨⟨_,flat_mem π (q 0) hq⟩, hq, rfl, xy_ext rfl rfl⟩)

lemma hasChart (p : X π) : ∃ h : OpenPartialHomeomorph (X π) Plane, p ∈ h.source := by
  rcases p.property with h | ⟨i,h⟩
  · exact ⟨outsideChart π,h.1⟩
  · exact ⟨stripChart π i,h⟩

def charts : ChartedSpace Plane (X π) where
  atlas := univ
  chartAt := fun p => (hasChart π p).choose
  mem_chart_source := fun p => (hasChart π p).choose_spec
  chart_mem_atlas := fun _ => mem_univ _

def sheet (s : Set ℝ) : Set E :=
  (fun p : ℝ × ℝ => flat p.1 p.2) '' (univ ×ˢ s)

def band (i : Fin n) : Set E :=
  (fun p : ℝ × ℝ => strip π i p.1 p.2) '' (Ioo (-1) 2 ×ˢ univ)

lemma sheet_mem {s : Set ℝ} {y : ℝ} (hy : y ∈ s) (x : ℝ) :
    flat x y ∈ sheet s := ⟨(x,y),⟨mem_univ _,hy⟩,rfl⟩

lemma sheet_sub {s : Set ℝ} (h : ∀ y ∈ s, outside y) : sheet s ⊆ region π := by
  rintro _ ⟨p,hp,rfl⟩
  exact flat_mem π _ (h _ hp.2)

lemma sheet_pre {s : Set ℝ} (h : IsPreconnected s) : IsPreconnected (sheet s) :=
  (isPreconnected_univ.prod h).image _ (by unfold flat; fun_prop)

lemma band_sub (i : Fin n) : band π i ⊆ region π := by
  rintro _ ⟨p,hp,rfl⟩
  exact strip_mem π i hp.1 _

lemma band_pre (i : Fin n) : IsPreconnected (band π i) :=
  (isPreconnected_Ioo.prod isPreconnected_univ).image _
    (by unfold strip center tag mix bump; fun_prop)

lemma band_meets (i : Fin n) {s : Set ℝ} {y : ℝ} (hy : y ∈ s) (ho : outside y) :
    (sheet s ∩ band π i).Nonempty := by
  refine ⟨flat (center π i y) y, sheet_mem hy _, (0,y),
    ⟨by norm_num, mem_univ _⟩, ?_⟩
  simp [strip, flat, tag_zero i (ho.imp le_of_lt le_of_lt)]

lemma region_connected (hn : 0 < n) : IsConnected (region π) := by
  let A := sheet (Iio 2)
  let B := sheet (Ioi 6)
  let T := band π ⟨0,hn⟩
  have ha : A ⊆ region π := sheet_sub π (fun _ h => Or.inl h)
  have hb : B ⊆ region π := sheet_sub π (fun _ h => Or.inr h)
  have hm (i : Fin n) : (A ∩ band π i).Nonempty :=
    band_meets π i (y := 0) (by norm_num) (Or.inl (by norm_num))
  have ht : (B ∩ T).Nonempty :=
    band_meets π _ (y := 8) (by norm_num) (Or.inr (by norm_num))
  have hA : IsPreconnected A := sheet_pre isPreconnected_Iio
  have hB : IsPreconnected B := sheet_pre isPreconnected_Ioi
  have h0 : flat 0 0 ∈ A := sheet_mem (by norm_num : (0 : ℝ) ∈ Iio 2) _
  refine ⟨⟨_,ha h0⟩, isPreconnected_of_forall (flat 0 0) ?_⟩
  intro p hp
  rcases hp with ⟨ho,hz⟩ | ⟨i,hi⟩
  · have eq : flat p.1 p.2.1 = p := Prod.ext rfl (Prod.ext rfl hz.symm)
    rcases ho with h | h
    · exact ⟨A,ha,h0,⟨(p.1,p.2.1),⟨mem_univ _,h⟩,eq⟩,hA⟩
    · have hAT : IsPreconnected (A ∪ T) := hA.union' (hm _) (band_pre π _)
      obtain ⟨x,hx,hxt⟩ := ht
      exact ⟨B ∪ (A ∪ T),union_subset hb (union_subset ha (band_sub π _)),
        Or.inr (Or.inl h0), Or.inl ⟨(p.1,p.2.1),⟨mem_univ _,h⟩,eq⟩,
        hB.union' ⟨x,hx,Or.inr hxt⟩ hAT⟩
  · exact ⟨A ∪ band π i,union_subset ha (band_sub π i), Or.inl h0,
      Or.inr ⟨(_,p.2.1),⟨hi.2,mem_univ _⟩,lane_eq π hi⟩,
      hA.union' (hm i) (band_pre π i)⟩

def surface (hn : 0 < n) : Surface where
  space := TopCat.of (X π)
  hausdorff := inferInstanceAs (T2Space (X π))
  secondCountable := inferInstanceAs (SecondCountableTopology (X π))
  connected := isConnected_iff_connectedSpace.mp (region_connected π hn)
  charts := charts π


/-! Two copies of the permutation graph. A vertex records colour, row and
position. Numbering by row first orients every matching edge upwards. -/

abbrev Vtx (n : ℕ) := Bool × Bool × Fin (n + 2)
abbrev Idx (n : ℕ) := Fin (4 * n + 8)

def bit (b : Bool) : ℕ := if b then 1 else 0
def off (b : Bool) : ℝ := (bit b : ℝ)
def level (b r : Bool) : ℝ := if r then 8 - off b else off b
def col (b : Bool) (j : ℕ) : ℝ := 4 * (j : ℝ) + off b

lemma off_bounds (b : Bool) : 0 ≤ off b ∧ off b ≤ 1 := by
  cases b <;> norm_num [off,bit]

lemma off_lane (b : Bool) : off b ∈ Ioo (-1 : ℝ) 2 := by
  obtain ⟨h,k⟩ := off_bounds b
  constructor <;> linarith

lemma off_inj : Function.Injective off := by
  intro b c
  cases b <;> cases c <;> norm_num [off,bit]

lemma level_out (b r : Bool) : outside (level b r) := by
  have := (off_bounds b).2
  cases r
  · left
    change off b < 2
    linarith
  · right
    change 6 < 8 - off b
    linarith

lemma level_inj {b c r s : Bool} (h : level b r = level c s) : b = c ∧ r = s := by
  cases b <;> cases c <;> cases r <;> cases s <;> norm_num [level,off,bit] at *

lemma col_inj {b : Bool} {i j : ℕ} (h : col b i = col b j) : i = j := by
  unfold col at h
  have : (i : ℝ) = j := by linarith
  exact_mod_cast this

def pack (v : Vtx n) : Idx n :=
  ⟨bit v.2.1 * (2 * n + 4) + 2 * v.2.2.val + bit v.1, by
    rcases v with ⟨b,r,j⟩
    cases b <;> cases r <;> simp [bit] <;> omega⟩

lemma pack_inj : Function.Injective (pack (n := n)) := by
  rintro ⟨b,r,j⟩ ⟨c,s,k⟩ h
  have he := congrArg Fin.val h
  cases b <;> cases c <;> cases r <;> cases s <;> simp [pack,bit] at he ⊢ <;> omega

def labels (n : ℕ) : Vtx n ≃ Idx n :=
  Equiv.ofBijective pack ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨pack_inj, by simp [Vtx,Idx] <;> ring⟩)

def colour (v : Idx n) := ((labels n).symm v).1

inductive Route (n : ℕ)
  | rail (b r : Bool) (j : Fin (n + 1))
  | link (b : Bool) (i : Fin n)

open Route

def pos (i : Fin n) : Fin (n + 2) := ⟨i.val + 1, by omega⟩

def start : Route n → Vtx n
  | rail b r j => (b,r,j.castSucc)
  | link b i => (b,false,pos i)

def finish : Route n → Vtx n
  | rail b r j => (b,r,j.succ)
  | link b i => (b,true,pos (π i))

def first (a : Route n) := labels n (start a)
def last (a : Route n) := labels n (finish π a)

lemma endpoints_lt (a : Route n) : first a < last π a := by
  change (pack (start a)).val < (pack (finish π a)).val
  cases a with
  | rail b r j => simp [pack,start,finish] <;> omega
  | link b i => cases b <;> simp [pack,start,finish,pos,bit] <;> omega

def follows (u v : Idx n) := ∃ a : Route n, first a = u ∧ last π a = v

lemma follows_lt {u v : Idx n} (h : follows π u v) : u < v := by
  obtain ⟨a,rfl,rfl⟩ := h
  exact endpoints_lt π a

def graph : SimpleGraph (Idx n) where
  Adj u v := follows π u v ∨ follows π v u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => lt_irrefl u (follows_lt π (h.elim id id))⟩

lemma compatible (u v : Idx n) (h : (graph π).Adj u v) : colour u = colour v := by
  have same (a : Route n) : colour (first a) = colour (last π a) := by
    cases a <;> simp [colour,first,last,start,finish]
  rcases h with ⟨a,rfl,rfl⟩ | ⟨a,rfl,rfl⟩
  · exact same a
  · exact (same a).symm

abbrev Ed := Edge (graph π)

lemma edge_route (e : Ed π) : follows π e.val.1 e.val.2 :=
  e.property.2.resolve_right (fun h => (follows_lt π h).not_ge e.property.1.le)

def route (e : Ed π) : Route n := (edge_route π e).choose

lemma route_ends (e : Ed π) :
    first (route π e) = e.val.1 ∧ last π (route π e) = e.val.2 :=
  (edge_route π e).choose_spec

lemma route_inj : Function.Injective (route π) := by
  intro e f h
  obtain ⟨he,he'⟩ := route_ends π e
  rw [h] at he he'
  exact Subtype.ext (Prod.ext (he.symm.trans (route_ends π f).1)
    (he'.symm.trans (route_ends π f).2))

def site (v : Vtx n) : X π :=
  ⟨flat (col v.1 v.2.2.val) (level v.1 v.2.1),flat_mem π _ (level_out _ _)⟩

lemma site_inj : Function.Injective (site π) := by
  rintro ⟨b,r,i⟩ ⟨c,s,j⟩ h
  have hx : col b i.val = col c j.val := congrArg (fun p : X π => p.val.1) h
  have hy : level b r = level c s := congrArg (fun p : X π => p.val.2.1) h
  obtain ⟨rfl,rfl⟩ := level_inj hy
  rw [Fin.ext (col_inj hx)]

def vertices : Idx n ↪ X π :=
  ⟨site π ∘ (labels n).symm, (site_inj π).comp (labels n).symm.injective⟩

def index (i : Fin n) (r : Bool) := if r then π i else i

lemma index_inj (r : Bool) : Function.Injective (fun i => index π i r) := by
  cases r
  · exact Function.injective_id
  · exact π.injective

lemma center_level (i : Fin n) (c r : Bool) :
    center π i (level c r) = base (index π i r) := by
  have := (off_bounds c).2
  cases r
  · exact center_lo π i (by change off c ≤ 2; linarith)
  · exact center_hi π i (by change 6 ≤ 8 - off c; linarith)

lemma strip_level (i : Fin n) (b c r : Bool) :
    strip π i (off b) (level c r) =
      flat (col b ((index π i r).val + 1)) (level c r) := by
  have ho := level_out c r
  simp [strip, center_level, tag_zero i (ho.imp le_of_lt le_of_lt), flat,col,base]

def height (b : Bool) (t : unitInterval) : ℝ := off b + (8 - 2 * off b) * t.val

lemma height_range (b : Bool) : range (height b) = Icc (off b) (8 - off b) := by
  have h : 0 < 8 - 2 * off b := by linarith [(off_bounds b).2]
  ext y
  constructor
  · rintro ⟨t,rfl⟩
    unfold height
    constructor
    · exact le_add_of_nonneg_right (mul_nonneg h.le t.property.1)
    · linarith [mul_le_of_le_one_right h.le t.property.2]
  · rintro ⟨hl,hu⟩
    refine ⟨⟨(y - off b) / (8 - 2 * off b), div_nonneg (by linarith) h.le,
      (div_le_iff₀ h).mpr (by linarith)⟩, ?_⟩
    change off b + (8 - 2 * off b) * ((y - off b) / (8 - 2 * off b)) = y
    rw [mul_div_cancel₀ _ h.ne']
    ring

def trace : Route n → unitInterval → X π
  | rail b r j, t =>
    ⟨flat (col b j.val + 4 * t.val) (level b r), flat_mem π _ (level_out _ _)⟩
  | link b i, t => ⟨strip π i (off b) (height b t), strip_mem π i (off_lane b) _⟩

lemma trace_cont (a : Route n) : Continuous (trace π a) := by
  apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
  cases a with
  | rail b r j =>
    change Continuous (fun t : unitInterval => (col b j.val + 4 * t.val, level b r, (0 : ℝ)))
    fun_prop
  | link b i =>
    change Continuous (fun t : unitInterval => strip π i (off b) (height b t))
    unfold strip center height mix tag bump
    fun_prop

lemma trace_inj (a : Route n) : Function.Injective (trace π a) := by
  intro t u h
  apply Subtype.ext
  cases a with
  | rail b r j =>
    have he : col b j.val + 4 * t.val = col b j.val + 4 * u.val :=
      congrArg (fun p : X π => p.val.1) h
    linarith
  | link b i =>
    have he : height b t = height b u := congrArg (fun p : X π => p.val.2.1) h
    have hd : 0 < 8 - 2 * off b := by linarith [(off_bounds b).2]
    exact mul_left_cancel₀ hd.ne' (add_left_cancel he : (8 - 2 * off b) * t.val =
      (8 - 2 * off b) * u.val)

lemma trace_zero (a : Route n) : trace π a 0 = vertices π (first a) := by
  change _ = site π ((labels n).symm (labels n (start a)))
  rw [Equiv.symm_apply_apply]
  apply Subtype.ext
  cases a with
  | rail b r j => simp [trace,site,start]
  | link b i =>
    change strip π i (off b) (height b 0) = flat (col b (i.val + 1)) (level b false)
    rw [show height b 0 = level b false by simp [height,level]]
    exact strip_level π i b b false

lemma trace_one (a : Route n) : trace π a 1 = vertices π (last π a) := by
  change _ = site π ((labels n).symm (labels n (finish π a)))
  rw [Equiv.symm_apply_apply]
  apply Subtype.ext
  cases a with
  | rail b r j =>
    simp [trace,site,finish,col,flat]
    <;> ring
  | link b i =>
    change strip π i (off b) (height b 1) = flat (col b ((π i).val + 1)) (level b true)
    rw [show height b 1 = level b true by simp [height,level] <;> ring]
    exact strip_level π i b b true

def arc (e : Ed π) : Path (vertices π e.val.1) (vertices π e.val.2) where
  toFun := trace π (route π e)
  continuous_toFun := trace_cont π _
  source' := (trace_zero π _).trans (congrArg (vertices π) (route_ends π e).1)
  target' := (trace_one π _).trans (congrArg (vertices π) (route_ends π e).2)


def pathSet (a : Route n) := range (trace π a)

lemma rail_spec (b r : Bool) (j : Fin (n + 1)) (p : X π) :
    p ∈ pathSet π (rail b r j) ↔
      p.val.2.1 = level b r ∧ p.val.1 ∈ Icc (col b j.val) (col b (j.val + 1)) := by
  constructor
  · rintro ⟨t,rfl⟩
    refine ⟨rfl, ?_⟩
    change col b j.val + 4 * t.val ∈ Icc _ _
    unfold col
    push_cast
    constructor <;> linarith [t.property.1,t.property.2]
  · rintro ⟨hy,hl,hu⟩
    have hz := region_flat π p.property (hy.symm ▸ level_out b r : outside p.val.2.1)
    have h : col b (j.val + 1) = col b j.val + 4 := by unfold col; push_cast; ring
    rw [h] at hu
    refine ⟨⟨(p.val.1 - col b j.val) / 4, by constructor <;> linarith⟩, ?_⟩
    apply Subtype.ext
    exact Prod.ext (show col b j.val + 4 * ((p.val.1 - col b j.val) / 4) = p.val.1 by ring)
      (Prod.ext hy.symm hz.symm)

lemma link_spec (b : Bool) (i : Fin n) (p : X π) :
    p ∈ pathSet π (link b i) ↔
      p.val = strip π i (off b) p.val.2.1 ∧ p.val.2.1 ∈ Icc (off b) (8 - off b) := by
  constructor
  · rintro ⟨t,rfl⟩
    refine ⟨rfl, ?_⟩
    rw [← height_range]
    exact ⟨t,rfl⟩
  · rintro ⟨he,hy⟩
    rw [← height_range] at hy
    obtain ⟨t,ht⟩ := hy
    refine ⟨t,Subtype.ext ?_⟩
    change strip π i (off b) (height b t) = p.val
    rw [ht,← he]

lemma col_between {b : Bool} {i j : ℕ}
    (h : col b i ∈ Icc (col b j) (col b (j+1))) : i = j ∨ i = j + 1 := by
  have h₁ : (j : ℝ) ≤ i := by unfold col at h; linarith [h.1]
  have h₂ : (i : ℝ) ≤ ((j+1 : ℕ) : ℝ) := by unfold col at h; linarith [h.2]
  have hl : j ≤ i := by exact_mod_cast h₁
  have hu : i ≤ j + 1 := by exact_mod_cast h₂
  omega

lemma off_compare (b c r : Bool) (h : level c r ∈ Icc (off b) (8 - off b)) :
    b = c ∨ (b = false ∧ c = true) := by
  cases b <;> cases c <;> cases r <;> norm_num [off,bit,level] at *

lemma level_x {p : X π} {b c r : Bool} {i : Fin n}
    (hl : p ∈ pathSet π (link b i)) (hy : p.val.2.1 = level c r) :
    p.val.1 = col b ((index π i r).val + 1) ∧ (b = c ∨ (b = false ∧ c = true)) := by
  obtain ⟨he,hb⟩ := (link_spec π b i p).mp hl
  rw [hy,strip_level] at he
  rw [hy] at hb
  exact ⟨congrArg Prod.fst he,off_compare b c r hb⟩

lemma vertex_route (v : Vtx n) (a : Route n) (h : site π v ∈ pathSet π a) :
    v = start a ∨ v = finish π a := by
  rcases v with ⟨c,r,k⟩
  cases a with
  | rail b s j =>
    obtain ⟨hy,hx⟩ := (rail_spec π b s j _).mp h
    obtain ⟨hb,hs⟩ := level_inj (show level c r = level b s from hy)
    subst b
    subst s
    rcases col_between (i := k.val) hx with h | h
    · exact Or.inl (congrArg (fun u => (c,r,u)) (Fin.ext h))
    · exact Or.inr (congrArg (fun u => (c,r,u)) (Fin.ext h))
  | link b i =>
    have hx : col c k.val = col b ((index π i r).val + 1) :=
      (level_x π (c := c) (r := r) h rfl).1
    have hc : c = b := by
      have hu : (4 * k.val + bit c : ℕ) = 4 * ((index π i r).val + 1) + bit b := by
        unfold col off at hx
        exact_mod_cast hx
      cases c <;> cases b <;> simp [bit] at hu ⊢ <;> omega
    subst c
    have hk : k = pos (index π i r) := Fin.ext (col_inj hx)
    subst k
    cases r
    · exact Or.inl rfl
    · exact Or.inr rfl

def drawing : Drawing (graph π) (TopCat.of (X π)) where
  vertex := vertices π
  arc := arc π
  arc_injective := fun e => trace_inj π (route π e)
  vertex_on_arc := by
    intro v e t h
    have hm : site π ((labels n).symm v) ∈ pathSet π (route π e) := ⟨t,h.symm⟩
    rcases vertex_route π _ _ hm with hs | hs
    · left
      rw [← (route_ends π e).1]
      exact (labels n).symm_apply_eq.mp hs
    · right
      rw [← (route_ends π e).2]
      exact (labels n).symm_apply_eq.mp hs

lemma edge_set (e : Ed π) : (drawing π).edgeImage e = pathSet π (route π e) := rfl

lemma rail_interior {p : X π} {b r : Bool} {j : Fin (n + 1)}
    (hn : p ∉ range (vertices π)) (hp : p ∈ pathSet π (rail b r j)) :
    p.val.1 ∈ Ioo (col b j.val) (col b (j.val + 1)) := by
  obtain ⟨t,rfl⟩ := hp
  have ht : t ≠ 0 := by
    rintro rfl
    exact hn ⟨_,(trace_zero π _).symm⟩
  have hu : t ≠ 1 := by
    rintro rfl
    exact hn ⟨_,(trace_one π _).symm⟩
  have hl : 0 < t.val := lt_of_le_of_ne t.property.1 (fun he => ht (Subtype.ext he.symm))
  have hr : t.val < 1 := lt_of_le_of_ne t.property.2 (fun he => hu (Subtype.ext he))
  change col b j.val + 4 * t.val ∈ Ioo _ _
  unfold col
  push_cast
  constructor <;> linarith

lemma col_mono (b : Bool) : Monotone (col b) := by
  intro i j h
  unfold col
  gcongr

lemma rail_unique {p : X π} {b c r s : Bool} {j k : Fin (n + 1)}
    (hn : p ∉ range (vertices π)) (h : p ∈ pathSet π (rail b r j))
    (h' : p ∈ pathSet π (rail c s k)) : rail b r j = rail c s k := by
  obtain ⟨hbc,hrs⟩ := level_inj (((rail_spec π b r j p).mp h).1.symm.trans
    ((rail_spec π c s k p).mp h').1)
  subst c
  subst s
  obtain ⟨hl,hu⟩ := rail_interior π hn h
  obtain ⟨hl',hu'⟩ := rail_interior π hn h'
  rcases lt_trichotomy j k with hj | hj | hj
  · exact (hu.not_ge ((col_mono b (show j.val + 1 ≤ k.val from hj)).trans hl'.le)).elim
  · rw [hj]
  · exact (hu'.not_ge ((col_mono b (show k.val + 1 ≤ j.val from hj)).trans hl.le)).elim

lemma link_unique {p : X π} {b c : Bool} {i j : Fin n}
    (h : p ∈ pathSet π (link b i)) (h' : p ∈ pathSet π (link c j)) :
    link b i = link c j := by
  have he := ((link_spec π b i p).mp h).1
  have hf := ((link_spec π c j p).mp h').1
  have hi : lane π i p.val := by rw [he]; exact strip_lane π i (off_lane b) _
  have hj : lane π j p.val := by rw [hf]; exact strip_lane π j (off_lane c) _
  have hij := unique_lane π (lane_closed π hi) (lane_closed π hj)
  subst j
  have hc : center π i p.val.2.1 + off b = center π i p.val.2.1 + off c :=
    congrArg Prod.fst (he.symm.trans hf)
  rw [off_inj (add_left_cancel hc)]

def crossPt (r : Bool) (i : Fin n) : X π :=
  ⟨flat (base (index π i r)) (level true r),flat_mem π _ (level_out _ _)⟩

def blue (r : Bool) (i : Fin n) : Route n := rail true r (index π i r).castSucc

lemma mixed_index {j : Fin (n + 1)} {i : Fin n}
    (h : col false (i.val + 1) ∈ Ioo (col true j.val) (col true (j.val + 1))) :
    j = i.castSucc := by
  obtain ⟨h₁,h₂⟩ := h
  have hl : 4 * j.val + 1 < 4 * (i.val + 1) := by
    norm_num [col,off,bit] at h₁
    exact_mod_cast h₁
  have hu : 4 * (i.val + 1) < 4 * (j.val + 1) + 1 := by
    norm_num [col,off,bit] at h₂
    exact_mod_cast h₂
  apply Fin.ext
  simp only [Fin.val_castSucc]
  omega

lemma mixed {p : X π} {b c r : Bool} {i : Fin n} {j : Fin (n + 1)}
    (hn : p ∉ range (vertices π))
    (hl : p ∈ pathSet π (link b i)) (hr : p ∈ pathSet π (rail c r j)) :
    link b i = link false i ∧ rail c r j = blue π r i ∧ p = crossPt π r i := by
  have hy := ((rail_spec π c r j p).mp hr).1
  have hx := rail_interior π hn hr
  obtain ⟨he,hc⟩ := level_x π hl hy
  rw [he] at hx
  rcases hc with hc | ⟨rfl,rfl⟩
  · subst c
    obtain h | h := col_between (Ioo_subset_Icc_self hx)
    · exact (hx.1.ne (congrArg (col b) h.symm)).elim
    · exact (hx.2.ne (congrArg (col b) h)).elim
  · refine ⟨rfl,congrArg (rail true r) (mixed_index hx),Subtype.ext ?_⟩
    have hz := region_flat π p.property (by rw [hy]; exact level_out _ _)
    exact Prod.ext (he.trans (by simp [col,base,off,bit,crossPt,flat])) (Prod.ext hy hz)

def Meet (e f : Ed π) (p : X π) : Prop :=
  p ∉ range (vertices π) ∧ p ∈ pathSet π (route π e) ∧ p ∈ pathSet π (route π f)

lemma classify {e f : Ed π} {p : X π} (hne : e ≠ f) (h : Meet π e f p) :
    ∃ (r : Bool) (i : Fin n), p = crossPt π r i ∧
      ((route π e = link false i ∧ route π f = blue π r i) ∨
       (route π f = link false i ∧ route π e = blue π r i)) := by
  obtain ⟨hn,he,hf⟩ := h
  cases ha : route π e with
  | rail b r j =>
    rw [ha] at he
    cases hb : route π f with
    | rail c s k =>
      rw [hb] at hf
      exact (hne (route_inj π (ha.trans ((rail_unique π hn he hf).trans hb.symm)))).elim
    | link c i =>
      rw [hb] at hf
      obtain ⟨h₁,h₂,h₃⟩ := mixed π hn hf he
      exact ⟨r,i,h₃,Or.inr ⟨h₁,h₂⟩⟩
  | link b i =>
    rw [ha] at he
    cases hb : route π f with
    | rail c r j =>
      rw [hb] at hf
      obtain ⟨h₁,h₂,h₃⟩ := mixed π hn he hf
      exact ⟨r,i,h₃,Or.inl ⟨h₁,h₂⟩⟩
    | link c j =>
      rw [hb] at hf
      exact (hne (route_inj π (ha.trans ((link_unique π he hf).trans hb.symm)))).elim


/-! A rectangle chart at a crossing, with the two possible coordinate orders. -/

def orient (swap : Bool) (x y : ℝ) := if swap then xy y x else xy x y
def coordX (swap : Bool) (q : Plane) := if swap then q 1 else q 0
def coordY (swap : Bool) (q : Plane) := if swap then q 0 else q 1

lemma orient_x (s : Bool) (x y : ℝ) : coordX s (orient s x y) = x := by
  cases s <;> rfl

lemma orient_y (s : Bool) (x y : ℝ) : coordY s (orient s x y) = y := by
  cases s <;> rfl

lemma orient_eta (s : Bool) (q : Plane) : orient s (coordX s q) (coordY s q) = q := by
  cases s <;> exact xy_ext rfl rfl

lemma coordX_cont (s : Bool) : Continuous (coordX s) := by
  cases s
  · exact PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0
  · exact PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1

lemma coordY_cont (s : Bool) : Continuous (coordY s) := by
  cases s
  · exact PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1
  · exact PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0

def small := Ioo (-(1:ℝ)/2) (1/2)

lemma local_level (r : Bool) {y : ℝ} (hy : y - level true r ∈ small) :
    outside y ∧ y ∈ Icc (off false) (8 - off false) ∧
    ∀ i : Fin n, center π i y = base (index π i r) := by
  rcases hy with ⟨hl,hu⟩
  cases r
  · norm_num [level,off,bit] at hl hu
    refine ⟨Or.inl (by linarith), ?_, fun i => center_lo π i (by linarith)⟩
    norm_num [off,bit]
    <;> constructor <;> linarith
  · norm_num [level,off,bit] at hl hu
    refine ⟨Or.inr (by linarith), ?_, fun i => center_hi π i (by linarith)⟩
    norm_num [off,bit]
    <;> constructor <;> linarith

def box (x : ℝ) (r : Bool) : Set (X π) :=
  {p | p.val.1 - x ∈ small ∧ p.val.2.1 - level true r ∈ small}

def square (s : Bool) : Set Plane :=
  {q | coordX s q ∈ small ∧ coordY s q ∈ small}

def localChart (x : ℝ) (r s : Bool) : OpenPartialHomeomorph (X π) Plane :=
  patch π (box π x r) (square s)
    (fun p => orient s (p.val.1 - x) (p.val.2.1 - level true r))
    (fun q => flat (coordX s q + x) (coordY s q + level true r))
    (by
      exact (isOpen_Ioo.preimage (f := fun p : X π => p.val.1 - x) (by fun_prop)).inter
        (isOpen_Ioo.preimage (f := fun p : X π => p.val.2.1 - level true r) (by fun_prop)))
    ((isOpen_Ioo.preimage (coordX_cont s)).inter (isOpen_Ioo.preimage (coordY_cont s)))
    (by cases s <;> apply cont_xy <;> fun_prop)
    (((coordX_cont s).add continuous_const).prodMk
      (((coordY_cont s).add continuous_const).prodMk continuous_const))
    (by
      intro p hp
      have hz := region_flat π p.property (local_level π r hp.2).1
      constructor
      · simpa only [square, mem_setOf_eq,orient_x,orient_y] using
          (show p.val.1 - x ∈ small ∧ p.val.2.1 - level true r ∈ small from hp)
      · simp only [orient_x,orient_y,sub_add_cancel]
        exact Prod.ext rfl (Prod.ext rfl hz.symm))
    (by
      intro q hq
      have hy : coordY s q + level true r - level true r ∈ small := by
        rw [add_sub_cancel_right]
        exact hq.2
      refine ⟨⟨_,flat_mem π (coordX s q + x) (local_level π r hy).1⟩,
        ⟨?_,hy⟩,rfl,?_⟩
      · change coordX s q + x - x ∈ small
        rw [add_sub_cancel_right]
        exact hq.1
      · simpa only [flat,add_sub_cancel_right] using orient_eta s q)

lemma box_link (r : Bool) (i : Fin n) {p : X π}
    (hp : p ∈ box π (base (index π i r)) r) :
    p ∈ pathSet π (link false i) ↔ p.val.1 - base (index π i r) = 0 := by
  obtain ⟨ho,hy,hc⟩ := local_level π r hp.2
  have hz := region_flat π p.property ho
  rw [link_spec, and_iff_left hy]
  constructor
  · intro he
    have h : p.val.1 = center π i p.val.2.1 + off false := congrArg Prod.fst he
    simpa [hc i,off,bit,sub_eq_zero] using h
  · intro he
    apply Prod.ext
    · change p.val.1 = center π i p.val.2.1 + off false
      simpa [hc i,off,bit] using sub_eq_zero.mp he
    · exact Prod.ext rfl (hz.trans (tag_zero i (ho.imp le_of_lt le_of_lt)).symm)

lemma box_rail (r : Bool) (i : Fin n) {p : X π}
    (hp : p ∈ box π (base (index π i r)) r) :
    p ∈ pathSet π (blue π r i) ↔ p.val.2.1 - level true r = 0 := by
  unfold blue
  rw [rail_spec, sub_eq_zero, and_iff_left]
  obtain ⟨hl,hu⟩ := hp.1
  simp only [Fin.val_castSucc,col,base,off,bit,if_true,Nat.cast_add,Nat.cast_one] at hl hu ⊢
  constructor <;> linarith

lemma chart_image {U : Set (X π)} (h : OpenPartialHomeomorph (X π) Plane)
    (a : Fin 2) (he : ∀ p ∈ h.source, p ∈ U ↔ h p a = 0) :
    h '' (U ∩ h.source) = {q ∈ h.target | q a = 0} := by
  ext q
  constructor
  · rintro ⟨p,⟨hp,hs⟩,rfl⟩
    exact ⟨h.map_source hs,(he p hs).mp hp⟩
  · rintro ⟨hq,hz⟩
    have hs := h.map_target hq
    exact ⟨h.symm q,⟨(he _ hs).mpr (by rw [h.right_inv hq]; exact hz),hs⟩,h.right_inv hq⟩

def Axes (p : X π) (a b : Route n) : Prop :=
  ∃ h : OpenPartialHomeomorph (X π) Plane, p ∈ h.source ∧ h p = 0 ∧
    h '' (pathSet π a ∩ h.source) = {q ∈ h.target | q 0 = 0} ∧
    h '' (pathSet π b ∩ h.source) = {q ∈ h.target | q 1 = 0}

lemma chart_cross (r : Bool) (i : Fin n) (s : Bool) :
    crossPt π r i ∈ (localChart π (base (index π i r)) r s).source ∧
      localChart π (base (index π i r)) r s (crossPt π r i) = 0 := by
  constructor
  · change crossPt π r i ∈ box π (base (index π i r)) r
    norm_num [box,crossPt,flat,small]
  · change orient s (base (index π i r) - base (index π i r))
      (level true r - level true r) = 0
    cases s <;> apply xy_ext <;> simp [orient]

lemma crossing_axes (r : Bool) (i : Fin n) :
    Axes π (crossPt π r i) (link false i) (blue π r i) ∧
    Axes π (crossPt π r i) (blue π r i) (link false i) := by
  constructor
  · exact ⟨_,(chart_cross π r i false).1,(chart_cross π r i false).2,
      chart_image π _ _ (fun _ hp => box_link π r i hp),
      chart_image π _ _ (fun _ hp => box_rail π r i hp)⟩
  · exact ⟨_,(chart_cross π r i true).1,(chart_cross π r i true).2,
      chart_image π _ _ (fun _ hp => box_rail π r i hp),
      chart_image π _ _ (fun _ hp => box_link π r i hp)⟩

lemma route_colour (e : Ed π) :
    colour e.val.1 = (start (route π e)).1 := by
  rw [← (route_ends π e).1]
  simp [colour,first]

lemma separate_edges {e f : Ed π} (h : colour e.val.1 ≠ colour f.val.1) :
    Disjoint ({e.val.1,e.val.2} : Set (Idx n)) {f.val.1,f.val.2} := by
  apply Set.disjoint_left.mpr
  intro v hv hw
  have eq (a : Ed π) (ha : v ∈ ({a.val.1,a.val.2} : Set (Idx n))) :
      colour a.val.1 = colour v := by
    rcases ha with rfl | ha
    · rfl
    · rw [show v = a.val.2 from ha]
      exact compatible π _ _ a.property.2
  exact h ((eq e hv).trans (eq f hw).symm)

lemma same_point {p : X π} {r : Bool} {i : Fin n}
    (hn : p ∉ range (vertices π)) (hl : p ∈ pathSet π (link false i))
    (hr : p ∈ pathSet π (blue π r i)) : p = crossPt π r i :=
  (mixed π hn hl hr).2.2

lemma two_only {p : X π} {r : Bool} {i : Fin n}
    (hn : p ∉ range (vertices π)) (hl : p ∈ pathSet π (link false i))
    (hr : p ∈ pathSet π (blue π r i)) (a : Route n) (ha : p ∈ pathSet π a) :
    a = link false i ∨ a = blue π r i := by
  cases a with
  | link b j => exact Or.inl (link_unique π ha hl)
  | rail b s j => exact Or.inr (rail_unique π hn ha hr)

def points (z : Bool × Fin n) := crossPt π z.1 z.2

lemma crossings_subset : (drawing π).crossings ⊆ range (points π) := by
  rintro p ⟨hn,e,f,hne,he,hf⟩
  obtain ⟨r,i,hp,_⟩ := classify π hne (p := p) ⟨hn,he,hf⟩
  exact ⟨(r,i),hp.symm⟩

theorem proper : (drawing π).IsProper := by
  refine ⟨(finite_range (points π)).subset (crossings_subset π), ?_⟩
  intro p e f hn hne he hf
  have hm : Meet π e f p := ⟨hn,he,hf⟩
  obtain ⟨r,i,hp,hcase⟩ := classify π hne hm
  change p ∉ range (vertices π) at hn
  rw [edge_set] at he hf
  refine ⟨separate_edges π ?_, ?_, ?_, ?_⟩
  · rw [route_colour,route_colour]
    rcases hcase with ⟨h,k⟩ | ⟨h,k⟩ <;> rw [h,k] <;> simp [blue,start]
  · intro q hq h₁ h₂
    rw [edge_set] at h₁ h₂
    rw [hp]
    rcases hcase with ⟨h,k⟩ | ⟨h,k⟩
    · rw [h] at h₁
      rw [k] at h₂
      exact same_point π hq h₁ h₂
    · rw [k] at h₁
      rw [h] at h₂
      exact same_point π hq h₂ h₁
  · intro g hg
    rw [edge_set] at hg
    rcases hcase with ⟨h,k⟩ | ⟨h,k⟩
    · rw [h] at he
      rw [k] at hf
      exact (two_only π hn he hf _ hg).imp
        (fun t => route_inj π (t.trans h.symm)) (fun t => route_inj π (t.trans k.symm))
    · rw [k] at he
      rw [h] at hf
      exact (two_only π hn hf he _ hg).symm.imp
        (fun t => route_inj π (t.trans k.symm)) (fun t => route_inj π (t.trans h.symm))
  · change Axes π p (route π e) (route π f)
    rw [hp]
    rcases hcase with ⟨h,k⟩ | ⟨h,k⟩
    · rw [h,k]
      exact (crossing_axes π r i).1
    · rw [h,k]
      exact (crossing_axes π r i).2


/-! Counting the crossings and taking minima. -/

lemma route_ext {a b : Route n} (h₁ : first a = first b) (h₂ : last π a = last π b) :
    a = b := by
  have h := (labels n).injective h₁
  have k := (labels n).injective h₂
  change start a = start b at h
  change finish π a = finish π b at k
  cases a <;> cases b <;> simp [start,finish,pos,Fin.ext_iff] at h k ⊢ <;> aesop

def edgeOf (a : Route n) : Ed π :=
  ⟨(first a,last π a),endpoints_lt π a,Or.inl ⟨a,rfl,rfl⟩⟩

lemma route_edgeOf (a : Route n) : route π (edgeOf π a) = a :=
  route_ext π (route_ends π _).1 (route_ends π _).2

lemma point_not_vertex (r : Bool) (i : Fin n) : crossPt π r i ∉ range (vertices π) := by
  rintro ⟨v,hv⟩
  change site π ((labels n).symm v) = _ at hv
  generalize (labels n).symm v = w at hv
  rcases w with ⟨b,s,j⟩
  have hy : level b s = level true r := congrArg (fun p : X π => p.val.2.1) hv
  have hx : col b j.val = base (index π i r) := congrArg (fun p : X π => p.val.1) hv
  rw [(level_inj hy).1] at hx
  have hn : 4 * j.val + 1 = 4 * ((index π i r).val + 1) := by
    norm_num [col,off,bit,base] at hx
    exact_mod_cast hx
  omega

lemma points_subset : range (points π) ⊆ (drawing π).crossings := by
  rintro _ ⟨⟨r,i⟩,rfl⟩
  have hb : crossPt π r i ∈ box π (base (index π i r)) r := (chart_cross π r i false).1
  refine ⟨point_not_vertex π r i, edgeOf π (link false i), edgeOf π (blue π r i), ?_, ?_, ?_⟩
  · intro h
    have he := congrArg (route π) h
    rw [route_edgeOf,route_edgeOf] at he
    cases he
  · rw [edge_set,route_edgeOf]
    exact (box_link π r i hb).mpr (sub_self _)
  · rw [edge_set,route_edgeOf]
    exact (box_rail π r i hb).mpr (sub_self _)

lemma points_inj : Function.Injective (points π) := by
  rintro ⟨r,i⟩ ⟨s,j⟩ h
  have hy : level true r = level true s := congrArg (fun p : X π => p.val.2.1) h
  have hrs := (level_inj hy).2
  subst s
  have hx : base (index π i r) = base (index π j r) :=
    congrArg (fun p : X π => p.val.1) h
  have he : index π i r = index π j r := by
    rcases lt_trichotomy (index π i r) (index π j r) with ht | ht | ht
    · linarith [base_gap ht]
    · exact ht
    · linarith [base_gap ht]
  rw [index_inj π r he]

theorem drawing_count : (drawing π).crossings.ncard = 2 * n := by
  rw [Subset.antisymm (crossings_subset π) (points_subset π),
    ncard_range_of_injective (points_inj π), Nat.card_eq_fintype_card]
  simp

abbrev Draw := Drawing (graph π) (TopCat.of (X π))

def Optimal (D : Draw π) := D.IsProper ∧
  ∀ D' : Draw π, D'.IsProper → D.crossings.ncard ≤ D'.crossings.ncard

theorem minimum : ∃ D : Draw π, Optimal π D ∧ D.crossings.ncard ≤ 2 * n := by
  let P (k : ℕ) := ∃ D : Draw π, D.IsProper ∧ D.crossings.ncard = k
  have he : ∃ k, P k := ⟨2 * n,drawing π,proper π,drawing_count π⟩
  obtain ⟨D,hd,hc⟩ := Nat.find_spec he
  refine ⟨D,⟨hd,fun E hE => ?_⟩,?_⟩
  · rw [hc]
    exact Nat.find_min' he (show P E.crossings.ncard from ⟨E,hE,rfl⟩)
  · rw [hc]
    exact Nat.find_min' he (show P (2 * n) from ⟨drawing π,proper π,drawing_count π⟩)


/-! Planarization by successive marked parameters. Marking uses actual
surface points, so the two parameters of a crossing yield a single vertex. -/

section Subdivision

variable (D : Draw π)

def marks : Set (X π) := range D.vertex ∪ D.crossings

def cuts (e : Ed π) : Set unitInterval := D.arc e ⁻¹' marks π D

lemma cuts_zero (e : Ed π) : 0 ∈ cuts π D e := Or.inl ⟨_,(D.arc e).source.symm⟩
lemma cuts_one (e : Ed π) : 1 ∈ cuts π D e := Or.inl ⟨_,(D.arc e).target.symm⟩

lemma cuts_finite (hd : D.IsProper) (e : Ed π) : (cuts π D e).Finite :=
  ((finite_range D.vertex).union hd.1).preimage (D.arc_injective e).injOn

lemma interior_cross {e : Ed π} {t : unitInterval} (ht : t ∈ cuts π D e)
    (h₀ : t ≠ 0) (h₁ : t ≠ 1) : D.arc e t ∈ D.crossings := by
  rcases ht with ⟨v,hv⟩ | h
  · rcases D.vertex_on_arc v e t hv with rfl' | rfl'
    · rw [rfl'] at hv
      exact (h₀ (D.arc_injective e (hv.symm.trans (D.arc e).source.symm))).elim
    · rw [rfl'] at hv
      exact (h₁ (D.arc_injective e (hv.symm.trans (D.arc e).target.symm))).elim
  · exact h

def starts (b : Bool) : Set (Ed π × unitInterval) :=
  {z | colour z.1.val.1 = b ∧ z.2 ∈ cuts π D z.1 ∧ z.2 < 1}

abbrev Seg (b : Bool) := ↥(starts π D b)

lemma starts_finite (hd : D.IsProper) (b : Bool) : (starts π D b).Finite := by
  have hf : (⋃ e : Ed π, (fun t => (e,t)) '' cuts π D e).Finite :=
    finite_iUnion (fun e => (cuts_finite π D hd e).image _)
  apply hf.subset
  rintro ⟨e,t⟩ h
  exact mem_iUnion.mpr ⟨e,t,h.2.1,rfl⟩

lemma next_exists (hd : D.IsProper) {b : Bool} (a : Seg π D b) :
    ∃ t ∈ cuts π D a.val.1, a.val.2 < t ∧
      ∀ u ∈ cuts π D a.val.1, a.val.2 < u → t ≤ u := by
  let s := cuts π D a.val.1 ∩ Ioi a.val.2
  have hf : s.Finite := (cuts_finite π D hd _).inter_of_left _
  obtain ⟨t,⟨ht,hl⟩,hmin⟩ := Set.exists_min_image s id hf ⟨1,cuts_one π D _,a.property.2.2⟩
  exact ⟨t,ht,hl,fun u hu h => hmin u ⟨hu,h⟩⟩

variable (hd : D.IsProper) {b : Bool}

def stop (a : Seg π D b) := (next_exists π D hd a).choose

lemma stop_cut (a : Seg π D b) : stop π D hd a ∈ cuts π D a.val.1 :=
  (next_exists π D hd a).choose_spec.1

lemma stop_gt (a : Seg π D b) : a.val.2 < stop π D hd a :=
  (next_exists π D hd a).choose_spec.2.1

lemma stop_le (a : Seg π D b) {u : unitInterval} (hu : u ∈ cuts π D a.val.1)
    (h : a.val.2 < u) : stop π D hd a ≤ u :=
  (next_exists π D hd a).choose_spec.2.2 u hu h

def segment (a : Seg π D b) : Set (X π) :=
  D.arc a.val.1 '' Icc a.val.2 (stop π D hd a)

def inside (a : Seg π D b) : Set (X π) :=
  D.arc a.val.1 '' Ioo a.val.2 (stop π D hd a)

lemma segment_sub (a : Seg π D b) : segment π D hd a ⊆ D.partImage colour b := by
  rintro _ ⟨t,_,rfl⟩
  exact Or.inr ⟨a.val.1,a.property.1,t,rfl⟩

lemma segment_compact (a : Seg π D b) : IsCompact (segment π D hd a) :=
  isCompact_Icc.image (D.arc a.val.1).continuous

lemma segment_connected (a : Seg π D b) : IsConnected (segment π D hd a) :=
  ⟨⟨_,a.val.2,⟨le_rfl,(stop_gt π D hd a).le⟩,rfl⟩,
    isPreconnected_Icc.image _ (D.arc a.val.1).continuous.continuousOn⟩

lemma inside_unmarked (a : Seg π D b) : Disjoint (inside π D hd a) (marks π D) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨t,⟨hl,hu⟩,rfl⟩ hm
  exact hu.not_ge (stop_le π D hd a hm hl)

lemma inside_unique {a c : Seg π D b} {p : X π}
    (ha : p ∈ inside π D hd a) (hc : p ∈ segment π D hd c) : a = c := by
  have hn := Set.disjoint_left.mp (inside_unmarked π D hd a) ha
  obtain ⟨t,⟨hl,hu⟩,ht⟩ := ha
  obtain ⟨u,⟨hk,hv⟩,hs⟩ := hc
  have he : a.val.1 = c.val.1 := by
    by_contra ne
    exact hn (Or.inr ⟨fun hv => hn (Or.inl hv),a.val.1,c.val.1,ne,⟨t,ht⟩,⟨u,hs⟩⟩)
  rw [← he] at hs
  obtain rfl := D.arc_injective _ (ht.trans hs.symm)
  refine Subtype.ext (Prod.ext he (le_antisymm ?_ ?_))
  · by_contra! h
    have hm : a.val.2 ∈ cuts π D c.val.1 := by rw [← he]; exact a.property.2.1
    exact hl.not_ge (hv.trans (stop_le π D hd c hm h))
  · by_contra! h
    have hm : c.val.2 ∈ cuts π D a.val.1 := by rw [he]; exact c.property.2.1
    exact hu.not_ge ((stop_le π D hd a hm h).trans hk)

lemma arc_covered (e : Ed π) (he : colour e.val.1 = b) (t : unitInterval) :
    ∃ a : Seg π D b, a.val.1 = e ∧ D.arc e t ∈ segment π D hd a := by
  let s := cuts π D e ∩ (Iic t ∩ Iio 1)
  have hf : s.Finite := (cuts_finite π D hd e).inter_of_left _
  have hz : (0 : unitInterval) ∈ s := ⟨cuts_zero π D _,t.property.1,Set.mem_Iio.mpr zero_lt_one⟩
  obtain ⟨u,⟨hu,hl,hk⟩,hmax⟩ := Set.exists_max_image s id hf ⟨0,hz⟩
  let a : Seg π D b := ⟨(e,u),he,hu,hk⟩
  refine ⟨a,rfl,t,⟨hl,?_⟩,rfl⟩
  by_contra! h
  have ht : t ≤ (1 : unitInterval) := t.property.2
  exact (stop_gt π D hd a).not_ge (hmax _ ⟨stop_cut π D hd a,h.le,h.trans_le ht⟩)

lemma side_compact (c : Bool) : IsCompact (D.partImage colour c) := by
  let J := {e : Ed π // colour e.val.1 = c}
  have he : D.partImage colour c = (D.vertex '' {v | colour v = c}) ∪
      ⋃ e : J, D.edgeImage e.val := by
    ext p
    apply or_congr Iff.rfl
    constructor
    · rintro ⟨e,h,hp⟩
      exact mem_iUnion.mpr ⟨⟨e,h⟩,hp⟩
    · intro hp
      obtain ⟨e,he⟩ := mem_iUnion.mp hp
      exact ⟨e.val,e.property,he⟩
  rw [he]
  exact ((toFinite _).image _).isCompact.union
    (isCompact_iUnion (fun e => isCompact_range (D.arc e.val).continuous))

/-! At most two new starts can be charged to each crossing. -/

def sideEdges (c : Bool) := {e : Ed π | colour e.val.1 = c}

lemma side_edges_le (c : Bool) : (sideEdges π c).ncard ≤ 3 * n + 2 := by
  let f : (Bool × Fin (n+1)) ⊕ Fin n → Ed π :=
    Sum.elim (fun z => edgeOf π (rail c z.1 z.2)) (fun i => edgeOf π (link c i))
  have h : sideEdges π c ⊆ f '' univ := by
    intro e he
    have hc : colour e.val.1 = c := he
    rw [route_colour] at hc
    cases ha : route π e with
    | rail d r j =>
      rw [ha] at hc
      change d = c at hc
      subst d
      exact ⟨Sum.inl (r,j),mem_univ _,route_inj π ((route_edgeOf π _).trans ha.symm)⟩
    | link d i =>
      rw [ha] at hc
      change d = c at hc
      subst d
      exact ⟨Sum.inr i,mem_univ _,route_inj π ((route_edgeOf π _).trans ha.symm)⟩
  refine (ncard_le_ncard h).trans ((ncard_image_le (s := univ) (f := f)).trans ?_)
  rw [ncard_univ,Nat.card_eq_fintype_card]
  simp
  <;> omega

include hd in
lemma pair_at (p : X π) (hp : p ∈ D.crossings) :
    ∃ e : Ed π, ∃ f : Ed π, ∀ g : Ed π, p ∈ D.edgeImage g → g = e ∨ g = f := by
  obtain ⟨hn,e,f,hne,he,hf⟩ := hp
  exact ⟨e,f,(hd.2 p e f hn hne he hf).2.2.1⟩

include hd in
lemma new_starts (c : Bool) :
    {z ∈ starts π D c | z.2 ≠ 0}.ncard ≤ 2 * D.crossings.ncard := by
  let S := {z ∈ starts π D c | z.2 ≠ 0}
  let pick (p : X π) := if hp : p ∈ D.crossings then
    some (pair_at π D hd p hp).choose else none
  let flag (p : X π) (e : Ed π) : Bool := decide (some e = pick p)
  let f (z : Ed π × unitInterval) := (D.arc z.1 z.2,flag (D.arc z.1 z.2) z.1)
  have mem (z : Ed π × unitInterval) (hz : z ∈ S) : D.arc z.1 z.2 ∈ D.crossings :=
    interior_cross π D hz.1.2.1 hz.2 hz.1.2.2.ne
  have hi : InjOn f S := by
    rintro ⟨e,t⟩ he ⟨g,u⟩ hg h
    have h₁ : D.arc e t = D.arc g u := congrArg Prod.fst h
    have h₂ : flag (D.arc e t) e = flag (D.arc g u) g := congrArg Prod.snd h
    rw [← h₁] at h₂
    have hp : D.arc e t ∈ D.crossings := mem _ he
    let e0 : Ed π := (pair_at π D hd (D.arc e t) hp).choose
    have hpick : pick (D.arc e t) = some e0 := by simp [pick, hp, e0]
    obtain ⟨k,hk⟩ := (pair_at π D hd (D.arc e t) hp).choose_spec
    have ha : e = e0 ∨ e = k := hk e ⟨t,rfl⟩
    have hb : g = e0 ∨ g = k := hk g ⟨u,h₁.symm⟩
    have h₂' : (e = e0) ↔ (g = e0) := by
      simp [flag, hpick] at h₂
      exact h₂
    have heg : e = g := by
      rcases ha with ha | ha
      · exact ha.trans (h₂'.mp ha).symm
      · rcases hb with hb | hb
        · exact (h₂'.mpr hb).trans hb.symm
        · exact ha.trans hb.symm
    subst g
    rw [D.arc_injective e h₁]
  have ht : (D.crossings ×ˢ (univ : Set Bool)).Finite := hd.1.prod (finite_univ)
  calc
    _ ≤ (D.crossings ×ˢ (univ : Set Bool)).ncard :=
      ncard_le_ncard_of_injOn f (fun z hz => ⟨mem z hz,mem_univ _⟩) hi ht
    _ = _ := by rw [ncard_prod,ncard_univ,Nat.card_eq_fintype_card]; simp [mul_comm]

include hd in
lemma seg_bound (c : Bool) (hc : D.crossings.ncard ≤ 2 * n) (hn : 2 ≤ n) :
    Nat.card (Seg π D c) ≤ 8 * n := by
  let f (e : Ed π) := (e,(0 : unitInterval))
  let T := {z ∈ starts π D c | z.2 ≠ 0}
  have ht : T.Finite := (starts_finite π D hd c).subset (fun _ h => h.1)
  have hu : starts π D c ⊆ f '' (sideEdges π c) ∪ T := by
    rintro ⟨e,t⟩ h
    by_cases hz : t = 0
    · exact Or.inl ⟨e,h.1,Prod.ext rfl hz.symm⟩
    · exact Or.inr ⟨h,hz⟩
  have hf : (f '' (sideEdges π c)).Finite := (toFinite _).image _
  change Nat.card ↥(starts π D c) ≤ _
  rw [Nat.card_coe_set_eq]
  apply (ncard_le_ncard hu (hf.union ht)).trans
  apply (ncard_union_le _ _).trans
  have h₁ : (f '' (sideEdges π c)).ncard ≤ 3 * n + 2 :=
    (ncard_image_le (s := sideEdges π c) (f := f)).trans (side_edges_le π c)
  have h₂ : T.ncard ≤ 2 * D.crossings.ncard := new_starts π D hd c
  omega


/-! A chain of three compact pieces for each segment. The left and right
pieces include their corresponding endpoints. -/

lemma thirds (a : Seg π D b) :
    ∃ l r : unitInterval, a.val.2 < l ∧ l < r ∧ r < stop π D hd a := by
  obtain ⟨r,hr,ht⟩ := exists_between (stop_gt π D hd a)
  obtain ⟨l,hl,hu⟩ := exists_between hr
  exact ⟨l,r,hl,hu,ht⟩

def lo (a : Seg π D b) := (thirds π D hd a).choose

def hi (a : Seg π D b) := (thirds π D hd a).choose_spec.choose

lemma thirds_spec (a : Seg π D b) :
    a.val.2 < lo π D hd a ∧ lo π D hd a < hi π D hd a ∧
      hi π D hd a < stop π D hd a :=
  (thirds π D hd a).choose_spec.choose_spec

abbrev Half (b : Bool) := Seg π D b × Bool

def endpoint (d : Half π D b) : X π :=
  D.arc d.1.val.1 (if d.2 then stop π D hd d.1 else d.1.val.2)

lemma endpoint_mark (d : Half π D b) : endpoint π D hd d ∈ marks π D := by
  unfold endpoint
  split
  · exact stop_cut π D hd _
  · exact d.1.property.2.1

def times (a : Seg π D b) : Option Bool → Set unitInterval
  | none => Icc (lo π D hd a) (hi π D hd a)
  | some false => Icc a.val.2 (lo π D hd a)
  | some true => Icc (hi π D hd a) (stop π D hd a)

def piece (a : Seg π D b) (k : Option Bool) : Set (X π) :=
  D.arc a.val.1 '' times π D hd a k

lemma piece_compact (a : Seg π D b) (k : Option Bool) : IsCompact (piece π D hd a k) := by
  refine IsCompact.image (s := times π D hd a k) ?_ (D.arc a.val.1).continuous
  match k with
  | none => exact isCompact_Icc
  | some false => exact isCompact_Icc
  | some true => exact isCompact_Icc

lemma piece_pre (a : Seg π D b) (k : Option Bool) : IsPreconnected (piece π D hd a k) := by
  refine IsPreconnected.image (s := times π D hd a k) ?_ _ (D.arc a.val.1).continuous.continuousOn
  match k with
  | none => exact isPreconnected_Icc
  | some false => exact isPreconnected_Icc
  | some true => exact isPreconnected_Icc

lemma piece_sub (a : Seg π D b) (k : Option Bool) :
    piece π D hd a k ⊆ segment π D hd a := by
  obtain ⟨hl,hm,hr⟩ := thirds_spec π D hd a
  apply image_mono
  match k with
  | none => exact Icc_subset_Icc hl.le hr.le
  | some false => exact Icc_subset_Icc le_rfl (hm.trans hr).le
  | some true => exact Icc_subset_Icc (hl.trans hm).le le_rfl

lemma mid_sub (a : Seg π D b) : piece π D hd a none ⊆ inside π D hd a := by
  obtain ⟨hl,_,hr⟩ := thirds_spec π D hd a
  apply image_mono
  exact fun _ ht => ⟨hl.trans_le ht.1,lt_of_le_of_lt ht.2 hr⟩

lemma end_or_interior (d : Half π D b) {p : X π}
    (hp : p ∈ piece π D hd d.1 (some d.2)) :
    p = endpoint π D hd d ∨ p ∈ inside π D hd d.1 := by
  rcases d with ⟨a,c⟩
  obtain ⟨t,ht,rfl⟩ := hp
  obtain ⟨hl,hm,hr⟩ := thirds_spec π D hd a
  cases c
  · change t ∈ Icc a.val.2 (lo π D hd a) at ht
    rcases ht.1.eq_or_lt with h | h
    · subst t
      exact Or.inl rfl
    · exact Or.inr ⟨t,⟨h,lt_of_le_of_lt ht.2 (hm.trans hr)⟩,rfl⟩
  · change t ∈ Icc (hi π D hd a) (stop π D hd a) at ht
    rcases ht.2.eq_or_lt with h | h
    · subst t
      exact Or.inl rfl
    · exact Or.inr ⟨t,⟨(hl.trans hm).trans_le ht.1,h⟩,rfl⟩

lemma ends_disjoint (a : Seg π D b) :
    Disjoint (piece π D hd a (some false)) (piece π D hd a (some true)) := by
  apply Set.disjoint_left.mpr
  rintro p ⟨t,ht,rfl⟩ ⟨u,hu,he⟩
  obtain rfl := D.arc_injective _ he
  exact (thirds_spec π D hd a).2.1.not_ge (hu.1.trans ht.2)

lemma ends_meet {d e : Half π D b} {p : X π}
    (h : p ∈ piece π D hd d.1 (some d.2)) (k : p ∈ piece π D hd e.1 (some e.2)) :
    endpoint π D hd d = endpoint π D hd e := by
  by_cases ha : d.1 = e.1
  · rcases d with ⟨a,s⟩
    rcases e with ⟨c,t⟩
    change a = c at ha
    subst c
    cases s <;> cases t
    · rfl
    · exact (Set.disjoint_left.mp (ends_disjoint π D hd a) h k).elim
    · exact (Set.disjoint_left.mp (ends_disjoint π D hd a) k h).elim
    · rfl
  · rcases end_or_interior π D hd d h with h' | h'
    · rcases end_or_interior π D hd e k with k' | k'
      · exact h'.symm.trans k'
      · exact (ha (inside_unique π D hd k' (piece_sub π D hd _ _ h)).symm).elim
    · exact (ha (inside_unique π D hd h' (piece_sub π D hd _ _ k))).elim

lemma end_meets_mid (a : Seg π D b) (c : Bool) :
    (piece π D hd a (some c) ∩ piece π D hd a none).Nonempty := by
  obtain ⟨hl,hm,hr⟩ := thirds_spec π D hd a
  cases c
  · exact ⟨_,⟨lo π D hd a,⟨hl.le,le_rfl⟩,rfl⟩,lo π D hd a,⟨le_rfl,hm.le⟩,rfl⟩
  · exact ⟨_,⟨hi π D hd a,⟨le_rfl,hr.le⟩,rfl⟩,hi π D hd a,⟨hm.le,le_rfl⟩,rfl⟩

def pieces (c : Bool) : Set (Set (X π)) :=
  range (fun z : Seg π D c × Option Bool => piece π D hd z.1 z.2)

lemma pieces_finite (c : Bool) : (pieces π D hd c).Finite := by
  letI : Fintype (Seg π D c) := (starts_finite π D hd c).fintype
  exact finite_range _

lemma pieces_compact (c : Bool) {s : Set (X π)} (hs : s ∈ pieces π D hd c) :
    IsCompact s := by
  obtain ⟨z,rfl⟩ := hs
  exact piece_compact π D hd _ _

lemma pieces_side (c : Bool) {s : Set (X π)} (hs : s ∈ pieces π D hd c) :
    s ⊆ D.partImage colour c := by
  obtain ⟨z,rfl⟩ := hs
  exact (piece_sub π D hd _ _).trans (segment_sub π D hd _)

end Subdivision

section Mesh

open Filter Metric
open scoped Topology
variable {Y : Type*} [MetricSpace Y]

/-- One mesh size suffices for all the disjoint pairs, including pairs
belonging to different sides. -/
lemma uniform_separation {F : Set (Set Y)} (hf : F.Finite)
    (hc : ∀ s ∈ F, IsCompact s) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ F, ∀ t ∈ F, Disjoint s t →
      Disjoint (thickening δ s) (thickening δ t) := by
  have he : ∀ᶠ δ : ℝ in 𝓝 0, ∀ s ∈ F, ∀ t ∈ F, Disjoint s t →
      Disjoint (thickening δ s) (thickening δ t) := by
    apply (eventually_all_finite hf).mpr
    intro s hs
    apply (eventually_all_finite hf).mpr
    intro t ht
    by_cases h : Disjoint s t
    · obtain ⟨r,hr,hd⟩ := h.exists_thickenings (hc s hs) (hc t ht).isClosed
      filter_upwards [eventually_lt_nhds hr] with d hd'
      exact fun _ => hd.mono (thickening_mono hd'.le _) (thickening_mono hd'.le _)
    · exact Eventually.of_forall (fun _ h' => (h h').elim)
  have hp : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
  exact (hp.and (he.filter_mono nhdsWithin_le_nhds)).exists

lemma mesh (D : Draw π) (hd : D.IsProper) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ s ∈ pieces π D hd false ∪ pieces π D hd true,
      ∀ t ∈ pieces π D hd false ∪ pieces π D hd true,
        Disjoint s t → Disjoint (thickening δ s) (thickening δ t) := by
  apply uniform_separation ((pieces_finite π D hd false).union (pieces_finite π D hd true))
  rintro s (h | h)
  · exact pieces_compact π D hd false h
  · exact pieces_compact π D hd true h

/-- Cells hit by a connected set form a connected family even if a path
touches a corner infinitely often. -/
lemma cell_chain {J : Type*} [Finite J] (C : J → Set Y) (hc : ∀ j, IsClosed (C j))
    {s : Set Y} (hs : IsPreconnected s) (hcov : s ⊆ ⋃ j, C j)
    {a b : J} (ha : (s ∩ C a).Nonempty) (hb : (s ∩ C b).Nonempty) :
    Relation.ReflTransGen (fun i j => (s ∩ (C i ∩ C j)).Nonempty) a b := by
  let R := Relation.ReflTransGen (fun i j => (s ∩ (C i ∩ C j)).Nonempty) a
  let U := ⋃ i : {i // R i}, C i.val
  let V := ⋃ j : {j // ¬ R j}, C j.val
  have hu : IsClosed U := isClosed_iUnion_of_finite (fun i => hc i.val)
  have hv : IsClosed V := isClosed_iUnion_of_finite (fun j => hc j.val)
  have h : s ⊆ U ∪ V := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hcov hx)
    by_cases hr : R i
    · exact Or.inl (mem_iUnion.mpr ⟨⟨i,hr⟩,hi⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨i,hr⟩,hi⟩)
  by_contra hbad
  obtain ⟨x,hx,xa⟩ := ha
  obtain ⟨y,hy,yb⟩ := hb
  have xu : x ∈ U := mem_iUnion.mpr ⟨⟨a,.refl⟩,xa⟩
  have yv : y ∈ V := mem_iUnion.mpr ⟨⟨b,hbad⟩,yb⟩
  obtain ⟨z,hz,zu,zv⟩ := isPreconnected_closed_iff.mp hs U V hu hv h
    ⟨x,hx,xu⟩ ⟨y,hy,yv⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp zu
  obtain ⟨j,hj⟩ := mem_iUnion.mp zv
  exact j.property (i.property.tail ⟨z,hz,hi,hj⟩)

lemma cell_separation {δ : ℝ} {s t A B : Set Y}
    (hd : Disjoint (thickening δ s) (thickening δ t))
    (ha : ∀ x ∈ A, ∀ y ∈ A, dist x y < δ) (hb : ∀ x ∈ B, ∀ y ∈ B, dist x y < δ)
    (hs : (s ∩ A).Nonempty) (ht : (t ∩ B).Nonempty) : Disjoint A B := by
  obtain ⟨x,hx,hxa⟩ := hs
  obtain ⟨y,hy,hyb⟩ := ht
  apply Set.disjoint_left.mpr
  intro z za zb
  exact Set.disjoint_left.mp hd (mem_thickening_iff.mpr ⟨x,hx,ha z za x hxa⟩)
    (mem_thickening_iff.mpr ⟨y,hy,hb z zb y hyb⟩)

end Mesh


/-! The permutation convention is to reverse a dart first and then take
the next dart around the new vertex. Fixed points count as cycles. -/

def reverse (A : Type) : Equiv.Perm (A × Bool) where
  toFun d := (d.1,!d.2)
  invFun d := (d.1,!d.2)
  left_inv d := by simp
  right_inv d := by simp

def cycles {A : Type} (σ : Equiv.Perm A) : ℕ :=
  Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ))

def Rotation {A V : Type} (src : A × Bool → V) (ρ : Equiv.Perm (A × Bool)) :=
  ∀ d e, ρ.SameCycle d e ↔ src d = src e

def cost {A : Type} (ρ : Equiv.Perm (A × Bool)) : ℤ :=
  2 + (Nat.card A : ℤ) - (cycles ρ : ℤ) - (cycles (ρ * reverse A) : ℤ)

structure Net where
  v : ℕ
  m : ℕ
  src : Fin m × Bool → Fin v
  rot : Equiv.Perm (Fin m × Bool)
  rotation : Rotation src rot
  onto : Function.Surjective src

def Net.Touches (G : Net) (x y : Fin G.v) :=
  ∃ d, G.src d = x ∧ G.src (reverse (Fin G.m) d) = y

/-- Every subset closed under steps within W and containing x also contains y. -/
def Net.Joined (G : Net) (W : Set (Fin G.v)) :=
  ∀ P : Fin G.v → Prop, (∀ x ∈ W, ∀ y ∈ W, G.Touches x y → P x → P y) →
    ∀ x ∈ W, ∀ y ∈ W, P x → P y

structure Cover {Y : Type} [MetricSpace Y] (G : Net) (K : Set Y) (δ : ℝ) where
  k : ℕ
  cell : Fin k → Set Y
  rim : Fin k → Set (Fin G.v)
  closed : ∀ i, IsClosed (cell i)
  covers : K ⊆ ⋃ i, cell i
  size : ∀ i, ∀ x ∈ cell i, ∀ y ∈ cell i, dist x y < δ
  joined : ∀ i, G.Joined (rim i)
  meet : ∀ i j, (cell i ∩ cell j).Nonempty ↔ (rim i ∩ rim j).Nonempty

namespace Cover

variable {Y : Type} [MetricSpace Y] {G : Net} {K : Set Y} {δ : ℝ}
  (C : Cover G K δ) {s t : Set Y}

def footprint (s : Set Y) := {x | ∃ i, (s ∩ C.cell i).Nonempty ∧ x ∈ C.rim i}

lemma meet_of_meet (hs : s ⊆ K) (h : (s ∩ t).Nonempty) :
    (C.footprint s ∩ C.footprint t).Nonempty := by
  obtain ⟨x,hx,hy⟩ := h
  obtain ⟨i,hi⟩ := mem_iUnion.mp (C.covers (hs hx))
  obtain ⟨u,hu,_⟩ := (C.meet i i).mp ⟨x,hi,hi⟩
  exact ⟨u,⟨i,⟨x,hx,hi⟩,hu⟩,i,⟨x,hy,hi⟩,hu⟩

lemma disjoint (h : Disjoint (Metric.thickening δ s) (Metric.thickening δ t)) :
    Disjoint (C.footprint s) (C.footprint t) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨i,hi,hx⟩ ⟨j,hj,hy⟩
  obtain ⟨z,hu,hv⟩ := (C.meet i j).mpr ⟨x,hx,hy⟩
  exact Set.disjoint_left.mp (cell_separation h (C.size i) (C.size j) hi hj) hu hv

lemma footprint_joined (hs : s ⊆ K) (hp : IsPreconnected s) :
    G.Joined (C.footprint s) := by
  rintro P step x ⟨i,hi,hx⟩ y ⟨j,hj,hy⟩ hpx
  have localStep (a : Fin C.k) (ha : (s ∩ C.cell a).Nonempty) :
      ∀ u ∈ C.rim a, ∀ v ∈ C.rim a, P u → P v :=
    C.joined a P (fun u hu v hv => step u ⟨a,ha,hu⟩ v ⟨a,ha,hv⟩)
  have transport (a : Fin C.k)
      (h : Relation.ReflTransGen (fun u v => (s ∩ (C.cell u ∩ C.cell v)).Nonempty) i a) :
      ∀ z ∈ C.rim a, P z := by
    induction h with
    | refl => exact fun z hz => localStep i hi x hx z hz hpx
    | @tail a b _ hab ih =>
      obtain ⟨p,hs',h₁,h₂⟩ := hab
      obtain ⟨u,hu,hv⟩ := (C.meet a b).mp ⟨p,h₁,h₂⟩
      exact fun z hz => localStep b ⟨p,hs',h₂⟩ u hv z hz (ih u hu)
  exact transport j (cell_chain C.cell C.closed hp (hs.trans C.covers) hi hj) y hy

end Cover

section Models

variable (D : Draw π) (hd : D.IsProper)

def whole : Set (X π) := D.partImage colour false ∪ D.partImage colour true

def family : Set (Set (X π)) := pieces π D hd false ∪ pieces π D hd true

lemma family_sub {s : Set (X π)} (hs : s ∈ family π D hd) : s ⊆ whole π D := by
  rcases hs with h | h
  · exact (pieces_side π D hd false h).trans subset_union_left
  · exact (pieces_side π D hd true h).trans subset_union_right

lemma family_pre {s : Set (X π)} (hs : s ∈ family π D hd) : IsPreconnected s := by
  rcases hs with ⟨z,rfl⟩ | ⟨z,rfl⟩
  · exact piece_pre π D hd z.1 z.2
  · exact piece_pre π D hd z.1 z.2

def Realized (G : Net) :=
  ∃ W : Set (X π) → Set (Fin G.v),
    (∀ s ∈ family π D hd, G.Joined (W s)) ∧
    ∀ s ∈ family π D hd, ∀ t ∈ family π D hd,
      (s ∩ t).Nonempty ↔ (W s ∩ W t).Nonempty

lemma realize {G : Net} {δ : ℝ} (C : Cover G (whole π D) δ)
    (hδ : ∀ s ∈ family π D hd, ∀ t ∈ family π D hd, Disjoint s t →
      Disjoint (Metric.thickening δ s) (Metric.thickening δ t)) :
    Realized π D hd G := by
  refine ⟨C.footprint, fun _ hs => C.footprint_joined (family_sub π D hd hs)
    (family_pre π D hd hs), ?_⟩
  intro s hs t ht
  refine ⟨C.meet_of_meet (family_sub π D hd hs), ?_⟩
  intro h
  by_contra hn
  have hst : Disjoint s t := Set.disjoint_left.mpr (fun x hx hy => hn ⟨x,hx,hy⟩)
  obtain ⟨u,hu,hv⟩ := h
  exact Set.disjoint_left.mp (C.disjoint (hδ s hs t ht hst)) hu hv

def Cheap (b : Bool) :=
  ∃ ρ : Equiv.Perm (Half π D b), Rotation (endpoint π D hd) ρ ∧
    2 * cost ρ ≤ (n : ℤ)

end Models

/-- A minor model before contracting the edge regions. Vertex regions
are indexed by their names in V. Unused names have empty regions. -/
structure Branches (G : Net) (A : Bool → Type) (V : Type)
    (src : ∀ b, A b × Bool → V) where
  node : V → Set (Fin G.v)
  bridge : ∀ b, A b → Set (Fin G.v)
  node_joined : ∀ v, G.Joined (node v)
  bridge_joined : ∀ b e, G.Joined (bridge b e)
  nodes : ∀ v w, (node v ∩ node w).Nonempty → v = w
  bridges : ∀ b c e f, (bridge b e ∩ bridge c f).Nonempty → b = c
  distinct : ∀ b e f, (bridge b e ∩ bridge b f).Nonempty → e = f
  incidence : ∀ b e v, (bridge b e ∩ node v).Nonempty ↔ ∃ t, src b (e,t) = v
  separate : ∀ b c e f, src b e = src c f → b = c
  loopless : ∀ b e, src b (e,false) ≠ src b (e,true)

section BranchConstruction

variable (D : Draw π) (hd : D.IsProper)

def wing {b : Bool} (d : Half π D b) := piece π D hd d.1 (some d.2)

lemma wing_contains {b : Bool} (d : Half π D b) :
    endpoint π D hd d ∈ wing π D hd d := by
  obtain ⟨a,c⟩ := d
  obtain ⟨hl,_,hr⟩ := thirds_spec π D hd a
  cases c
  · exact ⟨a.val.2,⟨le_rfl,hl.le⟩,rfl⟩
  · exact ⟨stop π D hd a,⟨hr.le,le_rfl⟩,rfl⟩

lemma piece_family {b : Bool} (a : Seg π D b) (k : Option Bool) :
    piece π D hd a k ∈ family π D hd := by
  have h : piece π D hd a k ∈ pieces π D hd b := ⟨(a,k),rfl⟩
  cases b
  · exact Or.inl h
  · exact Or.inr h

lemma common_side (hs : Disjoint (D.partImage colour false) (D.partImage colour true))
    {b c : Bool} {a : Seg π D b} {e : Seg π D c} {k l : Option Bool}
    (h : (piece π D hd a k ∩ piece π D hd e l).Nonempty) : b = c := by
  obtain ⟨p,hp,hq⟩ := h
  have hb := segment_sub π D hd a (piece_sub π D hd a k hp)
  have hc := segment_sub π D hd e (piece_sub π D hd e l hq)
  cases b <;> cases c
  · rfl
  · exact (Set.disjoint_left.mp hs hb hc).elim
  · exact (Set.disjoint_left.mp hs hc hb).elim
  · rfl

lemma opposite_ends {b : Bool} (a : Seg π D b) :
    endpoint π D hd (a,false) ≠ endpoint π D hd (a,true) := by
  intro h
  have h₁ := wing_contains π D hd (b := b) (a,false)
  rw [h] at h₁
  exact Set.disjoint_left.mp (ends_disjoint π D hd a) h₁
    (wing_contains π D hd (b := b) (a,true))

lemma branches_of_realized (hs : Disjoint (D.partImage colour false) (D.partImage colour true))
    (G : Net) (h : Realized π D hd G) :
    Nonempty (Branches G (Seg π D) (X π) (fun _ => endpoint π D hd)) := by
  obtain ⟨W,hj,hm⟩ := h
  let node (v : X π) : Set (Fin G.v) :=
    {x | ∃ (b : Bool) (d : Half π D b), endpoint π D hd d = v ∧ x ∈ W (wing π D hd d)}
  have hw {b : Bool} (d : Half π D b) : wing π D hd d ∈ family π D hd :=
    piece_family π D hd _ _
  have mid {b : Bool} (a : Seg π D b) : piece π D hd a none ∈ family π D hd :=
    piece_family π D hd _ _
  have sub {b : Bool} (d : Half π D b) {v : X π} (he : endpoint π D hd d = v) :
      W (wing π D hd d) ⊆ node v := fun _ hx => ⟨b,d,he,hx⟩
  refine ⟨{
    node := node
    bridge := fun _ e => W (piece π D hd e none)
    node_joined := ?_
    bridge_joined := fun _ e => hj _ (mid e)
    nodes := ?_
    bridges := ?_
    distinct := ?_
    incidence := ?_
    separate := ?_
    loopless := fun _ e => opposite_ends π D hd e
  }⟩
  · rintro v P step x ⟨b,d,hv,hx⟩ y ⟨c,e,hu,hy⟩ hpx
    have hin : v ∈ wing π D hd d := hv ▸ wing_contains π D hd d
    have hcn : v ∈ wing π D hd e := hu ▸ wing_contains π D hd e
    obtain ⟨z,hz,hz'⟩ := (hm _ (hw d) _ (hw e)).mp ⟨v,hin,hcn⟩
    have carry {a : Bool} (f : Half π D a) (he : endpoint π D hd f = v) :
        ∀ u ∈ W (wing π D hd f), ∀ w ∈ W (wing π D hd f), P u → P w :=
      hj _ (hw f) P (fun u hu' w hw' => step u (sub f he hu') w (sub f he hw'))
    exact carry e hu z hz' y hy (carry d hv x hx z hz hpx)
  · rintro v w ⟨x,⟨b,d,hv,hx⟩,c,e,hu,hy⟩
    have hc := (hm _ (hw d) _ (hw e)).mpr ⟨x,hx,hy⟩
    have hbc := common_side π D hd hs hc
    subst c
    obtain ⟨p,hp,hq⟩ := hc
    exact hv.symm.trans ((ends_meet π D hd (d := d) (e := e) hp hq).trans hu)
  · intro b c e f hmeet
    exact common_side π D hd hs ((hm _ (mid e) _ (mid f)).mpr hmeet)
  · intro b e f hmeet
    obtain ⟨p,hp,hq⟩ := (hm _ (mid e) _ (mid f)).mpr hmeet
    exact inside_unique π D hd (mid_sub π D hd e hp) (piece_sub π D hd f none hq)
  · intro b e v
    constructor
    · rintro ⟨x,hx,c,d,hv,hy⟩
      have hc := (hm _ (mid e) _ (hw d)).mpr ⟨x,hx,hy⟩
      have hbc := common_side π D hd hs hc
      subst c
      obtain ⟨p,hp,hq⟩ := hc
      have he : e = d.1 := inside_unique π D hd (mid_sub π D hd e hp)
        (piece_sub π D hd d.1 (some d.2) hq)
      subst e
      exact ⟨d.2,hv⟩
    · rintro ⟨t,ht⟩
      obtain ⟨x,hu,hx⟩ := (hm _ (hw (e,t)) _ (mid e)).mp (end_meets_mid π D hd e t)
      exact ⟨x,hx,sub (e,t) ht hu⟩
  · intro b c d e he
    have hp := wing_contains π D hd d
    rw [he] at hp
    exact common_side π D hd hs (a := d.1) (e := e.1) (k := some d.2) (l := some e.2)
      ⟨_,hp,wing_contains π D hd e⟩

end BranchConstruction

/-! Three outstanding statements. The first concerns the surface alone.
The second transfers rotations along a disjoint minor. The third concerns
the number of permutations recoverable from maps with bounded cost. -/

def GridBound (k : ℕ) : Prop :=
  ∀ (σ : Perm k) (K : Set (X σ)), IsCompact K → ∀ δ : ℝ, 0 < δ →
    ∃ G : Net, G.Joined univ ∧ cost G.rot ≤ (k : ℤ) - 1 ∧ Nonempty (Cover G K δ)

def MinorBound : Prop :=
  ∀ (G : Net), G.Joined univ →
    ∀ (A : Bool → Type) (V : Type) (src : ∀ b, A b × Bool → V),
      (∀ b, Finite (A b)) → (∀ b, Nonempty (A b)) → Nonempty (Branches G A V src) →
      ∃ (r : Equiv.Perm (A false × Bool)) (s : Equiv.Perm (A true × Bool)),
        Rotation (src false) r ∧ Rotation (src true) s ∧ cost r + cost s ≤ cost G.rot

def EncodingBound (k : ℕ) : Prop :=
  ∃ decode : Code k → Perm k,
    ∀ (σ : Perm k) (D : Draw σ) (hd : D.IsProper) (b : Bool),
      D.crossings.ncard ≤ 2 * k →
      Disjoint (D.partImage colour false) (D.partImage colour true) →
      Nat.card (Seg σ D b) ≤ 8 * k → Cheap σ D hd b → σ ∈ range decode

lemma cheap_side (H1 : GridBound n) (H2 : MinorBound)
    (D : Draw π) (hd : D.IsProper)
    (h : Disjoint (D.partImage colour false) (D.partImage colour true)) :
    ∃ b, Cheap π D hd b := by
  obtain ⟨δ,hδ,hsep⟩ := mesh π D hd
  have hc : IsCompact (whole π D) :=
    (side_compact π D false).union (side_compact π D true)
  obtain ⟨G,hG,hcost,⟨C⟩⟩ := H1 π _ hc δ hδ
  have hf (b : Bool) : Finite (Seg π D b) := (starts_finite π D hd b).to_subtype
  have hex (b : Bool) : Nonempty (Seg π D b) := by
    let e := edgeOf π (rail b false 0)
    have he : colour e.val.1 = b := by
      rw [route_colour]
      change (start (route π (edgeOf π (rail b false 0)))).1 = b
      rw [route_edgeOf]
      rfl
    exact ⟨⟨(e,0),he,cuts_zero π D e,zero_lt_one⟩⟩
  have model := branches_of_realized π D hd h G (realize π D hd C hsep)
  obtain ⟨r,s,hr,hs,hadd⟩ := H2 G hG _ _ _ hf hex model
  by_cases hsmall : 2 * cost r ≤ (n : ℤ)
  · exact ⟨false,r,hr,hsmall⟩
  · exact ⟨true,s,hs,by linarith⟩

lemma counterexample (hn : n = 2 ^ 512) (H1 : GridBound n) (H2 : MinorBound)
    (H3 : EncodingBound n) :
    ∃ (σ : Perm n) (D : Draw σ), Optimal σ D ∧
      ¬ Disjoint (D.partImage colour false) (D.partImage colour true) := by
  obtain ⟨decode,he⟩ := H3
  have hns : ¬ Function.Surjective decode := by
    intro h
    exact (code_gap n hn).not_ge (Fintype.card_le_of_surjective decode h)
  unfold Function.Surjective at hns
  obtain ⟨σ,hσ⟩ := not_forall.mp hns
  obtain ⟨D,hopt,hcross⟩ := minimum σ
  refine ⟨σ,D,hopt,fun h => ?_⟩
  obtain ⟨b,hb⟩ := cheap_side σ H1 H2 D hopt.1 h
  have hn' : 2 ≤ n := by
    rw [hn]
    exact le_self_pow₀ (by decide) (by decide)
  exact hσ (he σ D hopt.1 b hcross h (seg_bound σ D hopt.1 b hcross hn') hb)

def N : ℕ := 2 ^ 512

end Bands

end

open Bands

theorem OMA.disproof_of_bounds (H1 : GridBound N) (H2 : MinorBound)
    (H3 : EncodingBound N) :
    ¬ (type_of% @OMA.S_opg_drawing_disconnected_graphs_on_surfaces.main) := by
  intro universal
  obtain ⟨σ,D,ho,hn⟩ := counterexample (n := N) rfl H1 H2 H3
  have hN : 0 < N := pow_pos (by decide : (0 : ℕ) < 2) _
  exact hn (universal (surface σ hN) (4 * N + 8) (graph σ) colour
    (compatible σ) D ho.1 ho.2)

section Part1
namespace Bands
namespace MinorProof

noncomputable section
open Classical Equiv Set

/- Keep the original darts, even at isolated vertices. A missing edge acts
as the identity on its two darts. Components are the join of two partitions. -/

variable {D : Type} [Finite D]

private abbrev orb (p : Equiv.Perm D) := Equiv.Perm.SameCycle.setoid p

private def count (R : Setoid D) : ℤ := Nat.card (Quotient R)

omit [Finite D] in
private lemma step (p : Equiv.Perm D) (x : D) : (orb p) x (p x) :=
  (Equiv.Perm.SameCycle.refl p x).apply_right

private lemma generated {p : Equiv.Perm D} {R : Setoid D}
    (h : ∀ x, R x (p x)) : orb p ≤ R := by
  intro x y hxy
  obtain ⟨n,rfl⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq (f := p) hxy
  clear hxy
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact R.trans' ih (h _)

private lemma fewer {R S : Setoid D} (h : R ≤ S) : count S ≤ count R := by
  have hs : Function.Surjective (Setoid.map_of_le h) := by
    intro z
    induction z using Quotient.inductionOn with
    | _ x => exact ⟨Quotient.mk R x, rfl⟩
  unfold count
  exact_mod_cast Nat.card_le_card_of_surjective _ hs

section Surgery

variable [DecidableEq D]

private abbrev link (x y : D) := orb (swap x y)

omit [Finite D] in
private lemma linked (x y : D) : link x y x y := by
  simpa only [swap_apply_left] using step (swap x y) x

private lemma link_le {x y : D} {R : Setoid D} (h : R x y) : link x y ≤ R := by
  apply generated
  intro z
  by_cases hx : z = x
  · subst z
    rwa [swap_apply_left]
  by_cases hy : z = y
  · subst z
    rw [swap_apply_right]
    exact R.symm' h
  rw [swap_apply_of_ne_of_ne hx hy]

private lemma merge_count (R : Setoid D) {x y : D} (h : ¬ R x y) :
    count (R ⊔ link x y) + 1 = count R := by
  let q := Quotient.mk R
  have hy : q y ≠ q x := fun e => h (Quotient.exact e.symm)
  let pack : Quotient R → {a // a ≠ q x} := fun a =>
    if ha : a = q x then ⟨q y,hy⟩ else ⟨a,ha⟩
  let f := fun z => pack (q z)
  have sur : Function.Surjective f := by
    rintro ⟨a,ha⟩
    obtain ⟨z,rfl⟩ := Quotient.exists_rep a
    refine ⟨z,?_⟩
    dsimp only [f, pack]
    rw [dif_neg (show q z ≠ q x from ha)]
  let T := R ⊔ link x y
  have hr : R ≤ T := le_sup_left
  have ht : T x y := (show link x y ≤ T from le_sup_right) (linked x y)
  have aux (z : D) : T z (f z).val.out := by
    have ho (w : D) : T w (q w).out :=
      hr (Quotient.exact (Quotient.out_eq (q w)).symm)
    dsimp only [f, pack]
    by_cases hz : q z = q x
    · rw [dif_pos hz]
      exact T.trans' (hr (Quotient.exact hz)) (T.trans' ht (ho y))
    · rw [dif_neg hz]
      exact ho z
  have eq : R ⊔ link x y = Setoid.ker f := by
    apply le_antisymm
    · refine sup_le ?_ (link_le ?_)
      · intro a b hab
        have e : q a = q b := Quotient.sound hab
        exact congrArg pack e
      · change f x = f y
        simp [f, pack, hy]
    · intro a b hab
      change f a = f b at hab
      have ha := aux a
      rw [hab] at ha
      exact T.trans' ha (T.symm' (aux b))
  unfold count
  rw [eq, Nat.card_congr (Setoid.quotientKerEquivOfSurjective f sur)]
  let := Fintype.ofFinite {a // a ≠ q x}
  rw [← Nat.card_congr (Equiv.optionSubtypeNe (q x)), Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_option, Nat.cast_add, Nat.cast_one]

omit [DecidableEq D] in
private lemma mul_le (p q : Equiv.Perm D) : orb (p * q) ≤ orb p ⊔ orb q := by
  let R := orb p ⊔ orb q
  have hp : orb p ≤ R := le_sup_left
  have hq : orb q ≤ R := le_sup_right
  exact generated fun x => R.trans' (hq (step q x)) (hp (step p (q x)))

/- From x the switched cycle follows the old cycle of y until it reaches y. -/
private lemma merge (p : Equiv.Perm D) {x y : D} (h : ¬ (orb p) x y) :
    orb (p * swap x y) = orb p ⊔ link x y := by
  let R := orb (p * swap x y)
  have reach (n : ℕ) : R x y ∨ R x ((p ^ n) (p y)) := by
    induction n with
    | zero =>
      right
      simpa only [pow_zero, Equiv.Perm.one_apply, Equiv.Perm.mul_apply, swap_apply_left] using
        step (p * swap x y) x
    | succ n ih =>
      rcases ih with done | ih
      · exact Or.inl done
      let z := (p ^ n) (p y)
      by_cases hz : z = y
      · left
        rw [← hz]
        exact ih
      have hx : z ≠ x := by
        intro hx
        have hy : p.SameCycle y z := (Equiv.Perm.SameCycle.refl p y).apply_right.pow_right
        rw [hx] at hy
        exact h hy.symm
      have hs := step (p * swap x y) z
      rw [Equiv.Perm.mul_apply, swap_apply_of_ne_of_ne hx hz] at hs
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact Or.inr (R.trans' ih hs)
  obtain ⟨n,hn⟩ := ((Equiv.Perm.SameCycle.refl p y).apply_left).exists_nat_pow_eq
  have hr := reach n
  rw [hn, or_self] at hr
  have hl : link x y ≤ R := link_le hr
  refine le_antisymm (mul_le _ _) (sup_le ?_ hl)
  simpa only [mul_swap_mul_self] using
    (mul_le (p * swap x y) (swap x y)).trans (sup_le le_rfl hl)

private lemma swap_bound (p : Equiv.Perm D) (x y : D) :
    count (orb (p * swap x y)) ≤ count (orb p) + 1 := by
  let q := p * swap x y
  have he : orb p ≤ orb q ⊔ link x y := by
    simpa only [q, mul_swap_mul_self] using mul_le q (swap x y)
  by_cases h : (orb q) x y
  · have hl : orb p ≤ orb q := he.trans (sup_le le_rfl (link_le h))
    exact (fewer hl).trans (le_add_of_nonneg_right zero_le_one)
  · change count (orb q) ≤ _
    linarith only [fewer he, merge_count (orb q) h]

private def genus (p t : Equiv.Perm D) (n : ℕ) : ℤ :=
  2 * count (orb p ⊔ orb t) + n - count (orb p) - count (orb (p * t))

omit [Finite D] [DecidableEq D] in
private lemma fixed_sep {p : Equiv.Perm D} {x y : D} (hx : p x = x) (hy : y ≠ x) :
    ¬ (orb p) x y :=
  fun h => hy (Equiv.Perm.SameCycle.eq_of_left (f := p) h hx).symm

private lemma deletion (p t : Equiv.Perm D) (n : ℕ) {x y : D}
    (hx : t x = x) (hy : y ≠ x) :
    genus p t n ≤ genus p (t * swap x y) (n + 1) := by
  let R := orb p ⊔ orb t
  unfold genus
  rw [merge t (fixed_sep hx hy), ← sup_assoc, ← mul_assoc, Nat.cast_add, Nat.cast_one]
  by_cases h : R x y
  · rw [sup_eq_left.mpr (show link x y ≤ orb p ⊔ orb t from link_le h)]
    linarith only [swap_bound (p * t) x y]
  · have hf : ¬ (orb (p * t)) x y := fun e => h (mul_le p t e)
    rw [merge _ hf]
    linarith only [merge_count (orb p ⊔ orb t) h, merge_count (orb (p * t)) hf]

private lemma contraction (p t : Equiv.Perm D) (n : ℕ) {x y : D}
    (hx : t x = x) (hy : t y = y) (hne : y ≠ x) (h : ¬ (orb p) x y) :
    genus (p * swap x y) t n = genus p (t * swap x y) (n + 1) := by
  have comm : t * swap x y = swap x y * t := by
    rw [mul_swap_eq_swap_mul, hx, hy]
  unfold genus
  rw [merge p h, merge t (fixed_sep hx hne), sup_right_comm, sup_assoc,
    mul_assoc, ← comm, Nat.cast_add, Nat.cast_one]
  linarith only [merge_count (orb p) h]

/- Split off a dart on which reversal is trivial. It becomes an isolated
vertex with one empty boundary, contributing zero to the genus. -/
private lemma split_cycle (p : Equiv.Perm D) (x y : D) (h : p x = y) (hne : y ≠ x) :
    orb p = orb (swap x y * p) ⊔ link x y := by
  let q := swap x y * p
  have hq : q x = x := by
    change swap x y (p x) = x
    rw [h, swap_apply_right]
  have inv (a : Equiv.Perm D) : orb a⁻¹ = orb a :=
    Setoid.ext fun _ _ => Equiv.Perm.sameCycle_inv
  have hs : ¬ (orb q⁻¹) x y := by rw [inv]; exact fixed_sep hq hne
  have e := merge q⁻¹ hs
  rw [inv q, show q⁻¹ * swap x y = p⁻¹ by
    simp only [q, mul_inv_rev, swap_inv, mul_swap_mul_self], inv p] at e
  exact e

private lemma isolate (p t : Equiv.Perm D) (n : ℕ) (x : D) (ht : t x = x) (hp : p x ≠ x) :
    ∃ q : Equiv.Perm D, genus q t n = genus p t n ∧ q x = x ∧
      (∀ z, p z = z → q z = z) ∧
      ∀ a b, a ≠ x → b ≠ x → (orb q a b ↔ orb p a b) := by
  let y := p x
  let q := swap x y * p
  have hx : q x = x := swap_apply_right x (p x)
  have he : orb p = orb q ⊔ link x y := split_cycle p x y rfl hp
  have hf : orb (p * t) = orb (q * t) ⊔ link x y := by
    dsimp only [q]
    rw [mul_assoc]
    exact split_cycle _ _ _ (by rw [Equiv.Perm.mul_apply, ht]) hp
  have sep (r : Equiv.Perm D) (hr : r x = x) : orb r ≤ Setoid.ker (fun z => z = x) := by
    apply generated
    intro z
    change (z = x) = (r z = x)
    apply propext
    exact ⟨fun e => by rw [e,hr], fun e => r.injective (e.trans hr.symm)⟩
  refine ⟨q, ?_, hx, ?_, ?_⟩
  · have hc : ¬ (orb q ⊔ orb t : Setoid D) x y := by
      intro e
      have hh : (x = x) = (y = x) := (sup_le (sep q hx) (sep t ht)) e
      exact hp (hh.mp rfl)
    have htq : (q * t) x = x := by rw [Equiv.Perm.mul_apply, ht, hx]
    unfold genus
    rw [hf, he, sup_right_comm]
    linarith only [merge_count _ hc, merge_count _ (fixed_sep hx hp),
      merge_count _ (fixed_sep htq hp)]
  · intro z hz
    have hzx : z ≠ x := by rintro rfl; exact hp hz
    have hzy : z ≠ y := fun e => hzx (p.injective (hz.trans e))
    exact (show swap x y (p z) = z by rw [hz, swap_apply_of_ne_of_ne hzx hzy])
  · intro a b ha hb
    rw [he]
    refine ⟨fun e => (show orb q ≤ orb q ⊔ link x y from le_sup_left) e, ?_⟩
    let f := fun z => Quotient.mk (orb q) (if z = x then y else z)
    have hl : orb q ⊔ link x y ≤ Setoid.ker f := by
      refine sup_le ?_ (link_le ?_)
      · intro u v huv
        have e : (u = x) = (v = x) := sep q hx huv
        change f u = f v
        by_cases hu : u = x
        · simp only [f, if_pos hu, if_pos (e.mp hu)]
        · simpa only [f, if_neg hu, if_neg (mt e.mpr hu)] using
            (show Quotient.mk (orb q) u = Quotient.mk (orb q) v from Quotient.sound huv)
      · change f x = f y
        simp [f, show y ≠ x from hp]
    intro e
    have eq : f a = f b := hl e
    simp only [f, if_neg ha, if_neg hb] at eq
    exact Quotient.exact eq

private lemma clean (p t : Equiv.Perm D) (n : ℕ) :
    ∃ q : Equiv.Perm D, genus q t n = genus p t n ∧ (∀ x, t x = x → q x = x) ∧
      ∀ a b, t a ≠ a → t b ≠ b → (orb q a b ↔ orb p a b) := by
  let fixed := fun r : Equiv.Perm D => {x | r x = x}
  let s := {r : Equiv.Perm D | genus r t n = genus p t n ∧
    ∀ a b, t a ≠ a → t b ≠ b → (orb r a b ↔ orb p a b)}
  obtain ⟨r,⟨he,hr⟩,hm⟩ := Set.Finite.exists_maximalFor' fixed s (Set.toFinite _)
    ⟨p,rfl,fun _ _ _ _ => Iff.rfl⟩
  refine ⟨r,he,?_,hr⟩
  intro x hx
  by_contra hn
  obtain ⟨q,hq,hxq,hs,ho⟩ := isolate r t n x hx hn
  have mem : q ∈ s := by
    refine ⟨hq.trans he, fun a b ha hb => (ho a b ?_ ?_).trans (hr a b ha hb)⟩
    · rintro rfl
      exact ha hx
    · rintro rfl
      exact hb hx
  exact hn (hm mem (show fixed r ≤ fixed q from fun z => hs z) hxq)

end Surgery

section Reduction

variable {E : Type} [Finite E] [DecidableEq E]

private def turn (S : Finset E) : Equiv.Perm (E × Bool) where
  toFun d := if d.1 ∈ S then reverse E d else d
  invFun d := if d.1 ∈ S then reverse E d else d
  left_inv := by rintro ⟨e,b⟩; by_cases h : e ∈ S <;> simp [reverse, h]
  right_inv := by rintro ⟨e,b⟩; by_cases h : e ∈ S <;> simp [reverse, h]

omit [Finite E] in
private lemma turn_mem {S : Finset E} {d : E × Bool} (h : d.1 ∈ S) :
    turn S d = reverse E d := if_pos h

omit [Finite E] in
private lemma turn_out {S : Finset E} {d : E × Bool} (h : d.1 ∉ S) :
    turn S d = d := if_neg h

omit [Finite E] in
private lemma turn_insert (S : Finset E) (e : E) (h : e ∉ S) :
    turn (insert e S) = turn S * swap (e,false) (e,true) := by
  ext1 d
  obtain ⟨f,b⟩ := d
  by_cases he : f = e
  · subst f
    cases b <;> rw [Equiv.Perm.mul_apply] <;> simp [turn, reverse, h]
  · rw [Equiv.Perm.mul_apply, swap_apply_of_ne_of_ne (by simp [he]) (by simp [he])]
    simp [turn, he]

private def score (p : Equiv.Perm (E × Bool)) (S : Finset E) := genus p (turn S) S.card

private lemma remove_one {L : Type} (l : E × Bool → L) (p : Equiv.Perm (E × Bool))
    (hp : orb p ≤ Setoid.ker l) (S : Finset E) (e : E) (h : e ∉ S) :
    ∃ q, score q S ≤ score p (insert e S) ∧ orb p ≤ orb q ∧ orb q ≤ Setoid.ker l ∧
      (l (e,false) = l (e,true) → orb q (e,false) (e,true)) := by
  have hx : turn S (e,false) = (e,false) := turn_out h
  have hy : turn S (e,true) = (e,true) := turn_out h
  have hn : (e,true) ≠ (e,false) := by simp
  unfold score
  rw [turn_insert S e h, Finset.card_insert_of_notMem h]
  by_cases hc : l (e,false) = l (e,true) → orb p (e,false) (e,true)
  · exact ⟨p,deletion p _ _ hx hn,le_rfl,hp,hc⟩
  push Not at hc
  refine ⟨p * swap (e,false) (e,true), (contraction p _ _ hx hy hn hc.2).le, ?_⟩
  rw [merge p hc.2]
  exact ⟨le_sup_left, sup_le hp (link_le hc.1), fun _ =>
    (show link (e,false) (e,true) ≤ orb p ⊔ link (e,false) (e,true) from le_sup_right)
      (linked _ _)⟩

/- Minimize the set of live edges. Equal labels allow contraction, and an
edge whose ends already belong to the same cycle can just be deleted. -/
private lemma reduce_to [Fintype E] {L : Type} (l : E × Bool → L)
    (p : Equiv.Perm (E × Bool)) (hp : orb p ≤ Setoid.ker l)
    (K : Finset E) (hk : ∀ e ∈ K, l (e,false) ≠ l (e,true)) :
    ∃ q, score q K ≤ score p Finset.univ ∧ orb p ≤ orb q ∧ orb q ≤ Setoid.ker l ∧
      ∀ d, l d = l (reverse E d) → orb q d (reverse E d) := by
  let good : Set (Finset E) := {S | K ⊆ S ∧ ∃ q,
    score q S ≤ score p Finset.univ ∧ orb p ≤ orb q ∧ orb q ≤ Setoid.ker l ∧
    ∀ e ∉ S, l (e,false) = l (e,true) → orb q (e,false) (e,true)}
  have init : Finset.univ ∈ good :=
    ⟨Finset.subset_univ _,p,le_rfl,le_rfl,hp,fun e he => (he (Finset.mem_univ e)).elim⟩
  obtain ⟨S,⟨hs,q,hq,he,hl,ho⟩,hm⟩ :=
    (Set.toFinite good).exists_minimal ⟨_,init⟩
  have eq : S = K := by
    apply Finset.Subset.antisymm _ hs
    intro e es
    by_contra ek
    obtain ⟨r,hr,he',hl',ho'⟩ := remove_one l q hl (S.erase e) e (Finset.notMem_erase _ _)
    rw [Finset.insert_erase es] at hr
    have mem : S.erase e ∈ good := by
      refine ⟨?_,r,hr.trans hq,he.trans he',hl',?_⟩
      · exact fun f hf => Finset.mem_erase.mpr ⟨fun h => ek (h ▸ hf),hs hf⟩
      · intro f hf hf'
        by_cases hfe : f = e
        · subst f
          exact ho' hf'
        exact he' (ho f (fun h => hf (Finset.mem_erase.mpr ⟨hfe,h⟩)) hf')
    exact Finset.notMem_erase e S (hm mem (Finset.erase_subset _ _) es)
  subst S
  have aux (e : E) (h : l (e,false) = l (e,true)) : orb q (e,false) (e,true) :=
    ho e (fun k => hk e k h) h
  refine ⟨q,hq,he,hl,?_⟩
  rintro ⟨e,b⟩ h
  cases b
  · exact aux e h
  · exact (orb q).symm' (aux e h.symm)

end Reduction

variable {G : Net} {A : Bool → Type} {V : Type} {src : ∀ b, A b × Bool → V}

private lemma reverse_twice {E : Type} (d : E × Bool) :
    reverse E (reverse E d) = d := by simp [reverse]

private lemma lift_joined (W : Set (Fin G.v)) (hw : G.Joined W)
    (R : Setoid (Fin G.m × Bool)) (hr : orb G.rot ≤ R)
    (hs : ∀ d, G.src d ∈ W → G.src (reverse _ d) ∈ W → R d (reverse _ d))
    {a b} (ha : G.src a ∈ W) (hb : G.src b ∈ W) : R a b := by
  let P := fun x => ∀ d, G.src d = x → R a d
  have hv {d e} (h : G.src d = G.src e) : R d e := hr ((G.rotation d e).mpr h)
  have hstep : ∀ x ∈ W, ∀ y ∈ W, G.Touches x y → P x → P y := by
    rintro _ hx _ hy ⟨d,rfl,rfl⟩ hd e he
    exact R.trans' (R.trans' (hd d rfl) (hs d hx hy)) (hv he.symm)
  exact hw P hstep _ ha _ hb (fun _ he => hv he.symm) b rfl

private lemma initial (G : Net) (hj : G.Joined univ) :
    score G.rot Finset.univ ≤ cost G.rot := by
  let R := orb G.rot ⊔ orb (reverse (Fin G.m))
  have hr : orb G.rot ≤ R := le_sup_left
  have ht : orb (reverse (Fin G.m)) ≤ R := le_sup_right
  have all (a b) : R a b := lift_joined univ hj R hr (fun d _ _ => ht (step _ d))
    (mem_univ _) (mem_univ _)
  have : Subsingleton (Quotient R) :=
    ⟨fun a b => Quotient.inductionOn₂ a b fun x y => Quotient.sound (all x y)⟩
  have hc : count R ≤ 1 := by
    unfold count
    have h := Nat.card_le_card_of_injective (fun _ : Quotient R => ())
      (fun _ _ _ => Subsingleton.elim _ _)
    rw [show Nat.card Unit = 1 from Nat.card_unique] at h
    exact_mod_cast h
  have hu : turn (Finset.univ : Finset (Fin G.m)) = reverse _ :=
    Equiv.ext fun _ => turn_mem (Finset.mem_univ _)
  unfold score genus
  rw [hu, Finset.card_univ, ← Nat.card_eq_fintype_card]
  change 2 * count R + (Nat.card (Fin G.m) : ℤ) - count (orb G.rot) -
    count (orb (G.rot * reverse (Fin G.m))) ≤
    2 + (Nat.card (Fin G.m) : ℤ) - count (orb G.rot) -
    count (orb (G.rot * reverse (Fin G.m)))
  linarith only [hc]

/- Enlarge disjoint connected node regions one vertex at a time. At a
maximal model each bridge crosses directly between its two node regions. -/

private def used (B : Branches G A V src) : Set (Fin G.v) :=
  {x | ∃ v, x ∈ B.node v}

private lemma grow (B : Branches G A V src) (b : Bool) (e : A b)
    {x y} (hx : x ∈ B.node (src b (e,false))) (hy : y ∈ B.bridge b e)
    (ht : G.Touches x y) (hn : y ∉ used B) :
    ∃ C : Branches G A V src, used B ⊆ used C ∧ y ∈ used C := by
  let u := src b (e,false)
  let N := fun v => {z | z ∈ B.node v ∨ z = y ∧ v = u}
  have back : G.Touches y x := by
    obtain ⟨d,hd,hd'⟩ := ht
    exact ⟨reverse _ d,hd',by rwa [reverse_twice]⟩
  have join (v) : G.Joined (N v) := by
    intro P stepN
    have old : ∀ a ∈ B.node v, ∀ c ∈ B.node v, P a → P c :=
      B.node_joined v P (fun a ha c hc => stepN a (.inl ha) c (.inl hc))
    rintro a (ha | ⟨rfl,hv⟩) c (hc | ⟨rfl,hv'⟩) h
    · exact old a ha c hc h
    · subst v
      exact stepN x (.inl hx) _ (.inr ⟨rfl,rfl⟩) ht (old _ ha _ hx h)
    · subst v
      exact old _ hx _ hc (stepN _ (.inr ⟨rfl,rfl⟩) _ (.inl hx) back h)
    · exact h
  have dis (v w) : (N v ∩ N w).Nonempty → v = w := by
    rintro ⟨z,hz,hw⟩
    rcases hz with hz | ⟨he,hv⟩ <;> rcases hw with hw | ⟨he',hw⟩
    · exact B.nodes _ _ ⟨z,hz,hw⟩
    · exact (hn ⟨v,he' ▸ hz⟩).elim
    · exact (hn ⟨w,he ▸ hw⟩).elim
    · exact hv.trans hw.symm
  have inc (c) (f : A c) (v) :
      (B.bridge c f ∩ N v).Nonempty ↔ ∃ t, src c (f,t) = v := by
    constructor
    · rintro ⟨z,hz,hv⟩
      rcases hv with hv | ⟨rfl,rfl⟩
      · exact (B.incidence _ _ _).mp ⟨_,hz,hv⟩
      · have bc := B.bridges b c e f ⟨_,hy,hz⟩
        subst c
        have ef := B.distinct b e f ⟨_,hy,hz⟩
        subst f
        exact ⟨false,rfl⟩
    · intro h
      obtain ⟨z,hz,hv⟩ := (B.incidence c f v).mpr h
      exact ⟨z,hz,.inl hv⟩
  let C : Branches G A V src :=
    ⟨N,B.bridge,join,B.bridge_joined,dis,B.bridges,B.distinct,inc,B.separate,B.loopless⟩
  refine ⟨C,?_,u,.inr ⟨rfl,rfl⟩⟩
  rintro z ⟨v,hv⟩
  exact ⟨v,.inl hv⟩

private lemma crossing (B : Branches G A V src)
    (hm : ∀ C : Branches G A V src, used B ⊆ used C → used C ⊆ used B)
    (b : Bool) (e : A b) :
    ∃ d, G.src d ∈ B.bridge b e ∩ B.node (src b (e,false)) ∧
      G.src (reverse _ d) ∈ B.bridge b e ∩ B.node (src b (e,true)) := by
  obtain ⟨a,ha,ha'⟩ := (B.incidence b e _).mpr ⟨false,rfl⟩
  obtain ⟨c,hc,hc'⟩ := (B.incidence b e _).mpr ⟨true,rfl⟩
  by_contra no
  apply B.loopless b e
  refine B.nodes _ _ ⟨c,B.bridge_joined b e (fun z => z ∈ B.node (src b (e,false)))
    ?_ a ha c hc ha',hc'⟩
  intro x hx y hy hxy xn
  have hu : y ∈ used B := by
    by_contra hn
    obtain ⟨C,hC,hyC⟩ := grow B b e xn hy hxy hn
    exact hn (hm C hC hyC)
  obtain ⟨v,hv⟩ := hu
  obtain ⟨t,rfl⟩ := (B.incidence b e v).mp ⟨y,hy,hv⟩
  cases t
  · exact hv
  · obtain ⟨d,rfl,rfl⟩ := hxy
    exact (no ⟨d,⟨hx,xn⟩,hy,hv⟩).elim

private def label (B : Branches G A V src) (d : Fin G.m × Bool) : Set V :=
  {v | G.src d ∈ B.node v}

private lemma same_label (B : Branches G A V src) {a c : Fin G.m × Bool} {v w : V}
    (ha : G.src a ∈ B.node v) (hc : G.src c ∈ B.node w) :
    label B a = label B c ↔ v = w := by
  have one {d : Fin G.m × Bool} {u : V} (h : G.src d ∈ B.node u) :
      label B d = {u} := by
    ext z
    change G.src d ∈ B.node z ↔ z = u
    exact ⟨fun hz => B.nodes z u ⟨G.src d,hz,h⟩, fun hz => hz.symm ▸ h⟩
  rw [one ha,one hc,Set.singleton_eq_singleton_iff]

private lemma collapse (B : Branches G A V src) (hj : G.Joined univ)
    (K : Finset (Fin G.m)) (hk : ∀ e ∈ K, label B (e,false) ≠ label B (e,true)) :
    ∃ p, score p K ≤ cost G.rot ∧ (∀ d : Fin G.m × Bool, d.1 ∉ K → p d = d) ∧
      ∀ a c : Fin G.m × Bool, a.1 ∈ K → c.1 ∈ K → ∀ v w, G.src a ∈ B.node v → G.src c ∈ B.node w →
        (orb p a c ↔ v = w) := by
  have hl : orb G.rot ≤ Setoid.ker (label B) := by
    intro a c h
    change label B a = label B c
    unfold label
    rw [(G.rotation a c).mp h]
  obtain ⟨q,hq,hr,hs,ht⟩ := reduce_to (label B) G.rot hl K hk
  obtain ⟨p,hp,hfix,hrel⟩ := clean q (turn K) K.card
  have moved (d : Fin G.m × Bool) (hd : d.1 ∈ K) : turn K d ≠ d := by
    rw [turn_mem hd]
    obtain ⟨e,b⟩ := d
    cases b <;> simp [reverse]
  refine ⟨p,hp.le.trans (hq.trans (initial G hj)),fun d hd => hfix d (turn_out hd),?_⟩
  intro a c ha hc v w hv hw
  rw [hrel a c (moved a ha) (moved c hc)]
  refine ⟨fun h => (same_label B hv hw).mp (hs h),?_⟩
  intro e
  subst w
  exact lift_joined _ (B.node_joined v) (orb q) hr
    (fun d hd hd' => ht d ((same_label B hd hd').mpr rfl)) hv hw

/- Restrict a permutation to a closed family of darts. -/
private lemma restrict_perm {X : Type} [Finite X] (p : Equiv.Perm D)
    (j : X → D) (hi : Function.Injective j) (hc : ∀ x, ∃ y, j y = p (j x)) :
    ∃ r : Equiv.Perm X, (∀ x, j (r x) = p (j x)) ∧
      ∀ x y, r.SameCycle x y ↔ p.SameCycle (j x) (j y) := by
  choose f hf using hc
  have inj : Function.Injective f := by
    intro x y h
    apply hi
    apply p.injective
    rw [← hf, ← hf, h]
  let r := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  have comm (x) : j (r x) = p (j x) := hf x
  have powers (x) (n : ℕ) : j ((r ^ n) x) = (p ^ n) (j x) := by
    induction n with
    | zero => rw [pow_zero, pow_zero, Equiv.Perm.one_apply, Equiv.Perm.one_apply]
    | succ n ih => rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, comm, ih]
  refine ⟨r,comm,fun x y => ⟨?_,?_⟩⟩
  · intro h
    obtain ⟨n,hn⟩ := h.exists_nat_pow_eq
    rw [← hn, powers]
    exact (Equiv.Perm.SameCycle.refl p _).pow_right
  · intro h
    obtain ⟨n,hn⟩ := h.exists_nat_pow_eq
    have he := hi ((powers x n).trans hn)
    rw [← he]
    exact (Equiv.Perm.SameCycle.refl r _).pow_right

section Counting

variable {X : Bool → Type} [∀ b, Finite (X b)] (j : ∀ b, X b → D)

private abbrev outside : Type := {z : D // ¬ ∃ b x, j b x = z}

private lemma cycle_upper (p : Equiv.Perm D) (r : ∀ b, Equiv.Perm (X b))
    (h : ∀ b x, j b (r b x) = p (j b x)) :
    count (orb p) ≤ count (orb (r false)) + count (orb (r true)) + Nat.card (outside j) := by
  let Q := Quotient.mk (orb p)
  have well (b) : orb (r b) ≤ Setoid.ker (fun x => Q (j b x)) := by
    apply generated
    intro x
    change Q (j b x) = Q (j b (r b x))
    rw [h]
    exact Quotient.sound (step _ _)
  let f (b) : Quotient (orb (r b)) → Quotient (orb p) :=
    Quotient.lift (fun x => Q (j b x)) (fun _ _ e => well b e)
  let F : (Quotient (orb (r false)) ⊕ Quotient (orb (r true))) ⊕ outside j →
      Quotient (orb p) := Sum.elim (Sum.elim (f false) (f true)) (fun z => Q z.val)
  have sur : Function.Surjective F := by
    intro q
    obtain ⟨z,rfl⟩ := Quotient.exists_rep q
    by_cases hz : ∃ b x, j b x = z
    · obtain ⟨b,x,rfl⟩ := hz
      cases b
      · exact ⟨.inl (.inl (Quotient.mk _ x)),rfl⟩
      · exact ⟨.inl (.inr (Quotient.mk _ x)),rfl⟩
    · exact ⟨.inr ⟨z,hz⟩,rfl⟩
  have bound := Nat.card_le_card_of_surjective F sur
  rw [Nat.card_sum, Nat.card_sum] at bound
  unfold count
  exact_mod_cast bound

omit [∀ b, Finite (X b)] in
private lemma component_lower (p t : Equiv.Perm D) (ne : ∀ b, Nonempty (X b))
    (sep : ∀ b c x y, j b x = j c y → b = c)
    (closed : ∀ b x, (∃ y, j b y = p (j b x)) ∧ (∃ y, j b y = t (j b x)))
    (fixed : ∀ z : outside j, p z.val = z.val ∧ t z.val = z.val) :
    2 + (Nat.card (outside j) : ℤ) ≤ count (orb p ⊔ orb t) := by
  let paint : D → Bool ⊕ outside j := fun z =>
    if h : ∃ b x, j b x = z then .inl h.choose else .inr ⟨z,h⟩
  have col (b x) : paint (j b x) = .inl b := by
    have he : ∃ c y, j c y = j b x := ⟨b,x,rfl⟩
    dsimp only [paint]
    rw [dif_pos he]
    obtain ⟨y,hy⟩ := he.choose_spec
    rw [sep _ _ _ _ hy]
  have reach : Function.Surjective paint := by
    rintro (b | z)
    · exact ⟨_,col b (ne b).some⟩
    · exact ⟨z.val,dif_neg z.property⟩
  have stable (z : D) : paint z = paint (p z) ∧ paint z = paint (t z) := by
    by_cases hz : ∃ b x, j b x = z
    · obtain ⟨b,x,rfl⟩ := hz
      obtain ⟨⟨a,ha⟩,⟨c,hc⟩⟩ := closed b x
      rw [← ha, ← hc, col, col, col]
      exact ⟨rfl,rfl⟩
    · obtain ⟨hp,ht⟩ := fixed ⟨z,hz⟩
      change p z = z at hp
      change t z = z at ht
      rw [hp, ht]
      exact ⟨rfl,rfl⟩
  have hl : orb p ⊔ orb t ≤ Setoid.ker paint :=
    sup_le (generated fun z => (stable z).1) (generated fun z => (stable z).2)
  have h := fewer hl
  unfold count at h ⊢
  rw [Nat.card_congr (Setoid.quotientKerEquivOfSurjective paint reach), Nat.card_sum,
    show Nat.card Bool = 2 by rw [Nat.card_eq_fintype_card,Fintype.card_bool]] at h
  simpa only [Nat.cast_add, Nat.cast_ofNat] using h

end Counting

section Readout

variable [∀ b, Finite (A b)]

private lemma readout (ne : ∀ b, Nonempty (A b)) (p : Equiv.Perm (Fin G.m × Bool))
    (K : Finset (Fin G.m)) (j : ∀ b, A b × Bool → Fin G.m × Bool)
    (inj : ∀ b, Function.Injective (j b))
    (rev : ∀ b x, j b (reverse _ x) = reverse _ (j b x))
    (live : ∀ d : Fin G.m × Bool, (∃ b x, j b x = d) ↔ d.1 ∈ K)
    (card : K.card = Nat.card (A false) + Nat.card (A true))
    (fix : ∀ d : Fin G.m × Bool, d.1 ∉ K → p d = d)
    (rot : ∀ b c x y, p.SameCycle (j b x) (j c y) ↔ src b x = src c y)
    (sep : ∀ b c x y, src b x = src c y → b = c) :
    ∃ r : ∀ b, Equiv.Perm (A b × Bool), (∀ b, Rotation (src b) (r b)) ∧
      cost (r false) + cost (r true) ≤ score p K := by
  have mem (b x) := (live (j b x)).mp ⟨b,x,rfl⟩
  have close (b x) : ∃ y, j b y = p (j b x) := by
    have hm : (p (j b x)).1 ∈ K := by
      by_contra hn
      have he := p.injective (fix _ hn)
      exact hn (he.symm ▸ mem b x)
    obtain ⟨c,y,hy⟩ := (live _).mpr hm
    have hbc : b = c := sep b c x y ((rot b c x y).mp (by rw [hy]; exact step _ _))
    subst c
    exact ⟨y,hy⟩
  choose r hr hcy using fun b => restrict_perm p (j b) (inj b) (close b)
  refine ⟨r,fun b x y => (hcy b x y).trans (rot b b x y),?_⟩
  have ht (b x) : j b (reverse _ x) = turn K (j b x) :=
    (rev b x).trans (turn_mem (mem b x)).symm
  have hv := cycle_upper j p r hr
  have hf := cycle_upper j (p * turn K) (fun b => r b * reverse _) (by
    intro b x
    rw [Equiv.Perm.mul_apply,hr,ht,Equiv.Perm.mul_apply])
  have hc := component_lower j p (turn K) (fun b => ⟨(ne b).some,false⟩)
    (fun b c x y e => sep _ _ _ _ ((rot b c x y).mp (e.sameCycle p)))
    (fun b x => ⟨close b x,_,ht b x⟩) (by
      intro z
      have hz := mt (live z.val).mpr z.property
      exact ⟨fix _ hz,turn_out hz⟩)
  unfold cost score genus
  rw [card, Nat.cast_add]
  unfold count at hv hf hc ⊢
  unfold cycles
  linarith only [hv,hf,hc]

private def orient {E : Type} (d : E × Bool) (t : Bool) : E × Bool :=
  if t then reverse E d else d

private lemma first_orient {E : Type} (d : E × Bool) (t : Bool) :
    (orient d t).1 = d.1 := by cases t <;> rfl

private lemma either_end {E : Type} {a d : E × Bool} (h : a.1 = d.1) :
    ∃ t, orient a t = d := by
  rcases a with ⟨e,s⟩
  rcases d with ⟨f,t⟩
  change e = f at h
  subst f
  cases s <;> cases t
  · exact ⟨false,rfl⟩
  · exact ⟨true,rfl⟩
  · exact ⟨true,rfl⟩
  · exact ⟨false,rfl⟩

private lemma finish (B : Branches G A V src) (hj : G.Joined univ)
    (ne : ∀ b, Nonempty (A b)) (d : ∀ b, A b → Fin G.m × Bool)
    (ends : ∀ b e t, G.src (orient (d b e) t) ∈ B.bridge b e ∩ B.node (src b (e,t))) :
    ∃ r : ∀ b, Equiv.Perm (A b × Bool), (∀ b, Rotation (src b) (r b)) ∧
      cost (r false) + cost (r true) ≤ cost G.rot := by
  let edge : Sigma A → Fin G.m := fun i => (d i.1 i.2).1
  have meet (b c) (e : A b) (f : A c) (h : (d b e).1 = (d c f).1) :
      (B.bridge b e ∩ B.bridge c f).Nonempty := by
    obtain ⟨t,he⟩ := either_end h
    have hmem := (ends b e t).1
    rw [he] at hmem
    exact ⟨G.src (d c f),hmem,(ends c f false).1⟩
  have hi : Function.Injective edge := by
    rintro ⟨b,e⟩ ⟨c,f⟩ h
    have bc := B.bridges b c e f (meet b c e f h)
    subst c
    have ef := B.distinct b e f (meet b b e f h)
    subst f
    rfl
  let K := (Set.toFinite (Set.range edge)).toFinset
  have km (a) : a ∈ K ↔ ∃ b e, (d b e).1 = a := by
    dsimp only [K]
    rw [Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨⟨b,e⟩,he⟩
      exact ⟨b,e,he⟩
    · rintro ⟨b,e,he⟩
      exact ⟨⟨b,e⟩,he⟩
  have kc : K.card = Nat.card (A false) + Nat.card (A true) := by
    dsimp only [K]
    rw [← Nat.card_eq_card_finite_toFinset, Nat.card_range_of_injective hi,
      Nat.card_sigma, Fintype.sum_bool, add_comm]
  have hk (a) (ha : a ∈ K) : label B (a,false) ≠ label B (a,true) := by
    obtain ⟨b,e,rfl⟩ := (km a).mp ha
    have hn := mt (same_label B (ends b e false).2 (ends b e true).2).mp (B.loopless b e)
    rcases hd : d b e with ⟨f,t⟩
    rw [hd] at hn
    cases t
    · exact hn
    · exact Ne.symm hn
  let j := fun b (x : A b × Bool) => orient (d b x.1) x.2
  have hj' (b) : Function.Injective (j b) := by
    rintro ⟨e,s⟩ ⟨f,t⟩ h
    change orient (d b e) s = orient (d b f) t at h
    have he := congrArg Prod.fst h
    rw [first_orient, first_orient] at he
    have ef := B.distinct b e f (meet b b e f he)
    subst f
    have aux (z : Fin G.m × Bool) (hz : orient z s = orient z t) : s = t := by
      obtain ⟨a,u⟩ := z
      cases u <;> cases s <;> cases t <;> simp [orient, reverse] at hz ⊢
    rw [aux _ h]
  have jr (b x) : j b (reverse _ x) = reverse _ (j b x) := by
    obtain ⟨e,t⟩ := x
    cases t
    · rfl
    · exact (reverse_twice _).symm
  have jl (z : Fin G.m × Bool) : (∃ b x, j b x = z) ↔ z.1 ∈ K := by
    rw [km]
    constructor
    · rintro ⟨b,⟨e,t⟩,rfl⟩
      exact ⟨b,e,(first_orient (d b e) t).symm⟩
    · rintro ⟨b,e,h⟩
      obtain ⟨t,ht⟩ := either_end h
      exact ⟨b,(e,t),ht⟩
  obtain ⟨p,hp,hfix,hrot⟩ := collapse B hj K hk
  have mem (b x) := (jl (j b x)).mp ⟨b,x,rfl⟩
  obtain ⟨r,hr,hle⟩ := readout (G := G) (src := src) ne p K j hj' jr jl kc hfix
    (fun b c x y => hrot (j b x) (j c y) (mem b x) (mem c y) (src b x) (src c y)
      (ends b x.1 x.2).2 (ends c y.1 y.2).2) B.separate
  exact ⟨r,hr,hle.trans hp⟩

end Readout

private lemma main (B : Branches G A V src) (hj : G.Joined univ)
    [∀ b, Finite (A b)] (ne : ∀ b, Nonempty (A b)) :
    ∃ r : ∀ b, Equiv.Perm (A b × Bool), (∀ b, Rotation (src b) (r b)) ∧
      cost (r false) + cost (r true) ≤ cost G.rot := by
  obtain ⟨C,_,hm⟩ := Set.Finite.exists_maximalFor' used
    (univ : Set (Branches G A V src)) (Set.toFinite _) ⟨B,mem_univ _⟩
  choose d hd hd' using crossing C (fun D => hm (mem_univ D))
  refine finish C hj ne d ?_
  intro b e t
  cases t
  · exact hd b e
  · exact hd' b e

end
end MinorProof

theorem minorBound_proved : MinorBound := by
  rintro G hj A V src hf ne ⟨B⟩
  let : ∀ b, Finite (A b) := hf
  obtain ⟨r,hr,h⟩ := MinorProof.main B hj ne
  exact ⟨r false,r true,hr false,hr true,h⟩

end Bands
end Part1

section Part2
namespace Bands
namespace EncodingProof

noncomputable section
open Classical Route

/- A tree is a minimal connecting set of switches. Each switch then has
a separating cut. The same construction will be used in the dual. -/

variable {A B : Type}
private abbrev Dart (A : Type) := A × Bool
private def flipD (x : Dart A) := reverse A x

private lemma twice (x : Dart A) : flipD (flipD x) = x := by
  simp [flipD, reverse]

private lemma other (x : Dart A) : flipD x ≠ x := by
  rcases x with ⟨a, b⟩
  cases b <;> simp [flipD, reverse]

private lemma sameEdge {x y : Dart A} (h : x.1 = y.1) : x = y ∨ x = flipD y := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  change a = c at h
  subst c
  cases b <;> cases d <;> simp [flipD, reverse]

private def switch (s : Set A) : Equiv.Perm (Dart A) :=
  let f := fun x : Dart A => if x.1 ∈ s then flipD x else x
  have hf : Function.Involutive f := by
    intro x
    by_cases h : x.1 ∈ s
    · have h' : (flipD x).1 ∈ s := h
      simp only [f, if_pos h, if_pos h', twice]
    · simp only [f, if_neg h]
  ⟨f, f, hf, hf⟩

private def Connect (P : Equiv.Perm (Dart A)) (s : Set A) :=
  ∀ f : Dart A → Bool, (∀ x, f (P x) = f x) →
    (∀ x, x.1 ∈ s → f (flipD x) = f x) → ∀ x y, f x = f y

private structure Tree (P : Equiv.Perm (Dart A)) (s : Set A) : Prop where
  conn : Connect P s
  cut : ∀ x : Dart A, x.1 ∈ s → ∃ f : Dart A → Bool,
    (∀ y, f (P y) = f y) ∧ (∀ y, y.1 ∈ s → y.1 ≠ x.1 → f (flipD y) = f y) ∧
    f (flipD x) ≠ f x

private lemma spanning [Finite A] {P : Equiv.Perm (Dart A)} {u : Set A}
    (h : Connect P u) : ∃ s ⊆ u, Tree P s := by
  obtain ⟨s,⟨hs,hc⟩,hm⟩ := Set.exists_min_image
    {s : Set A | s ⊆ u ∧ Connect P s} Set.ncard (toFinite _) ⟨u,Subset.rfl,h⟩
  refine ⟨s,hs,hc,?_⟩
  intro x hx
  have hn : ¬ Connect P (s \ {x.1}) := fun hd =>
    (Set.ncard_sdiff_singleton_lt_of_mem hx).not_ge
      (hm _ ⟨fun _ ha => hs ha.1,hd⟩)
  unfold Connect at hn
  push Not at hn
  obtain ⟨f,hp,hf,a,b,hab⟩ := hn
  refine ⟨f,hp,fun y hy ne => hf y ⟨hy,ne⟩,?_⟩
  intro he
  apply hab
  apply hc f hp _ a b
  intro y hy
  by_cases eq : y.1 = x.1
  · rcases sameEdge eq with rfl | rfl
    · exact he
    · rw [twice,he]
  exact hf y ⟨hy,eq⟩

private lemma invariant [Finite A] {P : Equiv.Perm A} {f : A → Bool}
    (h : ∀ x, f (P x) = f x) {x y : A} (hxy : P.SameCycle x y) : f x = f y := by
  obtain ⟨i,rfl⟩ := hxy.exists_nat_pow_eq
  clear hxy
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply,h,← ih]

private lemma parity (i j k l : Bool) (hij : decide (i = j) = decide (k = l)) :
    decide (i = k) = decide (j = l) := by
  cases i <;> cases j <;> cases k <;> cases l <;> simp_all

/- A colouring of the cycles is determined by the root colour and
the equality bit across each switch. This gives the tree size inequality
without a separate induction on contractions. -/
private lemma treeSize [Finite A] (z : Dart A) {P : Equiv.Perm (Dart A)}
    {s : Set A} (h : Tree P s) : cycles P ≤ s.ncard + 1 := by
  let Q := Quotient (Equiv.Perm.SameCycle.setoid P)
  let q : Dart A → Q := Quotient.mk (Equiv.Perm.SameCycle.setoid P)
  let enc : (Q → Bool) → Bool × (s → Bool) := fun f =>
    (f (q z),fun e => decide (f (q (e.val,false)) = f (q (e.val,true))))
  have hi : Function.Injective enc := by
    intro f g eq
    let b (x : Dart A) := decide (f (q x) = g (q x))
    have hp (x : Dart A) : b (P x) = b x := by
      have e : q (P x) = q x := Quotient.sound (Equiv.Perm.SameCycle.rfl.apply_left)
      simp only [b,e]
    have hs (x : Dart A) (hx : x.1 ∈ s) : b (flipD x) = b x := by
      rcases x with ⟨a,c⟩
      have e : decide (f (q (a,false)) = f (q (a,true))) =
          decide (g (q (a,false)) = g (q (a,true))) :=
        congrFun (congrArg Prod.snd eq) ⟨a,hx⟩
      have he : b (a,false) = b (a,true) := by
        exact parity _ _ _ _ e
      cases c
      · exact he.symm
      · exact he
    funext v
    refine Quotient.inductionOn v ?_
    intro x
    have hz : f (q z) = g (q z) := congrArg Prod.fst eq
    have hb := h.conn b hp hs x z
    change f (q x) = g (q x)
    simpa [b,hz] using hb
  have hc := Nat.card_le_card_of_injective enc hi
  rw [Nat.card_fun,Nat.card_prod,Nat.card_fun,Nat.card_coe_set_eq,
    show Nat.card Bool = 2 by simp [Nat.card_eq_fintype_card],mul_comm,← pow_succ] at hc
  change Nat.card Q ≤ s.ncard + 1
  exact (pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp hc

private def tour (P : Equiv.Perm (Dart A)) (s : Set A) := P * switch s

private lemma travel (P : Equiv.Perm (Dart A)) (s : Set A) (x : Dart A) :
    tour P s x = P (if x.1 ∈ s then flipD x else x) := rfl

/- On a closed orbit a cut cannot be crossed just once. -/
private lemma returns [Finite A] (P : Equiv.Perm A) (x : A) (f : A → Bool)
    (h : f (P x) ≠ f x) : ∃ y, P.SameCycle x y ∧ f y ≠ f x ∧ f (P y) = f x := by
  obtain ⟨i,hi,_,he⟩ := (Equiv.Perm.SameCycle.refl P x).exists_pow_eq''
  have ex : ∃ j : ℕ, 0 < j ∧ f ((P ^ j) x) = f x := ⟨i,hi,by rw [he]⟩
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.find_spec ex).1.ne'
  have eq := (Nat.find_spec ex).2
  rw [hj,pow_succ',Equiv.Perm.mul_apply] at eq
  refine ⟨(P ^ j) x,Equiv.Perm.SameCycle.rfl.pow_right,?_,eq⟩
  intro e
  by_cases hz : j = 0
  · subst j
    exact h (by simpa using eq)
  exact (Nat.find_min ex (show j < Nat.find ex by omega))
    ⟨Nat.pos_of_ne_zero hz,e⟩

private lemma fullTour [Finite A] {P : Equiv.Perm (Dart A)} {s : Set A}
    (h : Tree P s) (x y : Dart A) : (tour P s).SameCycle x y := by
  let R := tour P s
  let f (a : Dart A) := decide (R.SameCycle x a)
  have hr (a : Dart A) : f (R a) = f a := by
    simp [f,Equiv.Perm.sameCycle_apply_right]
  have hs (a : Dart A) (ha : a.1 ∈ s) : f (flipD a) = f a := by
    obtain ⟨g,hp,hg,ne⟩ := h.cut a ha
    have hn : g (R a) ≠ g a := by simpa [R,travel,ha,hp] using ne
    obtain ⟨b,hab,hb,he⟩ := returns R a g hn
    have e : b.1 = a.1 := by
      by_contra hne
      apply hb
      rw [← he]
      unfold R
      rw [travel,hp]
      split
      · rename_i hbs
        exact (hg b hbs hne).symm
      · rfl
    rcases sameEdge e with rfl | rfl
    · exact (hb rfl).elim
    · exact (invariant hr hab).symm
  have hp (a : Dart A) : f (P a) = f a := by
    by_cases ha : a.1 ∈ s
    · have hh : (flipD a).1 ∈ s := ha
      simpa only [R,travel,if_pos hh,twice,hs a ha] using hr (flipD a)
    · simpa only [R,travel,if_neg ha] using hr a
  have he := h.conn f hp hs y x
  simpa [f,R,Equiv.Perm.SameCycle.rfl] using he

private lemma dualConn [Finite A] {P : Equiv.Perm (Dart A)} {s : Set A}
    (h : Tree P s) : Connect (P * reverse A) sᶜ := by
  intro f hp hs x y
  refine invariant (P := tour P s) ?_ (fullTour h x y)
  intro a
  rw [travel]
  split
  · exact hp a
  · rename_i ha
    have he : f (P (flipD (flipD a))) = f (flipD a) := hp (flipD a)
    rw [twice,hs a ha] at he
    exact he


/- Linear numbering of a single orbit, cut just before the root. -/
private structure Clock (P : Equiv.Perm A) (z : A) where
  num : A → ℕ
  lt : ∀ a, num a < Nat.card A
  back : ∀ a, (P ^ num a) z = a
  read : ∀ i : ℕ, i < Nat.card A → num ((P ^ i) z) = i

private lemma clockExists [Finite A] {P : Equiv.Perm A} (z : A)
    (h : ∀ a, P.SameCycle z a) : Nonempty (Clock P z) := by
  let n (a : A) := Nat.find (h a).exists_nat_pow_eq
  have hn (a : A) : (P ^ n a) z = a := Nat.find_spec (h a).exists_nat_pow_eq
  have le (i : ℕ) : n ((P ^ i) z) ≤ i :=
    Nat.find_min' (h ((P ^ i) z)).exists_nat_pow_eq rfl
  have small (a : A) (i : ℕ) (hi : i ≤ n a) : n ((P ^ i) z) = i := by
    apply le_antisymm (le _)
    have hb : n a ≤ (n a - i) + n ((P ^ i) z) := by
      apply Nat.find_min' (h a).exists_nat_pow_eq
      rw [pow_add,Equiv.Perm.mul_apply,hn,← Equiv.Perm.mul_apply,← pow_add,
        Nat.sub_add_cancel hi,hn]
    omega
  have lt (a : A) : n a < Nat.card A := by
    let f : Fin (n a + 1) → A := fun i => (P ^ i.val) z
    have hi : Function.Injective f := by
      intro i j e
      have he := congrArg n e
      unfold f at he
      rw [small a _ (Nat.le_of_lt_succ i.isLt),small a _ (Nat.le_of_lt_succ j.isLt)] at he
      exact Fin.ext he
    simpa using Nat.card_le_card_of_injective f hi
  let g : A → Fin (Nat.card A) := fun a => ⟨n a,lt a⟩
  have hg : Function.Injective g := by
    intro a b e
    have he : n a = n b := congrArg Fin.val e
    exact (hn a).symm.trans (by rw [he,hn])
  refine ⟨⟨n,lt,hn,?_⟩⟩
  intro i hi
  obtain ⟨a,ha⟩ := (hg.bijective_of_nat_card_le (by simp)).2 ⟨i,hi⟩
  exact small a i (le_of_eq (congrArg Fin.val ha).symm)

variable {P : Equiv.Perm A} {Q : Equiv.Perm B} {z : A} {w : B}

private lemma Clock.inj (c : Clock P z) : Function.Injective c.num := by
  intro a b h
  exact (c.back a).symm.trans (by rw [h,c.back])

private lemma Clock.root (c : Clock P z) : c.num z = 0 := by
  simpa using c.read 0 (Nat.zero_lt_of_lt (c.lt z))

private lemma Clock.sync (c : Clock P z) (d : Clock Q w) (hc : Nat.card A = Nat.card B) :
    ∃ e : A ≃ B, (∀ x, d.num (e x) = c.num x) ∧ e z = w ∧ ∀ x, e (P x) = Q (e x) := by
  let f (x : A) := (Q ^ c.num x) w
  have hf (x : A) : d.num (f x) = c.num x := d.read _ (hc ▸ c.lt x)
  have hi : Function.Injective f := fun x y h =>
    c.inj ((hf x).symm.trans ((congrArg d.num h).trans (hf y)))
  have hs : Function.Surjective f := by
    intro y
    refine ⟨(P ^ d.num y) z,?_⟩
    exact d.inj ((hf _).trans (c.read _ (hc.symm ▸ d.lt y)))
  refine ⟨Equiv.ofBijective f ⟨hi,hs⟩,hf,d.inj ((hf z).trans (c.root.trans d.root.symm)),?_⟩
  have advance {X : Type} {R : Equiv.Perm X} {a : X} (k : Clock R a) (u : X) :
      k.num (R u) = if k.num u + 1 < Nat.card X then k.num u + 1 else 0 := by
    split
    · rename_i h
      simpa only [pow_succ',Equiv.Perm.mul_apply,k.back] using k.read _ h
    · rename_i h
      by_contra hn
      obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hn
      have e := k.back (R u)
      rw [hj,pow_succ',Equiv.Perm.mul_apply] at e
      have hj' := k.lt (R u)
      have hu := k.read j (by omega)
      rw [R.injective e] at hu
      omega
  intro x
  change f (P x) = Q (f x)
  apply d.inj
  rw [hf,advance c,advance d,hf,hc]

private lemma Clock.follow (c : Clock P z) (d : Clock Q w) {e : A ≃ B}
    (hr : e z = w) (he : ∀ x, e (P x) = Q (e x)) (x : A) : d.num (e x) = c.num x := by
  have h (i : ℕ) : e ((P ^ i) z) = (Q ^ i) w := by
    induction i with
    | zero => simpa using hr
    | succ i ih => rw [pow_succ',pow_succ' Q,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,he,ih]
  have hl := c.lt x
  rw [Nat.card_congr e] at hl
  have h' := h (c.num x)
  rw [c.back] at h'
  rw [h',d.read _ hl]

private lemma Clock.interval (c : Clock P z) (f : A → Bool) {x y : A}
    (h : c.num x ≤ c.num y)
    (hf : ∀ a, c.num x ≤ c.num a → c.num a < c.num y → f (P a) = f a) :
    f x = f y := by
  have aux (i : ℕ) (lo : c.num x ≤ i) (hi : i ≤ c.num y) :
      f x = f ((P ^ i) z) := by
    induction i,lo using Nat.le_induction with
    | base => rw [c.back]
    | succ j hj ih =>
      have hj' := c.read j (lt_trans (Nat.lt_of_succ_le hi) (c.lt y))
      rw [pow_succ',Equiv.Perm.mul_apply,hf ((P ^ j) z) (by omega) (by omega)]
      exact ih (by omega)
  simpa only [c.back] using aux _ h le_rfl

/- A pair of tree switches cannot alternate along the tour. The cut
for the first switch changes sides exactly at its two appearances. -/
private lemma nested {R : Equiv.Perm (Dart A)} {s : Set A} {a : Dart A}
    (t : Tree R s) (c : Clock (tour R s) a) (x y : Dart A)
    (hx : x.1 ∈ s) (hy : y.1 ∈ s) (h₁ : c.num x < c.num y)
    (h₂ : c.num y < c.num (flipD x)) : c.num (flipD y) < c.num (flipD x) := by
  by_contra! h
  have ne : y.1 ≠ x.1 := by
    intro e
    rcases sameEdge e with e | e
    · exact h₁.ne (congrArg c.num e.symm)
    · exact h₂.ne (congrArg c.num e)
  have lt : c.num (flipD x) < c.num (flipD y) :=
    h.lt_of_ne (fun e => ne (congrArg (fun d => d.1) (c.inj e).symm))
  obtain ⟨f,hp,hf,hn⟩ := t.cut x hx
  let U := tour R s
  have step (u : Dart A) (hu : u ≠ x) (hv : u ≠ flipD x) : f (U u) = f u := by
    unfold U
    rw [travel,hp]
    split
    · rename_i hus
      exact hf u hus (fun e => (sameEdge e).elim hu hv)
    · rfl
  have firstStep (u v : Dart A) (hu : c.num u < c.num v) : c.num (U u) = c.num u + 1 := by
    have le := (Nat.succ_le_of_lt hu).trans_lt (c.lt v)
    simpa only [pow_succ',Equiv.Perm.mul_apply,c.back] using c.read _ le
  have left : f (U x) = f y := by
    refine c.interval f ?_ ?_
    · rw [firstStep x y h₁]
      exact h₁
    intro u l r
    rw [firstStep x y h₁] at l
    exact step u (fun e => by rw [e] at l; omega)
      (fun e => by rw [e] at r; exact h₂.not_ge r.le)
  have right : f (U (flipD x)) = f (flipD y) := by
    refine c.interval f ?_ ?_
    · rw [firstStep _ _ lt]
      exact lt
    intro u l _
    rw [firstStep _ _ lt] at l
    exact step u (fun e => by rw [e] at l; omega) (fun e => by rw [e] at l; omega)
  have hx' : (flipD x).1 ∈ s := hx
  simp only [U,travel,if_pos hx,if_pos hx',hp,twice,hf y hy ne] at left right
  exact hn (left.trans right.symm)


private def opens (n : Dart A → ℕ) (x : Dart A) := n x < n (flipD x)

private lemma closeUnique {R : Equiv.Perm (Dart A)} {S : Equiv.Perm (Dart B)}
    {s : Set A} {t : Set B} {a : Dart A} {b : Dart B}
    (h : Tree R s) (c : Clock (tour R s) a) (d : Clock (tour S t) b)
    (e : Dart A ≃ Dart B) (hn : ∀ x, d.num (e x) = c.num x)
    (hs : ∀ x, x.1 ∈ s ↔ (e x).1 ∈ t)
    (ho : ∀ x, x.1 ∈ s → (opens c.num x ↔ opens d.num (e x)))
    (x : Dart A) (hx : x.1 ∈ s) (hl : c.num (flipD x) < c.num x)
    (ih : ∀ u, u.1 ∈ s → c.num u < c.num x → c.num (flipD u) < c.num u →
      e (flipD u) = flipD (e u)) :
    d.num (flipD (e x)) ≤ c.num (flipD x) := by
  by_contra! bad
  let y := e.symm (flipD (e x))
  have ey : e y = flipD (e x) := e.apply_symm_apply _
  have ny : d.num (flipD (e x)) = c.num y := by rw [← ey,hn]
  have hy : y.1 ∈ s := (hs y).mpr (by rw [ey]; exact (hs x).mp hx)
  have ly : c.num y < c.num x := by
    have hne : d.num (e x) ≠ d.num (flipD (e x)) := fun q => other _ (d.inj q.symm)
    have hnop : ¬ opens d.num (e x) := fun o => hl.not_ge (le_of_lt ((ho x hx).mpr o))
    unfold opens at hnop
    rw [← ny,← hn x]
    exact lt_of_le_of_ne (le_of_not_gt hnop) hne.symm
  have op : c.num y < c.num (flipD y) := by
    apply (ho y hy).mpr
    unfold opens
    rw [ey,twice,ny,hn]
    exact ly
  have bound := nested h c (flipD x) y hx hy (ny ▸ bad) (by rw [twice]; exact ly)
  rw [twice] at bound
  have eq := ih (flipD y) hy bound (by rw [twice]; exact op)
  rw [twice,ey] at eq
  have ex := congrArg flipD eq
  rw [twice,twice] at ex
  exact bound.ne (congrArg c.num (e.injective ex.symm))

private lemma treeMatch [Finite A] {R : Equiv.Perm (Dart A)} {S : Equiv.Perm (Dart B)}
    {s : Set A} {t : Set B} {a : Dart A} {b : Dart B}
    (h : Tree R s) (g : Tree S t) (c : Clock (tour R s) a) (d : Clock (tour S t) b)
    (e : Dart A ≃ Dart B) (hn : ∀ x, d.num (e x) = c.num x)
    (hs : ∀ x, x.1 ∈ s ↔ (e x).1 ∈ t)
    (ho : ∀ x, x.1 ∈ s → (opens c.num x ↔ opens d.num (e x))) :
    ∀ x, x.1 ∈ s → e (flipD x) = flipD (e x) := by
  let F := {x : Dart A | x.1 ∈ s ∧ e (flipD x) ≠ flipD (e x)}
  by_contra! bad
  obtain ⟨u,hu,ne⟩ := bad
  let m (x : Dart A) := max (c.num x) (c.num (flipD x))
  obtain ⟨v,hv,hm⟩ := Set.exists_min_image F m (toFinite _) ⟨u,hu,ne⟩
  have ex : ∃ x ∈ F, c.num (flipD x) < c.num x ∧ m x = m v := by
    rcases lt_or_gt_of_ne (fun eq => other v (c.inj eq) : c.num (flipD v) ≠ c.num v)
      with l | l
    · exact ⟨v,hv,l,rfl⟩
    · refine ⟨flipD v,⟨hv.1,?_⟩,by rw [twice]; exact l,by simp [m,twice,max_comm]⟩
      intro eq
      rw [twice] at eq
      exact hv.2 (by rw [eq,twice])
  obtain ⟨x,⟨hx,hne⟩,lt,eq⟩ := ex
  have prev (y : Dart A) (hy : y.1 ∈ s) (l : c.num y < c.num x)
      (r : c.num (flipD y) < c.num y) : e (flipD y) = flipD (e y) := by
    by_contra ne'
    have le := hm y ⟨hy,ne'⟩
    rw [← eq] at le
    simp only [m,max_eq_left lt.le,max_eq_left r.le] at le
    exact l.not_ge le
  have le := closeUnique h c d e hn hs ho x hx lt prev
  have hn' (y : Dart B) : c.num (e.symm y) = d.num y := by rw [← hn,e.apply_symm_apply]
  have hs' (y : Dart B) : y.1 ∈ t ↔ (e.symm y).1 ∈ s := by rw [hs,e.apply_symm_apply]
  have ho' (y : Dart B) (hy : y.1 ∈ t) : opens d.num y ↔ opens c.num (e.symm y) := by
    rw [ho _ ((hs' y).mp hy),e.apply_symm_apply]
  have ge := closeUnique g d c e.symm hn' hs' ho' (e x) ((hs x).mp hx)
    (by rw [hn]; exact le.trans_lt lt) (by
      intro y hy l r
      rw [hn] at l
      have rp : c.num (flipD (e.symm y)) < c.num (e.symm y) := by
        have no : ¬ opens c.num (e.symm y) := fun o => r.not_ge (le_of_lt ((ho' y hy).mpr o))
        exact lt_of_le_of_ne (le_of_not_gt no) (fun he => other _ (c.inj he))
      have ee := prev (e.symm y) ((hs' y).mp hy) (by rw [hn']; exact l) rp
      rw [e.apply_symm_apply] at ee
      exact e.symm_apply_eq.mpr ee.symm)
  rw [e.symm_apply_apply] at ge
  exact hne (d.inj ((hn _).trans (le_antisymm ge le)))


/- A table on a small set of keys. An arbitrary numbering of that set
is shared by any two presentations having the same set of keys. -/
private def slots {X : Type} (s : Set X) (n : ℕ) : X → Option (Fin n) :=
  if h : Nonempty (s ↪ Fin n) then
    fun x => if hx : x ∈ s then some (h.some ⟨x,hx⟩) else none
  else fun _ => none

private lemma slotInj {X : Type} {s : Set X} {n : ℕ} (hf : s.Finite) (hb : s.ncard ≤ n) :
    ∀ x ∈ s, ∃ i, slots s n x = some i ∧ ∀ y ∈ s, slots s n y = some i → x = y := by
  let := hf.fintype
  have h : Nonempty (s ↪ Fin n) := Function.Embedding.nonempty_of_card_le
    (by rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,Fintype.card_fin]; exact hb)
  intro x hx
  refine ⟨h.some ⟨x,hx⟩,by simp [slots,h,hx],?_⟩
  intro y hy he
  simp only [slots,dif_pos h,dif_pos hy,Option.some.injEq] at he
  exact (congrArg Subtype.val (h.some.injective he)).symm

private def table {X Y Z : Type} [Nonempty Z] (n : ℕ) (key : Y → X) (val : Y → Z) :
    Fin n → Z := fun i =>
  if h : ∃ y, slots (range key) n (key y) = some i then val h.choose
  else Classical.arbitrary _

private lemma tableEq {X Y Y' Z : Type} [Nonempty Z] [Finite Y]
    {n : ℕ} {key : Y → X} {key' : Y' → X} {v : Y → Z} {v' : Y' → Z}
    (hk : Function.Injective key) (hk' : Function.Injective key')
    (hb : Nat.card Y ≤ n) (hr : range key = range key')
    (ht : table n key v = table n key' v') (x : Y) (y : Y') (he : key x = key' y) :
    v x = v' y := by
  obtain ⟨i,hi,hu⟩ := slotInj (finite_range key)
    (by rw [ncard_range_of_injective hk]; exact hb : (range key).ncard ≤ n)
    _ (mem_range_self x)
  have a : ∃ u, slots (range key) n (key u) = some i := ⟨x,hi⟩
  have b : ∃ u, slots (range key') n (key' u) = some i := ⟨y,by rw [← hr,← he,hi]⟩
  have e := congrFun ht i
  rw [table,table,dif_pos a,dif_pos b] at e
  have ea := hk (hu _ (mem_range_self _) a.choose_spec)
  have eb : y = b.choose := hk' (he.symm.trans (hu _ (by rw [hr]; exact mem_range_self _)
    (by rw [hr]; exact b.choose_spec)))
  exact (congrArg v ea).trans (e.trans (congrArg v' eb.symm))

variable {k : ℕ}

private structure Plan (A : Type) (k : ℕ) where
  rot : Equiv.Perm (Dart A)
  z : Dart A
  t : Set A
  d : Set A
  ht : Tree rot t
  hd : Tree (rot * reverse A) d
  dis : Disjoint t d
  c : Clock (tour rot t) z
  f : Clock (tour (rot * reverse A) d) z
  size : Nat.card A ≤ 8 * k
  few : (univ \ (t ∪ d)).ncard ≤ k / 2

private lemma planExists [Finite A] (R : Equiv.Perm (Dart A)) (a : Dart A)
    (hc : Connect R univ) (hm : Nat.card A ≤ 8 * k) (hg : 2 * cost R ≤ (k : ℤ)) :
    ∃ p : Plan A k, p.rot = R ∧ p.z = a := by
  obtain ⟨t,_,ht⟩ := spanning hc
  obtain ⟨d,hd,hd'⟩ := spanning (dualConn ht)
  have dis : Disjoint t d := Set.disjoint_left.mpr (fun _ h h' => hd h' h)
  obtain ⟨c⟩ := clockExists a (fullTour ht a)
  obtain ⟨f⟩ := clockExists a (fullTour hd' a)
  refine ⟨⟨R,a,t,d,ht,hd',dis,c,f,hm,?_⟩,rfl,rfl⟩
  rw [ncard_sdiff (subset_univ (t ∪ d)),ncard_univ,ncard_union_eq dis]
  have h₁ := treeSize a ht
  have h₂ := treeSize a hd'
  unfold cost at hg
  omega

private abbrev Bits (k : ℕ) := Fin (16*k) → Bool × Bool × Bool × Bool

private def Plan.addr (p : Plan A k) (x : Dart A) : Fin (16*k) :=
  ⟨p.c.num x,by
    have h := p.c.lt x
    rw [Nat.card_prod,show Nat.card Bool = 2 by simp [Nat.card_eq_fintype_card]] at h
    have := p.size
    omega⟩

/- In primal order the first two bits give tree-open, tree-close,
dual or residual. The third bit gives openings in dual order. The last
bit records the segment direction in primal order. -/
private def Plan.bits (p : Plan A k) : Bits k := fun i =>
  let x := (tour p.rot p.t ^ i.val) p.z
  let y := (tour (p.rot * reverse A) p.d ^ i.val) p.z
  (decide (x.1 ∈ p.t),
    decide (if x.1 ∈ p.t then opens p.c.num x else x.1 ∈ p.d),
    decide (opens p.f.num y),x.2)

private abbrev Plan.Rest (p : Plan A k) := ↥(univ \ (p.t ∪ p.d))
private def Plan.key (p : Plan A k) (u : p.Rest) := p.c.num (u.val,false)
private def Plan.extra (p : Plan A k) (u : p.Rest) := p.addr (u.val,true)

private lemma Plan.keyInj (p : Plan A k) : Function.Injective p.key :=
  fun _ _ h => Subtype.ext (congrArg Prod.fst (p.c.inj h))

private lemma Plan.restEq [Finite A] [Finite B] {p : Plan A k} {q : Plan B k}
    [Nonempty (Fin (16*k))] (e : Dart A ≃ Dart B)
    (n : ∀ x, q.c.num (e x) = p.c.num x) (dir : ∀ x, (e x).2 = x.2)
    (rest : ∀ x, x.1 ∉ p.t ∪ p.d ↔ (e x).1 ∉ q.t ∪ q.d)
    (he : table (k/2) p.key p.extra = table (k/2) q.key q.extra) :
    ∀ x, x.1 ∉ p.t ∪ p.d → e (flipD x) = flipD (e x) := by
  let g : p.Rest → q.Rest := fun a =>
    ⟨(e (a.val,false)).1,mem_univ _,(rest (a.val,false)).mp a.property.2⟩
  have eg (a : p.Rest) : e (a.val,false) = ((g a).val,false) :=
    Prod.ext rfl (dir _)
  have kg (a : p.Rest) : p.key a = q.key (g a) := by
    have h := n (a.val,false)
    rw [eg] at h
    exact h.symm
  have hr : range p.key = range q.key := by
    ext i
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨g a,(kg a).symm⟩
    · rintro ⟨b,rfl⟩
      obtain ⟨⟨a,c⟩,ha⟩ := e.surjective (b.val,false)
      have v := dir (a,c)
      rw [ha] at v
      change false = c at v
      subst c
      have h : a ∉ p.t ∪ p.d := (rest (a,false)).mpr (by rw [ha]; exact b.property.2)
      refine ⟨⟨a,mem_univ _,h⟩,?_⟩
      exact (n (a,false)).symm.trans (congrArg q.c.num ha)
  have pair (a : p.Rest) : e (a.val,true) = ((g a).val,true) := by
    have hs : Nat.card p.Rest ≤ k/2 := by
      unfold Plan.Rest
      rw [Nat.card_coe_set_eq]
      exact p.few
    have h := tableEq p.keyInj q.keyInj hs hr he a (g a) (kg a)
    exact q.c.inj ((n _).trans (congrArg Fin.val h))
  rintro ⟨a,c⟩ ha
  let u : p.Rest := ⟨a,mem_univ _,ha⟩
  cases c
  · change e (u.val,true) = flipD (e (u.val,false))
    rw [pair,eg]; rfl
  · change e (u.val,false) = flipD (e (u.val,true))
    rw [pair,eg]; rfl

/- The two tours differ precisely by the residual switches, whose
partners are stored at the addresses of their outgoing darts. -/
private lemma Plan.dual (p : Plan A k) (x : Dart A) : tour (p.rot * reverse A) p.d x =
      tour p.rot p.t (if x.1 ∈ p.t ∪ p.d then x else flipD x) := by
    rw [travel,Equiv.Perm.mul_apply]
    change p.rot (flipD (if x.1 ∈ p.d then flipD x else x)) = _
    by_cases h : x.1 ∈ p.t
    · rw [if_neg (Set.disjoint_left.mp p.dis h),
        if_pos ((Set.mem_union x.1 p.t p.d).mpr (Or.inl h)),travel,if_pos h]
    by_cases g : x.1 ∈ p.d
    · rw [if_pos g,twice,if_pos ((Set.mem_union x.1 p.t p.d).mpr (Or.inr g)),
        travel,if_neg h]
    rw [if_neg g,if_neg (by
        rw [Set.mem_union]
        exact not_or.mpr ⟨h,g⟩),travel,
      if_neg (show (flipD x).1 ∉ p.t from h)]

private lemma Plan.compare [Finite A] [Finite B] {p : Plan A k} {q : Plan B k}
    [Nonempty (Fin (16*k))] (hm : Nat.card A = Nat.card B)
    (hb : p.bits = q.bits)
    (he : table (k/2) p.key p.extra = table (k/2) q.key q.extra) :
    ∃ e : Dart A ≃ Dart B, (∀ x, q.c.num (e x) = p.c.num x) ∧ e p.z = q.z ∧
      (∀ x, (e x).2 = x.2) ∧ (∀ x, e (flipD x) = flipD (e x)) ∧
      ∀ x, e (p.rot x) = q.rot (e x) := by
  obtain ⟨e,n,zr,tr⟩ := p.c.sync q.c (by rw [Nat.card_prod,Nat.card_prod,hm])
  have data (x : Dart A) :
      (x.1 ∈ p.t ↔ (e x).1 ∈ q.t) ∧
      ((if x.1 ∈ p.t then opens p.c.num x else x.1 ∈ p.d) ↔
       (if (e x).1 ∈ q.t then opens q.c.num (e x) else (e x).1 ∈ q.d)) ∧
      (e x).2 = x.2 := by
    have h := congrFun hb (p.addr x)
    have r := q.c.back (e x)
    rw [n] at r
    simp only [Plan.bits,Plan.addr,p.c.back,r,Prod.mk.injEq,decide_eq_decide] at h
    exact ⟨h.1,h.2.1,h.2.2.2.symm⟩
  have ht (x) := (data x).1
  have dir (x) := (data x).2.2
  have hd (x : Dart A) : x.1 ∈ p.d ↔ (e x).1 ∈ q.d := by
    by_cases h : x.1 ∈ p.t
    · exact iff_of_false (Set.disjoint_left.mp p.dis h) (Set.disjoint_left.mp q.dis ((ht x).mp h))
    · simpa only [if_neg h,if_neg (mt (ht x).mpr h)] using (data x).2.1
  have rest (x : Dart A) : x.1 ∉ p.t ∪ p.d ↔ (e x).1 ∉ q.t ∪ q.d := by
    simp only [mem_union,ht,hd]
  have er := Plan.restEq (p := p) (q := q) e n dir rest he
  have nf := p.f.follow q.f (e := e) zr (by
    intro x
    rw [p.dual,q.dual,tr]
    by_cases h : x.1 ∈ p.t ∪ p.d
    · rw [if_pos h,if_pos (not_not.mp (mt (rest x).mpr (not_not.mpr h)))]
    · rw [if_neg h,if_neg ((rest x).mp h),er x h])
  have et := treeMatch p.ht q.ht p.c q.c e n ht (by
    intro x h
    simpa only [if_pos h,if_pos ((ht x).mp h)] using (data x).2.1)
  have ed := treeMatch p.hd q.hd p.f q.f e nf hd (by
    intro x _
    have l := p.f.lt x
    rw [Nat.card_prod,show Nat.card Bool = 2 by simp [Nat.card_eq_fintype_card]] at l
    have sz := p.size
    have r := q.f.back (e x)
    rw [nf] at r
    have hh := congrArg (fun v : Bool × Bool × Bool × Bool => v.2.2.1)
      (congrFun hb ⟨p.f.num x,by clear * - l sz; omega⟩)
    simpa only [Plan.bits,p.f.back,r,decide_eq_decide] using hh)
  refine ⟨e,n,zr,dir,?_,?_⟩
  · intro x
    by_cases h : x.1 ∈ p.t ∪ p.d
    · exact h.elim (et x) (ed x)
    exact er x h
  intro x
  by_cases h : x.1 ∈ p.t
  · have l := tr (flipD x)
    rw [travel,if_pos (show (flipD x).1 ∈ p.t from h),twice,et x h,travel,
      if_pos (show (flipD (e x)).1 ∈ q.t from (ht x).mp h),twice] at l
    exact l
  simpa only [travel,if_neg h,if_neg (mt (ht x).mpr h)] using tr x


/- Subdivision. The orientation of a segment is its parameter order. -/
private structure Scene (k : ℕ) where
  σ : Perm k
  D : Draw σ
  hd : D.IsProper
  b : Bool
  count : D.crossings.ncard ≤ 2*k

namespace Scene

private abbrev S (u : Scene k) := Seg u.σ u.D u.b
private abbrev H (u : Scene k) := Dart u.S
private abbrev pt (u : Scene k) : u.H → X u.σ := endpoint u.σ u.D u.hd
private abbrev endT (u : Scene k) (a : u.S) := stop u.σ u.D u.hd a
private abbrev V (u : Scene k) (r : Bool) (j : Fin (k+2)) :=
  u.D.vertex (labels k (u.b,r,j))
private def railE (u : Scene k) (r : Bool) (j : Fin (k+1)) :=
  edgeOf u.σ (rail u.b r j)
private def linkE (u : Scene k) (i : Fin k) := edgeOf u.σ (link u.b i)
private def railS (u : Scene k) (r : Bool) (j : Fin (k+1)) : u.S :=
  ⟨(u.railE r j,0),by simp [railE,edgeOf,colour,first,start],cuts_zero _ _ _,zero_lt_one⟩
private def linkS (u : Scene k) (i : Fin k) : u.S :=
  ⟨(u.linkE i,0),by simp [linkE,edgeOf,colour,first,start],cuts_zero _ _ _,zero_lt_one⟩

variable (u : Scene k)

private lemma fin : Finite u.S := (starts_finite u.σ u.D u.hd u.b).to_subtype

private lemma prev (e : Ed u.σ) (he : colour e.val.1 = u.b) (t : unitInterval)
    (ht : t ∈ cuts u.σ u.D e) (h : 0 < t) :
    ∃ a : u.S, a.val.1 = e ∧ u.endT a = t := by
  let s := cuts u.σ u.D e ∩ Iio t
  obtain ⟨w,⟨hw,hw'⟩,hm⟩ := Set.exists_max_image s id
    ((cuts_finite u.σ u.D u.hd e).inter_of_left _) ⟨0,cuts_zero _ _ _,h⟩
  let a : u.S := ⟨(e,w),he,hw,lt_of_lt_of_le hw' t.property.2⟩
  refine ⟨a,rfl,le_antisymm (stop_le _ _ u.hd a ht hw') (le_of_not_gt ?_)⟩
  intro hl
  exact (stop_gt _ _ u.hd a).not_ge (hm _ ⟨stop_cut _ _ u.hd a,hl⟩)

private lemma carry (e : Ed u.σ) (P : u.S → Prop)
    (init : ∀ a, a.val.1 = e → a.val.2 = 0 → P a)
    (step : ∀ a b : u.S, a.val.1 = e → b.val.1 = e → u.endT a = b.val.2 → P a → P b) :
    ∀ a : u.S, a.val.1 = e → P a := by
  let := u.fin
  by_contra! bad
  obtain ⟨a,h,hn⟩ := bad
  obtain ⟨b,⟨hb,hnb⟩,hm⟩ := Set.exists_min_image {b : u.S | b.val.1 = e ∧ ¬ P b}
    (fun b => b.val.2) (toFinite _) ⟨a,h,hn⟩
  have hp : 0 < b.val.2 := lt_of_le_of_ne b.val.2.property.1
    (fun hz => hnb (init b hb hz.symm))
  obtain ⟨c,hc,ht⟩ := u.prev b.val.1 b.property.1 _ b.property.2.1 hp
  apply hnb
  apply step c b (hc.trans hb) hb ht
  by_contra hn'
  exact (stop_gt _ _ u.hd c).not_ge (ht.le.trans (hm c ⟨hc.trans hb,hn'⟩))

private lemma consecutive {a b : u.S} (he : a.val.1 = b.val.1) (ht : u.endT a = b.val.2) :
    u.pt (a,true) = u.pt (b,false) := by
  change u.D.arc a.val.1 (u.endT a) = u.D.arc b.val.1 b.val.2
  rw [he,ht]

private lemma terminal {a : u.S} (h : u.endT a = 1) :
    u.pt (a,true) = u.D.vertex a.val.1.val.2 := by
  change u.D.arc a.val.1 (u.endT a) = _
  rw [h,(u.D.arc _).target]

private lemma initial {a : u.S} (h : a.val.2 = 0) :
    u.pt (a,false) = u.D.vertex a.val.1.val.1 := by
  change u.D.arc a.val.1 a.val.2 = _
  rw [h,(u.D.arc _).source]

private lemma connected (hk : 4 ≤ k) (R : Equiv.Perm u.H) (hr : Rotation u.pt R) :
    Connect R univ := by
  let := u.fin
  intro f hp hs x y
  let g (p : X u.σ) := if h : ∃ a, u.pt a = p then f h.choose else false
  have gf (a : u.H) : g (u.pt a) = f a := by
    have h : ∃ d, u.pt d = u.pt a := ⟨a,rfl⟩
    unfold g
    rw [dif_pos h]
    exact invariant hp ((hr _ _).mpr h.choose_spec)
  have same (a : u.S) : g (u.pt (a,true)) = g (u.pt (a,false)) := by
    rw [gf,gf]
    exact hs (a,false) (mem_univ _)
  have src (a : u.S) : g (u.pt (a,false)) = g (u.D.vertex a.val.1.val.1) := by
    refine u.carry a.val.1 (fun c => g (u.pt (c,false)) = g (u.D.vertex c.val.1.val.1))
      (fun c _ h => by rw [u.initial h]) ?_ a rfl
    intro c d hc hd ht ih
    rw [← u.consecutive (hc.trans hd.symm) ht,same,ih,hc,hd]
  have edge (a : u.S) : g (u.D.vertex a.val.1.val.2) = g (u.D.vertex a.val.1.val.1) := by
    obtain ⟨c,hc,ht⟩ := u.prev _ a.property.1 1 (cuts_one _ _ _) zero_lt_one
    rw [← hc,← u.terminal ht,same,src]
  have row (r : Bool) (j : Fin (k+2)) : g (u.V r j) = g (u.V r 0) := by
    induction j using Fin.induction with
    | zero => rfl
    | succ j ih => exact (edge (u.railS r j)).trans ih
  let i : Fin k := ⟨0,by omega⟩
  have bridge : g (u.V true (pos (u.σ i))) = g (u.V false (pos i)) := edge (u.linkS i)
  rw [row,row false] at bridge
  have all (d : u.H) : f d = g (u.V false 0) := by
    rcases d with ⟨a,c⟩
    rw [← gf]
    have h : g (u.pt (a,c)) = g (u.pt (a,false)) := by
      cases c
      · rfl
      · exact same a
    rw [h,src]
    have he := a.property.1
    change ((labels k).symm a.val.1.val.1).1 = u.b at he
    generalize hw : (labels k).symm a.val.1.val.1 = v at he
    have hw' := (labels k).apply_symm_apply a.val.1.val.1
    rw [hw] at hw'
    rw [← hw']
    rcases v with ⟨b,r,j⟩
    change b = u.b at he
    subst b
    cases r
    · exact row false j
    · exact (row true j).trans bridge
  exact (all x).trans (all y).symm

private lemma vertexSide (d : u.H) (v : Idx k) (h : u.D.vertex v = u.pt d) :
    colour v = u.b := by
  rcases u.D.vertex_on_arc v d.1.val.1
    (if d.2 then u.endT d.1 else d.1.val.2) h with rfl | rfl
  · exact d.1.property.1
  · exact (compatible u.σ _ _ d.1.val.1.property.2).symm.trans d.1.property.1

private lemma vertexCount : Nat.card ↥(range u.pt) ≤ 4*k+4 := by
  let v (p : Bool × Fin (k+2)) := u.V p.1 p.2
  have h : range u.pt ⊆ range v ∪ u.D.crossings := by
    rintro _ ⟨d,rfl⟩
    rcases endpoint_mark _ _ u.hd d with ⟨x,hx⟩ | hc
    · left
      refine ⟨((labels k).symm x).2,?_⟩
      have he := u.vertexSide d x hx
      unfold colour at he
      simp only [v,V,← he,Prod.mk.eta,Equiv.apply_symm_apply]
      exact hx
    · exact Or.inr hc
  rw [Nat.card_coe_set_eq]
  apply (ncard_le_ncard h ((finite_range v).union u.hd.1)).trans
  apply (ncard_union_le _ _).trans
  have hv : (range v).ncard ≤ 2*(k+2) := by
    rw [← image_univ]
    apply (ncard_image_le (s := univ) (f := v)).trans
    simp [ncard_univ,Nat.card_eq_fintype_card]
  have := u.count
  omega

private lemma notStart (a : u.S) : u.pt (a,false) ∉ u.D.crossings → a.val.2 = 0 := by
  intro h
  by_contra ne
  exact h (interior_cross _ _ a.property.2.1 ne a.property.2.2.ne)

private lemma notEnd (a : u.S) : u.pt (a,true) ∉ u.D.crossings → u.endT a = 1 := by
  intro h
  by_contra ne
  exact h (interior_cross _ _ (stop_cut _ _ u.hd a)
    (lt_of_le_of_lt (show 0 ≤ a.val.2 from a.val.2.property.1) (stop_gt _ _ u.hd a)).ne' ne)

private lemma unique (a b : u.S) (c : Bool) (hp : u.pt (a,c) = u.pt (b,c))
    (he : a.val.1 = b.val.1) : a = b := by
  apply Subtype.ext
  apply Prod.ext he
  cases c
  · change u.D.arc a.val.1 a.val.2 = u.D.arc b.val.1 b.val.2 at hp
    rw [he] at hp
    exact u.D.arc_injective _ hp
  · change u.D.arc a.val.1 (u.endT a) = u.D.arc b.val.1 (u.endT b) at hp
    rw [he] at hp
    have eq := u.D.arc_injective _ hp
    rcases lt_trichotomy a.val.2 b.val.2 with h | h | h
    · have le := stop_le _ _ u.hd a (u := b.val.2)
        (by rw [he]; exact b.property.2.1) h
      exact ((stop_gt _ _ u.hd b).not_ge (eq.symm.le.trans le)).elim
    · exact h
    · have le := stop_le _ _ u.hd b (u := a.val.2)
        (by rw [← he]; exact a.property.2.1) h
      exact ((stop_gt _ _ u.hd a).not_ge (eq.le.trans le)).elim


private def low (n : u.S → ℕ) (c : Bool) (a : u.S) :=
  ∀ b : u.S, u.pt (b,c) = u.pt (a,c) → n a ≤ n b

private lemma lowPair (n : u.S → ℕ) (hi : Function.Injective n)
    {a b : u.S} {c : Bool} (h : u.pt (a,c) = u.pt (b,c))
    (hc : u.pt (a,c) ∈ u.D.crossings) (hne : a ≠ b) :
    u.low n c a ↔ ¬ u.low n c b := by
  have ne : a.val.1 ≠ b.val.1 := fun e => hne (u.unique a b c h e)
  have mem (d : u.S) : u.pt (d,c) ∈ u.D.edgeImage d.val.1 :=
    ⟨if c then u.endT d else d.val.2,rfl⟩
  have two := (u.hd.2 _ _ _ hc.1 ne (mem a) (h.symm ▸ mem b)).2.2.1
  constructor
  · intro ha hb
    exact hne (hi (le_antisymm (ha b h.symm) (hb a h)))
  intro hb d hd
  by_contra! lt
  have pick (y : u.S) (hy : u.pt (y,c) = u.pt (a,c)) : y = a ∨ y = b := by
    rcases two y.val.1 (hy ▸ mem y) with e | e
    · exact Or.inl (u.unique _ _ c hy e)
    · exact Or.inr (u.unique _ _ c (hy.trans h) e)
  rcases pick d hd with rfl | rfl
  · exact lt_irrefl _ lt
  apply hb
  intro y hy
  rcases pick y (hy.trans h.symm) with rfl | rfl
  · exact lt.le
  · exact le_rfl

/- The trit distinguishes an original vertex from the two possible
bijections between incoming and outgoing segments at a crossing.
The test is independent of which of the two strands is inspected. -/
private def tagAt (n : u.S → ℕ) (p : X u.σ) : Fin 3 :=
  if p ∈ u.D.crossings then
    if ∃ a b : u.S, u.pt (a,true) = p ∧ u.pt (b,false) = p ∧ a.val.1 = b.val.1 ∧
      (u.low n true a ↔ u.low n false b) then 1 else 2
  else 0

private lemma nonzero (n : u.S → ℕ) (p : X u.σ) :
    u.tagAt n p ≠ 0 ↔ p ∈ u.D.crossings := by
  unfold tagAt
  by_cases hc : p ∈ u.D.crossings
  · rw [if_pos hc]
    constructor
    · intro _
      exact hc
    · intro _
      split_ifs <;> decide
  · rw [if_neg hc]
    simp [hc]

private lemma alignment (n : u.S → ℕ) (hi : Function.Injective n)
    (a b : u.S) (hp : u.pt (a,true) = u.pt (b,false))
    (hc : u.pt (a,true) ∈ u.D.crossings) (he : a.val.1 = b.val.1) :
    u.tagAt n (u.pt (a,true)) = 1 ↔ (u.low n true a ↔ u.low n false b) := by
  unfold tagAt
  rw [if_pos hc]
  split
  · rename_i h
    obtain ⟨x,y,hx,hy,hxy,hl⟩ := h
    have hby := hp.symm.trans hy.symm
    by_cases e : a.val.1 = x.val.1
    · have ax := u.unique a x true hx.symm e
      have by' := u.unique b y false hby (he.symm.trans (e.trans hxy))
      rw [ax,by']
      exact iff_of_true rfl hl
    have ax := u.lowPair n hi hx.symm hc (fun t => e (congrArg (fun d : u.S => d.val.1) t))
    have by' := u.lowPair n hi hby (hp ▸ hc)
      (fun t => e (he.trans ((congrArg (fun d : u.S => d.val.1) t).trans hxy.symm)))
    rw [ax,by',hl]
    simp
  · rename_i h
    exact iff_of_false (by decide) (fun hl => h ⟨a,b,rfl,hp.symm,he,hl⟩)

private def vkey (n : u.H → ℕ) (p : ↥(range u.pt)) : Set ℕ :=
  {i | ∃ x, u.pt x = p.val ∧ n x = i}

private lemma vkeyInj (n : u.H → ℕ) (hi : Function.Injective n) :
    Function.Injective (u.vkey n) := by
  rintro ⟨p,x,rfl⟩ ⟨q,hq⟩ e
  have h : n x ∈ u.vkey n ⟨q,hq⟩ := by
    rw [← e]
    exact ⟨x,rfl,rfl⟩
  obtain ⟨y,hy,he⟩ := h
  exact Subtype.ext ((congrArg u.pt (hi he).symm).trans hy)

private def labelsAt (n : u.H → ℕ) :=
  table (4*k+4) (u.vkey n) (fun v => u.tagAt (fun a => n (a,false)) v.val)

private lemma labelsEq {v : Scene k} {n : u.H → ℕ} {m : v.H → ℕ}
    (hi : Function.Injective n) (hj : Function.Injective m)
    (e : u.H ≃ v.H) (hn : ∀ x, m (e x) = n x)
    (hp : ∀ x y, u.pt x = u.pt y ↔ v.pt (e x) = v.pt (e y))
    (ht : u.labelsAt n = v.labelsAt m) (x : u.H) :
    u.tagAt (fun a => n (a,false)) (u.pt x) =
      v.tagAt (fun a => m (a,false)) (v.pt (e x)) := by
  let := u.fin
  have eq (a : u.H) : u.vkey n ⟨u.pt a,mem_range_self _⟩ =
      v.vkey m ⟨v.pt (e a),mem_range_self _⟩ := by
    ext i
    constructor
    · rintro ⟨b,hb,rfl⟩
      exact ⟨e b,(hp b a).mp hb,hn b⟩
    · rintro ⟨b,hb,rfl⟩
      obtain ⟨b,rfl⟩ := e.surjective b
      exact ⟨b,(hp b a).mpr hb,(hn b).symm⟩
  have hr : range (u.vkey n) = range (v.vkey m) := by
    ext s
    constructor
    · rintro ⟨⟨_,a,rfl⟩,rfl⟩
      exact ⟨_,(eq a).symm⟩
    · rintro ⟨⟨_,b,rfl⟩,rfl⟩
      obtain ⟨a,rfl⟩ := e.surjective b
      exact ⟨_,eq a⟩
  unfold labelsAt at ht
  exact tableEq (u.vkeyInj n hi) (v.vkeyInj m hj) u.vertexCount hr ht _ _ (eq x)

private lemma railStart (r : Bool) (j : Fin (k+1)) :
    u.pt (u.railS r j,false) = u.V r j.castSucc := u.initial rfl
private lemma linkStart (i : Fin k) :
    u.pt (u.linkS i,false) = u.V false (pos i) := u.initial rfl

private lemma candidates (r : Bool) (j : Fin (k+1)) (a : u.S)
    (h : u.pt (a,false) = u.V r j.castSucc) :
    a = u.railS r j ∨ ∃ i : Fin k, r = false ∧ j = i.succ ∧ a = u.linkS i := by
  have hz := u.notStart a (by rw [h]; exact fun hc => hc.1 ⟨_,rfl⟩)
  rw [u.initial hz] at h
  have hv : a.val.1.val.1 = labels k (u.b,r,j.castSucc) := u.D.vertex.injective h
  have he : edgeOf u.σ (route u.σ a.val.1) = a.val.1 :=
    route_inj _ (route_edgeOf _ _)
  have hs : start (route u.σ a.val.1) = (u.b,r,j.castSucc) :=
    (labels k).injective ((route_ends _ _).1.trans hv)
  cases hr : route u.σ a.val.1 with
  | rail b s l =>
    rw [hr] at he hs
    simp only [start,Prod.mk.injEq,Fin.castSucc_inj] at hs
    obtain ⟨rfl,rfl,rfl⟩ := hs
    exact Or.inl (Subtype.ext (Prod.ext he.symm hz))
  | link b i =>
    rw [hr] at he hs
    simp only [start,Prod.mk.injEq] at hs
    obtain ⟨hb,hr',hj⟩ := hs
    subst b
    exact Or.inr ⟨i,hr'.symm,Fin.ext (by
        simpa [pos,Fin.val_castSucc] using congrArg Fin.val hj.symm),
      Subtype.ext (Prod.ext he.symm hz)⟩

private lemma distinct (i : Fin k) : u.railS false i.succ ≠ u.linkS i := by
  intro h
  have e : edgeOf u.σ (rail u.b false i.succ) = edgeOf u.σ (link u.b i) :=
    congrArg (fun a : u.S => a.val.1) h
  have := congrArg (route u.σ) e
  rw [route_edgeOf,route_edgeOf] at this
  cases this

private def orderBit (n : u.S → ℕ) (i : Fin k) :=
  decide (n (u.railS false i.succ) < n (u.linkS i))

end Scene


/- Compare two marked maps without choosing names for their vertices. -/
private structure Match (u v : Scene k) where
  e : u.H ≃ v.H
  n : u.S → ℕ
  m : v.S → ℕ
  hi : Function.Injective n
  hj : Function.Injective m
  dir : ∀ x, (e x).2 = x.2
  rev : ∀ x, e (flipD x) = flipD (e x)
  rank : ∀ a, m (e (a,false)).1 = n a
  ends : ∀ x y, u.pt x = u.pt y ↔ v.pt (e x) = v.pt (e y)
  tag : ∀ x, u.tagAt n (u.pt x) = v.tagAt m (v.pt (e x))
  ord : u.orderBit n = v.orderBit m
  root : ∀ r, e (u.railS r 0,false) = (v.railS r 0,false)

namespace Match
variable {u v : Scene k} (M : Match u v)

private def seg (a : u.S) := (M.e (a,false)).1

private lemma mapSeg (a : u.S) (c : Bool) : M.e (a,c) = (M.seg a,c) := by
  have h : M.e (a,false) = (M.seg a,false) := Prod.ext rfl (M.dir _)
  cases c
  · exact h
  · exact (M.rev (a,false)).trans (congrArg flipD h)

private lemma inj : Function.Injective M.seg := by
  intro a b h
  exact congrArg Prod.fst (M.e.injective ((M.mapSeg a false).trans
    (by rw [h,M.mapSeg])))

private lemma onto : Function.Surjective M.seg := by
  intro b
  obtain ⟨⟨a,c⟩,h⟩ := M.e.surjective (b,false)
  rw [M.mapSeg] at h
  exact ⟨a,congrArg Prod.fst h⟩

private lemma same (a b : u.S) (c d : Bool) :
    u.pt (a,c) = u.pt (b,d) ↔ v.pt (M.seg a,c) = v.pt (M.seg b,d) := by
  rw [M.ends,M.mapSeg,M.mapSeg]

private lemma cross (a : u.S) (c : Bool) :
    u.pt (a,c) ∈ u.D.crossings ↔ v.pt (M.seg a,c) ∈ v.D.crossings := by
  rw [← u.nonzero M.n,← v.nonzero M.m,M.tag,M.mapSeg]

private lemma low (a : u.S) (c : Bool) : u.low M.n c a ↔ v.low M.m c (M.seg a) := by
  have r (b) : M.m (M.seg b) = M.n b := M.rank b
  constructor
  · intro h b
    obtain ⟨b,rfl⟩ := M.onto b
    rw [r,r]
    exact fun e => h b ((M.same b a c c).mpr e)
  intro h b e
  rw [← r a,← r b]
  exact h _ ((M.same b a c c).mp e)

private lemma through (a b : u.S) (he : a.val.1 = b.val.1) (ht : u.endT a = b.val.2) :
    (M.seg a).val.1 = (M.seg b).val.1 := by
  have hp := u.consecutive he ht
  have hc : u.pt (a,true) ∈ u.D.crossings := by
    rw [hp]
    exact interior_cross _ _ b.property.2.1
      (by rw [← ht]; exact (lt_of_le_of_lt (show 0 ≤ a.val.2 from a.val.2.property.1) (stop_gt _ _ u.hd a)).ne')
      b.property.2.2.ne
  have hd := (M.cross a true).mp hc
  have hlt : v.endT (M.seg a) < 1 := lt_of_le_of_ne (v.endT (M.seg a)).property.2
    (fun h => hd.1 ⟨_,(v.terminal h).symm⟩)
  let y : v.S := ⟨((M.seg a).val.1,v.endT (M.seg a)),
    (M.seg a).property.1,stop_cut _ _ v.hd _,hlt⟩
  have hy : v.pt (M.seg a,true) = v.pt (y,false) := rfl
  have h₁ := u.alignment M.n M.hi a b hp hc he
  have h₂ := v.alignment M.m M.hj (M.seg a) y hy hd rfl
  rw [M.tag,M.mapSeg,M.low,M.low] at h₁
  have eq : v.low M.m false (M.seg b) ↔ v.low M.m false y := by
    clear * - h₁ h₂
    tauto
  have hpb := (M.same a b true false).mp hp
  have ey : M.seg b = y := by
    by_contra ne
    have no := v.lowPair M.m M.hj (hpb.symm.trans hy) (hpb ▸ hd) ne
    clear * - eq no
    tauto
  rw [ey]

private def Rel (p : X u.σ) (q : X v.σ) := ∃ x, u.pt x = p ∧ v.pt (M.e x) = q

private lemma unique {p : X u.σ} {q r : X v.σ} (h : M.Rel p q) (g : M.Rel p r) :
    q = r := by
  obtain ⟨x,hx,ex⟩ := h
  obtain ⟨y,hy,ey⟩ := g
  exact ex.symm.trans (((M.ends x y).mp (hx.trans hy.symm)).trans ey)

private lemma finish (a : u.S) (hz : a.val.2 = 0) :
    M.Rel (u.D.vertex a.val.1.val.2) (v.D.vertex (M.seg a).val.1.val.2) := by
  have prop := u.carry a.val.1 (fun b => (M.seg b).val.1 = (M.seg a).val.1)
    (by
      intro b hb ht
      have eq : b = a := Subtype.ext (Prod.ext hb (ht.trans hz.symm))
      rw [eq])
    (fun b c hb hc ht ih => (M.through b c (hb.trans hc.symm) ht).symm.trans ih)
  obtain ⟨b,hb,ht⟩ := u.prev _ a.property.1 1 (cuts_one _ _ _) zero_lt_one
  have hn : u.pt (b,true) ∉ u.D.crossings := fun h => h.1 ⟨_,(u.terminal ht).symm⟩
  have ht' := v.notEnd (M.seg b) (mt (M.cross b true).mpr hn)
  exact ⟨(b,true),by rw [u.terminal ht,hb],by rw [M.mapSeg,v.terminal ht',prop b hb]⟩

private lemma start {p : X u.σ} {q : X v.σ} (h : M.Rel p q)
    (a : u.S) (ha : u.pt (a,false) = p) : v.pt (M.seg a,false) = q := by
  apply M.unique _ h
  exact ⟨(a,false),ha,by rw [M.mapSeg]⟩

private lemma fork (i : Fin k) (h : M.Rel (u.V false (pos i)) (v.V false (pos i))) :
    M.seg (u.railS false i.succ) = v.railS false i.succ ∧
    M.seg (u.linkS i) = v.linkS i := by
  have choices (a : u.S) (ha : u.pt (a,false) = u.V false (pos i)) :
      M.seg a = v.railS false i.succ ∨ M.seg a = v.linkS i := by
    rcases v.candidates false i.succ _ (M.start h a ha) with e | ⟨j,_,ej,e⟩
    · exact Or.inl e
    · have eq : i = j := Fin.succ_injective _ ej
      subst j
      exact Or.inr e
  have nr := M.inj.ne (u.distinct i)
  rcases choices _ (u.railStart false i.succ) with r | r <;>
    rcases choices _ (u.linkStart i) with l | l
  · exact (nr (r.trans l.symm)).elim
  · exact ⟨r,l⟩
  · have ord := congrFun M.ord i
    have rank (a) : M.m (M.seg a) = M.n a := M.rank a
    simp only [Scene.orderBit,← rank,r,l,decide_eq_decide] at ord
    exact ((lt_or_gt_of_ne (M.hj.ne (v.distinct i))).elim
      (fun t => t.not_ge (ord.mpr t).le) (fun t => t.not_ge (ord.mp t).le)).elim
  · exact (nr (r.trans l.symm)).elim

private lemma row (r : Bool) (j : Fin (k+2)) : M.Rel (u.V r j) (v.V r j) := by
  induction j using Fin.induction with
  | zero =>
    exact ⟨(u.railS r 0,false),u.railStart r 0,by rw [M.root]; exact v.railStart r 0⟩
  | succ j ih =>
    have e : M.seg (u.railS r j) = v.railS r j := by
      rcases v.candidates r j _ (M.start ih _ (u.railStart r j)) with e | ⟨i,rfl,rfl,_⟩
      · exact e
      · exact (M.fork i ih).1
    have h := M.finish (u.railS r j) rfl
    rw [e] at h
    exact h

include M in
private lemma recover : u.σ = v.σ := by
  ext i
  have h := M.finish (u.linkS i) rfl
  rw [(M.fork i (M.row false (pos i))).2] at h
  have eq : v.V true (pos (u.σ i)) = v.V true (pos (v.σ i)) :=
    M.unique (M.row true (pos (u.σ i))) h
  have he : (v.b,true,pos (u.σ i)) = (v.b,true,pos (v.σ i)) :=
    (labels k).injective (v.D.vertex.injective eq)
  simpa [pos,Fin.ext_iff] using he

end Match


private lemma moves [Finite A] {P : Equiv.Perm A} {Q : Equiv.Perm B}
    (e : A ≃ B) (he : ∀ x, e (P x) = Q (e x)) {x y : A} (h : P.SameCycle x y) :
    Q.SameCycle (e x) (e y) := by
  obtain ⟨i,rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction i with
  | zero => simpa using Equiv.Perm.SameCycle.refl Q (e x)
  | succ i ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,he]
    exact ih.apply_right

private structure Model (k : ℕ) where
  u : Scene k
  p : Plan u.S k
  rot : Rotation u.pt p.rot
  z : p.z = (u.railS false 0,false)

private abbrev Head (k : ℕ) := Fin (8*k+1) × Fin (16*k)
private abbrev Decor (k : ℕ) := (Fin (4*k+4) → Fin 3) × (Fin k → Bool)
private abbrev Raw (k : ℕ) :=
  Head k × Bits k × (Fin (k/2) → Fin (16*k)) × Decor k

private def Model.raw [Nonempty (Fin (16*k))] (a : Model k) : Raw k :=
  ((⟨Nat.card a.u.S,Nat.lt_succ_of_le a.p.size⟩,a.p.addr (a.u.railS true 0,false)),
   a.p.bits,table (k/2) a.p.key a.p.extra,a.u.labelsAt a.p.c.num,
   a.u.orderBit (fun x => a.p.c.num (x,false)))

private lemma Model.determined [Nonempty (Fin (16*k))] (a b : Model k)
    (h : a.raw = b.raw) : a.u.σ = b.u.σ := by
  let := a.u.fin
  let := b.u.fin
  simp only [Model.raw,Prod.mk.injEq] at h
  obtain ⟨⟨hm,hw⟩,hb,he,ht,ho⟩ := h
  obtain ⟨e,hn,hz,hd,hr,hp⟩ := Plan.compare (p := a.p) (q := b.p)
    (congrArg Fin.val hm) hb he
  have ends (x y : a.u.H) : a.u.pt x = a.u.pt y ↔ b.u.pt (e x) = b.u.pt (e y) := by
    rw [← a.rot x y,← b.rot (e x) (e y)]
    constructor
    · exact moves e hp
    intro hy
    have inv (z : b.u.H) : e.symm (b.p.rot z) = a.p.rot (e.symm z) := by
      apply e.injective
      rw [e.apply_symm_apply,hp,e.apply_symm_apply]
    simpa only [e.symm_apply_apply] using moves e.symm inv hy
  exact Match.recover (u := a.u) (v := b.u)
    { e := e
      n := fun x => a.p.c.num (x,false)
      m := fun x => b.p.c.num (x,false)
      hi := fun _ _ q => congrArg Prod.fst (a.p.c.inj q)
      hj := fun _ _ q => congrArg Prod.fst (b.p.c.inj q)
      dir := hd
      rev := hr
      rank := by
        intro x
        have eq : ((e (x,false)).1,false) = e (x,false) := Prod.ext rfl (hd (x,false)).symm
        rw [eq,hn]
      ends := ends
      tag := a.u.labelsEq a.p.c.inj b.p.c.inj e hn ends ht
      ord := ho
      root := by
        intro r
        cases r
        · rw [← a.z,← b.z,hz]
        · exact b.p.c.inj ((hn _).trans (congrArg Fin.val hw)) }

/- Repack the fields by cardinality. The two rail roots need one
extra dart address, as the first root starts both tours. -/
private lemma headSize :
    Fintype.card (Head k) ≤ Fintype.card (Fin 3 → Fin (8*k+1)) := by
  simp only [Head,Fintype.card_prod,Fintype.card_fin,Fintype.card_fun]
  rw [pow_succ,mul_comm ((8*k+1)^2)]
  apply Nat.mul_le_mul_left
  nlinarith [Nat.zero_le (k^2)]

private lemma bitSize : Fintype.card (Bits k) ≤ Fintype.card (Fin (64*k) → Bool) := by
  simp only [Bits,Fintype.card_prod,Fintype.card_bool,Fintype.card_fun,Fintype.card_fin]
  rw [show 2 * (2 * (2 * 2)) = (2:ℕ)^4 by decide,← pow_mul,← mul_assoc]
  exact le_rfl

private lemma decorSize (hk : 4 ≤ k) :
    Fintype.card (Decor k) ≤ Fintype.card
      ((Fin (2*k) → Fin 3) × Fin 4 × (Fin (3*k+2) → Fin 3)) := by
  simp only [Decor,Fintype.card_prod,Fintype.card_bool,Fintype.card_fun,Fintype.card_fin]
  have aux (j : ℕ) (hj : 4 ≤ j) : 3^2 * 2^j ≤ 4 * 3^j := by
    induction j,hj using Nat.le_induction with
    | base => decide
    | succ j _ ih =>
      rw [pow_succ 2 j,pow_succ 3 j,← mul_assoc,← mul_assoc]
      exact Nat.mul_le_mul ih (by decide)
  calc
    _ = 3^(4*k+2) * (3^2 * 2^k) := by rw [← mul_assoc,← pow_add]
    _ ≤ 3^(4*k+2) * (4 * 3^k) := Nat.mul_le_mul_left _ (aux k hk)
    _ = _ := by
      rw [mul_left_comm _ 4,mul_left_comm (3^(2*k)) 4,← pow_add,← pow_add]
      congr 2
      omega

private def packRaw (hk : 4 ≤ k) : Raw k ↪ Code k :=
  let f : Head k ↪ (Fin 3 → Fin (8*k+1)) :=
    (Function.Embedding.nonempty_of_card_le headSize).some
  let g : Bits k ↪ (Fin (64*k) → Bool) :=
    (Function.Embedding.nonempty_of_card_le bitSize).some
  let j : Decor k ↪ ((Fin (2*k) → Fin 3) × Fin 4 × (Fin (3*k+2) → Fin 3)) :=
    (Function.Embedding.nonempty_of_card_le (decorSize hk)).some
  ⟨fun x => (f x.1,g x.2.1,x.2.2.1,j x.2.2.2),by
    rintro ⟨a,b,c,d⟩ ⟨a',b',c',d'⟩ h
    simp only [Prod.mk.injEq,EmbeddingLike.apply_eq_iff_eq] at h
    exact Prod.ext h.1 (Prod.ext h.2.1 (Prod.ext h.2.2.1 h.2.2.2))⟩

private def Good (k : ℕ) : Set (Perm k) :=
  {σ | ∃ D : Draw σ, ∃ hd : D.IsProper, ∃ b : Bool,
    D.crossings.ncard ≤ 2*k ∧ Disjoint (D.partImage colour false) (D.partImage colour true) ∧
    Nat.card (Seg σ D b) ≤ 8*k ∧ Cheap σ D hd b}

private lemma present (hk : 4 ≤ k) (x : Good k) :
    ∃ a : Model k, a.u.σ = x.val := by
  rcases x with ⟨σ,D,hd,b,hc,_,hm,R,hr,hg⟩
  let u : Scene k := ⟨σ,D,hd,b,hc⟩
  let := u.fin
  obtain ⟨p,hp,hz⟩ := planExists (A := u.S) R (u.railS false 0,false)
    (u.connected hk R hr) hm hg
  exact ⟨⟨u,p,by rw [hp]; exact hr,hz⟩,rfl⟩

private lemma bound (k : ℕ) (hk : 4 ≤ k) : EncodingBound k := by
  let : Nonempty (Fin (16*k)) := ⟨⟨0,by omega⟩⟩
  let encode (x : Good k) := packRaw hk (present hk x).choose.raw
  have inj : Function.Injective encode := by
    intro x y h
    exact Subtype.ext ((present hk x).choose_spec.symm.trans
      ((Model.determined _ _ ((packRaw hk).injective h)).trans (present hk y).choose_spec))
  let decode (c : Code k) : Perm k :=
    if h : ∃ x, encode x = c then h.choose.val else 1
  refine ⟨decode,?_⟩
  intro σ D hd b hc hs hm hg
  let x : Good k := ⟨σ,D,hd,b,hc,hs,hm,hg⟩
  have h : ∃ y, encode y = encode x := ⟨x,rfl⟩
  refine ⟨encode x,?_⟩
  change decode (encode x) = x.val
  unfold decode
  rw [dif_pos h,inj h.choose_spec]

end
end EncodingProof

theorem encodingBound_proved : EncodingBound N := by
  apply EncodingProof.bound
  have hpow : ∀ e : ℕ, 2 ≤ e → 4 ≤ 2 ^ e := by
    intro e he
    have h : 2 ^ 2 ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
    exact le_trans (by norm_num : 4 ≤ 2 ^ 2) h
  exact hpow 512 (by norm_num)

end Bands
end Part2

section Part3
namespace Bands
namespace GridProof

open Set
noncomputable section
open Classical

private def mod4 (n : ℕ) : Fin 4 := Fin.ofNat 4 n

private lemma mod4_add (a b : ℕ) : mod4 (a + b) = mod4 a + mod4 b := by
  ext
  simp [mod4, Fin.val_add, Nat.add_mod]

private lemma invariant {D Y : Type} [Finite D] {r : Equiv.Perm D} {f : D → Y}
    (h : ∀ d, f (r d) = f d) {d e : D} (he : r.SameCycle d e) : f d = f e := by
  obtain ⟨n,rfl⟩ := he.exists_nat_pow_eq
  clear he
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, h, ← ih]

-- Directions in clockwise order are east, south, west, north.
private lemma rotate {D : Type} [Finite D] (s : D → E) (a : D → Fin 4)
    (inj : ∀ d e, s d = s e → a d = a e → d = e) :
    ∃ r : Equiv.Perm D, (∀ d e, r.SameCycle d e ↔ s d = s e) ∧
      ∀ d e, s d = s e → a d + 1 = a e → r d = e := by
  have gap (i j : Fin 4) : ∃ n : ℕ, i + (mod4 n + 1) = j := by
    have h : ∀ i j : Fin 4, ∃ n : Fin 4, i + (n + 1) = j := by decide
    obtain ⟨n,hn⟩ := h i j
    refine ⟨n.val, ?_⟩
    have e : mod4 n.val = n := by
      ext
      simp [mod4]
    rw [e]
    exact hn
  let R (d : D) (n : ℕ) (e : D) := s d = s e ∧ a d + (mod4 n + 1) = a e
  have ex (d : D) : ∃ n, ∃ e, R d n e := by
    obtain ⟨n,h⟩ := gap (a d) (a d)
    exact ⟨n,d,rfl,h⟩
  let m (d : D) := Nat.find (ex d)
  choose f hf using (show ∀ d, ∃ e, R d (m d) e from fun d => Nat.find_spec (ex d))
  have reach (P : D → Prop) (step : ∀ d, P d → P (f d)) (n : ℕ) :
      ∀ d e, R d n e → P (f d) → P e := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro d e he hp
      have hl : m d ≤ n := Nat.find_min' (ex d) ⟨e,he⟩
      rcases hl.eq_or_lt with h | h
      · have eq := inj (f d) e ((hf d).1.symm.trans he.1)
          (by rw [← (hf d).2, h, he.2])
        exact eq ▸ hp
      · refine ih (n - (m d + 1)) (by omega) (f d) e
          ⟨(hf d).1.symm.trans he.1, ?_⟩ (step _ hp)
        rw [← (hf d).2, ← he.2]
        have hn : (m d + 1) + (n - (m d + 1)) = n := by omega
        have h1 : mod4 n = mod4 ((m d + 1) + (n - (m d + 1))) := by
          rw [hn]
        have hc : mod4 n = mod4 (m d) + 1 + mod4 (n - (m d + 1)) := by
          rw [h1, mod4_add, mod4_add]
          rfl
        rw [hc]
        ac_rfl
  have sur : Function.Surjective f := by
    intro e
    obtain ⟨n,h⟩ := gap (a e) (a e)
    exact reach (· ∈ range f) (fun d _ => ⟨d,rfl⟩) n e e ⟨rfl,h⟩ ⟨e,rfl⟩
  let r : Equiv.Perm D := Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr sur,sur⟩
  refine ⟨r, fun d e => ⟨invariant (r := r) (f := s) (fun x => (hf x).1.symm), ?_⟩, ?_⟩
  · intro h
    obtain ⟨n,hn⟩ := gap (a d) (a e)
    exact reach (r.SameCycle d) (fun _ h' => h'.apply_right) n d e ⟨h,hn⟩
      ((Equiv.Perm.SameCycle.refl r d).apply_right)
  · intro d e hs ha
    have h : m d ≤ 0 := Nat.find_min' (ex d) ⟨e,hs,by simpa [mod4] using ha⟩
    apply inj (f d) e ((hf d).1.symm.trans hs)
    rw [← (hf d).2, Nat.eq_zero_of_le_zero h]
    simpa [mod4] using ha

private structure Corners where
  sw : E
  se : E
  ne : E
  nw : E

private def rim (c : Corners) : Set E := {c.sw,c.se,c.ne,c.nw}

private def Arc {A : Type} (s : A × Bool → E) (a : A × Bool → Fin 4)
    (i : Fin 4) (x y : E) : Prop :=
  ∃ d, s d = x ∧ s (reverse A d) = y ∧ a d = i ∧ a (reverse A d) = i + 2

private def Boundary {A : Type} (s : A × Bool → E) (a : A × Bool → Fin 4)
    (c : Corners) : Prop :=
  Arc s a 0 c.sw c.se ∧ Arc s a 3 c.se c.ne ∧
  Arc s a 2 c.ne c.nw ∧ Arc s a 1 c.nw c.sw

private lemma faceCount {A Q : Type} [Finite A] [Fintype Q]
    (s : A × Bool → E) (a : A × Bool → Fin 4) (r : Equiv.Perm (A × Bool))
    (turn : ∀ d e, s d = s e → a d + 1 = a e → r d = e)
    (c : Q → Corners) (bd : ∀ q, Boundary s a (c q))
    (uniq : Function.Injective (fun q => (c q).se))
    (out : ∃ d, a d = 3 ∧ ∀ q, s d ≠ (c q).se) :
    Fintype.card Q + 1 ≤ cycles (r * reverse A) := by
  let g := r * reverse A
  have loop (q : Q) : ∃ d, s d = (c q).se ∧ a d = 3 ∧
      ∀ e, g.SameCycle d e → a e = 3 → d = e := by
    obtain ⟨⟨b,b₁,b₂,b₃,b₄⟩,⟨d,d₁,d₂,d₃,d₄⟩,⟨w,w₁,w₂,w₃,w₄⟩,⟨l,l₁,l₂,l₃,l₄⟩⟩ := bd q
    have hb : g b = d := turn _ _ (b₂.trans d₁.symm) (by rw [b₄,d₃]; rfl)
    have hd : g d = w := turn _ _ (d₂.trans w₁.symm) (by rw [d₄,w₃]; rfl)
    have hw : g w = l := turn _ _ (w₂.trans l₁.symm) (by rw [w₄,l₃]; rfl)
    have hl : g l = b := turn _ _ (l₂.trans b₁.symm) (by rw [l₄,b₃]; rfl)
    refine ⟨d,d₁,d₃,?_⟩
    intro e he ha
    have h : e = d ∨ e = w ∨ e = l ∨ e = b := by
      obtain ⟨n,rfl⟩ := he.exists_nat_pow_eq
      clear ha
      induction n with
      | zero => exact .inl rfl
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        rcases ih ⟨n, rfl⟩ with h | h | h | h <;> rw [h] <;> simp [hd,hw,hl,hb]
    rcases h with h | h | h | h
    · exact h.symm
    · rw [h,w₃] at ha; exact absurd ha (by decide)
    · rw [h,l₃] at ha; exact absurd ha (by decide)
    · rw [h,b₃] at ha; exact absurd ha (by decide)
  choose f hf using loop
  obtain ⟨o,ho,hn⟩ := out
  let p : Option Q → A × Bool := fun i => i.elim o f
  let u : Option Q → Quotient (Equiv.Perm.SameCycle.setoid g) := fun i => Quotient.mk _ (p i)
  have hi : Function.Injective u := by
    intro i j h
    have hh : g.SameCycle (p i) (p j) := Quotient.exact h
    cases i <;> cases j
    · rfl
    · rename_i j
      exact (hn j (by rw [← (hf j).2.2 o hh.symm ho, (hf j).1])).elim
    · rename_i i
      exact (hn i (by rw [← (hf i).2.2 o hh ho, (hf i).1])).elim
    · rename_i i j
      have e := (hf i).2.2 (f j) hh (hf j).2.1
      have se : (c i).se = (c j).se := by rw [← (hf i).1, ← (hf j).1, e]
      exact congrArg some (uniq se)
  have h := Nat.card_le_card_of_injective u hi
  rw [Nat.card_eq_fintype_card (α := Option Q), Fintype.card_option] at h
  exact h

private lemma build {A Q V : Type} [Fintype A] [Fintype Q] [Fintype V]
    (s : A × Bool → E) (a : A × Bool → Fin 4) (c : Q → Corners)
    (v : V → E) (vi : Function.Injective v) (vs : ∀ i, v i ∈ range s)
    (inj : ∀ d e, s d = s e → a d = a e → d = e)
    (bd : ∀ q, Boundary s a (c q)) (uniq : Function.Injective (fun q => (c q).se))
    (out : ∃ d, a d = 3 ∧ ∀ q, s d ≠ (c q).se)
    (conn : ∀ P : E → Prop, (∀ d, P (s d) ↔ P (s (reverse A d))) →
      ∀ d e, P (s d) ↔ P (s e)) :
    ∃ (G : Net) (z : Fin G.v → E), G.Joined univ ∧
      cost G.rot ≤ 1 + (Fintype.card A : ℤ) - Fintype.card V - Fintype.card Q ∧
      (∀ q, G.Joined (z ⁻¹' rim (c q))) ∧ ∀ q, rim (c q) ⊆ range z := by
  let t := (Fintype.equivFin A).symm.prodCongr (Equiv.refl Bool)
  let S := s ∘ t
  let D := a ∘ t
  have rev (d) : t (reverse _ d) = reverse A (t d) := rfl
  obtain ⟨r,hr,ht⟩ := rotate S D (fun d e h k => t.injective (inj _ _ h k))
  have bd' (q) : Boundary S D (c q) := by
    have tr {i x y} : Arc s a i x y → Arc S D i x y := by
      rintro ⟨d,h⟩
      exact ⟨t.symm d, by simpa only [S,D,Function.comp_apply,rev,t.apply_symm_apply] using h⟩
    exact ⟨tr (bd q).1,tr (bd q).2.1,tr (bd q).2.2.1,tr (bd q).2.2.2⟩
  have fc := faceCount S D r ht c bd' uniq (by
    obtain ⟨d,hd,h⟩ := out
    exact ⟨t.symm d, by simpa [D] using hd, by simpa [S] using h⟩)
  have vc : Fintype.card V ≤ cycles r := by
    choose f hf using (show ∀ i, ∃ d, s d = v i from vs)
    let u : V → Quotient (Equiv.Perm.SameCycle.setoid r) :=
      fun i => Quotient.mk _ (t.symm (f i))
    have hi : Function.Injective u := by
      intro i j h
      apply vi
      have e := (hr (t.symm (f i)) (t.symm (f j))).mp (Quotient.exact h)
      simpa [S,hf] using e
    simpa only [Nat.card_eq_fintype_card (α := V),cycles] using
      Nat.card_le_card_of_injective u hi
  let : Fintype (range S) := Fintype.ofFinite _
  let b := Fintype.equivFin (range S)
  let z := fun i => (b.symm i).val
  let src := fun d => b ⟨S d,d,rfl⟩
  have zi : Function.Injective z := Subtype.val_injective.comp b.symm.injective
  have zs (d) : z (src d) = S d := by simp [z,src]
  have onto : Function.Surjective src := by
    intro i
    obtain ⟨d,hd⟩ := (b.symm i).property
    exact ⟨d,zi ((zs d).trans hd)⟩
  let G : Net := ⟨Fintype.card (range S),Fintype.card A,src,r,
    fun d e => by rw [hr, ← zi.eq_iff, zs, zs],onto⟩
  refine ⟨G,z,?_,?_,?_,?_⟩
  · intro P step x _ y _ hx
    let U (p : E) := ∃ i, z i = p ∧ P i
    have hu (d) : U (S d) ↔ P (src d) := by
      change (∃ i, z i = S d ∧ P i) ↔ P (src d)
      constructor
      · rintro ⟨i,hi,h⟩
        have hz : z i = z (src d) := hi.trans (zs d).symm
        have e : i = src d := zi hz
        rw [e] at h
        exact h
      · intro h
        exact ⟨src d,zs d,h⟩
    have go (d) : P (src d) → P (src (reverse _ d)) :=
      step _ (mem_univ _) _ (mem_univ _) ⟨d,rfl,rfl⟩
    have st (d) : U (s d) ↔ U (s (reverse A d)) := by
      obtain ⟨d,rfl⟩ := t.surjective d
      rw [← rev]
      change U (S d) ↔ U (S (reverse _ d))
      rw [hu,hu]
      refine ⟨go d,?_⟩
      have back := go (reverse _ d)
      rcases d with ⟨i,b'⟩
      cases b' <;> exact back
    obtain ⟨d,rfl⟩ := onto x
    obtain ⟨e,rfl⟩ := onto y
    exact (hu e).mp ((conn U st (t d) (t e)).mp ((hu d).mpr hx))
  · change cost r ≤ _
    unfold cost
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]
    linarith only [show (Fintype.card V : ℤ) ≤ cycles r by exact_mod_cast vc,
      show (Fintype.card Q : ℤ) + 1 ≤ cycles (r * reverse _) by exact_mod_cast fc]
  · intro q P step x hx y hy hp
    let U (p : E) := ∃ i, z i = p ∧ P i
    have walk {i p w} (h : Arc S D i p w) (h₁ : p ∈ rim (c q)) (h₂ : w ∈ rim (c q)) :
        U p → U w := by
      obtain ⟨d,rfl,rfl,_⟩ := h
      rintro ⟨j,hj,hp'⟩
      have ej := zi (hj.trans (zs d).symm)
      subst j
      have j₁ : z (src d) ∈ rim (c q) := by rwa [zs]
      have j₂ : z (src (reverse _ d)) ∈ rim (c q) := by rwa [zs]
      exact ⟨_,zs (reverse _ d),step (src d) j₁ (src (reverse _ d)) j₂ ⟨d,rfl,rfl⟩ hp'⟩
    obtain ⟨h₁,h₂,h₃,h₄⟩ := bd' q
    have w₁ := walk h₁ (by simp [rim]) (by simp [rim])
    have w₂ := walk h₂ (by simp [rim]) (by simp [rim])
    have w₃ := walk h₃ (by simp [rim]) (by simp [rim])
    have w₄ := walk h₄ (by simp [rim]) (by simp [rim])
    have h : U (z x) := ⟨_,rfl,hp⟩
    simp only [mem_preimage,rim,mem_insert_iff,mem_singleton_iff] at hx hy
    have hsw : U (c q).sw := by
      rcases hx with e | e | e | e <;> rw [e] at h
      · exact h
      · exact w₄ (w₃ (w₂ h))
      · exact w₄ (w₃ h)
      · exact w₄ h
    have hy' : U (z y) := by
      rcases hy with e | e | e | e <;> rw [e]
      · exact hsw
      · exact w₁ hsw
      · exact w₂ (w₁ hsw)
      · exact w₃ (w₂ (w₁ hsw))
    obtain ⟨i,hi,hp'⟩ := hy'
    exact zi hi ▸ hp'
  · intro q p hp
    have start {i x y} (h : Arc S D i x y) : x ∈ range z := by
      obtain ⟨d,rfl,_⟩ := h
      exact ⟨_,zs d⟩
    obtain ⟨h₁,h₂,h₃,h₄⟩ := bd' q
    simp only [rim,mem_insert_iff,mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact start h₁
    · exact start h₂
    · exact start h₃
    · exact start h₄

variable {k : ℕ}
private abbrev Tile (k : ℕ) := Bool ⊕ Fin k

private structure Grid (k : ℕ) where
  σ : Perm k
  m : ℤ
  l : ℤ
  hm : 4 ≤ m
  hl : (4 * (k : ℤ) + 8) * m ≤ l

namespace Grid

variable (g : Grid k)

private lemma big : 8 * g.m ≤ g.l := by
  have h : 0 ≤ (k : ℤ) * g.m := mul_nonneg (by positivity) (by linarith [g.hm])
  linarith [g.hl]

private lemma pos : 0 < (g.m : ℝ) := by exact_mod_cast (show 0 < g.m by linarith [g.hm])

private def left : Tile k → ℤ
  | .inl _ => -g.l
  | .inr _ => -g.m + 1

private def right : Tile k → ℤ
  | .inl _ => g.l
  | .inr _ => 2 * g.m - 1

private def bot : Tile k → ℤ
  | .inl false => -g.l
  | .inl true => 6 * g.m + 1
  | .inr _ => 2 * g.m - 1

private def top : Tile k → ℤ
  | .inl false => 2 * g.m - 1
  | .inl true => g.l
  | .inr _ => 6 * g.m + 1

private def low : Tile k → ℤ
  | .inl b => g.bot (.inl b)
  | .inr _ => 2 * g.m

private def high : Tile k → ℤ
  | .inl b => g.top (.inl b)
  | .inr _ => 6 * g.m

private lemma width (t) : g.left t < g.right t := by
  cases t <;> simp only [left,right] <;> linarith [g.hm,g.big]

private lemma height (t) : g.bot t < g.top t := by
  rcases t with b | i
  · cases b <;> simp only [bot,top] <;> linarith [g.hm,g.big]
  · simp only [bot,top]
    linarith [g.hm]

private lemma rows (t) : g.bot t ≤ g.low t ∧ g.low t ≤ g.high t ∧ g.high t ≤ g.top t := by
  rcases t with b | i
  · exact ⟨le_rfl,(g.height (.inl b)).le,le_rfl⟩
  · simp only [low,high,bot,top]
    exact ⟨by linarith,by linarith [g.hm],by linarith⟩

private abbrev V := Σ t : Tile k, Icc (g.left t) (g.right t) × Icc (g.low t) (g.high t)
private abbrev H := Σ t : Tile k, Ico (g.left t) (g.right t) × Icc (g.low t) (g.high t)
private abbrev W := Σ t : Tile k, Icc (g.left t) (g.right t) × Ico (g.bot t) (g.top t)
private abbrev Q := Σ t : Tile k, Ico (g.left t) (g.right t) × Ico (g.bot t) (g.top t)
private abbrev Ed := g.H ⊕ g.W

private lemma euler :
    (Fintype.card g.V : ℤ) - Fintype.card g.Ed + Fintype.card g.Q = 2 - (k : ℤ) := by
  have localCount (t : Tile k) :
      (Fintype.card (Icc (g.left t) (g.right t) × Icc (g.low t) (g.high t)) : ℤ) -
      (Fintype.card (Ico (g.left t) (g.right t) × Icc (g.low t) (g.high t)) +
       (Fintype.card (Icc (g.left t) (g.right t) × Ico (g.bot t) (g.top t)) : ℤ)) +
       Fintype.card (Ico (g.left t) (g.right t) × Ico (g.bot t) (g.top t)) =
        Sum.elim (fun _ : Bool => (1 : ℤ)) (fun _ : Fin k => -1) t := by
    have hw := g.width t
    have hy := (g.rows t).2.1
    simp only [Fintype.card_prod,Nat.cast_mul,
      Int.card_fintype_Icc_of_le (a := g.left t) (b := g.right t) (by linarith),
      Int.card_fintype_Icc_of_le (a := g.low t) (b := g.high t) (by linarith),
      Int.card_fintype_Ico_of_le (a := g.left t) (b := g.right t) hw.le,
      Int.card_fintype_Ico_of_le (a := g.bot t) (b := g.top t) (g.height t).le]
    cases t <;> simp only [low,high,bot,top,Sum.elim_inl,Sum.elim_inr] <;> ring
  simp only [V,Ed,H,W,Q,Fintype.card_sum,Fintype.card_sigma,Nat.cast_add,Nat.cast_sum,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  simp_rw [localCount]
  simp [Fintype.sum_sum_type,sub_eq_add_neg]

private def f : Tile k → ℝ → ℝ → E
  | .inl _, x, y => flat (x / g.m) (y / g.m)
  | .inr i, x, y => strip g.σ i (x / g.m) (y / g.m)

private def pt (t : Tile k) (x y : ℤ) := g.f t x y

private lemma fy (t x y) : (g.f t x y).2.1 = y / g.m := by cases t <;> rfl

private lemma fx (t x z y) (h : g.f t x y = g.f t z y) : x = z := by
  have e := congrArg Prod.fst h
  cases t <;> simp [f,flat,strip] at e <;> exact (div_left_inj' g.pos.ne').mp e

private lemma laneX (i : Fin k) {x : ℝ}
    (hx : x ∈ Icc ((g.left (.inr i) : ℤ) : ℝ) (g.right (.inr i))) :
    x / g.m ∈ Ioo (-1 : ℝ) 2 := by
  simp only [left,right,mem_Icc,Int.cast_add,Int.cast_neg,Int.cast_one,Int.cast_sub,
    Int.cast_mul,Int.cast_ofNat] at hx
  exact ⟨(lt_div_iff₀ g.pos).mpr (by linarith [hx.1]),
    (div_lt_iff₀ g.pos).mpr (by linarith [hx.2])⟩

private def Inside (t : Tile k) (x y : ℝ) : Prop :=
  x ∈ Icc (g.left t : ℝ) (g.right t) ∧ y ∈ Icc (g.bot t : ℝ) (g.top t)

private lemma mem {t x y} (h : g.Inside t x y) : g.f t x y ∈ region g.σ := by
  rcases t with b | i
  · apply flat_mem
    cases b
    · left
      have hy := h.2.2
      simp only [top,Int.cast_sub,Int.cast_one,Int.cast_mul,Int.cast_ofNat] at hy
      exact (div_lt_iff₀ g.pos).mpr (by linarith)
    · right
      have hy := h.2.1
      simp only [bot,Int.cast_add,Int.cast_one,Int.cast_mul,Int.cast_ofNat] at hy
      exact (lt_div_iff₀ g.pos).mpr (by linarith)
  · exact strip_mem _ _ (g.laneX i h.1) _

private def shift (i : Fin k) : ℤ := 4 * ((i.val : ℤ) + 1) * g.m

private lemma shifted (i j : Fin k) {x : ℤ}
    (hx : x ∈ Icc (g.left (.inr i)) (g.right (.inr i))) (b : Bool) :
    x + g.shift j ∈ Icc (g.left (.inl b)) (g.right (.inl b)) := by
  have h : (j.val : ℤ) + 1 ≤ k := by exact_mod_cast (show j.val + 1 ≤ k from j.isLt)
  have hm : 0 ≤ g.m := by linarith [g.hm]
  have h₁ := mul_le_mul_of_nonneg_right h hm
  have h₂ := mul_nonneg (show (0 : ℤ) ≤ j.val by positivity) hm
  simp only [left,right,mem_Icc] at hx ⊢
  unfold shift
  constructor <;> linarith [g.big,g.hl,hx.1,hx.2]

private lemma seam (i : Fin k) (b : Bool) (x : ℝ) :
    g.f (.inr i) x (if b then (g.top (.inr i) : ℝ) else g.bot (.inr i)) =
    g.f (.inl b) (x + g.shift (if b then g.σ i else i))
      (if b then (g.top (.inr i) : ℝ) else g.bot (.inr i)) := by
  have hs (j : Fin k) : (x + g.shift j) / g.m = base j + x / g.m := by
    unfold base shift
    push_cast
    rw [add_div,mul_div_cancel_right₀ _ g.pos.ne',add_comm]
  cases b
  · have h : (g.bot (.inr i) : ℝ) / g.m ≤ 2 := by
      apply (div_le_iff₀ g.pos).mpr
      simp [bot]
    simp only [Bool.false_eq_true,if_false,f,strip,flat,center_lo g.σ i h,
      tag_zero i (Or.inl h),hs]
  · have h : 6 ≤ (g.top (.inr i) : ℝ) / g.m := by
      apply (le_div_iff₀ g.pos).mpr
      simp [top]
    simp only [↓reduceIte,f,strip,flat,center_hi g.σ i h,tag_zero i (Or.inr h),hs]

private def Cross (t u : Tile k) (x z y : ℝ) : Prop :=
  ((y = g.bot t ∧ y = g.top u) ∨ (y = g.top t ∧ y = g.bot u)) ∧
  (y ∉ Icc (g.low t : ℝ) (g.high t) ∨ y ∉ Icc (g.low u : ℝ) (g.high u)) ∧
  ∃ n : ℤ, z = x + n ∧ ∀ a : ℝ, g.f t a y = g.f u (a + n) y

private lemma mixed (i : Fin k) (b : Bool) {x z y}
    (h : g.Inside (.inr i) x y) (j : g.Inside (.inl b) z y)
    (e : g.f (.inr i) x y = g.f (.inl b) z y) :
    g.Cross (.inr i) (.inl b) x z y := by
  have hy : y = if b then (g.top (.inr i) : ℝ) else g.bot (.inr i) := by
    cases b
    · exact le_antisymm j.2.2 h.2.1
    · exact le_antisymm h.2.2 j.2.1
  have hs (a : ℝ) : g.f (.inr i) a y =
      g.f (.inl b) (a + g.shift (if b then g.σ i else i)) y := by
    rw [hy]
    exact g.seam i b a
  refine ⟨?_,.inl ?_,g.shift (if b then g.σ i else i),g.fx _ _ _ _ (e.symm.trans (hs x)),hs⟩
  · cases b
    · exact .inl ⟨hy,hy⟩
    · exact .inr ⟨hy,hy⟩
  · rw [hy]
    intro hc
    cases b
    · have h' := hc.1
      simp only [low,bot,Bool.false_eq_true,if_false] at h'
      push_cast at h'
      linarith
    · have h' := hc.2
      simp only [high,top,↓reduceIte] at h'
      push_cast at h'
      linarith

private lemma comparePts {t u x z y} (h : g.Inside t x y) (j : g.Inside u z y)
    (e : g.f t x y = g.f u z y) : (t = u ∧ x = z) ∨ g.Cross t u x z y := by
  by_cases eq : t = u
  · subst u
    exact .inl ⟨rfl,g.fx _ _ _ _ e⟩
  right
  rcases t with b | i <;> rcases u with c | l
  · have hm := g.pos
    have h₁ := h.2
    have h₂ := j.2
    cases b <;> cases c <;> first | exact (eq rfl).elim |
      (simp only [mem_Icc,bot,top] at h₁ h₂; push_cast at h₁ h₂; exfalso; linarith)
  · obtain ⟨d,r,n,hn,hs⟩ := g.mixed l b j h e.symm
    refine ⟨d.elim (fun a => .inr ⟨a.2,a.1⟩) (fun a => .inl ⟨a.2,a.1⟩),
      r.elim Or.inr Or.inl, -n, ?_, ?_⟩
    · rw [hn,Int.cast_neg]; ring
    · intro a
      rw [hs,Int.cast_neg,show a + -(n : ℝ) + n = a by ring]
  · exact g.mixed i c h j e
  · have hi := lane_closed g.σ (strip_lane g.σ i (g.laneX i h.1) (y / g.m))
    have hj := lane_closed g.σ (strip_lane g.σ l (g.laneX l j.1) (y / g.m))
    change g.f (.inr i) x y ∈ closedLane g.σ i at hi
    rw [e] at hi
    exact (eq (congrArg Sum.inr (unique_lane g.σ hi hj))).elim

private def Valid (t : Tile k) (x y : ℤ) : Prop :=
  x ∈ Icc (g.left t) (g.right t) ∧ y ∈ Icc (g.bot t) (g.top t)

private lemma validCast {t x y} (h : g.Valid t x y) : g.Inside t x y := by
  exact ⟨⟨Int.cast_le.mpr h.1.1,Int.cast_le.mpr h.1.2⟩,
    Int.cast_le.mpr h.2.1,Int.cast_le.mpr h.2.2⟩

private lemma separate {t u x y z w} (h : g.Valid t x y) (j : g.Valid u z w)
    (e : g.pt t x y = g.pt u z w)
    (r : (y < g.top t ∧ w < g.top u) ∨ (g.bot t < y ∧ g.bot u < w) ∨
      (y ∈ Icc (g.low t) (g.high t) ∧ w ∈ Icc (g.low u) (g.high u))) :
    t = u ∧ x = z ∧ y = w := by
  unfold pt at e
  have ey := congrArg (fun p : E => p.2.1) e
  change (g.f t x y).2.1 = (g.f u z w).2.1 at ey
  rw [fy,fy,div_left_inj' g.pos.ne'] at ey
  have yw : y = w := by exact_mod_cast ey
  subst w
  rcases g.comparePts (g.validCast h) (g.validCast j) e with ⟨a,b⟩ | ⟨d,c,_⟩
  · exact ⟨a,by exact_mod_cast b,rfl⟩
  exfalso
  rcases r with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | r
  · rcases d with d | d
    · exact h₂.ne (by exact_mod_cast d.2)
    · exact h₁.ne (by exact_mod_cast d.1)
  · rcases d with d | d
    · exact h₁.ne' (by exact_mod_cast d.1)
    · exact h₂.ne' (by exact_mod_cast d.2)
  · simp only [mem_Icc] at r c
    exact c.elim (fun a => a (by exact_mod_cast r.1)) (fun a => a (by exact_mod_cast r.2))

private lemma canon {t x y} (h : x ∈ Icc (g.left t) (g.right t))
    (j : y ∈ Icc (g.low t) (g.high t)) : g.Valid t x y :=
  ⟨h,(g.rows t).1.trans j.1,j.2.trans (g.rows t).2.2⟩

private def vtx (p : g.V) := g.pt p.1 p.2.1 p.2.2

private def east (p : g.H) (b : Bool) :=
  g.pt p.1 (p.2.1.val + if b then 1 else 0) p.2.2

private def north (p : g.W) (b : Bool) :=
  g.pt p.1 p.2.1 (p.2.2.val + if b then 1 else 0)

private def source (d : g.Ed × Bool) := Sum.elim g.east g.north d.1 d.2

private def dir (d : g.Ed × Bool) : Fin 4 :=
  Sum.elim (fun _ => if d.2 then 2 else 0) (fun _ => if d.2 then 1 else 3) d.1

private lemma vInj : Function.Injective g.vtx := by
  rintro ⟨t,⟨x,h⟩,⟨y,j⟩⟩ ⟨u,⟨z,l⟩,⟨w,m⟩⟩ e
  obtain ⟨rfl,rfl,rfl⟩ := g.separate (g.canon h j) (g.canon l m) e (.inr (.inr ⟨j,m⟩))
  rfl

private lemma ends {a b x : ℤ} (h : x ∈ Ico a b) (c : Bool) :
    x + (if c then 1 else 0) ∈ Icc a b := by
  simp only [mem_Ico,mem_Icc] at *
  split <;> omega

private lemma eastInj (b) : Function.Injective (fun p => g.east p b) := by
  rintro ⟨t,⟨x,h⟩,⟨y,j⟩⟩ ⟨u,⟨z,l⟩,⟨w,m⟩⟩ e
  obtain ⟨rfl,he,rfl⟩ := g.separate (g.canon (ends h b) j) (g.canon (ends l b) m)
    e (.inr (.inr ⟨j,m⟩))
  obtain rfl := add_right_cancel he
  rfl

private lemma northInj (b) : Function.Injective (fun p => g.north p b) := by
  rintro ⟨t,⟨x,h⟩,⟨y,j⟩⟩ ⟨u,⟨z,l⟩,⟨w,m⟩⟩ e
  obtain ⟨rfl,rfl,he⟩ := g.separate (t := t) (u := u) ⟨h,ends j b⟩ ⟨l,ends m b⟩ e (by
    cases b
    · exact .inl ⟨by simpa using j.2,by simpa using m.2⟩
    · right; left
      change g.bot t < y + 1 ∧ g.bot u < w + 1
      exact ⟨by linarith [j.1],by linarith [m.1]⟩)
  obtain rfl := add_right_cancel he
  rfl

private lemma direction (d e) (hs : g.source d = g.source e) (ha : g.dir d = g.dir e) :
    d = e := by
  rcases d with ⟨p|p,b⟩ <;> rcases e with ⟨q|q,c⟩ <;> cases b <;> cases c <;>
    simp only [dir,Sum.elim_inl,Sum.elim_inr,Bool.false_eq_true,if_false,if_true] at ha <;>
    try exact absurd ha (by decide)
  · rw [g.eastInj false (show g.east p false = g.east q false from hs)]
  · rw [g.eastInj true (show g.east p true = g.east q true from hs)]
  · rw [g.northInj false (show g.north p false = g.north q false from hs)]
  · rw [g.northInj true (show g.north p true = g.north q true from hs)]

private lemma seamPt (i : Fin k) (b : Bool) (x : ℤ) :
    g.pt (.inr i) x (if b then g.top (.inr i) else g.bot (.inr i)) =
    g.pt (.inl b) (x + g.shift (if b then g.σ i else i))
      (if b then g.top (.inr i) else g.bot (.inr i)) := by
  have h := g.seam i b x
  cases b <;> simpa only [pt,Int.cast_add,Bool.false_eq_true,if_false,if_true] using h

private lemma horiz {t x y} (hx : x ∈ Ico (g.left t) (g.right t))
    (hy : y ∈ Icc (g.bot t) (g.top t)) :
    Arc g.source g.dir 0 (g.pt t x y) (g.pt t (x+1) y) := by
  have direct {u a b} (ha : a ∈ Ico (g.left u) (g.right u))
      (hb : b ∈ Icc (g.low u) (g.high u)) :
      Arc g.source g.dir 0 (g.pt u a b) (g.pt u (a+1) b) := by
    let p : g.H := ⟨u,⟨a,ha⟩,⟨b,hb⟩⟩
    exact ⟨(.inl p,false),by change g.pt u (a + 0) b = _; rw [add_zero],rfl,rfl,rfl⟩
  rcases t with b | i
  · exact direct hx hy
  by_cases hc : y ∈ Icc (g.low (.inr i)) (g.high (.inr i))
  · exact direct hx hc
  have edge : ∃ b : Bool, y = if b then g.top (.inr i) else g.bot (.inr i) := by
    simp only [mem_Icc,bot,top,low,high] at hy hc
    by_cases h : y = 2 * g.m - 1
    · exact ⟨false,h⟩
    · exact ⟨true,show y = 6 * g.m + 1 by omega⟩
  obtain ⟨b,rfl⟩ := edge
  rw [g.seamPt i b x,g.seamPt i b (x+1),add_right_comm x 1]
  apply direct
  · have h₁ := g.shifted i (if b then g.σ i else i) (x := x) ⟨hx.1,hx.2.le⟩ b
    have h₂ := g.shifted i (if b then g.σ i else i) (x := x+1)
      ⟨by linarith [hx.1],by exact Int.add_one_le_of_lt hx.2⟩ b
    exact ⟨h₁.1,by linarith [h₂.2]⟩
  · cases b <;> simp [low,high,top,bot] <;> linarith [g.big,g.hm]

private lemma vert {t x y} (hx : x ∈ Icc (g.left t) (g.right t))
    (hy : y ∈ Ico (g.bot t) (g.top t)) :
    Arc g.source g.dir 3 (g.pt t x y) (g.pt t x (y+1)) := by
  let p : g.W := ⟨t,⟨x,hx⟩,⟨y,hy⟩⟩
  exact ⟨(.inr p,false),by change g.pt t x (y + 0) = _; rw [add_zero],rfl,rfl,rfl⟩

private lemma revArc {i x y} (h : Arc g.source g.dir i x y) :
    Arc g.source g.dir (i+2) y x := by
  obtain ⟨⟨p,b⟩,h₁,h₂,h₃,h₄⟩ := h
  have hh : i + 2 + 2 = i := by fin_cases i <;> decide
  refine ⟨reverse _ (p,b),h₂,?_,h₄,?_⟩
  · cases b <;> exact h₁
  · rw [hh]; cases b <;> exact h₃

private lemma loEnd {a b x : ℤ} (h : x ∈ Ico a b) : x ∈ Icc a b := ⟨h.1,h.2.le⟩
private lemma hiEnd {a b x : ℤ} (h : x ∈ Ico a b) : x+1 ∈ Icc a b :=
  ⟨by linarith [h.1],Int.add_one_le_of_lt h.2⟩

private def corners (q : g.Q) : Corners :=
  let x := q.2.1.val
  let y := q.2.2.val
  ⟨g.pt q.1 x y,g.pt q.1 (x+1) y,g.pt q.1 (x+1) (y+1),g.pt q.1 x (y+1)⟩

private lemma boundary (q : g.Q) : Boundary g.source g.dir (g.corners q) := by
  rcases q with ⟨t,⟨x,h⟩,⟨y,j⟩⟩
  exact ⟨g.horiz h (loEnd j),g.vert (hiEnd h) j,
    g.revArc (g.horiz h (hiEnd j)),g.revArc (g.vert (loEnd h) j)⟩

private lemma uniqueSE : Function.Injective (fun q => (g.corners q).se) := by
  rintro ⟨t,⟨x,h⟩,⟨y,j⟩⟩ ⟨u,⟨z,l⟩,⟨w,m⟩⟩ e
  obtain ⟨rfl,he,rfl⟩ := g.separate (t := t) (u := u)
    ⟨hiEnd h,loEnd j⟩ ⟨hiEnd l,loEnd m⟩ e (.inl ⟨j.2,m.2⟩)
  obtain rfl := add_right_cancel he
  rfl

private lemma outer :
    ∃ d, g.dir d = 3 ∧ ∀ q, g.source d ≠ (g.corners q).se := by
  let t : Tile k := .inl false
  have h : g.left t ∈ Icc (g.left t) (g.right t) := ⟨le_rfl,(g.width t).le⟩
  have j : g.bot t ∈ Ico (g.bot t) (g.top t) := ⟨le_rfl,g.height t⟩
  obtain ⟨d,h₁,_,h₂,_⟩ := g.vert h j
  refine ⟨d,h₂,?_⟩
  rintro ⟨u,⟨x,l⟩,⟨y,m⟩⟩ e
  have eq := g.separate (t := t) (u := u) ⟨h,loEnd j⟩ ⟨hiEnd l,loEnd m⟩
    (h₁.symm.trans e) (.inl ⟨j.2,m.2⟩)
  have et := eq.1
  have ex := eq.2.1
  rw [et] at ex
  linarith [l.1]

private lemma incident (p : g.V) : g.vtx p ∈ range g.source := by
  rcases p with ⟨t,⟨x,h⟩,⟨y,j⟩⟩
  have hy := (g.canon h j).2
  change g.pt t x y ∈ range g.source
  rcases h.2.eq_or_lt with e | e
  · have hx : x-1 ∈ Ico (g.left t) (g.right t) := by
      have := g.width t
      rw [mem_Ico]; omega
    obtain ⟨d,_,hd,_⟩ := g.horiz hx hy
    exact ⟨reverse _ d,by simpa using hd⟩
  · obtain ⟨d,hd,_⟩ := g.horiz (t := t) (x := x) ⟨h.1,e⟩ hy
    exact ⟨_,hd⟩

private lemma line {a b : ℤ} (P : ℤ → Prop) (step : ∀ z ∈ Ico a b, P z ↔ P (z+1))
    (x : ℤ) (h : x ∈ Icc a b) : P x ↔ P a := by
  revert h
  refine Int.inductionOn' (motive := fun z => z ∈ Icc a b → (P z ↔ P a)) x a
    (fun _ => Iff.rfl) ?_ ?_
  · intro z hz ih h
    rw [← step z ⟨hz,by linarith [h.2]⟩]
    exact ih ⟨hz,by linarith [h.2]⟩
  · intro z hz _ h
    exfalso
    linarith [h.1]

private lemma connected (hk : 1 ≤ k) (P : E → Prop)
    (step : ∀ d, P (g.source d) ↔ P (g.source (reverse _ d))) (d e) :
    P (g.source d) ↔ P (g.source e) := by
  have arc {i x y} (h : Arc g.source g.dir i x y) : P x ↔ P y := by
    obtain ⟨a,rfl,rfl,_⟩ := h
    exact step a
  let R (t) := P (g.pt t (g.left t) (g.bot t))
  have block {t x y} (h : g.Valid t x y) : P (g.pt t x y) ↔ R t := by
    have hl : g.left t ∈ Icc (g.left t) (g.right t) := ⟨le_rfl,(g.width t).le⟩
    exact (line (fun a => P (g.pt t a y)) (fun _ ha => arc (g.horiz ha h.2)) x h.1).trans
      (line (fun b => P (g.pt t (g.left t) b)) (fun _ hb => arc (g.vert hl hb)) y h.2)
  have link (i : Fin k) (b : Bool) : R (.inr i) ↔ R (.inl b) := by
    have hx : g.left (.inr i) ∈ Icc (g.left (.inr i)) (g.right (.inr i)) :=
      ⟨le_rfl,(g.width _).le⟩
    let y := if b then g.top (.inr i) else g.bot (.inr i)
    have hy : y ∈ Icc (g.bot (.inr i)) (g.top (.inr i)) := by
      unfold y
      split
      · exact ⟨(g.height _).le,le_rfl⟩
      · exact ⟨le_rfl,(g.height _).le⟩
    refine (block (t := .inr i) (x := g.left (.inr i)) (y := y) ⟨hx,hy⟩).symm.trans ?_
    unfold y
    rw [g.seamPt]
    apply block
    refine ⟨g.shifted i _ hx b,?_⟩
    cases b <;> simp [top,bot] <;> linarith [g.big,g.hm]
  have common (t : Tile k) : R t ↔ R (.inl false) := by
    rcases t with b | i
    · let i : Fin k := ⟨0,hk⟩
      exact (link i b).symm.trans (link i false)
    · exact link i false
  have allD (a) : P (g.source a) ↔ R (.inl false) := by
    rcases a with ⟨⟨t,⟨x,h⟩,⟨y,j⟩⟩ | ⟨t,⟨x,h⟩,⟨y,j⟩⟩,b⟩
    · exact (block (g.canon (ends h b) j)).trans (common t)
    · exact (block (t := t) (x := x) (y := y + if b then 1 else 0)
        ⟨h,ends j b⟩).trans (common t)
  exact (allD d).trans (allD e).symm

private def unitI (a : ℤ) := Icc (a : ℝ) ((a : ℝ) + 1)

private def cell (q : g.Q) : Set (X g.σ) :=
  Subtype.val ⁻¹' ((fun p : ℝ × ℝ => g.f q.1 p.1 p.2) ''
    (unitI q.2.1 ×ˢ unitI q.2.2))

private lemma closed (q) : IsClosed (g.cell q) := by
  have hc : Continuous (fun p : ℝ × ℝ => g.f q.1 p.1 p.2) := by
    cases q.1 <;> simp only [f,flat,strip,center,mix,tag,bump] <;> fun_prop
  exact (((isCompact_Icc.prod isCompact_Icc).image hc).isClosed).preimage continuous_subtype_val

private lemma unitSub {l r a : ℤ} (ha : a ∈ Ico l r) :
    unitI a ⊆ Icc (l : ℝ) (r : ℝ) :=
  Icc_subset_Icc (by exact_mod_cast ha.1) (by exact_mod_cast (hiEnd ha).2)

private lemma inBox (q : g.Q) {x y} (hx : x ∈ unitI q.2.1) (hy : y ∈ unitI q.2.2) :
    g.Inside q.1 x y := ⟨unitSub q.2.1.property hx,unitSub q.2.2.property hy⟩

private lemma cornerMem (q : g.Q) {p} (hp : p ∈ rim (g.corners q)) :
    ∃ u ∈ g.cell q, u.val = p := by
  have mk {x y} (hx : x ∈ unitI q.2.1) (hy : y ∈ unitI q.2.2) :
      ∃ u ∈ g.cell q, u.val = g.f q.1 x y :=
    ⟨⟨_,g.mem (g.inBox q hx hy)⟩,⟨(x,y),⟨hx,hy⟩,rfl⟩,rfl⟩
  have h₁ (a : ℤ) : (a : ℝ) ∈ unitI a := ⟨le_rfl,by linarith⟩
  have h₂ (a : ℤ) : ((a+1 : ℤ) : ℝ) ∈ unitI a := by simp [unitI]
  simp only [rim,mem_insert_iff,mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact mk (h₁ _) (h₁ _)
  · exact mk (h₂ _) (h₁ _)
  · exact mk (h₂ _) (h₂ _)
  · exact mk (h₁ _) (h₂ _)

private lemma floorEnd {a : ℤ} {x : ℝ} (h : x ∈ unitI a) : ⌊x⌋ = a ∨ ⌊x⌋ = a+1 := by
  have lo := Int.le_floor.mpr h.1
  have hi : ⌊x⌋ ≤ a+1 := by
    have e := Int.floor_mono h.2
    simpa only [Int.floor_add_one,Int.floor_intCast] using e
  omega

private lemma roundMem (q : g.Q) {x y} (hx : x ∈ unitI q.2.1) (hy : y ∈ unitI q.2.2) :
    g.pt q.1 ⌊x⌋ ⌊y⌋ ∈ rim (g.corners q) := by
  rcases floorEnd hx with h | h <;> rcases floorEnd hy with j | j <;>
    simp [h,j,rim,corners]

-- Rounding down commutes with all translations on the two seams.
private lemma meet (q r) :
    (g.cell q ∩ g.cell r).Nonempty ↔ (rim (g.corners q) ∩ rim (g.corners r)).Nonempty := by
  constructor
  · rintro ⟨p,⟨⟨x,y⟩,⟨hx,hy⟩,h⟩,⟨⟨z,w⟩,⟨hz,hw⟩,j⟩⟩
    have e : g.f q.1 x y = g.f r.1 z w := h.trans j.symm
    have ey := congrArg (fun p : E => p.2.1) e
    change (g.f q.1 x y).2.1 = (g.f r.1 z w).2.1 at ey
    rw [fy,fy,div_left_inj' g.pos.ne'] at ey
    subst w
    refine ⟨_,g.roundMem q hx hy,?_⟩
    suffices he : g.pt q.1 ⌊x⌋ ⌊y⌋ = g.pt r.1 ⌊z⌋ ⌊y⌋ by
      rw [he]
      exact g.roundMem r hz hw
    rcases g.comparePts (g.inBox q hx hy) (g.inBox r hz hw) e with
      ⟨et,ex⟩ | ⟨d,_,n,en,hs⟩
    · dsimp only at ex
      rw [et,ex]
    · dsimp only at d en hs
      have fy' : (⌊y⌋ : ℝ) = y := by
        rcases d with d | d <;> rw [d.1,Int.floor_intCast]
      unfold pt
      rw [fy',en,Int.floor_add_intCast,Int.cast_add,hs]
  · rintro ⟨p,h,j⟩
    obtain ⟨x,hx,rfl⟩ := g.cornerMem q h
    obtain ⟨y,hy,e⟩ := g.cornerMem r j
    exact ⟨x,hx,Subtype.ext e ▸ hy⟩

private lemma locate {a b : ℤ} (h : a < b) {x : ℝ} (hx : x ∈ Icc (a : ℝ) (b : ℝ)) :
    ∃ i ∈ Ico a b, x ∈ unitI i := by
  rcases hx.2.eq_or_lt with e | e
  · refine ⟨b-1,by rw [mem_Ico]; omega,?_⟩
    rw [e,unitI,mem_Icc]
    push_cast
    constructor <;> linarith
  · exact ⟨⌊x⌋,⟨Int.le_floor.mpr hx.1,Int.floor_lt.mpr e⟩,
      Int.floor_le x,(Int.lt_floor_add_one x).le⟩

private lemma coverPt {p : X g.σ} {t x y} (h : g.Inside t x y) (e : g.f t x y = p.val) :
    ∃ q, p ∈ g.cell q := by
  obtain ⟨a,ha,hx⟩ := locate (g.width t) h.1
  obtain ⟨b,hb,hy⟩ := locate (g.height t) h.2
  exact ⟨⟨t,⟨a,ha⟩,⟨b,hb⟩⟩,(x,y),⟨hx,hy⟩,e⟩

private def domain : Set (ℝ × ℝ) := Icc (-1 : ℝ) 2 ×ˢ Icc (0 : ℝ) 8

private def Small (σ : Perm k) (δ ε : ℝ) : Prop :=
  ε < δ ∧ ∀ i : Fin k, ∀ p ∈ domain, ∀ q ∈ domain, dist p q ≤ ε →
    dist (strip σ i p.1 p.2) (strip σ i q.1 q.2) < δ

private lemma scaleDist {x z : ℝ} {a : ℤ} (hx : x ∈ unitI a) (hz : z ∈ unitI a) :
    dist (x / g.m) (z / g.m) ≤ 1 / (g.m : ℝ) := by
  rw [Real.dist_eq,← sub_div,abs_div,abs_of_pos g.pos]
  apply div_le_div_of_nonneg_right _ g.pos.le
  rw [abs_le]
  constructor <;> linarith [hx.1,hx.2,hz.1,hz.2]

private lemma domainMem {i : Fin k} {x y} (h : g.Inside (.inr i) x y) :
    (x / g.m,y / g.m) ∈ domain := by
  refine ⟨Ioo_subset_Icc_self (g.laneX i h.1),?_,?_⟩
  · have hy := h.2.1
    simp only [bot] at hy
    push_cast at hy
    refine div_nonneg ?_ g.pos.le
    have hm : (4 : ℝ) ≤ g.m := by exact_mod_cast g.hm
    linarith
  · have hy := h.2.2
    simp only [top] at hy
    push_cast at hy
    apply (div_le_iff₀ g.pos).mpr
    have hm : (4 : ℝ) ≤ g.m := by exact_mod_cast g.hm
    linarith

private lemma size {δ : ℝ} (hs : Small g.σ δ (1 / (g.m : ℝ))) (q) :
    ∀ p ∈ g.cell q, ∀ u ∈ g.cell q, dist p u < δ := by
  rintro p ⟨⟨x,y⟩,⟨hx,hy⟩,h⟩ u ⟨⟨z,w⟩,⟨hz,hw⟩,j⟩
  change dist p.val u.val < δ
  rw [← h,← j]
  change dist (g.f q.1 x y) (g.f q.1 z w) < δ
  have dx := g.scaleDist hx hz
  have dy := g.scaleDist hy hw
  have h₁ := g.inBox q hx hy
  have h₂ := g.inBox q hz hw
  cases et : q.1 with
  | inl b =>
    simp only [f,flat,Prod.dist_eq,dist_self,max_lt_iff]
    exact ⟨dx.trans_lt hs.1,dy.trans_lt hs.1,(one_div_pos.mpr g.pos).trans hs.1⟩
  | inr i =>
    rw [et] at h₁ h₂
    have hdist : dist ((x / (g.m : ℝ), y / (g.m : ℝ)) : ℝ × ℝ)
        (z / (g.m : ℝ), w / (g.m : ℝ)) ≤ 1 / (g.m : ℝ) := by
      simpa only [Prod.dist_eq] using max_le dx dy
    have hstep := hs.2 i (x / (g.m : ℝ), y / (g.m : ℝ)) (g.domainMem h₁)
      (z / (g.m : ℝ), w / (g.m : ℝ)) (g.domainMem h₂) hdist
    simpa only [f] using hstep

private lemma finish (hk : 1 ≤ k) {δ : ℝ} (hs : Small g.σ δ (1 / (g.m : ℝ)))
    (K : Set (X g.σ)) (hc : ∀ p ∈ K, ∃ q, p ∈ g.cell q) :
    ∃ G : Net, G.Joined univ ∧ cost G.rot ≤ (k : ℤ) - 1 ∧ Nonempty (Cover G K δ) := by
  obtain ⟨G,z,hg,hcost,hj,hr⟩ := build g.source g.dir g.corners g.vtx g.vInj g.incident
    g.direction g.boundary g.uniqueSE g.outer (g.connected hk)
  let b := Fintype.equivFin g.Q
  refine ⟨G,hg,by linarith only [g.euler,hcost],⟨⟨Fintype.card g.Q,fun i => g.cell (b.symm i),
    fun i => z ⁻¹' rim (g.corners (b.symm i)),fun i => g.closed (b.symm i),?_,
    fun i => g.size hs (b.symm i),fun i => hj (b.symm i),?_⟩⟩⟩
  · intro p hp
    obtain ⟨q,hq⟩ := hc p hp
    exact mem_iUnion.mpr ⟨b q,by simpa using hq⟩
  · intro i j
    rw [g.meet]
    constructor
    · rintro ⟨p,h,j'⟩
      obtain ⟨u,rfl⟩ := hr _ h
      exact ⟨u,h,j'⟩
    · rintro ⟨u,h,j'⟩
      exact ⟨z u,h,j'⟩

-- The sheets end one row short of the open edges of the surface.
private def safe (σ : Perm k) (r : ℝ) : Set (X σ) :=
  ({p | p.val.2.1 < 2 - r} ∪ {p | 6 + r < p.val.2.1}) ∪
  ⋃ i : Fin k, {p | lane σ i p.val} ∩
    {p | p.val.1 - center σ i p.val.2.1 ∈ Ioo (-1 + r) (2 - r)}

private lemma safeOpen (σ : Perm k) (r : ℝ) : IsOpen (safe σ r) := by
  have h : Continuous (fun p : X σ => p.val.2.1) := by fun_prop
  apply IsOpen.union
  · exact (isOpen_lt h continuous_const).union (isOpen_lt continuous_const h)
  · exact isOpen_iUnion (fun i => (lane_open σ i).inter (isOpen_Ioo.preimage
      (f := fun p : X σ => p.val.1 - center σ i p.val.2.1) (by unfold center mix; fun_prop)))

private lemma safeMono (σ : Perm k) {r s : ℝ} (h : r ≤ s) : safe σ s ⊆ safe σ r := by
  rintro p ((h₁ | h₁) | h₁)
  · exact Or.inl (Or.inl (lt_of_lt_of_le h₁ (sub_le_sub_left h _)))
  · exact Or.inl (Or.inr (lt_of_le_of_lt (add_le_add_right h _) h₁))
  · obtain ⟨i,hi,hx⟩ := mem_iUnion.mp h₁
    exact Or.inr (mem_iUnion.mpr ⟨i,hi,lt_of_le_of_lt (add_le_add_right h _) hx.1,
      lt_of_lt_of_le hx.2 (sub_le_sub_left h _)⟩)

private lemma clearance (σ : Perm k) (K : Set (X σ)) (hc : IsCompact K) :
    ∃ r : ℝ, 0 < r ∧ K ⊆ safe σ r := by
  let U := fun r : Ioi (0 : ℝ) => safe σ r
  let : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1,Set.mem_Ioi.mpr zero_lt_one⟩⟩
  have cov : K ⊆ ⋃ r, U r := by
    intro p _
    apply mem_iUnion.mpr
    rcases p.property with ⟨ho,_⟩ | ⟨i,hi⟩
    · rcases ho with h | h
      · refine ⟨⟨(2 - p.val.2.1)/2,show (0 : ℝ) < _ by linarith⟩,Or.inl (Or.inl ?_)⟩
        change p.val.2.1 < 2 - (2 - p.val.2.1)/2
        linarith
      · refine ⟨⟨(p.val.2.1 - 6)/2,show (0 : ℝ) < _ by linarith⟩,Or.inl (Or.inr ?_)⟩
        change 6 + (p.val.2.1 - 6)/2 < p.val.2.1
        linarith
    · let x := p.val.1 - center σ i p.val.2.1
      have h : -1 < x := hi.2.1
      have j : x < 2 := hi.2.2
      obtain ⟨r,hr,hr'⟩ := exists_between (show 0 < min (x+1) (2-x) from
        lt_min (by linarith) (by linarith))
      refine ⟨⟨r,hr⟩,Or.inr (mem_iUnion.mpr ⟨i,hi,?_⟩)⟩
      change x ∈ Ioo (-1+r) (2-r)
      rw [lt_min_iff] at hr'
      exact ⟨by linarith,by linarith⟩
  obtain ⟨r,hr⟩ := hc.elim_directed_cover U (fun _ => safeOpen σ _) cov (by
    intro r s
    exact ⟨⟨min r.val s.val,Set.mem_Ioi.mpr (lt_min r.property s.property)⟩,
      safeMono σ (min_le_left _ _),safeMono σ (min_le_right _ _)⟩)
  exact ⟨r,r.property,hr⟩

private lemma meshChoice (σ : Perm k) (hk : 1 ≤ k) {δ r : ℝ} (hd : 0 < δ) (hr : 0 < r) :
    ∃ m : ℤ, 4 ≤ m ∧ 1 / (m : ℝ) ≤ r ∧ Small σ δ (1 / (m : ℝ)) := by
  let F (i : Fin k) (p : ℝ × ℝ) := strip σ i p.1 p.2
  have hu (i : Fin k) : UniformContinuousOn (F i) domain := by
    have hc : Continuous (F i) := by unfold F strip center mix tag bump; fun_prop
    exact (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hc.continuousOn
  choose d hd₁ hd₂ using fun i => Metric.uniformContinuousOn_iff.mp (hu i) δ hd
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ d ⟨⟨0,hk⟩,Finset.mem_univ _⟩
  let ε := min r (min δ (d i))
  have he : 0 < ε := lt_min hr (lt_min hd (hd₁ i))
  obtain ⟨m,hm⟩ := exists_int_gt (max 4 (1/ε))
  have h₁ : (4 : ℝ) < m := (le_max_left _ _).trans_lt hm
  have h₂ : (1 : ℝ) / ε < m := (le_max_right _ _).trans_lt hm
  have hm' : (1 : ℝ) / m < ε := by
    apply (div_lt_iff₀ (show (0 : ℝ) < m by linarith)).mpr
    rw [mul_comm]
    exact (div_lt_iff₀ he).mp h₂
  obtain ⟨a,b,c⟩ := (show (1 : ℝ) / m < r ∧ 1 / (m : ℝ) < δ ∧ 1 / (m : ℝ) < d i by
    simpa only [ε,lt_min_iff] using hm')
  exact ⟨m,by exact_mod_cast h₁.le,a.le,b,fun j p hp q hq h =>
    hd₂ j p hp q hq (h.trans_lt (c.trans_le (hi j (Finset.mem_univ _))))⟩

private lemma covers (p : X g.σ) (hp : p ∈ safe g.σ (1 / (g.m : ℝ)))
    (hx : |p.val.1 * g.m| ≤ (g.l : ℝ)) (hy : |p.val.2.1 * g.m| ≤ (g.l : ℝ)) :
    ∃ q, p ∈ g.cell q := by
  let x := p.val.1
  let y := p.val.2.1
  have bx : x * g.m ∈ Icc ((-g.l : ℤ) : ℝ) (g.l : ℝ) := by
    rw [Int.cast_neg]; exact abs_le.mp hx
  have by' := abs_le.mp hy
  have fl (b : Bool) (h : outside y)
      (h' : y * g.m ∈ Icc (g.bot (.inl b) : ℝ) (g.top (.inl b))) :
      ∃ q, p ∈ g.cell q := by
    apply g.coverPt (t := .inl b) (x := x * g.m) (y := y * g.m) ⟨bx,h'⟩
    simp only [f,flat,mul_div_cancel_right₀ _ g.pos.ne']
    exact Prod.ext rfl (Prod.ext rfl (region_flat g.σ p.property h).symm)
  have inv : (1 : ℝ) / g.m * g.m = 1 := div_mul_cancel₀ _ g.pos.ne'
  have invp := one_div_pos.mpr g.pos
  by_cases lo : y ≤ 2 - 1 / (g.m : ℝ)
  · apply fl false (Or.inl (by linarith))
    simp only [bot,top,mem_Icc]
    push_cast
    exact ⟨by'.1,by simpa only [sub_mul,inv] using mul_le_mul_of_nonneg_right lo g.pos.le⟩
  by_cases hi : 6 + 1 / (g.m : ℝ) ≤ y
  · apply fl true (Or.inr (by linarith))
    simp only [bot,top,mem_Icc]
    push_cast
    exact ⟨by simpa only [add_mul,inv] using mul_le_mul_of_nonneg_right hi g.pos.le,by'.2⟩
  rcases hp with (h | h) | h
  · exact (lo (le_of_lt h)).elim
  · exact (hi (le_of_lt h)).elim
  obtain ⟨i,hl,hs⟩ := mem_iUnion.mp h
  let s := x - center g.σ i y
  have hs' : s ∈ Ioo (-1 + 1 / (g.m : ℝ)) (2 - 1 / (g.m : ℝ)) := hs
  apply g.coverPt (t := .inr i) (x := s * g.m) (y := y * g.m)
  · simp only [Inside,left,right,bot,top,mem_Icc]
    push_cast
    have a := mul_le_mul_of_nonneg_right hs'.1.le g.pos.le
    have b := mul_le_mul_of_nonneg_right hs'.2.le g.pos.le
    have c := mul_le_mul_of_nonneg_right (le_of_not_ge lo) g.pos.le
    have d := mul_le_mul_of_nonneg_right (le_of_not_ge hi) g.pos.le
    simp only [sub_mul,add_mul,inv,neg_mul,one_mul] at a b c d
    exact ⟨⟨a,b⟩,c,d⟩
  · simp only [f,mul_div_cancel_right₀ _ g.pos.ne']
    exact lane_eq g.σ hl

private lemma allGrids (k : ℕ) (hk : 1 ≤ k) : GridBound k := by
  intro σ K hc δ hd
  obtain ⟨r,hr,hK⟩ := clearance σ K hc
  obtain ⟨m,hm,hmr,hs⟩ := meshChoice σ hk hd hr
  let F (p : X σ) := (p.val.1 * (m : ℝ),p.val.2.1 * (m : ℝ))
  have hf : Continuous F := by unfold F; fun_prop
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)).mp
    (hc.image hf).isBounded
  obtain ⟨l,hl⟩ := exists_int_gt (max R (((4 * (k : ℤ) + 8) * m : ℤ) : ℝ))
  have hl' : (4 * (k : ℤ) + 8) * m ≤ l := by
    exact Int.cast_le.mp ((le_max_right _ _).trans_lt hl).le
  let g : Grid k := ⟨σ,m,l,hm,hl'⟩
  apply g.finish hk hs K
  intro p hp
  have h := Metric.mem_closedBall.mp (hR (mem_image_of_mem F hp))
  have h' := h.trans ((le_max_left _ _).trans_lt hl).le
  simp only [F,Prod.dist_eq,Real.dist_eq,Prod.fst_zero,Prod.snd_zero,sub_zero,max_le_iff] at h'
  exact g.covers p (safeMono σ hmr (hK hp)) h'.1 h'.2

end Grid
end
end GridProof

theorem gridBound_proved : GridBound N :=
  GridProof.Grid.allGrids N (show 0 < N from pow_pos (by decide : (0 : ℕ) < 2) _)

end Bands
end Part3

theorem OMA.disproof :
    ¬ (type_of% @OMA.S_opg_drawing_disconnected_graphs_on_surfaces.main) :=
  OMA.disproof_of_bounds Bands.gridBound_proved Bands.minorBound_proved Bands.encodingBound_proved
