import OMAReductions.R_mse_253518_c2_R1_H1_R1_H1_R1

-- Credit: @charlesbreeze with OpenAI GPT-6
-- Credit: @jgsuresh for the cyclic fan reduction and no-pinch formulation
-- Credit: @mikkolaaks0 for the flags and @bigdegenenergy for the geometric realization
-- Credit: @Genbox with Codex gpt-6.2 for the original formalization
-- Source: https://math.stackexchange.com/questions/253518
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/422169
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mse-253518-c2.R1.H1.R1.H1.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1cabc5ee196895d1d138b4a06500f3131a277bb1/reductions/mse-253518-c2.R1.H1.R1.H1.R1.lean

open OMA.S_mse_253518_c2 Filter Topology

namespace CornerSeparation

/-!
A potential on lattice vertices encodes an occupied walk from p to q.
Across exposed vertical sides it has zero increment. Across exposed
horizontal sides the increment records the two upward rays from p and q.
This construction uses only the cut condition on occupied cells.
-/

private def ray (p : Cell) (x y : ℤ) : ℤ :=
  if x = p.1 ∧ p.2 < y then 1 else 0

private def Walk (A : Finset Cell) (p q : Cell) (f : ℤ → ℤ → ℤ) : Prop :=
  (∀ x y : ℤ, (x, y) ∉ A ∨ (x, y - 1) ∉ A →
    f (x+1) y - f x y = ray q x y - ray p x y) ∧
  (∀ x y : ℤ, (x, y) ∉ A ∨ (x - 1, y) ∉ A → f x (y+1) = f x y)

variable {A : Finset Cell} {p q r : Cell} {f g : ℤ → ℤ → ℤ}

private lemma Walk.reverse (h : Walk A p q f) : Walk A q p (fun x y => -f x y) := by
  constructor
  · intro x y he
    dsimp only
    have := h.1 x y he
    omega
  · intro x y he
    exact congrArg Neg.neg (h.2 x y he)

private lemma Walk.join (h : Walk A p q f) (k : Walk A q r g) :
    Walk A p r (fun x y => f x y + g x y) := by
  constructor
  · intro x y he
    dsimp only
    have := h.1 x y he
    have := k.1 x y he
    omega
  · intro x y he
    dsimp only
    rw [h.2 x y he, k.2 x y he]

private lemma rightStep {a b : ℤ} (hp : (a,b) ∈ A) (hq : (a+1,b) ∈ A) :
    Walk A (a,b) (a+1,b) (fun x y => -ray (a+1,b) x y) := by
  constructor
  · intro x y _
    have e : ray (a+1,b) (x+1) y = ray (a,b) x y := by simp [ray]
    dsimp only
    rw [e]
    omega
  · intro x y he
    by_cases h : x = a+1 ∧ y = b
    · obtain ⟨rfl, rfl⟩ := h
      simp [hp, hq] at he
    · simp only [ray]
      split_ifs <;> omega

private lemma upStep {a b : ℤ} (hp : (a,b) ∈ A) (hq : (a,b+1) ∈ A) :
    Walk A (a,b) (a,b+1) (fun _ _ => 0) := by
  constructor
  · intro x y he
    by_cases h : x = a ∧ y = b+1
    · obtain ⟨rfl, rfl⟩ := h
      simp [hp, hq] at he
    · simp only [ray]
      split_ifs <;> omega
  · intro _ _ _
    rfl

private lemma oneStep (hp : p ∈ A) (hq : q ∈ A)
    (ha : |p.1-q.1| + |p.2-q.2| = 1) : ∃ g, Walk A p q g := by
  obtain ⟨a,b⟩ := p
  obtain ⟨c,d⟩ := q
  change |a-c| + |b-d| = 1 at ha
  have cases : (c = a+1 ∧ d = b) ∨ (a = c+1 ∧ b = d) ∨
      (c = a ∧ d = b+1) ∨ (a = c ∧ b = d+1) := by
    rw [abs_eq_max_neg, abs_eq_max_neg] at ha
    omega
  rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨_, rightStep hp hq⟩
  · exact ⟨_, (rightStep hq hp).reverse⟩
  · exact ⟨_, upStep hp hq⟩
  · exact ⟨_, (upStep hq hp).reverse⟩

private lemma walkExists (hc : edgeConnected A) (hp : p ∈ A) (ht : q ∈ A) :
    ∃ f, Walk A p q f := by
  classical
  let B := A.filter fun w => ∃ f, Walk A p w f
  have hb : B ⊆ A := Finset.filter_subset _ _
  have pb : p ∈ B := by
    refine Finset.mem_filter.mpr ⟨hp, fun _ _ => 0, ?_⟩
    simp [Walk]
  have h : B = A := by
    by_contra h
    obtain ⟨s, hs, t, ht', he⟩ := hc B hb ⟨p,pb⟩ h
    obtain ⟨ta,tb⟩ := Finset.mem_sdiff.mp ht'
    obtain ⟨f,hf⟩ := (Finset.mem_filter.mp hs).2
    obtain ⟨g,hg⟩ := oneStep (hb hs) ta he
    exact tb (Finset.mem_filter.mpr ⟨ta, _, hf.join hg⟩)
  have qb : q ∈ B := h.symm ▸ ht
  exact (Finset.mem_filter.mp qb).2

/-!
A colouring constant on edge-neighbouring vacant squares is constant
throughout a connected complement. At a grid vertex outside the shape
all four incident squares are vacant, so the same argument applies there.
-/

private def Flat (A : Finset Cell) (c : ℤ → ℤ → ℤ) : Prop :=
  (∀ x y, (x,y) ∉ A → (x+1,y) ∉ A → c x y = c (x+1) y) ∧
  (∀ x y, (x,y) ∉ A → (x,y+1) ∉ A → c x y = c x (y+1))

private lemma nearFloor (a : ℝ) :
    ∀ᶠ w in 𝓝 a, (⌊w⌋ : ℝ) ≤ a ∧ a ≤ (⌊w⌋ : ℝ) + 1 := by
  have ev : Set.Ioo ((⌈a⌉ : ℝ)-1) ((⌊a⌋ : ℝ)+1) ∈ 𝓝 a :=
    Ioo_mem_nhds (by linarith [Int.ceil_lt_add_one a]) (Int.lt_floor_add_one a)
  filter_upwards [ev] with w hw
  have h1 : ⌊w⌋ < ⌊a⌋ + 1 := Int.floor_lt.mpr (by push_cast; exact hw.2)
  have h2 : ⌈a⌉ - 1 ≤ ⌊w⌋ := Int.le_floor.mpr (by push_cast; exact hw.1.le)
  have h3 : (⌊w⌋ : ℝ) ≤ (⌊a⌋ : ℝ) := Int.cast_le.mpr (by omega)
  have h4 : (⌈a⌉ : ℝ) ≤ (⌊w⌋ : ℝ)+1 := by
    exact_mod_cast (show ⌈a⌉ ≤ ⌊w⌋ + 1 by omega)
  exact ⟨h3.trans (Int.floor_le a), (Int.le_ceil a).trans h4⟩

private lemma onSide (a : ℝ) (j : ℤ) (hl : (j : ℝ) ≤ a) (hu : a ≤ (j : ℝ)+1) :
    ⌊a⌋ = j ∨ ⌊a⌋ = j+1 := by
  have h := Int.le_floor.mpr hl
  have k : ⌊a⌋ ≤ j+1 := by
    exact_mod_cast (Int.floor_le a).trans hu
  omega

private lemma nearColour {c : ℤ → ℤ → ℤ} (hc : Flat A c)
    (z : ℂ) (hz : z ∈ (shape A)ᶜ) :
    ∀ᶠ w : ℂ in 𝓝 z, c ⌊w.re⌋ ⌊w.im⌋ = c ⌊z.re⌋ ⌊z.im⌋ := by
  have vacant (x y : ℤ) (hx : (x : ℝ) ≤ z.re ∧ z.re ≤ (x : ℝ)+1)
      (hy : (y : ℝ) ≤ z.im ∧ z.im ≤ (y : ℝ)+1) : (x,y) ∉ A :=
    fun h => hz ⟨_,h,hx.1,hx.2,hy⟩
  have xr := And.intro (Int.floor_le z.re) (Int.lt_floor_add_one z.re).le
  have yi := And.intro (Int.floor_le z.im) (Int.lt_floor_add_one z.im).le
  filter_upwards [(Complex.continuous_re.tendsto z).eventually (nearFloor z.re),
    (Complex.continuous_im.tendsto z).eventually (nearFloor z.im)] with w hx hy
  apply Eq.trans (b := c ⌊z.re⌋ ⌊w.im⌋)
  · rcases onSide z.re ⌊w.re⌋ hx.1 hx.2 with h|h
    · rw [h]
    · rw [h]
      exact hc.1 _ _ (vacant _ _ hx hy) (h ▸ vacant _ _ xr hy)
  · rcases onSide z.im ⌊w.im⌋ hy.1 hy.2 with h|h
    · rw [h]
    · rw [h]
      exact hc.2 _ _ (vacant _ _ xr hy) (h ▸ vacant _ _ xr yi)

private lemma centreIndex {j k : ℤ}
    (hl : (j : ℝ) ≤ (k : ℝ) + 1/2) (hu : (k : ℝ)+1/2 ≤ (j : ℝ)+1) : j = k := by
  have lo : k < j+1 := by
    exact_mod_cast (show (k : ℝ) < (j : ℝ)+1 by linarith)
  have hi : j < k+1 := by
    exact_mod_cast (show (j : ℝ) < (k : ℝ)+1 by linarith)
  omega

private lemma vacantCentre {x y : ℤ} (he : (x,y) ∉ A) :
    ∃ z ∈ (shape A)ᶜ, ⌊z.re⌋ = x ∧ ⌊z.im⌋ = y := by
  let z : ℂ := ⟨(x : ℝ)+1/2, (y : ℝ)+1/2⟩
  refine ⟨z, ?_, centreIndex (Int.floor_le z.re) (Int.lt_floor_add_one z.re).le,
    centreIndex (Int.floor_le z.im) (Int.lt_floor_add_one z.im).le⟩
  rintro ⟨⟨j,k⟩, h, l, r, b, t⟩
  have : j = x := centreIndex l r
  have : k = y := centreIndex b t
  subst j k
  exact he h

private lemma sameColour {c : ℤ → ℤ → ℤ} (hc : Flat A c) (hs : IsConnected (shape A)ᶜ)
    {a b d e : ℤ} (hu : (a,b) ∉ A) (hv : (d,e) ∉ A) : c a b = c d e := by
  by_contra h
  let U := {z : ℂ | c ⌊z.re⌋ ⌊z.im⌋ = c a b}
  have cover : (shape A)ᶜ ⊆ interior U ∪ interior Uᶜ := by
    intro z hz
    by_cases hz' : c ⌊z.re⌋ ⌊z.im⌋ = c a b
    · left
      exact mem_interior_iff_mem_nhds.mpr ((nearColour hc z hz).mono fun _ hh => hh.trans hz')
    · right
      exact mem_interior_iff_mem_nhds.mpr ((nearColour hc z hz).mono
        fun _ hh h' => hz' (hh.symm.trans h'))
  have meet : ((shape A)ᶜ ∩ interior U).Nonempty := by
    obtain ⟨z,hz,hx,hy⟩ := vacantCentre hu
    have hm : z ∈ U := by simp [U,hx,hy]
    exact ⟨z,hz,(cover hz).resolve_right fun ht => interior_subset ht hm⟩
  have other : ((shape A)ᶜ ∩ interior Uᶜ).Nonempty := by
    obtain ⟨z,hz,hx,hy⟩ := vacantCentre hv
    have hm : z ∉ U := by simp [U,hx,hy,Ne.symm h]
    exact ⟨z,hz,(cover hz).resolve_left fun ht => hm (interior_subset ht)⟩
  obtain ⟨_,_,hi,hj⟩ := hs.isPreconnected _ _ isOpen_interior isOpen_interior cover meet other
  exact (interior_subset hj) (interior_subset hi)

/-!
Order the occupied diagonal so that the left cell is (a,b) and the
right one is (a+1,d). Move the right endpoint of the walk one step
left on paper, by adding its ray to the potential. The two rays then
cancel except on the common side of (a,b) and (a,d). Sample the lower
left or upper left corner consistently, so the exceptional horizontal
increment runs from (a,d) to (a+1,d), and any exceptional vertical
increment also touches (a+1,d).
-/

private lemma ordered {a b d : ℤ} (hc : edgeConnected A) (hs : IsConnected (shape A)ᶜ)
    (hp : (a,b) ∈ A) (ht : (a+1,d) ∈ A) (hd : d = b+1 ∨ b = d+1) :
    (a,d) ∈ A ∨ (a+1,b) ∈ A := by
  by_contra h
  obtain ⟨hu,hv⟩ := not_or.mp h
  obtain ⟨f,hf⟩ := walkExists hc hp ht
  let s : ℤ := if b < d then 0 else 1
  have hs' : (s = 0 ∧ d = b+1) ∨ (s = 1 ∧ b = d+1) := by
    dsimp [s]
    split <;> omega
  let c : ℤ → ℤ → ℤ := fun x y => f x (y+s) + ray (a+1,d) x (y+s)
  have row (x y : ℤ) (hxy : (x,y) ∉ A) :
      c (x+1) y - c x y = ray (a,d) x (y+s) - ray (a,b) x (y+s) := by
    have he : (x,y+s) ∉ A ∨ (x,y+s-1) ∉ A := by
      rcases hs' with ⟨e,_⟩ | ⟨e,_⟩ <;> simp [e,hxy]
    have hrow := hf.1 x (y+s) he
    have e : ray (a+1,d) (x+1) (y+s) = ray (a,d) x (y+s) := by simp [ray]
    dsimp only [c]
    rw [e]
    omega
  have col (x y : ℤ) (hxy : (x,y+s) ∉ A) : c x y = c x (y+1) := by
    have hn : ¬(x = a+1 ∧ y+s = d) := by
      rintro ⟨rfl,he⟩
      exact hxy (he.symm ▸ ht)
    dsimp only [c]
    rw [show y+1+s = y+s+1 by omega, hf.2 x (y+s) (Or.inl hxy)]
    simp only [ray]
    split_ifs <;> omega
  have flat : Flat A c := by
    constructor
    · intro x y hxy hx'
      have hn : ¬(x = a ∧ y = d) := by
        rintro ⟨rfl,rfl⟩
        exact hx' ht
      have e : ray (a,d) x (y+s) = ray (a,b) x (y+s) := by
        simp only [ray]
        split_ifs <;> omega
      exact (sub_eq_zero.mp ((row x y hxy).trans (sub_eq_zero.mpr e))).symm
    · intro x y hxy hy'
      apply col
      rcases hs' with ⟨e,_⟩ | ⟨e,_⟩
      · simpa [e] using hxy
      · rw [e]
        exact hy'
  have vt : c (a+1) b = c (a+1) d := by
    rcases hs' with ⟨e,hd'⟩ | ⟨e,hb'⟩
    · rw [hd']
      exact col _ _ (by simpa [e] using hv)
    · rw [hb']
      exact (col _ _ (by rw [e, ← hb']; exact hv)).symm
  have same := (sameColour flat hs hu hv).trans vt
  have jump := row a d hu
  rw [same, sub_self] at jump
  rcases hs' with ⟨e,hd'⟩ | ⟨e,hb'⟩
  · simp [ray, e, hd'] at jump
  · simp [ray, e, hb'] at jump

end CornerSeparation

theorem OMA.solution : OMA.R_mse_253518_c2_R1_H1_R1_H1_R1.H1 := by
  rintro A hc hs ⟨a,b⟩ hp ⟨c,d⟩ ht hx hy
  change |a-c| = 1 at hx
  change |b-d| = 1 at hy
  rw [abs_eq (by decide : (0 : ℤ) ≤ 1)] at hx hy
  rcases (show c = a+1 ∨ a = c+1 by omega) with rfl|rfl
  · exact CornerSeparation.ordered hc hs hp ht (by omega)
  · exact (CornerSeparation.ordered hc hs ht hp (by omega)).symm
