import OMAStatements.S_oeis_a401524_c2

open OMA.S_oeis_a401524_c2

namespace Complexity401524

/- Work at zero-based offsets. Changing the very first letter to 2 makes
both coordinates of the pair at index 2k+1 complements of the pair at k.
We keep the initial letter as a parameter when counting the original word. -/
def word (c i : ℕ) : ℕ := if i = 0 then c else value (i + 1)

abbrev w := word 2

lemma twice (n : ℕ) (hn : 0 < n) : v₂ (2*n) = 1 + v₂ n := by
  unfold v₂
  rw [padicValNat.mul (by decide) hn.ne', padicValNat.self (by decide)]

lemma leftChar (k : ℕ) : w (2*k) = 1 + (1 + v₂ (k+1)) % 2 := by
  by_cases hk : k = 0
  · subst k
    have h : v₂ 1 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
    simp [w, word, h]
  unfold w word value
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega),
      show 2*k+1+1 = 2*(k+1) by omega, twice _ (by omega)]

lemma rightChar (c k : ℕ) : word c (2*k+1) =
    if k+1 = 2 ^ v₂ (k+1) then (1 + v₂ (k+1)) % 2 else 1 - (1 + v₂ (k+1)) % 2 := by
  unfold word value
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
      show 2*k+1+1 = 2*(k+1) by omega, twice _ (by omega), pow_add, pow_one]
  simp only [Nat.mul_right_inj (by decide : 2 ≠ 0)]

lemma bounds (k : ℕ) : w (2*k) ≤ 2 ∧ w (2*k+1) ≤ 1 := by
  rw [leftChar]
  unfold w
  rw [rightChar]
  split <;> omega

lemma zeroChar (c k : ℕ) : word c (4*k) = if k = 0 then c else 2 := by
  by_cases hk : k = 0
  · simp [hk, word]
  have h : v₂ (2*k+1) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
  rw [if_neg hk, show 4*k = 2*(2*k) by omega]
  have he : word c (2*(2*k)) = w (2*(2*k)) := by
    simp only [word, w, if_neg (show 2*(2*k) ≠ 0 by omega)]
  rw [he, leftChar, h]

lemma oneChar (c k : ℕ) : word c (4*k+1) = if k = 0 then 1 else 0 := by
  have h : v₂ (2*k+1) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
  rw [show 4*k+1 = 2*(2*k)+1 by omega, rightChar, h, pow_zero]
  split <;> split <;> omega

lemma twoChar (c k : ℕ) : word c (4*k+2) = 3 - w (2*k) := by
  have he : word c (4*k+2) = w (2*(2*k+1)) := by
    rw [show 4*k+2 = 2*(2*k+1) by omega]
    simp only [word, w, if_neg (show 2*(2*k+1) ≠ 0 by omega)]
  rw [he, leftChar, leftChar, show 2*k+1+1 = 2*(k+1) by omega, twice _ (by omega)]
  omega

lemma threeChar (c k : ℕ) : word c (4*k+3) = 1 - w (2*k+1) := by
  unfold w
  rw [show 4*k+3 = 2*(2*k+1)+1 by omega, rightChar, rightChar,
      show 2*k+1+1 = 2*(k+1) by omega, twice _ (by omega), pow_add, pow_one]
  simp only [Nat.mul_right_inj (by decide : 2 ≠ 0)]
  split <;> omega

/- The eight possible pairs of consecutive pairs in w. The exceptional
2110 occurs just at offset zero. -/
abbrev Row := ℕ × ℕ × ℕ × ℕ

def row (k : ℕ) : Row := (w (2*k), w (2*k+1), w (2*k+2), w (2*k+3))

def initial : Row := (2,1,1,0)

def rows : Finset Row :=
  {(1,0,2,0), (2,0,2,1), (2,1,2,0), (2,0,1,1), (1,1,2,0), (2,0,1,0), (2,0,2,0)}

def evenRow (p : Row) : Row := (2,0,3-p.1,1-p.2.1)
def oddRow (p : Row) : Row := (3-p.1,1-p.2.1,2,0)

lemma row_zero : row 0 = initial := by
  have ha := zeroChar 2 0
  have hb := oneChar 2 0
  have hc := twoChar 2 0
  have hd := threeChar 2 0
  norm_num [← show w = word 2 from rfl] at ha hb hc hd
  simp [row, initial, ha, hb, hc, hd, w] at *

lemma row_even (k : ℕ) (hk : 0 < k) : row (2*k) = evenRow (row k) := by
  unfold row evenRow w
  rw [show 2*(2*k) = 4*k by omega, zeroChar, oneChar, twoChar, threeChar,
      if_neg hk.ne', if_neg hk.ne']

lemma row_odd (k : ℕ) : row (2*k+1) = oddRow (row k) := by
  unfold row oddRow w
  rw [show 2*(2*k+1) = 4*k+2 by omega, show 4*k+2+1 = 4*k+3 by omega,
      show 4*k+2+2 = 4*(k+1) by omega, show 4*k+2+3 = 4*(k+1)+1 by omega,
      twoChar, threeChar, zeroChar, oneChar, if_neg (by omega), if_neg (by omega)]

lemma row_mem (k : ℕ) (hk : 0 < k) : row k ∈ rows := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    obtain ⟨j, rfl | rfl⟩ : ∃ j, k = 2*j ∨ k = 2*j+1 := ⟨k/2, by omega⟩
    · rw [row_even j (by omega)]
      exact (show ∀ p ∈ rows, evenRow p ∈ rows by decide) _ (ih j (by omega) (by omega))
    · rw [row_odd]
      by_cases hj : j = 0
      · rw [hj, row_zero]
        decide
      exact (show ∀ p ∈ rows, oddRow p ∈ rows by decide) _ (ih j (by omega) (by omega))

lemma row_occurs (p : Row) (hp : p ∈ rows) : ∃ k, 0 < k ∧ row k = p := by
  have h1 : row 1 = oddRow (row 0) := row_odd 0
  have h2 : row 2 = evenRow (row 1) := row_even 1 (by decide)
  have h3 : row 3 = oddRow (row 1) := row_odd 1
  have h4 : row 4 = evenRow (row 2) := row_even 2 (by decide)
  have h5 : row 5 = oddRow (row 2) := row_odd 2
  have h6 : row 6 = evenRow (row 3) := row_even 3 (by decide)
  have h10 : row 10 = evenRow (row 5) := row_even 5 (by decide)
  simp only [rows, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, by decide, by rw [h1, row_zero]; rfl⟩
  · exact ⟨2, by decide, by rw [h2, h1, row_zero]; rfl⟩
  · exact ⟨3, by decide, by rw [h3, h1, row_zero]; rfl⟩
  · exact ⟨4, by decide, by rw [h4, h2, h1, row_zero]; rfl⟩
  · exact ⟨5, by decide, by rw [h5, h2, h1, row_zero]; rfl⟩
  · exact ⟨6, by decide, by rw [h6, h3, h1, row_zero]; rfl⟩
  · exact ⟨10, by decide, by rw [h10, h5, h2, h1, row_zero]; rfl⟩

/- A ten-letter window starting at 4k contains every window of length at
most seven starting at 4k+r for r < 4. -/
def tile (a b : ℕ) (p : Row) : List ℕ :=
  [a,b,3-p.1,1-p.2.1,2,0,3-p.2.2.1,1-p.2.2.2,2,0]

def tiles (c : ℕ) := insert (tile c 1 initial) (rows.image (tile 2 0))

lemma ten (c k : ℕ) : block (word c) (4*k) 10 =
    tile (if k = 0 then c else 2) (if k = 0 then 1 else 0) (row k) := by
  change [word c (4*k),word c (4*k+1),word c (4*k+2),word c (4*k+3),
          word c (4*k+4),word c (4*k+5),word c (4*k+6),word c (4*k+7),
          word c (4*k+8),word c (4*k+9)] = _
  rw [show 4*k+4 = 4*(k+1) by omega, show 4*k+5 = 4*(k+1)+1 by omega,
      show 4*k+6 = 4*(k+1)+2 by omega, show 4*k+7 = 4*(k+1)+3 by omega,
      show 4*k+8 = 4*(k+2) by omega, show 4*k+9 = 4*(k+2)+1 by omega]
  simp only [zeroChar, oneChar, twoChar, threeChar,
    Nat.succ_ne_zero, if_false, tile, row, show 2*(k+1) = 2*k+2 by omega]

def windows (c d r n : ℕ) : Set (List ℕ) :=
  Set.range fun k => block (word c) (d*k+r) n

lemma ten_range (c : ℕ) : windows c 4 0 10 = ↑(tiles c) := by
  ext x
  simp only [windows, Set.mem_range, Nat.add_zero, ten, tiles, Finset.mem_coe,
    Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro ⟨k, rfl⟩
    by_cases hk : k = 0
    · left; simp [hk, row_zero]
    · right; exact ⟨row k, row_mem k (by omega), by simp [hk]⟩
  · rintro (rfl | ⟨p, hp, rfl⟩)
    · exact ⟨0, by simp [row_zero]⟩
    obtain ⟨k, hk, rfl⟩ := row_occurs p hp
    exact ⟨k, by simp [hk.ne']⟩

lemma take_block (u : ℕ → ℕ) (s n m : ℕ) (h : n ≤ m) :
    (block u s m).take n = block u s n := by
  induction n generalizing s m with
  | zero => simp [block]
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m => rw [block, List.take_succ_cons, ih _ _ (by omega), block]

lemma slice_block (u : ℕ → ℕ) (s r n m : ℕ) (h : r+n ≤ m) :
    ((block u s m).drop r).take n = block u (s+r) n := by
  induction r generalizing s m with
  | zero => simpa using take_block u s n m (by omega)
  | succ r ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [block, List.drop_succ_cons, ih _ _ (by omega), show s+1+r = s+(r+1) by omega]

def short (c r n : ℕ) := (tiles c).image fun l => (l.drop r).take n

lemma short_eq (c r n : ℕ) (h : r+n ≤ 10) : windows c 4 r n = ↑(short c r n) := by
  unfold short
  rw [Finset.coe_image, ← ten_range]
  ext x
  simp only [windows, Set.mem_range, Set.mem_image, Nat.add_zero]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨_, ⟨k, rfl⟩, slice_block _ _ _ _ _ h⟩
  · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
    exact ⟨k, (slice_block _ _ _ _ _ h).symm⟩

lemma split_windows (c d r n : ℕ) :
    windows c d r n = windows c (2*d) r n ∪ windows c (2*d) (r+d) n := by
  ext x
  simp only [windows, Set.mem_union, Set.mem_range]
  constructor
  · rintro ⟨k, rfl⟩
    obtain ⟨j, rfl | rfl⟩ : ∃ j, k = 2*j ∨ k = 2*j+1 := ⟨k/2, by omega⟩
    · left; exact ⟨j, by rw [show 2*d*j+r = d*(2*j)+r by ring]⟩
    · right; exact ⟨j, by rw [show 2*d*j+(r+d) = d*(2*j+1)+r by ring]⟩
  · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨2*j, by rw [show d*(2*j)+r = 2*d*j+r by ring]⟩
    · exact ⟨2*j+1, by rw [show d*(2*j+1)+r = 2*d*j+(r+d) by ring]⟩

def half (c r n : ℕ) := short c r n ∪ short c (r+2) n

lemma short_half (c r n : ℕ) (h : r+n ≤ 8) :
    windows c 2 r n = ↑(half c r n) := by
  rw [split_windows, show 2*2 = 4 by rfl, short_eq _ _ _ (by omega),
    short_eq _ _ _ (by omega), half, Finset.coe_union]

lemma short_all (c n : ℕ) (h : n ≤ 7) :
    windows c 1 0 n = ↑(half c 0 n ∪ half c 1 n) := by
  rw [split_windows, show 2*1 = 2 by rfl, short_half _ _ _ (by omega),
    short_half _ _ _ (by omega), Finset.coe_union]

lemma finite_windows (c d r n : ℕ) : (windows c d r n).Finite := by
  have h : (Set.range (word c)).Finite := by
    apply (Set.finite_Iic (max c 2)).subset
    rintro _ ⟨i, rfl⟩
    change word c i ≤ max c 2
    unfold word value
    split_ifs <;> omega
  induction n generalizing r with
  | zero =>
    apply (Set.finite_singleton ([] : List ℕ)).subset
    rintro _ ⟨k, rfl⟩
    rfl
  | succ n ih =>
    apply ((h.prod (ih (r+1))).image (fun p => p.1 :: p.2)).subset
    rintro _ ⟨k, rfl⟩
    refine ⟨(word c (d*k+r), block (word c) (d*k+r+1) n), ⟨⟨_, rfl⟩, ⟨k, ?_⟩⟩, rfl⟩
    simp [add_assoc]

lemma separate {c d i j n : ℕ} (hn : 5 ≤ n)
    (h : Disjoint (windows c d i 5) (windows c d j 5)) :
    Disjoint (windows c d i n) (windows c d j n) := by
  rw [Set.disjoint_left] at h ⊢
  rintro _ ⟨k, rfl⟩ ⟨l, hl⟩
  have he := congrArg (List.take 5) hl
  rw [take_block _ _ _ _ hn, take_block _ _ _ _ hn] at he
  exact h ⟨k, rfl⟩ ⟨l, he⟩

lemma separated (c : ℕ) (hc : c = 0 ∨ c = 2) :
    Disjoint (windows c 2 0 5) (windows c 2 1 5) ∧
    Disjoint (windows c 4 0 5) (windows c 4 2 5) ∧
    Disjoint (windows c 4 1 5) (windows c 4 3 5) := by
  rw [short_half _ _ _ (by decide), short_half _ _ _ (by decide),
      short_eq _ _ _ (by decide), short_eq _ _ _ (by decide),
      short_eq _ _ _ (by decide), short_eq _ _ _ (by decide)]
  simp only [Finset.disjoint_coe, Finset.disjoint_iff_inter_eq_empty]
  rcases hc with rfl | rfl <;> decide

lemma card_split (c d r n : ℕ) (hn : 5 ≤ n)
    (h : Disjoint (windows c (2*d) r 5) (windows c (2*d) (r+d) 5)) :
    (windows c d r n).ncard =
    (windows c (2*d) r n).ncard + (windows c (2*d) (r+d) n).ncard := by
  rw [split_windows]
  exact Set.ncard_union_eq (separate hn h) (finite_windows ..) (finite_windows ..)

lemma original (n : ℕ) : a n = (windows 0 1 0 n).ncard := by
  have hw : (fun i => value (i+1)) = word 0 := by
    funext i
    by_cases hi : i = 0
    · subst i; simp [word, value]
    · simp [word, hi]
  simp only [a, factors, windows, hw, one_mul, Nat.add_zero]

lemma small (n m : ℕ) (hn : n ≤ 7) (h : (half 0 0 n ∪ half 0 1 n).card = m) :
    a n = m := by
  rw [original, short_all _ _ hn, Set.ncard_coe_finset, h]

lemma first_three : a 1 = 3 ∧ a 2 = 7 ∧ a 3 = 11 := by
  exact ⟨small _ _ (by decide) (by decide), small _ _ (by decide) (by decide),
    small _ _ (by decide) (by decide)⟩

/- The number of distinct windows in a parametrized family depends only
on which pairs of parameters give equal windows. -/
lemma same_count (f g : ℕ → List ℕ)
    (h : ∀ i j, f i = f j ↔ g i = g j) :
    (Set.range f).ncard = (Set.range g).ncard := by
  classical
  let k (x : List ℕ) (hx : x ∈ Set.range f) := Classical.choose hx
  have hk (x : List ℕ) (hx : x ∈ Set.range f) : f (k x hx) = x :=
    Classical.choose_spec hx
  refine Set.ncard_congr (fun x hx => g (k x hx)) (fun x hx => ⟨_, rfl⟩) ?_ ?_
  · intro x y hx hy he
    exact (hk x hx).symm.trans (((h _ _).mpr he).trans (hk y hy))
  · rintro _ ⟨i, rfl⟩
    exact ⟨f i, ⟨i, rfl⟩, (h _ _).mp (hk _ _)⟩

lemma block_iff (u : ℕ → ℕ) (i j n : ℕ) :
    block u i n = block u j n ↔ ∀ t < n, u (i+t) = u (j+t) := by
  induction n generalizing i j with
  | zero => simp [block]
  | succ n ih =>
    rw [block, block, List.cons.injEq, ih]
    constructor
    · rintro ⟨h, ht⟩ (_ | t) htn
      · exact h
      simpa only [show i+1+t = i+t.succ by omega, show j+1+t = j+t.succ by omega]
        using ht t (by omega)
    · intro h
      refine ⟨h 0 (by omega), fun t ht => ?_⟩
      rw [show i+1+t = i+t.succ by omega, show j+1+t = j+t.succ by omega]
      exact h _ (by omega)

lemma unique_start (k : ℕ) (h : ∀ t < 3, w (2*k+t) = w (2*0+t)) : k = 0 := by
  by_contra hk
  have hp := (show ∀ p ∈ rows, (p.1, p.2.1, p.2.2.1) ≠ (2,1,1) by decide)
    (row k) (row_mem k (by omega))
  apply hp
  change (w (2*k), w (2*k+1), w (2*k+2)) = _
  rw [show w (2*k) = w (2*0) from h 0 (by decide), h 1 (by decide), h 2 (by decide)]
  exact congrArg (fun p : Row => (p.1,p.2.1,p.2.2.1)) row_zero

/- Of every four consecutive letters aligned at 4k, the last two encode
the smaller word. loc t is the location of encoded letter t, and cut s
counts the encoded letters strictly before s. -/
def loc (t : ℕ) := 4*(t/2)+2+t%2
def cut (s : ℕ) := 2*(s/4)+(s%4-2)

lemma loc_lt (t s : ℕ) : loc t < s ↔ t < cut s := by
  unfold loc cut
  omega

lemma encoded (c i j t : ℕ) :
    word c (4*i+loc t) = word c (4*j+loc t) ↔ w (2*i+t) = w (2*j+t) := by
  obtain ⟨p, rfl | rfl⟩ : ∃ p, t = 2*p ∨ t = 2*p+1 := ⟨t/2, by omega⟩
  · rw [show loc (2*p) = 4*p+2 by unfold loc; omega,
        show 4*i+(4*p+2) = 4*(i+p)+2 by omega, show 4*j+(4*p+2) = 4*(j+p)+2 by omega,
        twoChar, twoChar, show 2*i+2*p = 2*(i+p) by omega, show 2*j+2*p = 2*(j+p) by omega]
    have hi := (bounds (i+p)).1
    have hj := (bounds (j+p)).1
    omega
  · rw [show loc (2*p+1) = 4*p+3 by unfold loc; omega,
        show 4*i+(4*p+3) = 4*(i+p)+3 by omega, show 4*j+(4*p+3) = 4*(j+p)+3 by omega,
        threeChar, threeChar, show 2*i+(2*p+1) = 2*(i+p)+1 by omega,
        show 2*j+(2*p+1) = 2*(j+p)+1 by omega]
    have hi := (bounds (i+p)).2
    have hj := (bounds (j+p)).2
    omega

lemma fixed (c i j s : ℕ) (hs : s%4 < 2) (h : s ≤ 1 → (i = 0 ↔ j = 0)) :
    word c (4*i+s) = word c (4*j+s) := by
  obtain ⟨p, rfl | rfl⟩ : ∃ p, s = 4*p ∨ s = 4*p+1 := ⟨s/4, by omega⟩
  · rw [show 4*i+4*p = 4*(i+p) by omega, show 4*j+4*p = 4*(j+p) by omega, zeroChar, zeroChar]
    split_ifs <;> first | rfl | specialize h (by omega); omega
  · rw [show 4*i+(4*p+1) = 4*(i+p)+1 by omega, show 4*j+(4*p+1) = 4*(j+p)+1 by omega,
        oneChar, oneChar]
    split_ifs <;> first | rfl | specialize h (by omega); omega

lemma interval_iff (u : ℕ → ℕ) (i j r n : ℕ) :
    block u (i+r) n = block u (j+r) n ↔
    ∀ t, r ≤ t → t < r+n → u (i+t) = u (j+t) := by
  rw [block_iff]
  constructor
  · intro h t ht htn
    simpa only [show i+r+(t-r) = i+t by omega, show j+r+(t-r) = j+t by omega]
      using h (t-r) (by omega)
  · intro h t ht
    rw [add_assoc, add_assoc]
    exact h (r+t) (by omega) (by omega)

lemma reduce_block (c i j r n : ℕ) (hn : 8 ≤ n) :
    block (word c) (4*i+r) n = block (word c) (4*j+r) n ↔
    block w (2*i+cut r) (cut (r+n)-cut r) = block w (2*j+cut r) (cut (r+n)-cut r) := by
  rw [interval_iff, interval_iff]
  have hle : cut r ≤ cut (r+n) := by
    by_contra! hh
    have h := (loc_lt _ _).mpr hh
    exact lt_irrefl _ ((loc_lt _ (r+n)).mp (lt_of_lt_of_le h (by omega)))
  rw [Nat.add_sub_of_le hle]
  constructor
  · intro h t ht htn
    apply (encoded _ _ _ _).mp
    exact h _ (not_lt.mp (mt (loc_lt t r).mp (not_lt.mpr ht))) ((loc_lt t (r+n)).mpr htn)
  · intro h s hs hsn
    by_cases hfix : s%4 < 2
    · apply fixed _ _ _ _ hfix
      intro hs1
      have hr : cut r = 0 := by unfold cut; omega
      have hn3 : 3 ≤ cut (r+n) := by unfold cut; omega
      constructor
      · rintro rfl
        exact unique_start j (fun t ht => (h t (by omega) (by omega)).symm)
      · rintro rfl
        exact unique_start i (fun t ht => h t (by omega) (by omega))
    · have hl : loc (cut s) = s := by unfold loc cut; omega
      have hlow : cut r ≤ cut s := by
        exact not_lt.mp (mt (loc_lt _ _).mpr (by omega))
      have hupp : cut s < cut (r+n) := (loc_lt _ _).mp (by omega)
      simpa only [hl] using (encoded c i j (cut s)).mpr (h _ hlow hupp)

noncomputable def U (n : ℕ) := (windows 2 2 0 n).ncard
noncomputable def V (n : ℕ) := (windows 2 2 1 n).ncard

lemma reduce_count (c r n : ℕ) (hn : 8 ≤ n) :
    (windows c 4 r n).ncard = (windows 2 2 (cut r) (cut (r+n)-cut r)).ncard :=
  same_count _ _ (fun i j => reduce_block c i j r n hn)

lemma halves (c n : ℕ) (hc : c = 0 ∨ c = 2) (hn : 8 ≤ n) :
    (windows c 2 0 n).ncard = U (cut n) + U (cut (2+n)) ∧
    (windows c 2 1 n).ncard = U (cut (1+n)) + V (cut (3+n)-1) := by
  obtain ⟨_, h0, h1⟩ := separated c hc
  rw [card_split c 2 0 n (by omega) h0, card_split c 2 1 n (by omega) h1]
  change (windows c 4 0 n).ncard + (windows c 4 2 n).ncard = _ ∧
         (windows c 4 1 n).ncard + (windows c 4 3 n).ncard = _
  rw [reduce_count _ _ _ hn, reduce_count _ _ _ hn, reduce_count _ _ _ hn,
      reduce_count _ _ _ hn, zero_add]
  exact ⟨rfl, rfl⟩

lemma actual (n : ℕ) (hn : 8 ≤ n) : a n = U n + V n := by
  rw [original, card_split 0 1 0 n (by omega) (separated 0 (.inl rfl)).1]
  change (windows 0 2 0 n).ncard + (windows 0 2 1 n).ncard = _ + _
  obtain ⟨ha, hb⟩ := halves 0 n (.inl rfl) hn
  obtain ⟨ha', hb'⟩ := halves 2 n (.inr rfl) hn
  exact congrArg₂ (· + ·) (ha.trans ha'.symm) (hb.trans hb'.symm)

/- Solutions to the two counting recurrences. Here b is the left endpoint
of the dyadic interval, and q ranges from 0 to b inclusive. Keeping the
right endpoint makes the induction valid for windows crossing a boundary. -/
def uModel (b q : ℕ) :=
  if 2*q < b then (4*b + 5*q + 1)/2 else (5*b + 3*q)/2

def vModel (b q : ℕ) :=
  if q = 0 ∨ q = b then 2*(b+q)
  else if 2*q < b then (4*b + 5*q + 2)/2 else (5*b + 3*q - 1)/2

lemma mod_four (q : ℕ) : ∃ t, q = 4*t ∨ q = 4*t+1 ∨ q = 4*t+2 ∨ q = 4*t+3 :=
  ⟨q/4, by omega⟩

lemma cut0 (t : ℕ) : cut (4*t) = 2*t := by unfold cut; omega
lemma cut1 (t : ℕ) : cut (4*t+1) = 2*t := by unfold cut; omega
lemma cut2 (t : ℕ) : cut (4*t+2) = 2*t := by unfold cut; omega
lemma cut3 (t : ℕ) : cut (4*t+3) = 2*t+1 := by unfold cut; omega
lemma cut4 (t : ℕ) : cut (4*t+4) = 2*t+2 := by unfold cut; omega
lemma cut5 (t : ℕ) : cut (4*t+5) = 2*t+2 := by unfold cut; omega
lemma cut6 (t : ℕ) : cut (4*t+6) = 2*t+2 := by unfold cut; omega

lemma u_step (k q : ℕ) (hq : q ≤ 8*k) :
    uModel (8*k) q = uModel (4*k) (cut q) + uModel (4*k) (cut (q+2)) := by
  obtain ⟨t, rfl | rfl | rfl | rfl⟩ := mod_four q
  all_goals
    simp only [Nat.add_assoc, cut0, cut1, cut2, cut3, cut4, cut5, uModel]
    split_ifs <;> omega

lemma v_step (k q : ℕ) (hk : 0 < k) (hq : q ≤ 8*k) :
    vModel (8*k) q = uModel (4*k) (cut (q+1)) + vModel (4*k) (cut (q+3)-1) := by
  obtain ⟨t, rfl | rfl | rfl | rfl⟩ := mod_four q
  all_goals
    simp only [Nat.add_assoc, cut1, cut2, cut3, cut4, cut5, cut6,
      show 2*t+2-1 = 2*t+1 by omega, show 2*t+1-1 = 2*t by omega]
    simp only [uModel, vModel, Nat.succ_ne_zero, false_or]
    split_ifs <;> omega

lemma total (k q : ℕ) (hq : q < 4*k) :
    uModel (4*k) q + vModel (4*k) q =
      if q = 0 then 4*(4*k)
      else if 2*q < 4*k then 4*(4*k) + 5*q + 1 else 5*(4*k) + 3*q - 1 := by
  unfold uModel vModel
  split_ifs <;> omega

def Counts (b q : ℕ) : Prop :=
  U (b+q) = uModel b q ∧ V (b+q) = vModel b q

lemma base_low (q : ℕ) (hq : q < 4) : Counts 4 q := by
  unfold Counts U V
  rw [short_half _ _ _ (by omega), short_half _ _ _ (by omega),
      Set.ncard_coe_finset, Set.ncard_coe_finset]
  interval_cases q <;> constructor <;> decide

lemma base (q : ℕ) (hq : q ≤ 4) : Counts 4 q := by
  by_cases h : q < 4
  · exact base_low q h
  have hq4 : q = 4 := by omega
  subst q
  have h4 : U 4 = 8 ∧ V 4 = 8 := base_low 0 (by decide)
  have h8 : U 8 = U 4 + U 4 ∧ V 8 = U 4 + V 4 := halves 2 8 (.inr rfl) (by decide)
  change U 8 = 16 ∧ V 8 = 16
  rw [h8.1, h8.2, h4.1, h4.2]
  decide

lemma step (k : ℕ) (hk : 0 < k) (ih : ∀ q ≤ 4*k, Counts (4*k) q) :
    ∀ q ≤ 8*k, Counts (8*k) q := by
  intro q hq
  have h := halves 2 (8*k+q) (.inr rfl) (by omega)
  change U (8*k+q) = _ ∧ V (8*k+q) = _ at h
  have c0 : cut (8*k+q) = 4*k+cut q := by unfold cut; omega
  have c1 : cut (1+(8*k+q)) = 4*k+cut (q+1) := by unfold cut; omega
  have c2 : cut (2+(8*k+q)) = 4*k+cut (q+2) := by unfold cut; omega
  have c3 : cut (3+(8*k+q))-1 = 4*k+(cut (q+3)-1) := by unfold cut; omega
  rw [c0, c1, c2, c3] at h
  unfold Counts
  rw [h.1, h.2, (ih (cut q) (by unfold cut; omega)).1,
      (ih (cut (q+2)) (by unfold cut; omega)).1, (ih (cut (q+1)) (by unfold cut; omega)).1,
      (ih (cut (q+3)-1) (by unfold cut; omega)).2, u_step _ _ hq, v_step _ _ hk hq]
  exact ⟨rfl, rfl⟩

lemma counts (m : ℕ) : ∀ q ≤ 4*2^m, Counts (4*2^m) q := by
  induction m with
  | zero => exact base
  | succ m ih =>
    rw [show 4*2^(m+1) = 8*2^m by rw [pow_succ]; ring]
    exact step (2^m) (by positivity) ih

lemma actual_all (n : ℕ) (hn : 4 ≤ n) : a n = U n + V n := by
  by_cases h : 8 ≤ n
  · exact actual n h
  have h7 : n ≤ 7 := by omega
  rw [original, short_all _ _ h7, U, V, short_half _ _ _ (by omega),
    short_half _ _ _ (by omega), Set.ncard_coe_finset, Set.ncard_coe_finset, Set.ncard_coe_finset]
  interval_cases n <;> decide

end Complexity401524

open Complexity401524

theorem OMA.solution : type_of% @OMA.S_oeis_a401524_c2.main := by
  refine ⟨first_three.1, first_three.2.1, first_three.2.2, ?_⟩
  intro m q hm hq
  obtain ⟨j, rfl⟩ : ∃ j, m = j+2 := ⟨m-2, by omega⟩
  have hp : 2^(j+2) = 4*2^j := by rw [pow_add]; ring
  have hp' : 2^(j+2-1) = 2*2^j := by rw [show j+2-1 = j+1 by omega, pow_succ, mul_comm]
  rw [hp] at hq
  have hk : 0 < 2^j := by positivity
  obtain ⟨hu, hv⟩ := counts j q hq.le
  rw [hp, hp', actual_all _ (by omega), hu, hv, total _ _ hq]
  simp only [show 2*q < 4*2^j ↔ q < 2*2^j by omega]
