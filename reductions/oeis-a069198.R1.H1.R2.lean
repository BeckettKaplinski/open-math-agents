import OMAReductions.R_oeis_a069198_R1

-- Reduction oeis-a069198.R1.H1.R2 of step oeis-a069198.R1.H1
-- Credit: @winsid96

/-!
Any bounded orbit has a first repeat. The inverse trees below prove
a permanent lower bound from (a 44, a 45) = (259,117). They also
exclude a first visit to (715,504), whose 23-cycle violates the block
rule for arbitrary cycles. This motivates the reachability conditions
in both questions. The block analysis follows the idea of @TheBeems
in oeis-a069198.R1.H1.R1.

H2 tests a word at the first entrance, using a trace identity,
a primitive eigenvector and two different incoming digits. Once the
block rule holds, the successive visits after a digit 1 preserve x+2y
and follow just two affine maps. H1 asks for an inverse path obstruction
at the fixed points of their compositions.
-/

namespace OMA.R_oeis_a069198_R1_H1_R2

open Function OMA.S_oeis_a069198

/-- Regular words. An entry after a 1 has coprime coordinates x < y.
The weight x+2y is unchanged by either block. A binary word encodes
the affine inverse maps for 331 and 2331. Exclude a backwards path
to the first pair of the high tail for their primitive fixed points. -/
def H1 : Prop :=
  let letter (t : ℕ) := if 3 ∣ t then 3 else if 2 ∣ t then 2 else 1
  let back (r : ℕ) (q : ℕ × ℕ) := if 100+q.1 < r*q.2 ∧ letter (r*q.2) = r
    then (r*q.2-q.1,q.1) else (0,0)
  let undo (W : ℕ) (b : Bool) (v : ℤ) :=
    if b then 18*v-3*(W : ℤ) else 2*(W : ℤ)-9*v
  ∀ x y : ℕ, 100 < x → x < y → Nat.Coprime x y → ¬ 2 ∣ y → ¬ 3 ∣ y →
    ¬ 3 ∣ x+2*y → ∀ w : List Bool, w ≠ [] →
    w.foldr (undo (x+2*y)) (x : ℤ) = (x : ℤ) →
    ∀ u : List ℕ, u.foldr back (x,y) ≠ (259,117)

/-- Screen a periodic digit word by its trace, its primitive eigenvector
and the collision of two distinct incoming digits. Check the block
rule only for words that also avoid the exceptional 23-cycle and
pass the inverse path test. -/
def H2 : Prop :=
  let letter (t : ℕ) := if 3 ∣ t then 3 else if 2 ∣ t then 2 else 1
  let back (r : ℕ) (q : ℕ × ℕ) := if 100+q.1 < r*q.2 ∧ letter (r*q.2) = r
    then (r*q.2-q.1,q.1) else (0,0)
  let update (m : ℕ × ℕ × ℕ × ℕ) (r : ℕ) :=
    (r*m.2.2.1, r*m.2.2.2, m.1+m.2.2.1, m.2.1+m.2.2.2)
  ∀ p : ℕ, 0 < p → ∀ w : ℕ → ℕ, (∀ j, 1 ≤ w j ∧ w j ≤ 3) →
    (∀ j, w (j+p) = w j) →
    let v := (List.range p).map w
    let m := v.foldl update (1,0,0,1)
    let D := v.prod
    (if p%2 = 0 then m.1+m.2.2.2 = D+1 else m.1+m.2.2.2+1 = D) →
    ∀ x y g : ℕ, 100 < x → 100 < y → 0 < g → Nat.Coprime x y →
    m.2.1 = g*x → m.1+g*y = D →
    x < 2*y → y < 2*x → ¬ 3 ∣ y →
    v.foldr back (x,y) = (x,y) →
    (∀ k t : ℕ, k+t = p →
      ((List.range t).map (fun j => w (k+j))).foldr back (x,y) ≠ (715,504)) →
    ∀ r : ℕ, r ≠ w (p-1) → (∃ u : List ℕ, u.foldr back (back r (x,y)) = (259,117)) →
    ∀ j : ℕ, w j ≠ 3 →
      w (j+1) = 2 ∨ w (j+1) = 3 ∧ w (j+2) = 3 ∧ w (j+3) = 1


/-- A letter r sends (x,y) to (y,(x+y)/r). Track the numerator
matrix, the denominator and the alternating determinant, without division. -/
lemma matrix_path (s : ℕ → ℕ × ℕ) (w : ℕ → ℕ)
    (hs : ∀ j, (s (j+1)).1 = (s j).2)
    (hw : ∀ j, w j * (s (j+1)).2 = (s j).1 + (s j).2)
    (pos : ∀ j, 0 < w j) (p : ℕ) :
    let update (m : ℕ × ℕ × ℕ × ℕ) (r : ℕ) :=
    (r*m.2.2.1, r*m.2.2.2, m.1+m.2.2.1, m.2.1+m.2.2.2)
    let v := (List.range p).map w
    let m := v.foldl update (1,0,0,1)
    let D := v.prod
    0 < D ∧ 0 < m.2.2.2 ∧ (0 < p → 0 < m.2.1) ∧
    m.1 * (s 0).1 + m.2.1 * (s 0).2 = D * (s p).1 ∧
    m.2.2.1 * (s 0).1 + m.2.2.2 * (s 0).2 = D * (s p).2 ∧
    (if p%2 = 0 then m.1*m.2.2.2 = m.2.1*m.2.2.1 + D
     else m.1*m.2.2.2 + D = m.2.1*m.2.2.1) := by
  intro update
  induction p with
  | zero => simp
  | succ p ih =>
    let v := (List.range p).map w
    let m := v.foldl update (1,0,0,1)
    let D := v.prod
    obtain ⟨hD,hd,_,hx,hy,det⟩ := ih
    simp only [List.range_succ, List.map_append, List.map_singleton,
      List.foldl_append, List.foldl_cons, List.foldl_nil, List.prod_append,
      List.prod_singleton]
    change 0 < D * w p ∧ 0 < m.2.1 + m.2.2.2 ∧ (0 < p+1 → 0 < w p*m.2.2.2) ∧
      w p*m.2.2.1*(s 0).1 + w p*m.2.2.2*(s 0).2 = D*w p*(s (p+1)).1 ∧
      (m.1+m.2.2.1)*(s 0).1 + (m.2.1+m.2.2.2)*(s 0).2 = D*w p*(s (p+1)).2 ∧
      (if (p+1)%2=0 then
        w p*m.2.2.1*(m.2.1+m.2.2.2) = w p*m.2.2.2*(m.1+m.2.2.1) + D*w p
       else w p*m.2.2.1*(m.2.1+m.2.2.2) + D*w p = w p*m.2.2.2*(m.1+m.2.2.1))
    refine ⟨Nat.mul_pos hD (pos p), Nat.add_pos_right _ hd, fun _ => Nat.mul_pos (pos p) hd, ?_, ?_, ?_⟩
    · rw [hs]
      calc
        _ = w p * (m.2.2.1*(s 0).1 + m.2.2.2*(s 0).2) := by ring
        _ = _ := by rw [hy]; ring
    · calc
        _ = (m.1*(s 0).1+m.2.1*(s 0).2) + (m.2.2.1*(s 0).1+m.2.2.2*(s 0).2) := by ring
        _ = _ := by rw [hx, hy, Nat.mul_assoc D, hw]; ring
    · change (if p%2=0 then m.1*m.2.2.2=m.2.1*m.2.2.1+D
          else m.1*m.2.2.2+D=m.2.1*m.2.2.1) at det
      split at det <;> rename_i he
      · rw [if_neg (show (p+1)%2 ≠ 0 by omega)]
        calc
          _ = w p * (m.2.1*m.2.2.1 + D) + w p*m.2.2.1*m.2.2.2 := by ring
          _ = _ := by rw [← det]; ring
      · rw [if_pos (show (p+1)%2 = 0 by omega)]
        calc
          _ = w p * (m.2.1*m.2.2.1) + w p*m.2.2.1*m.2.2.2 := by ring
          _ = _ := by rw [← det]; ring


/-- A coprime returning pair is uniquely determined by the first row.
The determinant turns the trace condition into D+1 or D-1. -/
lemma spectrum {a b c d D x y : ℕ} (hx : 0 < x)
    (hb : 0 < b) (hD : 0 < D) (hxy : Nat.Coprime x y)
    (u : a*x+b*y = D*x) (v : c*x+d*y = D*y) :
    (∃ g : ℕ, 0 < g ∧ b = g*x ∧ a+g*y = D) ∧
    (a*d = b*c+D → a+d = D+1) ∧
    (a*d+D = b*c → a+d+1 = D) := by
  have tr : D*(a+d) + b*c = D*D + a*d := by
    apply Nat.eq_of_mul_eq_mul_right hx
    calc
      _ = D*(a*x) + d*(D*x) + b*c*x := by ring
      _ = D*(a*x) + d*(a*x+b*y) + b*c*x := by rw [u]
      _ = D*(a*x) + a*d*x + b*(c*x+d*y) := by ring
      _ = D*(a*x) + a*d*x + b*(D*y) := by rw [v]
      _ = D*(a*x+b*y) + a*d*x := by ring
      _ = _ := by rw [u]; ring
  refine ⟨?_, fun det => ?_, fun det => ?_⟩
  · have div : x ∣ b*y := by
      exact (Nat.dvd_add_right (dvd_mul_left x a)).mp (u.symm ▸ dvd_mul_left x D)
    obtain ⟨g,hg⟩ := hxy.dvd_of_dvd_mul_right div
    refine ⟨g, Nat.pos_of_ne_zero (fun e => ?_), by rw [hg, mul_comm], ?_⟩
    · rw [e, mul_zero] at hg
      omega
    · apply Nat.eq_of_mul_eq_mul_right hx
      rw [← u, hg]
      ring
  · apply Nat.eq_of_mul_eq_mul_left hD
    rw [Nat.mul_add D D 1, mul_one]
    omega
  · apply Nat.eq_of_mul_eq_mul_left hD
    rw [Nat.mul_add D (a+d) 1, mul_one]
    omega


/-- Two distinct predecessors enter the first point of a cycle.
The predecessor (ry-x,x) must have a positive first coordinate below 3x. -/
lemma two_predecessors {x y u v r t : ℕ} (hr : 1 ≤ r ∧ r ≤ 3)
    (ht : 1 ≤ t ∧ t ≤ 3) (hu : 0 < u ∧ u < 3*x) (hv : 0 < v ∧ v < 3*x)
    (eu : r*y = u+x) (ev : t*y = v+x) (ne : r ≠ t)
    (du : 3 ∣ u+x → r = 3) (dv : 3 ∣ v+x → t = 3) :
    x < 2*y ∧ y < 2*x ∧ ¬ 3 ∣ y := by
  have h3 : ¬ 3 ∣ y := by
    intro h
    exact ne ((du (eu ▸ dvd_mul_of_dvd_right h r)).trans
      (dv (ev ▸ dvd_mul_of_dvd_right h t)).symm)
  have ra : r = 1 ∨ r = 2 ∨ r = 3 := by omega
  have ta : t = 1 ∨ t = 2 ∨ t = 3 := by omega
  refine ⟨?_, ?_, h3⟩ <;> rcases ra with rfl | rfl | rfl <;>
    rcases ta with rfl | rfl | rfl <;> omega

lemma first_entry (s : ℕ → ℕ × ℕ) (d : ℕ → ℕ)
    (init : s 0 = (259,117)) (high : ∀ i, 100 < (s i).1)
    (pos : ∀ i, 0 < (s i).1 ∧ 0 < (s i).2)
    (shift : ∀ i, (s (i+1)).1 = (s i).2)
    (eqn : ∀ i, d i * (s (i+1)).2 = (s i).1 + (s i).2)
    (digit : ∀ i, 1 ≤ d i ∧ d i ≤ 3)
    (three : ∀ i, 3 ∣ (s i).1 + (s i).2 → d i = 3)
    (det : ∀ i j, s i = s j → s (i+1) = s (j+1))
    (repeats : ∃ i j, i < j ∧ s i = s j) :
    ∃ i p, 0 < p ∧ (∀ n, s (i+1+n+p) = s (i+1+n)) ∧ d i ≠ d (i+p) ∧
      (s (i+1)).1 < 2 * (s (i+1)).2 ∧ (s (i+1)).2 < 2 * (s (i+1)).1 ∧
      ¬ 3 ∣ (s (i+1)).2 := by
  classical
  have bound (i) : (s i).1 < 3 * (s i).2 := by
    cases i with
    | zero => rw [init]; decide
    | succ k =>
      rw [shift]
      have H := Nat.mul_le_mul_right (s (k+1)).2 (digit k).2
      rw [eqn] at H
      have := (pos k).1
      omega
  let k := Nat.find repeats
  obtain ⟨j,hj,hs⟩ := Nat.find_spec repeats
  change k < j at hj
  change s k = s j at hs
  obtain ⟨i,hi⟩ : ∃ i, k = i+1 := by
    by_cases hk : k = 0
    · rw [hk, init] at hs
      obtain ⟨u,hu⟩ : ∃ u, j = u+1 := ⟨j-1, by omega⟩
      rw [hu] at hs
      have h1 : (s u).2 = 259 := by rw [← shift, ← hs]
      have h2 : (s (u+1)).2 = 117 := by rw [← hs]
      have hh := eqn u
      rw [h1, h2] at hh
      have := high u
      have := (digit u).2
      omega
    · exact ⟨k-1, by omega⟩
  let p := j-k
  have hp : 0 < p := by omega
  have hj' : j = i+p+1 := by dsimp [p]; omega
  rw [hi, hj'] at hs
  have periodic (n : ℕ) : s (i+1+n+p) = s (i+1+n) := by
    induction n with
    | zero => simpa only [Nat.add_zero, show i+1+p=i+p+1 by omega] using hs.symm
    | succ n ih =>
      rw [show i+1+(n+1)+p=i+1+n+p+1 by omega]
      exact det _ _ ih
  have hy : (s (i+p)).2 = (s i).2 := by rw [← shift, ← hs, shift]
  have ev : d (i+p) * (s (i+1)).2 = (s (i+p)).1 + (s i).2 := by
    rw [hs, eqn, hy]
  have ne : d i ≠ d (i+p) := by
    intro h
    rw [← h, eqn] at ev
    have hq : s i = s (i+p) := Prod.ext (Nat.add_right_cancel ev) hy.symm
    exact Nat.find_min repeats (show i < k by omega) ⟨i+p, by omega, hq⟩
  refine ⟨i,p,hp,periodic,ne,?_⟩
  rw [shift]
  exact two_predecessors (digit i) (digit (i+p)) ⟨(pos i).1, bound i⟩
    ⟨(pos (i+p)).1, by rw [← hy]; exact bound _⟩ (eqn i) ev ne (three i)
    (by rw [← hy]; exact three _)


lemma reverse_path (s : ℕ → ℕ × ℕ) (d : ℕ → ℕ) (back : ℕ → ℕ × ℕ → ℕ × ℕ)
    (hb : ∀ j, back (d j) (s (j+1)) = s j) (k n : ℕ) :
    ((List.range n).map (fun j => d (k+j))).foldr back (s (k+n)) = s k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.foldr_append]
    rw [show k+(n+1) = k+n+1 by omega, List.map_singleton, List.foldr_cons,
      List.foldr_nil, hb]
    exact ih

/-- A tail consisting entirely of 3's would make the positive sum
of consecutive terms drop strictly every two steps. -/
lemma anchor (s : ℕ → ℕ × ℕ) (d : ℕ → ℕ)
    (pos : ∀ i, 0 < (s i).1 ∧ 0 < (s i).2)
    (shift : ∀ i, (s (i+1)).1 = (s i).2)
    (eqn : ∀ i, d i * (s (i+1)).2 = (s i).1 + (s i).2) (k : ℕ) :
    ∃ i, k ≤ i ∧ d i ≠ 3 := by
  by_contra! bad
  have decr (i : ℕ) (hi : k ≤ i) :
      (s (i+2)).1 + (s (i+2)).2 < (s i).1 + (s i).2 := by
    have u := eqn i
    have v := eqn (i+1)
    rw [bad i hi] at u
    rw [bad (i+1) (by omega), shift i] at v
    rw [show i+2 = (i+1)+1 by rfl, shift (i+1)]
    have := (pos i).1
    have := (pos i).2
    omega
  have drop (n : ℕ) :
      (s (k+2*n)).1 + (s (k+2*n)).2 + n ≤ (s k).1 + (s k).2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hv := decr (k+2*n) (by omega)
      rw [show k+2*(n+1) = k+2*n+2 by omega]
      omega
  have := drop ((s k).1+(s k).2+1)
  omega


/-- Read one entire period starting at the first entrance. The
preperiod supplies a legal reverse path with a different final digit. -/
lemma screen (h₂ : H2) (s : ℕ → ℕ × ℕ) (d : ℕ → ℕ)
    (init : s 0 = (259,117))
    (pos : ∀ i, 0 < (s i).1 ∧ 0 < (s i).2)
    (high : ∀ i, 100 < (s i).1 ∧ 100 < (s i).2 ∧ s i ≠ (715,504))
    (cop : ∀ i, Nat.Coprime (s i).1 (s i).2)
    (shift : ∀ i, (s (i+1)).1 = (s i).2)
    (eqn : ∀ i, d i * (s (i+1)).2 = (s i).1 + (s i).2)
    (digit : ∀ i, 1 ≤ d i ∧ d i ≤ 3)
    (same : ∀ i j, s i = s j → d i = d j)
    (i p : ℕ) (hp : 0 < p) (cyc : ∀ n, s (i+1+n+p) = s (i+1+n))
    (hne : d i ≠ d (i+p)) (hx : (s (i+1)).1 < 2*(s (i+1)).2)
    (hy : (s (i+1)).2 < 2*(s (i+1)).1) (h3 : ¬ 3 ∣ (s (i+1)).2) :
    let letter (t : ℕ) := if 3 ∣ t then 3 else if 2 ∣ t then 2 else 1
    let back (r : ℕ) (q : ℕ × ℕ) := if 100+q.1 < r*q.2 ∧ letter (r*q.2) = r
    then (r*q.2-q.1,q.1) else (0,0)
    (∀ j, back (d j) (s (j+1)) = s j) →
    ∀ j, i < j → d j ≠ 3 →
      d (j+1) = 2 ∨ d (j+1) = 3 ∧ d (j+2) = 3 ∧ d (j+3) = 1 := by
  intro letter back inv
  let u (j : ℕ) := s (i+1+j)
  let w (j : ℕ) := d (i+1+j)
  have up (j : ℕ) : u (j+p) = u j := by
    dsimp only [u]
    rw [← Nat.add_assoc, cyc]
  have wp (j : ℕ) : w (j+p) = w j := same _ _ (up j)
  have sh (j : ℕ) : (u (j+1)).1 = (u j).2 := by
    dsimp only [u]
    rw [← Nat.add_assoc, shift]
  have ee (j : ℕ) : w j * (u (j+1)).2 = (u j).1 + (u j).2 := by
    dsimp only [u,w]
    rw [← Nat.add_assoc, eqn]
  have ret : u p = u 0 := by simpa only [Nat.zero_add] using up 0
  let update (m : ℕ × ℕ × ℕ × ℕ) (r : ℕ) :=
    (r*m.2.2.1, r*m.2.2.2, m.1+m.2.2.1, m.2.1+m.2.2.2)
  let v := (List.range p).map w
  let m := v.foldl update (1,0,0,1)
  let D := v.prod
  obtain ⟨hD,_,hb,r,t,det⟩ := matrix_path u w sh ee (fun j => (digit _).1) p
  rw [ret] at r t
  obtain ⟨⟨g,hg,hb',ha'⟩,even,odd⟩ :=
    spectrum (pos (i+1)).1 (hb hp) hD (cop (i+1)) r t
  have tr : (if p%2=0 then m.1+m.2.2.2 = D+1 else m.1+m.2.2.2+1 = D) := by
    split at det <;> rename_i hh
    · rw [if_pos hh]
      exact even det
    · rw [if_neg hh]
      exact odd det
  have path : v.foldr back (s (i+1)) = s (i+1) := by
    have H := reverse_path s d back inv (i+1) p
    rw [show s (i+1+p) = s (i+1) from ret] at H
    exact H
  have avoid (k t : ℕ) (e : k+t = p) :
      ((List.range t).map (fun j => w (k+j))).foldr back (s (i+1)) ≠ (715,504) := by
    have h := reverse_path s d back inv (i+1+k) t
    rw [Nat.add_assoc (i+1) k t,e,show s (i+1+p) = s (i+1) from ret] at h
    simp only [w, ← Nat.add_assoc]
    rw [h]
    exact (high _).2.2
  have incoming : d i ≠ w (p-1) := by
    dsimp only [w]
    rwa [show i+1+(p-1) = i+p by omega]
  have before : ∃ z : List ℕ, z.foldr back (back (d i) (s (i+1))) = (259,117) := by
    refine ⟨(List.range i).map (fun j => d (0+j)), ?_⟩
    rw [inv, ← init]
    simpa only [Nat.zero_add] using reverse_path s d back inv 0 i
  have law := h₂ p hp w (fun j => digit _) wp tr (s (i+1)).1 (s (i+1)).2 g
    (high _).1 (high _).2.1 hg (cop _) hb' ha' hx hy h3 path avoid (d i) incoming before
  intro j hj
  obtain ⟨z,rfl⟩ : ∃ z, j = i+1+z := ⟨j-(i+1), by omega⟩
  simpa only [w,Nat.add_assoc] using law z


/-- An infinite run of 2's repeatedly halves a nonzero difference. -/
lemma no_tail_two (s : ℕ → ℕ × ℕ) (d : ℕ → ℕ)
    (ne : ∀ i, (s i).1 ≠ (s i).2)
    (shift : ∀ i, (s (i+1)).1 = (s i).2)
    (eqn : ∀ i, d i * (s (i+1)).2 = (s i).1 + (s i).2)
    (k : ℕ) (all : ∀ j, k ≤ j → d j = 2) : False := by
  let gap (j : ℕ) := ((s j).1-(s j).2) + ((s j).2-(s j).1)
  have down (j) (hj : k ≤ j) : gap (j+1) < gap j := by
    dsimp only [gap]
    rw [shift]
    have hh := eqn j
    rw [all j hj] at hh
    have := ne j
    omega
  have bound (n) : gap (k+n) + n ≤ gap k := by
    induction n with
    | zero => simp
    | succ n ih =>
      have := down (k+n) (by omega)
      rw [← Nat.add_assoc k n 1]
      omega
  have := bound (gap k+1)
  omega

/-- Locate a digit 1 in the periodic tail. -/
lemma marker (s : ℕ → ℕ × ℕ) (d : ℕ → ℕ)
    (pos : ∀ i, 0 < (s i).1 ∧ 0 < (s i).2)
    (ne : ∀ i, (s i).1 ≠ (s i).2)
    (shift : ∀ i, (s (i+1)).1 = (s i).2)
    (eqn : ∀ i, d i * (s (i+1)).2 = (s i).1 + (s i).2)
    (k : ℕ) (law : ∀ j, k < j → d j ≠ 3 →
      d (j+1) = 2 ∨ d (j+1) = 3 ∧ d (j+2) = 3 ∧ d (j+3) = 1) :
    ∃ i, k < i ∧ d i = 1 := by
  obtain ⟨i,hi,hn⟩ := anchor s d pos shift eqn (k+1)
  by_contra! h
  have next (j) (hj : k < j) (hn : d j ≠ 3) : d (j+1) = 2 := by
    rcases law j hj hn with a | ⟨_,_,c⟩
    · exact a
    · exact (h _ (by omega) c).elim
  apply no_tail_two s d ne shift eqn (i+1)
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact next _ hi hn
  | succ j hj ih => exact next _ (by omega) (by omega)

/-- At a boundary after a non-3, the new y is prime to 3.
If the weight were divisible by 3, only 2 could follow, forever. -/
lemma weight_not_three (s : ℕ → ℕ × ℕ) (d : ℕ → ℕ)
    (ne : ∀ i, (s i).1 ≠ (s i).2)
    (shift : ∀ i, (s (i+1)).1 = (s i).2)
    (eqn : ∀ i, d i * (s (i+1)).2 = (s i).1 + (s i).2)
    (three : ∀ i, d i = 3 ↔ 3 ∣ (s i).1 + (s i).2)
    (k : ℕ) (law : ∀ j, k < j → d j ≠ 3 →
      d (j+1) = 2 ∨ d (j+1) = 3 ∧ d (j+2) = 3 ∧ d (j+3) = 1)
    (i : ℕ) (hi : k < i) (hn : d i ≠ 3) :
    ¬ 3 ∣ (s (i+1)).1 + 2*(s (i+1)).2 := by
  intro bad
  have run (n : ℕ) : d (i+n) ≠ 3 ∧
      3 ∣ (s (i+n+1)).1 + 2*(s (i+n+1)).2 := by
    induction n with
    | zero => exact ⟨hn,bad⟩
    | succ n ih =>
      let j := i+n
      have hy : ¬ 3 ∣ (s (j+1)).2 := by
        intro h
        apply ih.1
        apply (three j).mpr
        rw [← eqn]
        exact dvd_mul_of_dvd_right h _
      have ht : d (j+1) = 2 := by
        rcases law j (by dsimp [j]; omega) ih.1 with h | ⟨h,_,_⟩
        · exact h
        · have h3 := (three _).mp h
          exact (hy ((Nat.dvd_add_right h3).mp (by
            rw [show (s (j+1)).1 + (s (j+1)).2 + (s (j+1)).2 =
                (s (j+1)).1 + 2*(s (j+1)).2 by omega]
            exact ih.2))).elim
      have e := eqn (j+1)
      rw [ht] at e
      change d (j+1) ≠ 3 ∧ 3 ∣ (s (j+1+1)).1 + 2*(s (j+1+1)).2
      refine ⟨by omega,?_⟩
      rw [shift (j+1), e, show (s (j+1)).2 + ((s (j+1)).1 + (s (j+1)).2) =
          (s (j+1)).1 + 2*(s (j+1)).2 by omega]
      exact ih.2
  apply no_tail_two s d ne shift eqn (i+1)
  intro j hj
  obtain ⟨n,rfl⟩ : ∃ n, j = i+n+1 := ⟨j-i-1, by omega⟩
  apply (law (i+n) (by omega) (run n).1).resolve_right
  exact fun h => (run (n+1)).1 h.1


/-- Adjacent 2's would make x+2y divisible by 3. Thus the interval
from one 1 to the next reads either 331 or 2331. Compress both blocks
into affine relations on their first coordinates. -/
lemma next_marker (s : ℕ → ℕ × ℕ) (d : ℕ → ℕ)
    (ne : ∀ i, (s i).1 ≠ (s i).2)
    (shift : ∀ i, (s (i+1)).1 = (s i).2)
    (eqn : ∀ i, d i * (s (i+1)).2 = (s i).1 + (s i).2)
    (three : ∀ i, d i = 3 ↔ 3 ∣ (s i).1 + (s i).2)
    (k : ℕ) (law : ∀ j, k < j → d j ≠ 3 →
      d (j+1) = 2 ∨ d (j+1) = 3 ∧ d (j+2) = 3 ∧ d (j+3) = 1)
    (j : ℕ) (hj : k < j) (dj : d j = 1) :
    let X (i : ℕ) := (s (i+1)).1
    let W (i : ℕ) := X i + 2*(s (i+1)).2
    ∃ l, j < l ∧ d l = 1 ∧ (∀ m, j < m → d m = 1 → l ≤ m) ∧
      W l = W j ∧ (X j + 9 * X l = 2 * W j ∨ X j + 3 * W j = 18 * X l) := by
  intro X W
  have h0 := eqn j
  have h1 := eqn (j+1)
  have h2 := eqn (j+2)
  have h3 := eqn (j+3)
  have h4 := eqn (j+4)
  rw [dj,one_mul] at h0
  rw [show (s (j+2)).1 = (s (j+1)).2 from shift (j+1)] at h2
  rw [show (s (j+3)).1 = (s (j+2)).2 from shift (j+2)] at h3
  rw [show (s (j+4)).1 = (s (j+3)).2 from shift (j+3)] at h4
  change d (j+1)*(s (j+2)).2 = _ at h1
  change d (j+2)*(s (j+3)).2 = _ at h2
  change d (j+3)*(s (j+4)).2 = _ at h3
  rcases law j hj (by omega) with ht | ⟨h,h',h''⟩
  · have ht' : d (j+2) ≠ 2 := by
      intro e
      have hn := weight_not_three s d ne shift eqn three k law j hj (by omega)
      have n₀ := mt (three j).mpr (show d j ≠ 3 by omega)
      have n₁ := mt (three (j+1)).mpr (show d (j+1) ≠ 3 by omega)
      have n₂ := mt (three (j+2)).mpr (show d (j+2) ≠ 3 by omega)
      rw [show (s (j+2)).1 = (s (j+1)).2 from shift (j+1)] at n₂
      rw [ht] at h1
      rw [← h0] at n₀
      rw [← h1] at n₁
      have hres (a b : ℕ) (ha : ¬ 3 ∣ a) (hb : ¬ 3 ∣ 2*b) (hs : ¬ 3 ∣ a+b) :
          3 ∣ 2*b+a := by
        rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
        rw [Nat.dvd_iff_mod_eq_zero] at ha hb
        rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod] at hs
        rw [Nat.mul_mod] at hb ⊢
        have ca : a%3 = 1 ∨ a%3 = 2 := by omega
        have cb : b%3 = 0 ∨ b%3 = 1 ∨ b%3 = 2 := by omega
        rcases ca with h|h <;> rcases cb with g|g|g <;> simp [h,g] at hb hs ⊢
      apply hn
      rw [show (s (j+1)).1 + 2*(s (j+1)).2 =
          2*(s (j+2)).2 + (s (j+1)).2 by omega]
      exact hres _ _ n₀ n₁ n₂
    obtain ⟨e,e',e''⟩ := (law (j+1) (by omega) (by omega)).resolve_left ht'
    change d (j+2) = 3 at e
    change d (j+3) = 3 at e'
    change d (j+4) = 1 at e''
    rw [ht] at h1
    rw [e] at h2
    rw [e'] at h3
    rw [e''] at h4
    have minimum (m) (hm : j < m) (he : d m = 1) : j+4 ≤ m := by
      have : m ≠ j+1 := by intro h; rw [h,ht] at he; omega
      have : m ≠ j+2 := by intro h; rw [h,e] at he; omega
      have : m ≠ j+3 := by intro h; rw [h,e'] at he; omega
      omega
    refine ⟨j+4,by omega,e'',minimum,?_,Or.inr ?_⟩ <;> dsimp only [W,X] <;>
      rw [shift (j+4)] <;> omega
  · rw [h] at h1
    rw [h'] at h2
    rw [h''] at h3
    have minimum (m) (hm : j < m) (he : d m = 1) : j+3 ≤ m := by
      have : m ≠ j+1 := by intro a; rw [a,h] at he; omega
      have : m ≠ j+2 := by intro a; rw [a,h'] at he; omega
      omega
    refine ⟨j+3,by omega,h'',minimum,?_,Or.inl ?_⟩ <;> dsimp only [W,X] <;>
      rw [shift (j+3)] <;> try rw [show j+3+1=j+4 by rfl]
    all_goals omega


/-- Compose from right to left, so each multiplier remains integral.
No division or search for the intermediate terms is needed. -/
lemma affine_path (d X W : ℕ → ℕ) (k : ℕ)
    (rise : ∀ j, k < j → d j = 1 →
      ∃ l, j < l ∧ d l = 1 ∧ (∀ m, j < m → d m = 1 → l ≤ m) ∧
        W l = W j ∧ (X j + 9 * X l = 2 * W j ∨ X j + 3 * W j = 18 * X l))
    (j n : ℕ) (hj : k < j) (dj : d j = 1) (dn : d (j+n) = 1) :
    let undo (W : ℕ) (b : Bool) (v : ℤ) :=
    if b then 18*v-3*(W : ℤ) else 2*(W : ℤ)-9*v
    ∃ w : List Bool, (0 < n → w ≠ []) ∧ w.foldr (undo (W j)) (X (j+n)) = (X j : ℤ) := by
  intro undo
  induction n using Nat.strong_induction_on generalizing j with
  | h n ih =>
    by_cases nz : n = 0
    · subst n
      exact ⟨[],by omega,rfl⟩
    obtain ⟨l,hl,dl,first,weight,rel⟩ := rise j hj dj
    have last := first (j+n) (by omega) dn
    have add : l+(j+n-l) = j+n := by omega
    obtain ⟨w,_,hw⟩ := ih (j+n-l) (by omega) l (by omega) dl (by rwa [add])
    rw [weight,add] at hw
    rcases rel with e | e
    · refine ⟨false :: w,fun _ => List.cons_ne_nil _ _,?_⟩
      rw [List.foldr_cons,hw]
      change 2*(W j : ℤ)-9*(X l : ℤ) = (X j : ℤ)
      omega
    · refine ⟨true :: w,fun _ => List.cons_ne_nil _ _,?_⟩
      rw [List.foldr_cons,hw]
      change 18*(X l : ℤ)-3*(W j : ℤ) = (X j : ℤ)
      omega

-- From @TheBeems, with the prior source below for the step identity.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bb2ef8fd3e5eff9673e07e12d6acb661e6d6766e/reductions/oeis-a069198.R1.H1.R1.lean#L41-L92 (via LTS Wiki)
-- The divisor identity and coprimality argument are adapted from
-- OMA.R_oeis_a069198_R2.main, already proved in the following source.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/reductions/oeis-a069198.R2.lean#L29-L69 (via LTS Wiki)
theorem step_factor (s : ℕ) : ∃ d : ℕ, d * step s = s ∧ d ≤ 3 := by
  unfold step
  split_ifs with h3 h2
  · exact ⟨3, Nat.mul_div_cancel' h3, le_rfl⟩
  · exact ⟨2, Nat.mul_div_cancel' h2, by decide⟩
  · exact ⟨1, Nat.one_mul s, by decide⟩

private theorem state_coprime (n : ℕ) : Nat.Coprime (a (n + 1)) (a (n + 2)) := by
  induction n with
  | zero => decide
  | succ n ih =>
    let x := a (n + 1)
    let y := a (n + 2)
    change Nat.Coprime y (step (y + x))
    apply Nat.coprime_iff_gcd_eq_one.mpr
    let g := Nat.gcd y (step (y + x))
    have hy : g ∣ y := Nat.gcd_dvd_left _ _
    have hz : g ∣ step (y + x) := Nat.gcd_dvd_right _ _
    obtain ⟨d, hd, _⟩ := step_factor (y + x)
    have hs : g ∣ y + x := by
      rw [← hd]
      exact dvd_mul_of_dvd_right hz d
    have hx : g ∣ x := by simpa using Nat.dvd_sub hs hy
    have hg : g ∣ Nat.gcd x y := Nat.dvd_gcd hx hy
    change Nat.Coprime x y at ih
    rw [ih.gcd_eq_one] at hg
    exact Nat.dvd_one.mp hg

-- The finite box argument uses the preimage method in the parent reduction.
private theorem state_collision (B : ℕ) (hB : ∀ n : ℕ, a n ≤ B) :
    ∃ i j : ℕ, i < j ∧ (a (43 + i + 1), a (43 + i + 2)) = (a (43 + j + 1), a (43 + j + 2)) := by
  let state (n : ℕ) : ℕ × ℕ := (a (43 + n + 1), a (43 + n + 2))
  change ∃ i j : ℕ, i < j ∧ state i = state j
  by_contra h
  have hinj : Function.Injective state := by
    intro i j hij
    rcases lt_trichotomy i j with hij' | hij' | hij'
    · exact (h ⟨i, j, hij', hij⟩).elim
    · exact hij'
    · exact (h ⟨j, i, hij', hij.symm⟩).elim
  let box := Set.Icc (0 : ℕ) B ×ˢ Set.Icc (0 : ℕ) B
  have hbox : box.Finite := (Set.finite_Icc 0 B).prod (Set.finite_Icc 0 B)
  have hf : (state ⁻¹' box).Finite := hbox.preimage hinj.injOn
  obtain ⟨N, hN⟩ := hf.bddAbove
  have hmem : N + 1 ∈ state ⁻¹' box :=
    ⟨⟨Nat.zero_le _, hB _⟩, ⟨Nat.zero_le _, hB _⟩⟩
  have hle : N + 1 ≤ N := hN hmem
  omega


/- A closed tree certificate. Test both sets of roots with List.all so
the kernel evaluates the recursively defined tests only at numerals.
The kernel checks that 100 levels suffice. The guard ensures r*y-x
is strictly positive. -/
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3500000 in
lemma closed_trees :
  ∃ tree : ℕ → ℕ → ℕ → Bool,
    (∀ x y, tree 0 x y = false) ∧
    (∀ n x y, tree (n+1) x y =
      let trial (r : ℕ) :=
        !(Nat.ble (101+x) (r*y) && Nat.ble (1+r*y) (4*x) &&
          (Nat.beq r 3 || (!Nat.beq (y%3) 0 && (Nat.beq r 2 || Nat.beq (y%2) 1))) &&
          Nat.beq (Nat.gcd r x) 1 && !(Nat.beq (r*y-x) 715 && Nat.beq x 504)) ||
          Nat.casesOn (motive := fun _ => Bool) (r*y-x) false (fun z => tree n (z+1) x)
      !(Nat.beq x 259 && Nat.beq y 117) && trial 1 && trial 2 && trial 3) ∧
  let tests (x y : ℕ) :=
    !(Nat.ble (x+y) 300 && Nat.beq ((x+y)%3) 0 && Nat.beq (Nat.gcd x y) 1) ||
      tree 100 x y
  let all := (List.range 100).all (fun i =>
    (List.range 100).all (fun j => tests (101+i) (101+j)))
  all = true ∧ ([0] : List ℕ).all (fun i => tree 100 (715+i) 504) = true := by
  let tree : ℕ → ℕ → ℕ → Bool := Nat.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun _ _ => false) (fun _ f x y =>
      let trial (r : ℕ) :=
        !(Nat.ble (101+x) (r*y) && Nat.ble (1+r*y) (4*x) &&
          (Nat.beq r 3 || (!Nat.beq (y%3) 0 && (Nat.beq r 2 || Nat.beq (y%2) 1))) &&
          Nat.beq (Nat.gcd r x) 1 && !(Nat.beq (r*y-x) 715 && Nat.beq x 504)) ||
          Nat.casesOn (motive := fun _ => Bool) (r*y-x) false (fun z => f (z+1) x)
      !(Nat.beq x 259 && Nat.beq y 117) && trial 1 && trial 2 && trial 3)
  refine ⟨tree, fun _ _ => rfl, fun _ _ _ => rfl, ?_⟩
  rw [← Bool.and_eq_true]
  unfold tree
  decide +kernel


/-- Compute the starting point of the high tail by threading just two
successive terms. Case analysis forces evaluation of each new numeral. -/
lemma start_tail (s : ℕ → ℕ × ℕ) (init : s 0 = (1,6))
    (next : ∀ i, s (i+1) = ((s i).2, step ((s i).2+(s i).1))) :
    s 43 = (259,117) := by
  let run : ℕ → ℕ → ℕ → ℕ × ℕ := Nat.rec (motive := fun _ => ℕ → ℕ → ℕ × ℕ)
    (fun x y => (x,y)) (fun _ f x y =>
      Nat.casesOn (motive := fun _ => ℕ × ℕ) (step (y+x)) (f y 0) (fun z => f y (z+1)))
  have move (n k : ℕ) : s (k+n) = run n (s k).1 (s k).2 := by
    induction n generalizing k with
    | zero => rfl
    | succ n ih =>
      rw [show k+(n+1) = k+1+n by omega, ih (k+1), next k]
      change run n (s k).2 (step ((s k).2+(s k).1)) =
        Nat.casesOn (motive := fun _ => ℕ × ℕ) (step ((s k).2+(s k).1))
          (run n (s k).2 0) (fun z => run n (s k).2 (z+1))
      cases step ((s k).2+(s k).1) <;> rfl
  have h : run 43 1 6 = (259,117) := by
    unfold run
    decide +kernel
  have e := move 43 0
  rw [Nat.zero_add,init] at e
  exact e.trans h


/- Above 100 a first drop can only divide by three, from the triangle
x,y > 100, x+y ≤ 300. The same reverse search rules out a first visit
to the exceptional 23-cycle at (715,504). A search that runs out of
fuel fails, so the depth need not be justified by a separate estimate. -/
set_option maxHeartbeats 1300000 in
lemma high_tail (s : ℕ → ℕ × ℕ) (d : ℕ → ℕ)
    (init : s 0 = (1,6))
    (next : ∀ i, s (i+1) = ((s i).2, step ((s i).2+(s i).1)))
    (pos : ∀ i, 0 < (s i).1 ∧ 0 < (s i).2)
    (cop : ∀ i, Nat.Coprime (s i).1 (s i).2)
    (shift : ∀ i, (s (i+1)).1 = (s i).2)
    (eqn : ∀ i, d i * (s (i+1)).2 = (s i).1 + (s i).2)
    (digit : ∀ i, 1 ≤ d i ∧ d i ≤ 3)
    (pick : ∀ i, d i = if 3 ∣ (s i).1+(s i).2 then 3 else
      if 2 ∣ (s i).1+(s i).2 then 2 else 1) :
    ∀ k, 43 ≤ k → 100 < (s k).1 ∧ 100 < (s k).2 ∧ s k ≠ (715,504) := by
  have hstart := start_tail s init next
  obtain ⟨tree,base,advance,cert⟩ := closed_trees
  let gate (r x y : ℕ) :=
    let ok := Nat.ble (101+x) (r*y) && Nat.ble (1+r*y) (4*x) &&
      (Nat.beq r 3 || (!Nat.beq (y%3) 0 && (Nat.beq r 2 || Nat.beq (y%2) 1))) &&
      Nat.beq (Nat.gcd r x) 1
    ok && !(Nat.beq (r*y-x) 715 && Nat.beq x 504)
  let tests (x y : ℕ) :=
    !(Nat.ble (x+y) 300 && Nat.beq ((x+y)%3) 0 && Nat.beq (Nat.gcd x y) 1) ||
      tree 100 x y
  let all := (List.range 100).all (fun i =>
    (List.range 100).all (fun j => tests (101+i) (101+j)))
  have ratio (k : ℕ) : (s k).1 < 3*(s k).2 := by
    cases k with
    | zero => rw [init]; decide
    | succ k =>
      have e := Nat.mul_le_mul_right (s (k+1)).2 (digit k).2
      rw [eqn] at e
      rw [shift]
      have := (pos k).1
      omega
  let safe (k : ℕ) := 100 < (s k).1 ∧ 100 < (s k).2 ∧ s k ≠ (715,504)
  have exclude (n k : ℕ) (hk : 43 ≤ k) (earlier : ∀ j, 43 ≤ j → j < k → safe j)
      (ok : tree n (s k).1 (s k).2 = true) : False := by
    induction n generalizing k with
    | zero => rw [base] at ok; contradiction
    | succ n ih =>
      let x := (s k).1
      let y := (s k).2
      let trial (r : ℕ) :=
        !gate r x y ||
          Nat.casesOn (motive := fun _ => Bool) (r*y-x) false (fun z => tree n (z+1) x)
      rw [advance] at ok
      change (!(Nat.beq x 259 && Nat.beq y 117) && trial 1 && trial 2 && trial 3) = true at ok
      simp only [Bool.and_eq_true] at ok
      obtain ⟨⟨⟨away,h1⟩,h2⟩,h3⟩ := ok
      by_cases h : k = 43
      · dsimp only [x,y] at away
        rw [h,hstart] at away
        contradiction
      obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
      obtain ⟨lo,_,avoid⟩ := earlier j (by omega) (by omega)
      have t : trial (d j) = true := by
        have := digit j
        rcases (show d j = 1 ∨ d j = 2 ∨ d j = 3 by omega) with e|e|e
        · rwa [e]
        · rwa [e]
        · rwa [e]
      have g : Nat.Coprime (d j) (s j).2 :=
        Nat.Coprime.of_dvd_left ⟨(s (j+1)).2, (eqn j).symm⟩
          (Nat.coprime_add_self_left.mpr (cop j))
      have no : (s j).1 ≠ 715 ∨ (s j).2 ≠ 504 := by
        by_contra! e
        exact avoid (Prod.ext e.1 e.2)
      have rule : d j = 3 ∨ ((s (j+1)).2 % 3 ≠ 0 ∧
          (d j = 2 ∨ (s (j+1)).2 % 2 = 1)) := by
        have h := pick j
        have e := eqn j
        split_ifs at h <;> rw [h] at e ⊢ <;> omega
      have guard : gate (d j) x y = true := by
        have allowed : (Nat.ble (101+x) (d j*y) && Nat.ble (1+d j*y) (4*x) &&
            (Nat.beq (d j) 3 || (!Nat.beq (y%3) 0 &&
              (Nat.beq (d j) 2 || Nat.beq (y%2) 1))) &&
            Nat.beq (Nat.gcd (d j) x) 1) = true := by
          simp only [Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq,Nat.beq_eq,
            Bool.not_eq_true',← Bool.not_eq_true]
          dsimp only [x,y]
          rw [eqn,shift]
          have := ratio j
          exact ⟨⟨⟨by omega,by omega⟩,rule⟩,g.gcd_eq_one⟩
        have away' : (!(Nat.beq (d j*y-x) 715 && Nat.beq x 504)) = true := by
          simp only [Bool.not_eq_true',← Bool.not_eq_true,Bool.and_eq_true,Nat.beq_eq]
          dsimp only [x,y]
          rw [eqn,shift,Nat.add_sub_cancel]
          tauto
        dsimp only [gate]
        rw [allowed,away']
        rfl
      unfold trial at t
      rw [guard] at t
      dsimp only [x,y] at t
      rw [eqn,shift,Nat.add_sub_cancel] at t
      apply ih j (by omega) (fun u a b => earlier u a (by omega))
      cases hz : (s j).1 with
      | zero => omega
      | succ z => rw [hz] at t; exact t
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    have earlier : ∀ j, 43 ≤ j → j < k → safe j := fun j a b => ih j b a
    have avoid : s k ≠ (715,504) := by
      intro eq
      apply exclude 100 k hk earlier
      rw [eq]
      exact List.all_eq_true.mp cert.2 0 (by simp)
    by_cases h : k = 43
    · rw [h,hstart]
      decide
    obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
    obtain ⟨lo,hi,_⟩ := earlier j (by omega) (by omega)
    refine ⟨by rw [shift]; exact hi, ?_, avoid⟩
    by_contra! small
    have three : d j = 3 := by
      have lim := digit j
      by_contra hne
      have e := Nat.mul_le_mul_right (s (j+1)).2 (show d j ≤ 2 by omega)
      rw [eqn] at e
      omega
    have e := eqn j
    rw [three] at e
    have cell : tests (s j).1 (s j).2 = true := by
      have c := List.all_eq_true.mp cert.1 ((s j).1-101) (List.mem_range.mpr (by omega))
      have b := List.all_eq_true.mp c ((s j).2-101) (List.mem_range.mpr (by omega))
      rwa [show 101+((s j).1-101) = (s j).1 by omega,
        show 101+((s j).2-101) = (s j).2 by omega] at b
    dsimp only [tests] at cell
    have cond : (Nat.ble ((s j).1+(s j).2) 300 &&
        Nat.beq (((s j).1+(s j).2)%3) 0 && Nat.beq (Nat.gcd (s j).1 (s j).2) 1) = true := by
      simp only [Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq]
      exact ⟨⟨by omega,by omega⟩,(cop j).gcd_eq_one⟩
    rw [cond] at cell
    exact exclude 100 j (by omega) (fun u a b => earlier u a (by omega)) cell


lemma tail_facts :
    let s (n : ℕ) := (a (n+1), a (n+2))
    s 43 = (259,117) ∧
    ∀ k, 43 ≤ k → 100 < (s k).1 ∧ 100 < (s k).2 ∧ s k ≠ (715,504) := by
  intro s
  let letter (t : ℕ) := if 3 ∣ t then 3 else if 2 ∣ t then 2 else 1
  let d (i : ℕ) := letter ((s i).1+(s i).2)
  have init : s 0 = (1,6) := rfl
  have shift (i : ℕ) : (s (i+1)).1 = (s i).2 := rfl
  have next (i : ℕ) : s (i+1) = ((s i).2, step ((s i).2 + (s i).1)) := rfl
  have eqn (i : ℕ) : d i * (s (i+1)).2 = (s i).1 + (s i).2 := by
    rw [next, Nat.add_comm (s i).2 (s i).1]
    dsimp only [d, letter, step]
    split_ifs with h3 h2
    · exact Nat.mul_div_cancel' h3
    · exact Nat.mul_div_cancel' h2
    · exact one_mul _
  have digit (i : ℕ) : 1 ≤ d i ∧ d i ≤ 3 := by
    dsimp only [d, letter]
    split_ifs <;> decide
  have pos (i : ℕ) : 0 < (s i).1 ∧ 0 < (s i).2 := by
    induction i with
    | zero => rw [init]; decide
    | succ i ih =>
      refine ⟨by rw [shift]; exact ih.2, Nat.pos_of_ne_zero (fun h => ?_)⟩
      have hh := eqn i
      rw [h,mul_zero] at hh
      omega
  exact ⟨start_tail s init next,
    high_tail s d init next pos (fun i => state_coprime i) shift eqn digit (fun _ => rfl)⟩


theorem main : H1 → H2 → OMA.R_oeis_a069198_R1.H1 := by
  intro h₁ h₂ B
  by_contra! bounded
  let s (n : ℕ) := (a (43+n+1), a (43+n+2))
  let letter (t : ℕ) := if 3 ∣ t then 3 else if 2 ∣ t then 2 else 1
  let back (r : ℕ) (q : ℕ × ℕ) := if 100+q.1 < r*q.2 ∧ letter (r*q.2) = r
    then (r*q.2-q.1,q.1) else (0,0)
  let d (i : ℕ) := letter ((s i).1+(s i).2)
  have init : s 0 = (259,117) := tail_facts.1
  have high (i : ℕ) : 100 < (s i).1 ∧ 100 < (s i).2 ∧ s i ≠ (715,504) :=
    tail_facts.2 _ (Nat.le_add_right 43 i)
  have shift (i : ℕ) : (s (i+1)).1 = (s i).2 := rfl
  have next (i : ℕ) : s (i+1) = ((s i).2, step ((s i).2 + (s i).1)) := rfl
  have det (i j : ℕ) (h : s i = s j) : s (i+1) = s (j+1) := by rw [next i,next j,h]
  have same (i j : ℕ) (h : s i = s j) : d i = d j := by dsimp only [d]; rw [h]
  have eqn (i : ℕ) : d i * (s (i+1)).2 = (s i).1 + (s i).2 := by
    rw [next, Nat.add_comm (s i).2 (s i).1]
    dsimp only [d, letter, step]
    split_ifs with h3 h2
    · exact Nat.mul_div_cancel' h3
    · exact Nat.mul_div_cancel' h2
    · exact one_mul _
  have digit (i : ℕ) : 1 ≤ d i ∧ d i ≤ 3 := by
    dsimp only [d, letter]
    split_ifs <;> decide
  have three (i : ℕ) (h : 3 ∣ (s i).1 + (s i).2) : d i = 3 := by
    dsimp only [d, letter]
    rw [if_pos h]
  have pos (i : ℕ) : 0 < (s i).1 ∧ 0 < (s i).2 := by
    have := high i
    omega
  have inv (i : ℕ) : back (d i) (s (i+1)) = s i := by
    dsimp only [back]
    rw [eqn, shift, if_pos ⟨Nat.add_lt_add_right (high i).1 _, rfl⟩,
      Nat.add_sub_cancel]
  have cop (i : ℕ) : Nat.Coprime (s i).1 (s i).2 := state_coprime (43+i)
  obtain ⟨i,p,hp,per,ne,hx,hy,h3⟩ :=
    first_entry s d init (fun l => (high l).1) pos shift eqn digit three det (state_collision B bounded)
  have law := screen h₂ s d init pos high cop shift eqn digit same i p hp per ne hx hy h3 inv
  have distinct (j : ℕ) : (s j).1 ≠ (s j).2 := by
    intro h
    have one := (cop j).gcd_eq_one
    rw [h,Nat.gcd_self] at one
    have := (high j).2.1
    omega
  have iff3 (j : ℕ) : d j = 3 ↔ 3 ∣ (s j).1 + (s j).2 := by
    dsimp only [d, letter]
    split_ifs <;> omega
  obtain ⟨j,hj,dj⟩ := marker s d pos distinct shift eqn i law
  have equal (l : ℕ) (hl : i < l) : s (l+p) = s l := by
    obtain ⟨v,rfl⟩ : ∃ v, l = i+1+v := ⟨l-(i+1),by omega⟩
    exact per v
  let X (l : ℕ) := (s (l+1)).1
  let W (l : ℕ) := X l + 2*(s (l+1)).2
  have rise := next_marker s d distinct shift eqn iff3 i law
  obtain ⟨w, hw, fix⟩ := affine_path d X W i rise j p hj dj
    ((same _ _ (equal j hj)).trans dj)
  have px : X (j+p) = X j := by
    dsimp only [X]
    rw [show j+p+1=j+1+p by omega, equal _ (by omega)]
  rw [px] at fix
  have hxy : (s (j+1)).1 < (s (j+1)).2 := by
    have hh := eqn j
    rw [dj,one_mul] at hh
    rw [shift]
    have := (pos j).1
    omega
  have primeTo : ¬ 2 ∣ (s (j+1)).2 ∧ ¬ 3 ∣ (s (j+1)).2 := by
    have hh := eqn j
    rw [dj,one_mul] at hh
    rw [hh]
    dsimp only [d,letter] at dj
    split_ifs at dj <;> omega
  have route : ((List.range (j+1)).map (fun l => d (0+l))).foldr back (s (j+1)) = (259,117) := by
    rw [← init]
    simpa only [Nat.zero_add] using reverse_path s d back inv 0 (j+1)
  exact h₁ _ _ (high (j+1)).1 hxy (cop _) primeTo.1 primeTo.2
    (weight_not_three s d distinct shift eqn iff3 i law j hj (by omega)) w (hw hp) fix _ route

end OMA.R_oeis_a069198_R1_H1_R2
