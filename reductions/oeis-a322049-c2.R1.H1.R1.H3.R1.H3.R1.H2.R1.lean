import OMAReductions.R_oeis_a322049_c2_R1_H1_R1_H3_R1_H3_R1

-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A322049 and https://oeis.org/A319018
-- Uses the Corner lemmas by @Valdemar1703 and the diagonal square
-- of @Zihanbubu. The three initial face lemmas are from my proof
-- of oeis-a322049-c2.R1.H1.R1.H2.

namespace OMA.R_oeis_a322049_c2_R1_H1_R1_H3_R1_H3_R1_H2_R1

open OMA.S_oeis_a322049_c2 OMA.R_oeis_a322049_c2_R1.Corner

/-!
Only two rows of birth times are needed, folded by exchange symmetry.
The tests omit the entire leading diagonal, all odd depths, and all
times outside a terminal interval. Together they actually give a
two-way comparison on every earlier board in the interior.
-/

/-- Penultimate row below the square. -/
def H1 : Prop :=
  ∀ k t : ℕ, let q := 2^k
    64 ≤ q → t+2 ≤ 2*q → ∀ x : ℤ, let y := 2*(q:ℤ)-2
    y ≤ x → x+y+2 ≤ 3*(t:ℤ) → (3*(t:ℤ)-x-y)%2 = 0 →
    ((x+3*(q:ℤ),y+3*(q:ℤ)) ∈ gen (2*q+t) \ gen (2*q+t-1) ↔
      (x,y) ∈ gen t \ gen (t-1))

/-- Row immediately below the square. -/
def H2 : Prop :=
  ∀ k t : ℕ, let q := 2^k
    64 ≤ q → t+2 ≤ 2*q → ∀ x : ℤ, let y := 2*(q:ℤ)-1
    y ≤ x → x+y+2 ≤ 3*(t:ℤ) → (3*(t:ℤ)-x-y)%2 = 0 →
    ((x+3*(q:ℤ),y+3*(q:ℤ)) ∈ gen (2*q+t) \ gen (2*q+t-1) ↔
      (x,y) ∈ gen t \ gen (t-1))

/-- A two-parent exclusive-or update has the same form at every dyadic
time scale, with both displacements multiplied by the elapsed time. -/
lemma jump (F : ℕ → ℤ → Prop) (a b : ℤ)
    (step : ∀ t y, F (t+1) y ↔ ¬ (F t (y+a) ↔ F t (y+b))) (k t : ℕ) (y : ℤ) :
    F (t+2^k) y ↔ ¬ (F t (y+2^k*a) ↔ F t (y+2^k*b)) := by
  induction k generalizing t y with
  | zero => simpa using step t y
  | succ k ih =>
    rw [show t+2^(k+1)=t+2^k+2^k by ring, ih, ih t, ih t]
    rw [show y+2^k*a+2^k*a=y+2^(k+1)*a by ring,
        show y+2^k*b+2^k*b=y+2^(k+1)*b by ring,
        show y+2^k*b+2^k*a=y+2^k*a+2^k*b by ring]
    tauto

lemma two_parents {t : ℕ} {p u v : ℤ × ℤ} (off : p ∉ gen t)
    (hu : u ∈ nbrs p) (hv : v ∈ nbrs p) (ne : u ≠ v)
    (only : ∀ w ∈ nbrs p, w ∈ gen t → w=u ∨ w=v) :
    p ∈ gen (t+1) ↔ ¬ (u ∈ gen t ↔ v ∈ gen t) := by
  have eq : (nbrs p).filter (fun w => w ∈ gen t) =
      ({u,v} : Finset (ℤ × ℤ)).filter (fun w => w ∈ gen t) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact fun h => ⟨only w h.1 h.2,h.2⟩
    · rintro ⟨rfl|rfl,h⟩
      · exact ⟨hu,h⟩
      · exact ⟨hv,h⟩
  rw [birth_iff, eq]
  by_cases h : u ∈ gen t <;> by_cases g : v ∈ gen t <;>
    simp [off,Finset.filter_insert,Finset.filter_singleton,h,g,ne]

/-- Two possible parents on the northeast face. -/
lemma diagonal_step (t : ℕ) (y : ℤ) :
    (3*((t+1:ℕ):ℤ)-y,y) ∈ gen (t+1) ↔
      ¬ ((3*(t:ℤ)-(y+(-1)),y+(-1)) ∈ gen t ↔ (3*(t:ℤ)-(y+(-2)),y+(-2)) ∈ gen t) := by
  apply two_parents
  · intro hp
    have := sum_bound hp
    dsimp only at this
    omega
  · rw [mem_nbrs']; dsimp only; omega
  · rw [mem_nbrs']; dsimp only; omega
  · intro h; have e := (Prod.mk.inj h).2; omega
  · rintro ⟨x,z⟩ hn hg
    have := sum_bound hg
    rw [mem_nbrs'] at hn
    simp only [Prod.mk.injEq] at *
    omega

lemma north_jump (k t : ℕ) (y : ℤ) :
    (3*((t+2^k:ℕ):ℤ)-y,y) ∈ gen (t+2^k) ↔
    ¬ ((3*(t:ℤ)-(y-(2:ℤ)^k),y-(2:ℤ)^k) ∈ gen t ↔
       (3*(t:ℤ)-(y-2*(2:ℤ)^k),y-2*(2:ℤ)^k) ∈ gen t) := by
  simpa only [mul_neg,mul_one,mul_comm ((2:ℤ)^k) 2,sub_eq_add_neg] using
    jump (fun t y => (3*(t:ℤ)-y,y) ∈ gen t) (-1) (-2) diagonal_step k t y

/-- On the leading diagonal, jump back by 2q then q on the larger
board and by q on the smaller one. The two external terms vanish. -/
lemma outer (k q t : ℕ) (hq : q = 2^k) (qt : q ≤ t) (x y : ℤ)
    (hx : 2*((t:ℤ)-q) < x) (hy : 2*((t:ℤ)-q) < y) (s : x+y = 3*(t:ℤ)) :
    (x+3*(q:ℤ),y+3*(q:ℤ)) ∈ gen (2*q+t) ↔ (x,y) ∈ gen t := by
  have back (v : ℤ) := north_jump k (t-q) v
  have twice := north_jump (k+1) t (y+3*(q:ℤ))
  have e : (2:ℤ)^k = q := by rw [hq]; simp
  rw [show 2^(k+1) = 2*q by rw [hq,pow_succ'],
      Nat.add_comm t (2*q), pow_succ',e,
      show 3*((2*q+t:ℕ):ℤ)-(y+3*(q:ℤ)) = x+3*(q:ℤ) by omega,
      show y+3*(q:ℤ)-2*q = y+q by omega,
      show y+3*(q:ℤ)-2*(2*q) = y-q by omega] at twice
  simp only [← hq,Nat.sub_add_cancel qt,e] at back
  have a := back (y+q)
  have b := back (y-q)
  have c := back y
  rw [show y+(q:ℤ)-q = y by omega,show y+(q:ℤ)-2*q=y-q by omega] at a
  rw [show y-(q:ℤ)-q=y-2*q by omega,show y-(q:ℤ)-2*q=y-3*q by omega] at b
  have high : (3*((t-q:ℕ):ℤ)-y,y) ∉ gen (t-q) := by
    intro h
    have d := x_bound ((gen_sw _ _ _).mpr h)
    dsimp only at d
    omega
  have low : (3*((t-q:ℕ):ℤ)-(y-3*(q:ℤ)),y-3*(q:ℤ)) ∉ gen (t-q) := by
    intro h
    have d := x_bound h
    dsimp only at d
    omega
  rw [show 3*(t:ℤ)-y=x by omega] at c
  rw [twice,a,b,c]
  simp only [high,low,false_iff,iff_false,not_not]

lemma birth_parity (t : ℕ) (p : ℤ × ℤ)
    (h : p ∈ gen (t+1) \ gen t) :
    (3*((t+1:ℕ):ℤ)-p.1-p.2)%2 = 0 := by
  induction t generalizing p with
  | zero =>
    obtain ⟨on,off⟩ := Finset.mem_sdiff.mp h
    obtain old | ⟨⟨a,ha,adj⟩,_⟩ := (mem_gen_succ _ _).mp on
    · exact (off old).elim
    rw [gen,Finset.mem_singleton] at ha
    subst a
    rw [mem_nbrs'] at adj
    simp only at adj
    omega
  | succ t ih =>
    obtain ⟨on,off⟩ := Finset.mem_sdiff.mp h
    obtain old | ⟨⟨a,ha,adj⟩,_⟩ := (mem_gen_succ _ _).mp on
    · exact (off old).elim
    have prev := ih a (parent_new h ha adj)
    rw [mem_nbrs'] at adj
    omega

lemma band (q t : ℕ) (x y : ℤ) (h :
    (x+3*(q:ℤ),y+3*(q:ℤ)) ∈ gen (2*q+(t+1)) \ gen (2*q+t)) :
    x+y ≤ 3*((t+1:ℕ):ℤ) ∧ (3*((t+1:ℕ):ℤ)-x-y)%2 = 0 := by
  have a := sum_bound (Finset.mem_sdiff.mp h).1
  have b := birth_parity (2*q+t) _ h
  dsimp only at a b
  omega

lemma rim (h1 : H1) (h2 : H2) (k q t : ℕ)
    (hq : q = 2^k) (big : 64 ≤ q) (endtime : t+1+2 ≤ 2*q)
    (x y : ℤ) (hyx : y ≤ x) (hy : 2*(q:ℤ)-2 ≤ y) (small : y < 2*(q:ℤ)) :
    ((x+3*(q:ℤ),y+3*(q:ℤ)) ∈ gen (2*q+(t+1)) \ gen (2*q+t) ↔
      (x,y) ∈ gen (t+1) \ gen t) := by
  by_cases edge : x+y = 3*((t+1:ℕ):ℤ)
  · have a : (x,y) ∉ gen t := by
      intro h
      have z := sum_bound h
      dsimp only at z
      omega
    have b : (x+3*(q:ℤ),y+3*(q:ℤ)) ∉ gen (2*q+t) := by
      intro h
      have z := sum_bound h
      dsimp only at z
      omega
    rw [Finset.mem_sdiff, Finset.mem_sdiff, and_iff_left b, and_iff_left a]
    exact outer k q (t+1) hq (by omega) x y (by omega) (by omega) edge
  have inside (s : x+y ≤ 3*((t+1:ℕ):ℤ)) (d : (3*((t+1:ℕ):ℤ)-x-y)%2 = 0) :
      ((x+3*(q:ℤ),y+3*(q:ℤ)) ∈ gen (2*q+(t+1)) \ gen (2*q+t) ↔
        (x,y) ∈ gen (t+1) \ gen t) := by
    subst q
    rcases (by omega : y = 2*((2^k:ℕ):ℤ)-2 ∨ y = 2*((2^k:ℕ):ℤ)-1) with rfl|rfl
    · exact h1 k (t+1) big endtime x hyx (by omega) d
    · exact h2 k (t+1) big endtime x hyx (by omega) d
  constructor
  · intro h
    exact (inside (band _ _ _ _ h).1 (band _ _ _ _ h).2).mp h
  · intro h
    exact (inside (sum_bound (Finset.mem_sdiff.mp h).1) (birth_parity _ _ h)).mpr h

/-- All eight neighbors remain in the enlarged square. -/
lemma next_square (q t : ℕ)
    (prev : ∀ x y : ℤ, 2*(q:ℤ)-2 ≤ x → 2*(q:ℤ)-2 ≤ y →
      ((x+3*(q:ℤ),y+3*(q:ℤ)) ∈ gen (2*q+t) ↔ (x,y) ∈ gen t))
    (x y : ℤ) (hx : 2*(q:ℤ) ≤ x) (hy : 2*(q:ℤ) ≤ y) :
    ((x+3*(q:ℤ),y+3*(q:ℤ)) ∈ gen (2*q+(t+1)) ↔ (x,y) ∈ gen (t+1)) := by
  apply local_congr (2*q+t) t _ _ (prev x y (by omega) (by omega))
  rintro ⟨a,b⟩ h
  rw [knight_mem] at h
  simp only [Prod.mk.injEq] at h
  simp only [Prod.mk_add_mk]
  rw [show x+3*(q:ℤ)+a=x+a+3*q by omega,show y+3*(q:ℤ)+b=y+b+3*q by omega]
  exact prev _ _ (by omega) (by omega)

lemma expand (h1 : H1) (h2 : H2) (k q : ℕ) (hq : q = 2^k) (big : 64 ≤ q) (t : ℕ)
    (et : t+2 ≤ 2*q) (x y : ℤ) (hx : 2*(q:ℤ)-2 ≤ x) (hy : 2*(q:ℤ)-2 ≤ y) :
    ((x+3*(q:ℤ),y+3*(q:ℤ)) ∈ gen (2*q+t) ↔ (x,y) ∈ gen t) := by
  induction t generalizing x y with
  | zero =>
    apply iff_of_false
    · intro h
      have z := sum_bound h
      dsimp only at z
      omega
    · intro h
      have z := sum_bound h
      dsimp only at z
      omega
  | succ t ih =>
    have prev := ih (by omega)
    have sorted (a b : ℤ) (ha : 2*(q:ℤ)-2 ≤ a) (hb : 2*(q:ℤ)-2 ≤ b) (s : b ≤ a) :
        ((a+3*(q:ℤ),b+3*(q:ℤ)) ∈ gen (2*q+(t+1)) ↔ (a,b) ∈ gen (t+1)) := by
      by_cases above : 2*(q:ℤ) ≤ b
      · exact next_square q t prev a b (by omega) above
      have old := prev a b ha hb
      have fresh := rim h1 h2 k q t hq big et a b s hb (by omega)
      rw [Finset.mem_sdiff,Finset.mem_sdiff,old] at fresh
      by_cases on : (a,b) ∈ gen t
      · exact iff_of_true (gen_mono _ (old.mpr on)) (gen_mono _ on)
      simpa only [on, not_false_eq_true, and_true] using fresh
    rcases le_total y x with s|s
    · exact sorted x y hx hy s
    rw [gen_sw,gen_sw t.succ]
    exact sorted y x hy hx s

theorem main : H1 → H2 → OMA.R_oeis_a322049_c2_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro h1 h2 k q big x y hx hy
  have prev := expand h1 h2 k q rfl big (2*q-2) (by omega)
  have last := next_square q _ prev x y hx hy
  have old := prev x y (by omega) (by omega)
  rw [show 2*q+(2*q-2+1) = 4*q-1 by omega, show 2*q-2+1=2*q-1 by omega] at last
  rw [show 2*q+(2*q-2) = 4*q-2 by omega] at old
  rw [Finset.mem_sdiff,Finset.mem_sdiff,last,old]
  exact id

end OMA.R_oeis_a322049_c2_R1_H1_R1_H3_R1_H3_R1_H2_R1
