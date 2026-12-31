import OMAReductions.R_oeis_a268507_R2_H2_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a268507.R2.H2.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: Zhi-Wei Sun for A268507
-- Source: https://oeis.org/A268507
-- Credit: @perturbedmuffin for R2 and @pRizz for the cap criterion in R2.H2.R1
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a268507.R2.H2.R1.lean

/-!
Index bit j by n = 8j + 7, so 3n = 24j + 21. Choose residues of
three squares summing to 21. We can then add their quotients by 24
without a carry. For a given last coordinate c, keep precisely the
part of the two-square mask with residual at most c²/4 and 80c+1599.
This second bound puts c within 39 of the integer square root of 3n.

The positive certificate need not enumerate all representations.
For the eight omissions we check nonexistence separately by the
two-square criterion, without the extra distance restriction.
-/

namespace Cap268507

def Cap (n c : ℕ) : Prop :=
  c^2 ≤ 3*n ∧ 12*n ≤ 5*c^2 ∧
    ∀ q ∈ (3*n-c^2).primeFactors, q % 4 = 3 → Even (padicValNat q (3*n-c^2))

def sweep (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => sweep f k ||| f k

def addSq (r v x : ℕ) : ℕ :=
  if Nat.beq (x^2 % 24) r then v <<< (x^2/24) else 0

def pairs (r s : ℕ) : ℕ :=
  let u := sweep (addSq r 1) 560
  sweep (addSq s u) 560

def stripe (r s t v c : ℕ) : ℕ :=
  if Nat.beq (c^2 % 24) t then
    let B := min (c^2 / 4) (80*c + 1599)
    let len := (B + 24 - (r+s)) / 24
    (v &&& ((1 <<< len) - 1)) <<< (c^2/24)
  else 0

def region (r s t bound : ℕ) : ℕ :=
  sweep (stripe r s t (pairs r s)) bound

def cover :=
  region 1 4 16 5017 ||| region 4 16 1 5017 ||| region 16 1 4 5017 |||
  region 0 9 12 25 ||| region 0 12 9 25 ||| region 9 12 0 25

def omitted : List ℕ := [7,31,55,223,367,439,455,815]

def gaps (l : List ℕ) : ℕ :=
  l.foldr (fun n v => (1 <<< (n/8)) ||| v) 0

def full := (1 <<< 1048576) - 1

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem table : ((cover ||| gaps omitted) &&& full) = full := by
  decide +kernel

lemma sweep_iff (f : ℕ → ℕ) (k n : ℕ) :
    (sweep f k).testBit n = true ↔ ∃ j < k, (f j).testBit n = true := by
  induction k with
  | zero => simp [sweep]
  | succ k ih =>
    rw [sweep,Nat.testBit_or,Bool.or_eq_true,ih]
    constructor
    · rintro (⟨j,hj,h⟩|h)
      · exact ⟨j,by omega,h⟩
      · exact ⟨k,by omega,h⟩
    · rintro ⟨j,hj,h⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hg|rfl
      · exact .inl ⟨j,hg,h⟩
      · exact .inr h

lemma shift {r v x i : ℕ} (h : (addSq r v x).testBit i = true) :
    x^2 % 24 = r ∧ x^2 / 24 ≤ i ∧ v.testBit (i - x^2 / 24) = true := by
  unfold addSq at h
  split at h
  · rename_i hr
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨Nat.beq_eq.mp hr,h⟩
  · simp at h

lemma two {r s i : ℕ} (h : (pairs r s).testBit i = true) :
    ∃ x y : ℕ, x^2 + y^2 = 24*i + (r+s) := by
  obtain ⟨y,_,hy⟩ := (sweep_iff _ _ _).mp h
  obtain ⟨sy,ly,hx⟩ := shift hy
  obtain ⟨x,_,hx⟩ := (sweep_iff _ _ _).mp hx
  obtain ⟨rx,lx,hb⟩ := shift hx
  rw [← pow_zero (2 : ℕ),Nat.testBit_two_pow,decide_eq_true_eq] at hb
  exact ⟨x,y,by omega⟩

lemma fromRegion {r s t k n : ℕ} (hrs : r+s+t = 21) (hn : n % 8 = 7)
    (h : (region r s t k).testBit (n/8) = true) :
    ∃ c, Cap n c ∧ (3*n).sqrt ≤ c + 39 := by
  obtain ⟨c,_,h⟩ := (sweep_iff _ _ _).mp h
  unfold stripe at h
  simp only [Nat.beq_eq] at h
  split at h
  · rename_i hc
    simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
      Nat.testBit_and,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one] at h
    obtain ⟨le,hp,len⟩ := h
    obtain ⟨x,y,hxy⟩ := two hp
    have e : x^2 + y^2 + c^2 = 3*n := by omega
    have b : x^2+y^2 ≤ min (c^2/4) (80*c+1599) := by omega
    obtain ⟨b₁,b₂⟩ := le_min_iff.mp b
    refine ⟨c,⟨by omega,by omega,Nat.eq_sq_add_sq_iff.mp ⟨x,y,by omega⟩⟩,?_⟩
    apply Nat.le_of_lt_succ
    rw [Nat.sqrt_lt',show (c+39+1)^2 = c^2+80*c+1600 by ring]
    omega
  · simp at h

lemma gap_hit (l : List ℕ) (i : ℕ) (h : (gaps l).testBit i = true) :
    ∃ n ∈ l, n/8 = i := by
  induction l with
  | nil => simp [gaps] at h
  | cons n l ih =>
    change ((1 <<< (n/8)) ||| gaps l).testBit i = true at h
    rw [Nat.testBit_or,Bool.or_eq_true,Nat.one_shiftLeft,Nat.testBit_two_pow,
      decide_eq_true_eq] at h
    rcases h with h|h
    · exact ⟨n,List.mem_cons_self,h⟩
    · obtain ⟨m,hm,he⟩ := ih h
      exact ⟨m,List.mem_cons_of_mem _ hm,he⟩

theorem narrow {n : ℕ} (hn : n % 8 = 7) (hi : n < 8388608) (ho : n ∉ omitted) :
    ∃ c, Cap n c ∧ (3*n).sqrt ≤ c + 39 := by
  have eq := congrArg (fun v : ℕ => v.testBit (n/8)) table
  have lt : n/8 < 1048576 := by omega
  simp only [Nat.testBit_and,full,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,
    lt,decide_true,Bool.and_true,cover,Nat.testBit_or,Bool.or_eq_true] at eq
  rcases eq with (((((h|h)|h)|h)|h)|h)|h
  · exact fromRegion (by decide) hn h
  · exact fromRegion (by decide) hn h
  · exact fromRegion (by decide) hn h
  · exact fromRegion (by decide) hn h
  · exact fromRegion (by decide) hn h
  · exact fromRegion (by decide) hn h
  · obtain ⟨m,hm,he⟩ := gap_hit _ _ h
    have props : ∀ v ∈ omitted, v % 8 = 7 := by decide
    have em : m = n := by have := props m hm; omega
    exact (ho (em ▸ hm)).elim

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem gaps_bad : ∀ i : Fin omitted.length, ∀ c : Fin 50, ¬ Cap omitted[i] c.val := by
  unfold Cap
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem far : ∀ i : Fin 39, ¬ Cap 5225279 (3921 + i.val) := by
  unfold Cap
  decide +kernel

lemma bounds {n : ℕ} (h : n ∈ omitted) : n ≤ 815 := by
  have props : ∀ m ∈ omitted, m ≤ 815 := by decide
  exact props n h

/-- The only obstructions to the original cap criterion in this range.
No squarefreeness or restriction modulo 3 is imposed. -/
theorem classification {n : ℕ} (hn : n % 8 = 7) (hi : n < 8388608) :
    (∃ c, Cap n c) ↔ n ∉ omitted := by
  constructor
  · rintro ⟨c,hc⟩ h
    have small := bounds h
    have cl : c < 50 := by
      have := hc.1
      by_contra! le
      have := Nat.pow_le_pow_left le 2
      omega
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp h
    exact gaps_bad i ⟨c,cl⟩ hc
  · intro ho
    obtain ⟨c,hc,_⟩ := narrow hn hi ho
    exact ⟨c,hc⟩

/-- The uniform additive error 39 in the choice of c is best possible,
even for squarefree n in the residue class 23 modulo 24. -/
theorem sharp :
    Squarefree 5225279 ∧ 5225279 % 24 = 23 ∧ (∃ c, Cap 5225279 c) ∧
      ∀ c, Cap 5225279 c → c + 39 ≤ Nat.sqrt (3*5225279) := by
  refine ⟨by decide +kernel,by decide,(classification (by decide) (by decide)).mpr (by decide),?_⟩
  intro c h
  have e : Nat.sqrt (3*5225279) = 3959 :=
    le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by decide))) (Nat.le_sqrt'.mpr (by decide))
  have u := Nat.le_sqrt'.mpr h.1
  by_contra! hlt
  have bad := far ⟨c-3921,by omega⟩
  change ¬Cap 5225279 (3921 + (c - 3921)) at bad
  rw [Nat.add_sub_of_le (by omega : 3921 ≤ c)] at bad
  exact bad h

theorem both {n : ℕ} (hn : n % 8 = 7) (lo : 815 < n) (hi : n < 8388608) :
    ∃ c, Cap n c := by
  exact (classification hn hi).mpr fun h => lo.not_ge (bounds h)

open OMA.R_oeis_a268507_R2

def Ordered (n : ℕ) : Prop :=
  ∃ w x y z : ℕ, 0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧
    n = w^2 + x^2 + y^2 + z^2 ∧ IsSquare (x^2*y^2 + y^2*z^2 + z^2*x^2)

/-- In a representation of 3n all three coordinates are units modulo
3, or all three vanish modulo 3. The latter case permits direct
alignment, so the lift also works for multiples of three. -/
lemma lift {a b c n : ℕ} (hn : n % 8 = 7) (hab : a ≤ b) (hbc : 2*b ≤ c)
    (h : a^2 + b^2 + c^2 = 3*n) : Ordered n := by
  have test : ∀ i j k : Fin 3, (i.val^2+j.val^2+k.val^2) % 3 = 0 →
      (i.val = 0 ∧ j.val = 0 ∧ k.val = 0) ∨
      (i.val ≠ 0 ∧ j.val ≠ 0 ∧ k.val ≠ 0) := by decide
  have hz := test ⟨a%3,by omega⟩ ⟨b%3,by omega⟩ ⟨c%3,by omega⟩
  have eq : ((a%3)^2+(b%3)^2+(c%3)^2)%3 = 0 := by
    have e : (a^2+b^2+c^2)%3 = 0 := by omega
    have ra := Nat.pow_mod a 2 3
    have rb := Nat.pow_mod b 2 3
    have rc := Nat.pow_mod c 2 3
    omega
  rcases hz eq with ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩
  · change a % 3 = 0 at ha
    change b % 3 = 0 at hb
    change c % 3 = 0 at hc
    exact aligned_witness hn a b c (by omega) (by omega) (by omega) (by omega)
      (by omega) (Or.inl (by omega)) (by exact_mod_cast h)
  · exact cone_witness hn hab hbc ha hb hc h

lemma ordered_of_cap {n c : ℕ} (hn : n % 8 = 7) (h : Cap n c) : Ordered n := by
  obtain ⟨hlo,hhi,hv⟩ := h
  obtain ⟨a,b,he⟩ := Nat.eq_sq_add_sq_iff.mpr hv
  have cross (x : ℕ) (h : x^2 ≤ a^2+b^2) : 2*x ≤ c := by
    by_contra! hlt
    have step := Nat.pow_le_pow_left (Nat.succ_le_of_lt hlt) 2
    rw [show (c+1)^2 = c^2 + 2*c + 1 by ring,show (2*x)^2 = 4*x^2 by ring] at step
    omega
  rcases le_total a b with h | h
  · exact lift hn h (cross b (by omega)) (by omega)
  · exact lift hn h (cross a (by omega)) (by omega)

lemma exceptional {n : ℕ} (hn : n % 8 = 7) (h : n ∈ omitted) : Ordered n := by
  simp only [omitted,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact triangle_witness hn 1 1 1 (by decide) (Or.inl (by decide))
  · exact triangle_witness hn 5 1 1 (by decide) (Or.inl (by decide))
  · exact triangle_witness hn 7 1 1 (by decide) (Or.inl (by decide))
  · exact triangle_witness hn 1 1 10 (by decide) (Or.inl (by decide))
  · exact triangle_witness hn 1 1 13 (by decide) (Or.inl (by decide))
  · exact triangle_witness hn 17 5 5 (by decide) (Or.inl (by decide))
  · exact triangle_witness hn 21 1 2 (by decide) (Or.inl (by decide))
  · exact triangle_witness hn 3 2 19 (by decide) (Or.inl (by decide))

/-- The actual ordered representation, also for every positive square
multiple of each base. -/
theorem square_family {n k : ℕ} (hn : n % 8 = 7) (hi : n < 8388608) (hk : 0 < k) :
    Ordered (k^2*n) := by
  apply scale_witness hk
  by_cases h : n ∈ omitted
  · exact exceptional hn h
  obtain ⟨c,hc⟩ := (classification hn hi).mpr h
  exact ordered_of_cap hn hc

/-- A single remaining threshold suffices for both outstanding
valuation branches of R2.H2.R1. -/
theorem reduce (three : OMA.R_oeis_a268507_R2.H1)
    (tail : ∀ n : ℕ, 8388608 ≤ n → Squarefree n → n % 8 = 7 → n % 3 ≠ 0 →
      ∃ c, Cap n c) :
    ∀ n : ℕ, 0 < n → Ordered n := by
  have merge (n : ℕ) (lo : 815 < n) (hs : Squarefree n) (h : n%24 = 7 ∨ n%24 = 23) :
      ∃ c, Cap n c := by
    rcases lt_or_ge n 8388608 with hi | hi
    · exact both (by omega) lo hi
    · exact tail n hi hs (by omega) (by omega)
  exact OMA.R_oeis_a268507_R2.main three (OMA.R_oeis_a268507_R2_H2_R1.main
    (fun n lo hs hr => merge n lo hs (.inl hr))
    (fun n lo hs hr => merge n lo hs (.inr hr)))

end Cap268507

theorem OMA.solution : OMA.R_oeis_a268507_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi _ hr
  exact Cap268507.both (n := n) (by omega) (by omega) (by omega)
