import OMAReductions.R_oeis_a242442_R1_H2_R2_H1_R1

-- Step oeis-a242442.R1.H2.R2.H1.R1.H1: hypothesis H1 of reduction oeis-a242442.R1.H2.R2.H1.R1
-- Credit: @PythonProgrammer77
-- H1 := ∀ d : ℕ, d%12 = 1 → 769 < d → d ≤ 1032961 → d ≠ 1129 → d ≠ 1297 →     ∃ t x y : ℕ, t%3 ≠ 0 ∧ d = 8*t^2 + x^2 + y^2 ∧ d < 16*t^2

/-!
Represent a set of integers by its bits. For a fixed t, cut the set of
sums of two squares off at 8t² before translating it by 8t². This enforces
the strict upper bound on d at the same time as the representation.
-/
namespace ShortWindow

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e7add731f5e23f2ed39020f0a85b0074bdc9d056/reductions/oeis-a337082-c2.R1.lean
-- Adapted from @king-p3nguin's extract_shift and repeat_bit, with period 12.
private lemma extract_shift {α : Type} (l : List α) (d : α → ℕ) (s n : ℕ)
    (h : (l.foldr (fun a b => (s <<< d a) ||| b) 0).testBit n = true) :
    ∃ a ∈ l, d a ≤ n ∧ s.testBit (n - d a) = true := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨a, List.mem_cons_self, h⟩
    · obtain ⟨c,hc,hd⟩ := ih h
      exact ⟨c, List.mem_cons_of_mem _ hc, hd⟩

private lemma repeat_bit (m p k : ℕ) (hp : p < 2^12) (hm : m < 2^k)
    (he : 2^12*m+p = 2^k*p+m) (n : ℕ) (hn : n < k) :
    m.testBit n = p.testBit (n%12) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hh := congrArg (fun a : ℕ => a.testBit n) he
    rw [Nat.testBit_two_pow_mul_add m hp, Nat.testBit_two_pow_mul_add p hm,
        if_pos hn] at hh
    rw [← hh]
    split_ifs with hn'
    · rw [Nat.mod_eq_of_lt hn']
    · rw [ih (n-12) (by omega) (by omega), show (n-12)%12=n%12 by omega]

private def shifts (s : ℕ) (L : List ℕ) : ℕ :=
  L.foldr (fun t a =>
    let k := 8*(t*t)
    if t%3 = 0 then a else ((s % 2^k) <<< k) ||| a) 0

private lemma readShift (s d : ℕ) (L : List ℕ) (h : (shifts s L).testBit d = true) :
    ∃ t : ℕ, t%3 ≠ 0 ∧ 8*(t*t) ≤ d ∧ d < 16*(t*t) ∧
      s.testBit (d - 8*(t*t)) = true := by
  induction L with
  | nil => simp [shifts] at h
  | cons t L ih =>
    by_cases ht : t%3 = 0
    · apply ih
      simpa only [shifts,List.foldr_cons,if_pos ht] using h
    · simp only [shifts,List.foldr_cons,if_neg ht,Nat.testBit_or,Bool.or_eq_true] at h
      rcases h with h|h
      · rw [Nat.testBit_shiftLeft,Nat.testBit_mod_two_pow,Bool.and_eq_true,
          Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at h
        exact ⟨t,ht,h.1,by omega,h.2.2⟩
      · exact ih h

private def sums (r : ℕ) :=
  let J := List.range r
  let squares := J.foldr (fun i b => ((1:ℕ) <<< (i*i)) ||| b) 0
  J.foldr (fun i b => (squares <<< (i*i)) ||| b) 0

private lemma readSum (r n : ℕ) (h : (sums r).testBit n = true) :
    ∃ x y : ℕ, n = x*x + y*y := by
  let J := List.range r
  let squares := J.foldr (fun i b => ((1:ℕ) <<< (i*i)) ||| b) 0
  obtain ⟨x,_,hx,h'⟩ := extract_shift J (fun i => i*i) squares n h
  obtain ⟨y,_,hy,h''⟩ := extract_shift J (fun i => i*i) 1 _ h'
  have hn : n - x*x - y*y = 0 :=
    (of_decide_eq_true ((Nat.testBit_two_pow (n := 0) (m := n-x*x-y*y)).symm.trans h'')).symm
  exact ⟨x,y,by omega⟩

private lemma checkWindow (k m r n : ℕ) (hm : m < 2^k)
    (he : 2^12*m+1 = 2^k*1+m)
    (cover : ((shifts (sums r) (List.range n) ||| 2^1129 ||| 2^1297) &&& (m <<< 781))
      = (m <<< 781))
    (d : ℕ) (hd : d%12 = 1) (lo : 769 < d) (hi : d-781 < k)
    (a : d ≠ 1129) (b : d ≠ 1297) :
    ∃ t x y : ℕ, t%3 ≠ 0 ∧ d = 8*t^2 + x^2 + y^2 ∧ d < 16*t^2 := by
  have good : (m <<< 781).testBit d = true := by
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨by omega,?_⟩
    rw [repeat_bit m 1 k (by decide) hm he _ hi,show (d-781)%12 = 0 by omega]
    decide
  have hit : (shifts (sums r) (List.range n)).testBit d = true := by
    rw [← cover,Nat.testBit_and,Bool.and_eq_true] at good
    have h := good.1
    simp only [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at h
    rcases h with (h|h)|h
    · exact h
    · omega
    · omega
  obtain ⟨t,ht,htd,hdt,h⟩ := readShift _ _ _ hit
  obtain ⟨x,y,hxy⟩ := readSum _ _ h
  refine ⟨t,x,y,ht,?_,?_⟩ <;> simp only [sq] <;> omega

end ShortWindow

open ShortWindow

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem OMA.solution : OMA.R_oeis_a242442_R1_H2_R2_H1_R1.H1 := by
  intro d hd lo hi a b
  exact checkWindow 1032192 ((2^1032192-1)/4095) 719 360
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    d hd lo (by omega) a b
