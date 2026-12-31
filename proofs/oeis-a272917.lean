import OMAStatements.S_oeis_a272917
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace OpenMath.A272917

open OMA.S_oeis_a272917 (L Mem Both)
open OMA.S_oeis_a272917 renaming FProduct → FP, Consecutive → Cn, ConsecutiveBoth → CB
open Or renaming inl → oL, inr → oR

-- The l, f and u prefixes refer to Lucas blocks, Fibonacci blocks and their union.

lemma ls (n : ℕ) : L (n+2) = L n + L (n+1) := rfl

lemma lp (n : ℕ) : 0 < L n := by
  induction n using Nat.twoStepInduction with
  | zero | one => decide
  | more k h g => rw [ls]; exact add_pos h g

lemma ll (a : ℕ) (ha : 1 ≤ a) : L a < L (a+1) := by
  obtain ⟨k,rfl⟩ : ∃ k, a = k+1 := ⟨a-1, by omega⟩
  change L (k+1) < L (k+2)
  rw [ls]
  have := lp k
  omega

lemma lle {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : L a ≤ L b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact ih.trans (ll n (by omega)).le

lemma la {a b : ℕ} (h : a+2 ≤ b) : L a < L b := by
  have h0 : L a < L (a+2) := by rw [ls]; have hp := lp (a+1); omega
  exact h0.trans_le (lle (by omega) h)

abbrev F (n : ℕ) : ℤ := Nat.fib n

lemma fs (n : ℕ) : F (n+2) = F n + F (n+1) := by
  simp [F,Nat.fib_add_two]

lemma fp (i : ℕ) (hi : 1 ≤ i) : 0 < F i := by
  exact_mod_cast Nat.fib_pos.mpr hi

lemma lf (n : ℕ) : L (n+1) = F n + F (n+2) := by
  induction n using Nat.twoStepInduction with
  | zero | one => decide
  | more k h1 h2 =>
    have hL := ls (k+1)
    have hF := fs (k+2)
    have hF0 := fs k
    simp only [Nat.add_assoc,Nat.reduceAdd] at h2 hL hF ⊢
    linarith only [h1,h2,hL,hF,hF0]

lemma f5 (j : ℕ) (hj : 1 ≤ j) : L (j+1)+L (j-1)=5*F j := by
  by_cases h : j=1
  · subst j
    decide
  obtain ⟨k,rfl⟩ : ∃ k, j=k+2 := ⟨j-2,by omega⟩
  rw [show k+2-1=k+1 by omega, lf, lf]
  have := fs k
  have h2 := fs (k+1)
  have h3 := fs (k+2)
  simp only [Nat.add_assoc,Nat.reduceAdd] at h2 h3
  linarith

-- The Lucas and Fibonacci products satisfy the same two-step recurrence.
lemma ps (i j : ℕ) (hij : i ≤ j) :
    L i * L j = L (i+j) + (-1 : ℤ)^i * L (j-i) ∧
    5*(F i*F j) = L (i+j) - (-1 : ℤ)^i * L (j-i) := by
  induction i using Nat.twoStepInduction with
  | zero => simp [L,two_mul]
  | one =>
    have := f5 j hij
    have w := ls (j-1)
    rw [show j-1+2=j+1 by omega,show j-1+1=j by omega] at w
    rw [show F 1 = 1 by rfl,one_mul, Nat.add_comm 1 j]
    norm_num [L]
    omega
  | more k h g =>
    have ⟨h1,h2⟩ := h (by omega)
    have ⟨g1,g2⟩ := g (by omega)
    have hsum := ls (k+j)
    rw [show k+j+2=k+2+j by omega, show k+j+1=k+1+j by omega] at hsum
    have hdiff := ls (j-(k+2))
    rw [show j-(k+2)+2=j-k by omega, show j-(k+2)+1=j-(k+1) by omega] at hdiff
    rw [ls,fs,add_mul,add_mul,mul_add,h1,h2,g1,g2,hsum,
      show (-1 : ℤ) ^ (k+2) = (-1)^k by rw [pow_add]; norm_num,
      pow_succ (-1 : ℤ) k, hdiff]
    constructor <;> ring

lemma ld (d : ℕ) :
    L (d+4) - L d = 5 * (Nat.fib (d+2) : ℤ) := by
  have h := f5 (d+2) (by omega)
  rw [show d+2-1=d+1 by omega] at h
  rw [show d+4=d+2+2 by omega,ls,ls]
  change _ = 5 * F (d+2)
  omega

def leN (s i : ℕ) : ℤ := L i * L (s-i)

def bk (s : ℕ) (x : ℤ) : Prop :=
  1 ≤ s ∧ (x = L s ∨ ∃ i : ℕ, 2 ≤ i ∧ 2*i ≤ s ∧ x = leN s i)

lemma ef (s i : ℕ) (hi : 2*i ≤ s) :
    leN s i = if i % 2 = 0 then L s + L (s-2*i) else L s - L (s-2*i) := by
  unfold leN
  rw [(ps i (s-i) (by omega)).1, show i+(s-i)=s by omega,
    show s-i-i=s-2*i by omega]
  by_cases h : i % 2 = 0
  · have hi' : Even i := ⟨i/2, by omega⟩
    simp [h, hi'.neg_one_pow]
  · have hi' : Odd i := ⟨i/2, by omega⟩
    simp [h, hi'.neg_one_pow]
    ring

lemma mb {s : ℕ} {x : ℤ} (hx : bk s x) : Mem x := by
  rcases hx with ⟨hs,rfl | ⟨i,hi,his,rfl⟩⟩
  · exact ⟨1,s,by decide,hs,by simp [L]⟩
  · exact ⟨i,s-i,by omega,by omega,rfl⟩

lemma bm {x : ℤ} (hx : Mem x) : ∃ s, bk s x := by
  obtain ⟨i,j,hi,hj,rfl⟩ := hx
  by_cases h : i ≤ j
  · by_cases h1 : i = 1
    · subst i
      exact ⟨j,hj,oL (by simp [L])⟩
    · exact ⟨i+j,by omega,oR ⟨i,by omega,by omega,by simp [leN]⟩⟩
  · by_cases h1 : j = 1
    · subst j
      exact ⟨i,hi,oL (by simp [L])⟩
    · exact ⟨j+i,by omega,oR ⟨j,by omega,by omega,by simp [leN, mul_comm]⟩⟩

lemma eo (s i j : ℕ) (his : 2*i ≤ s) (hjs : 2*j ≤ s)
    (hpar : i%2 = j%2) (hij : i<j) :
    if i%2=0 then leN s j < leN s i else leN s i < leN s j := by
  have hl : L (s-2*j) < L (s-2*i) := la (by omega)
  rw [ef s i his, ef s j hjs, ←hpar]
  split
  next _ => omega
  next _ => omega

lemma ob (s i : ℕ) (his : 2*i ≤ s) (hpar : i%2 ≠ 0) :
    leN s i < L s := by
  rw [ef s i his, if_neg hpar]
  have := lp (s-2*i)
  omega

lemma ea (s i : ℕ) (his : 2*i ≤ s) (hpar : i%2 = 0) :
    L s < leN s i := by
  rw [ef s i his, if_pos hpar]
  have := lp (s-2*i)
  omega

def lX (s : ℕ) := if 4 ≤ s then leN s 2 else L s
def lN (s : ℕ) := if 6 ≤ s then leN s 3 else L s

lemma mX {s : ℕ} (hs : 1 ≤ s) : bk s (lX s) := by
  refine ⟨hs, ?_⟩
  unfold lX
  split
  next h => exact oR ⟨2, by decide, h, rfl⟩
  next _ => exact oL rfl

lemma mN {s : ℕ} (hs : 1 ≤ s) : bk s (lN s) := by
  refine ⟨hs, ?_⟩
  unfold lN
  split
  next h => exact oR ⟨3, by decide, h, rfl⟩
  next _ => exact oL rfl

lemma lx {s : ℕ} {x : ℤ} (hx : bk s x) : x ≤ lX s := by
  by_cases h : 4 ≤ s
  · have hC := ea s 2 h (by decide)
    rw [lX, if_pos h]
    rcases hx.2 with rfl | ⟨i,hi,his,rfl⟩
    · exact hC.le
    by_cases hi2 : i=2
    · subst i
      exact le_rfl
    by_cases hip : i%2=0
    · have horder := eo s 2 i h his (by simpa using hip.symm) (by omega)
      norm_num at horder
      exact horder.le
    · exact (ob s i his hip).le.trans hC.le
  · rw [lX, if_neg h]
    rcases hx.2 with rfl | ⟨i,hi,his,_⟩
    · exact le_rfl
    · omega

lemma ln {s : ℕ} {x : ℤ} (hx : bk s x) : lN s ≤ x := by
  by_cases h : 6 ≤ s
  · have hC := ob s 3 h (by decide)
    rw [lN, if_pos h]
    rcases hx.2 with rfl | ⟨i,hi,his,rfl⟩
    · exact hC.le
    by_cases hi3 : i=3
    · subst i
      exact le_rfl
    by_cases hip : i%2=0
    · exact hC.le.trans (ea s i his hip).le
    · have horder := eo s 3 i h his (by simp; omega) (by omega)
      norm_num at horder
      exact horder.le
  · rw [lN, if_neg h]
    rcases hx.2 with rfl | ⟨i,hi,his,rfl⟩
    · exact le_rfl
    · have hi2 : i=2 := by omega
      subst i
      exact (ea s 2 his (by decide)).le

lemma lg (d : ℕ) : Mem (L d) ∨ FP (L d) := by
  by_cases h : 1 ≤ d
  · exact oL ⟨1,d,by decide,h,by simp [L]⟩
  · have hd : d=0 := by omega
    subst d
    exact oR ⟨1,3,by decide,by decide,by decide⟩

lemma pg (s i : ℕ) (his : 2*(i+2) ≤ s) :
    if i%2=0 then leN s i - leN s (i+2) = 5 * (Nat.fib (s-2*i-2) : ℤ)
    else leN s (i+2) - leN s i = 5 * (Nat.fib (s-2*i-2) : ℤ) := by
  have hi : 2*i ≤ s := by omega
  have hf := ld (s-2*(i+2))
  rw [show s-2*(i+2)+4=s-2*i by omega,
    show s-2*(i+2)+2=s-2*i-2 by omega] at hf
  rw [ef s i hi, ef s (i+2) his, show (i+2)%2=i%2 by omega]
  split
  next _ => omega
  next _ => omega

lemma gf (i : ℕ) (hi : 1 ≤ i) : FP (5 * (Nat.fib i : ℤ)) :=
  ⟨5,i,by decide,hi,rfl⟩

lemma nb {s i j : ℕ} {x y : ℤ} (hc : Cn x y)
    (his : 2*i ≤ s) (hjs : 2*j ≤ s) (hp : i%2=j%2) (lt : i<j)
    (o : x=leN s i ∧ y=leN s j ∨ y=leN s i ∧ x=leN s j) :
    FP (y-x) := by
  have := hc.1
  have q : j=i+2 := by
    by_contra ne
    have a := eo s i (i+2) his (by omega) (by omega) (by omega)
    have b := eo s (i+2) j (by omega) hjs (by omega) (by omega)
    rw [show (i+2)%2=i%2 by omega] at b
    apply hc.2.2.2 (leN s (i+2))
    · split at a <;> split at b <;> omega
    · split at a <;> split at b <;> omega
    · exact mb ⟨by omega,oR ⟨i+2,by omega,by omega,rfl⟩⟩
  subst j
  have b := pg s i hjs
  have a := eo s i (i+2) his hjs hp lt
  rw [show y-x=5*(Nat.fib (s-2*i-2) : ℤ) by split at a <;> split at b <;> omega]
  exact gf _ (by omega)

lemma sg {s : ℕ} {x y : ℤ} (hx : bk s x) (hy : bk s y)
    (hc : Cn x y) : Mem (y-x) ∨ FP (y-x) := by
  have hs := hx.1
  rcases hx.2 with rfl | ⟨i,hi,his,rfl⟩
  · rcases hy.2 with rfl | ⟨j,hj,hjs,rfl⟩
    · have h := hc.1
      omega
    · by_cases hjp : j%2=0
      · rw [ef s j hjs,if_pos hjp,add_sub_cancel_left]
        exact lg (s-2*j)
      · have h := ob s j hjs hjp
        have h' := hc.1
        omega
  · rcases hy.2 with rfl | ⟨j,hj,hjs,rfl⟩
    · by_cases hip : i%2=0
      · have h := ea s i his hip
        have h' := hc.1
        omega
      · rw [ef s i his,if_neg hip,sub_sub_cancel]
        exact lg (s-2*i)
    · have h := hc.1
      have p : i%2=j%2 := by
        by_contra ne
        by_cases e : i%2=0
        · have := ea s i his e
          have := ob s j hjs (by omega)
          omega
        exact hc.2.2.2 _ (ob s i his e) (ea s j hjs (by omega))
          (mb ⟨hs,oL rfl⟩)
      rcases lt_trichotomy i j with l|rfl|l
      · exact oR (nb hc his hjs p l (oL ⟨rfl,rfl⟩))
      · omega
      · exact oR (nb hc hjs his p.symm l (oR ⟨rfl,rfl⟩))

def fe (s i : ℕ) : ℤ := F i * F (s-i)
def fb (s : ℕ) (x : ℤ) : Prop :=
  4 ≤ s ∧ ∃ i : ℕ, 2 ≤ i ∧ 2*i ≤ s ∧ x = fe s i

lemma ff (s i : ℕ) (hi : 2*i ≤ s) :
    5*fe s i = if i%2=0 then L s - L (s-2*i) else L s + L (s-2*i) := by
  unfold fe
  rw [(ps i (s-i) (by omega)).2, show i+(s-i)=s by omega,
    show s-i-i=s-2*i by omega]
  by_cases h : i%2=0
  · have hi' : Even i := ⟨i/2, by omega⟩
    simp [h,hi'.neg_one_pow]
  · have hi' : Odd i := ⟨i/2, by omega⟩
    simp [h,hi'.neg_one_pow]

lemma mf {s : ℕ} {x : ℤ} (hx : fb s x) : FP x := by
  obtain ⟨hs,i,hi,his,rfl⟩ := hx
  exact ⟨i,s-i,by omega,by omega,rfl⟩

lemma fm {x : ℤ} (hx : FP x) : ∃ s, fb s x := by
  have ⟨i,j,hi,hj,he⟩ := hx
  let p := max i 2
  let q := max j 2
  have hF (m : ℕ) (hm : 1 ≤ m) : F (max m 2) = F m := by
    by_cases h : 2 ≤ m
    · rw [max_eq_left h]
    · have hm1 : m=1 := by omega
      subst m
      decide
  have he' : x = F p * F q := by rw [hF i hi,hF j hj]; exact he
  have hp : 2 ≤ p := le_max_right i 2
  have hq : 2 ≤ q := le_max_right j 2
  by_cases h : p ≤ q
  · exact ⟨p+q,by omega,p,hp,by omega,by simpa [fe] using he'⟩
  · exact ⟨q+p,by omega,q,hq,by omega,by simpa [fe,mul_comm] using he'⟩

lemma fo (s i j : ℕ) (his : 2*i ≤ s) (hjs : 2*j ≤ s)
    (hpar : i%2=j%2) (hij : i<j) :
    if i%2=0 then fe s i < fe s j else fe s j < fe s i := by
  have hl : L (s-2*j) < L (s-2*i) := la (by omega)
  have h1 := ff s i his
  have h2 := ff s j hjs
  rw [←hpar] at h2
  split
  next h =>
    rw [if_pos h] at h1 h2
    omega
  next h =>
    rw [if_neg h] at h1 h2
    omega

lemma bf (s i : ℕ) (his : 2*i ≤ s) (hip : i%2=0) :
    5*fe s i < L s := by
  rw [ff s i his,if_pos hip]
  have := lp (s-2*i)
  omega

lemma af (s i : ℕ) (his : 2*i ≤ s) (hip : i%2≠0) :
    L s < 5*fe s i := by
  rw [ff s i his,if_neg hip]
  have := lp (s-2*i)
  omega

def fN (s : ℕ) := fe s 2
def fX (s : ℕ) := if 6 ≤ s then fe s 3 else fe s 2

lemma nm {s : ℕ} (hs : 4 ≤ s) : fb s (fN s) :=
  ⟨hs,2,by decide,hs,rfl⟩

lemma xm {s : ℕ} (hs : 4 ≤ s) : fb s (fX s) := by
  refine ⟨hs,?_⟩
  unfold fX
  split
  next h => exact ⟨3,by decide,h,rfl⟩
  next _ => exact ⟨2,by decide,hs,rfl⟩

lemma fn {s : ℕ} {x : ℤ} (hx : fb s x) : fN s ≤ x := by
  obtain ⟨hs,i,hi,his,rfl⟩ := hx
  by_cases hi2 : i=2
  · subst i
    exact le_rfl
  by_cases hip : i%2=0
  · have h := fo s 2 i hs his (by simpa using hip.symm) (by omega)
    norm_num at h
    exact h.le
  · have h1 := bf s 2 hs (by decide)
    have := af s i his hip
    unfold fN
    omega

lemma fx {s : ℕ} {x : ℤ} (hx : fb s x) : x ≤ fX s := by
  obtain ⟨hs,i,hi,his,rfl⟩ := hx
  by_cases h : 6 ≤ s
  · rw [fX,if_pos h]
    by_cases hi3 : i=3
    · subst i
      exact le_rfl
    by_cases hip : i%2=0
    · have h1 := bf s i his hip
      have := af s 3 h (by decide)
      omega
    · have h := fo s 3 i h his (by simp; omega) (by omega)
      norm_num at h
      exact h.le
  · have hi2 : i=2 := by omega
    subst i
    rw [fX,if_neg h]

lemma fsG (s i : ℕ) (his : 2*(i+2) ≤ s) :
    if i%2=0 then fe s (i+2) - fe s i = F (s-2*i-2)
    else fe s i - fe s (i+2) = F (s-2*i-2) := by
  have hi : 2*i ≤ s := by omega
  have hf := ld (s-2*(i+2))
  rw [show s-2*(i+2)+4=s-2*i by omega,
    show s-2*(i+2)+2=s-2*i-2 by omega] at hf
  change L (s-2*i) - L (s-2*(i+2)) = 5 * F (s-2*i-2) at hf
  have h1 := ff s i hi
  have h2 := ff s (i+2) his
  rw [show (i+2)%2=i%2 by omega] at h2
  split
  next hp =>
    rw [if_pos hp] at h1 h2
    omega
  next hp =>
    rw [if_neg hp] at h1 h2
    omega

lemma fg (i : ℕ) (hi : 1 ≤ i) : FP (F i) :=
  ⟨1,i,by decide,hi,by norm_num⟩

lemma pc (s i j : ℕ) (his : 2*i ≤ s) (hjs : 2*j ≤ s)
    (hpar : i%2=j%2) (hij : i<j)
    (hc : ∀ z : ℤ, FP z →
      ¬((fe s i < z ∧ z < fe s j) ∨ (fe s j < z ∧ z < fe s i))) :
    j=i+2 := by
  have h2 : i+2 ≤ j := by omega
  by_contra hne
  have hz : FP (fe s (i+2)) :=
    mf ⟨by omega,i+2,by omega,by omega,rfl⟩
  have hl := fo s i (i+2) his (by omega) (by omega) (by omega)
  have hu := fo s (i+2) j (by omega) hjs (by omega) (by omega)
  rw [show (i+2)%2=i%2 by omega] at hu
  by_cases h : i%2=0
  · rw [if_pos h] at hl hu
    exact hc _ hz (oL ⟨hl,hu⟩)
  · rw [if_neg h] at hl hu
    exact hc _ hz (oR ⟨hu,hl⟩)

lemma bg {s : ℕ} {x y : ℤ} (hx : fb s x) (hy : fb s y)
    (hlt : x<y) (hc : ∀ z : ℤ, x<z → z<y → ¬FP z) : FP (y-x) := by
  obtain ⟨hs,i,hi,his,rfl⟩ := hx
  obtain ⟨_,j,hj,hjs,rfl⟩ := hy
  have hnc : i ≠ j := by intro h; subst j; omega
  have hl (z : ℤ) (hz : FP z) :
      ¬((fe s i < z ∧ z < fe s j) ∨ (fe s j < z ∧ z < fe s i)) := by
    rintro (⟨hl,hu⟩ | ⟨hl,hu⟩)
    · exact hc _ hl hu hz
    · omega
  by_cases hip : i%2=0
  · by_cases hjp : j%2=0
    · have hin : i<j := by
        by_contra! h
        have he := fo s j i hjs his (hjp.trans hip.symm) (by omega)
        rw [if_pos hjp] at he
        omega
      have hj' : j=i+2 := pc s i j his hjs (hip.trans hjp.symm) hin hl
      subst j
      have he := fsG s i hjs
      rw [if_pos hip] at he
      rw [he]
      exact fg _ (by omega)
    · have hid : s-2*i ≤ 3 := by
        by_contra! hbad
        have hi2 : 2*(i+2) ≤ s := by omega
        have hOrd := fo s i (i+2) his hi2 (by omega) (by omega)
        rw [if_pos hip] at hOrd
        have hBelow := bf s (i+2) hi2 (by omega)
        have hAbove := af s j hjs hjp
        have hmid : FP (fe s (i+2)) :=
          mf ⟨hs,i+2,by omega,hi2,rfl⟩
        exact hc _ hOrd (by omega) hmid
      have hjd : s-2*j ≤ 3 := by
        by_contra! hbad
        have hj2 : 2*(j+2) ≤ s := by omega
        have hOrd := fo s j (j+2) hjs hj2 (by omega) (by omega)
        rw [if_neg hjp] at hOrd
        have hBelow := bf s i his hip
        have hAbove := af s (j+2) hj2 (by omega)
        have hmid : FP (fe s (j+2)) :=
          mf ⟨hs,j+2,by omega,hj2,rfl⟩
        exact hc _ (by omega) hOrd hmid
      have hpair : (s-2*i=0 ∧ s-2*j=2) ∨ (s-2*i=1 ∧ s-2*j=3) ∨
          (s-2*i=2 ∧ s-2*j=0) ∨ (s-2*i=3 ∧ s-2*j=1) := by omega
      have hSum : L (s-2*i)+L (s-2*j)=5 := by
        rcases hpair with h|h|h|h <;> rw [h.1,h.2] <;> decide
      have hI := ff s i his
      have hJ := ff s j hjs
      rw [if_pos hip] at hI
      rw [if_neg hjp] at hJ
      have hg : fe s j-fe s i=1 := by omega
      rw [hg]
      exact ⟨1,1,by decide,by decide,by decide⟩
  · by_cases hjp : j%2=0
    · have h1 := af s i his hip
      have := bf s j hjs hjp
      omega
    · have hin : j < i := by
        by_contra! h
        have he := fo s i j his hjs (by omega) (by omega)
        rw [if_neg hip] at he
        omega
      have hi' : i=j+2 := pc s j i hjs his (by omega) hin
        (by intro z hz; simpa [or_comm] using hl z hz)
      subst i
      have he := fsG s j his
      rw [if_neg hjp] at he
      rw [he]
      exact fg _ (by omega)

lemma bl (s : ℕ) (hs : 6 ≤ s) :
    lN s - fX (s+3) = 2 * F (s-6) := by
  obtain ⟨d,rfl⟩ : ∃ d, s=d+6 := ⟨s-6,by omega⟩
  rw [lN,if_pos (by omega),fX,if_pos (by omega)]
  change 4*L (d+3)-2*F (d+6)=2*F (d+6-6)
  rw [show d+6-6=d by omega,show d+3=d+2+1 by omega,lf]
  have h1 := fs d
  have h2 := fs (d+1)
  have h3 := fs (d+2)
  have h4 := fs (d+3)
  have h5 := fs (d+4)
  simp only [Nat.add_assoc,Nat.reduceAdd] at h2 h3 h4 h5 ⊢
  linarith only [h1,h2,h3,h4,h5]

lemma rb (s : ℕ) (hs : 6 ≤ s) :
    fN (s+4) - lX s = F (s-6) := by
  obtain ⟨d,rfl⟩ : ∃ d, s=d+6 := ⟨s-6,by omega⟩
  have hfm : fN ((d+6)+4)=F (d+8) := by
    unfold fN fe
    rw [show F 2=1 from rfl,one_mul,show d+6+4-2=d+8 by omega]
  rw [hfm,lX,if_pos (by omega)]
  change F (d+8)-3*L (d+4)=F (d+6-6)
  rw [show d+6-6=d by omega,show d+4=d+3+1 by omega,lf]
  have h1 := fs d
  have h2 := fs (d+1)
  have h3 := fs (d+2)
  have h4 := fs (d+3)
  have h5 := fs (d+4)
  have h6 := fs (d+5)
  have h7 := fs (d+6)
  simp only [Nat.add_assoc,Nat.reduceAdd] at h2 h3 h4 h5 h6 h7 ⊢
  linarith only [h1,h2,h3,h4,h5,h6,h7]

def ub (s : ℕ) (x : ℤ) : Prop :=
  14 ≤ s ∧ (if s%2=0 then bk (s/2) x else fb (s/2+4) x)

def uN (s : ℕ) := if s%2=0 then lN (s/2) else fN (s/2+4)
def uX (s : ℕ) := if s%2=0 then lX (s/2) else fX (s/2+4)

lemma um {s : ℕ} (hs : 14 ≤ s) : ub s (uN s) := by
  refine ⟨hs,?_⟩
  unfold uN
  by_cases h : s%2=0
  · simp only [if_pos h]
    exact mN (by omega)
  · simp only [if_neg h]
    exact nm (by omega)

lemma mx {s : ℕ} (hs : 14 ≤ s) : ub s (uX s) := by
  refine ⟨hs,?_⟩
  unfold uX
  by_cases h : s%2=0
  · simp only [if_pos h]
    exact mX (by omega)
  · simp only [if_neg h]
    exact xm (by omega)

lemma mu {s : ℕ} {x : ℤ} (hx : ub s x) : Both x := by
  have ⟨_,h⟩ := hx
  split at h
  · exact oL (mb h)
  · exact oR (mf h)

lemma un {s : ℕ} {x : ℤ} (hx : ub s x) : uN s ≤ x := by
  have ⟨_,h⟩ := hx
  unfold uN
  split at h
  next hp => rw [if_pos hp]; exact ln h
  next hp => rw [if_neg hp]; exact fn h

lemma ux {s : ℕ} {x : ℤ} (hx : ub s x) : x ≤ uX s := by
  have ⟨_,h⟩ := hx
  unfold uX
  split at h
  next hp => rw [if_pos hp]; exact lx h
  next hp => rw [if_neg hp]; exact fx h

lemma bd (s : ℕ) (hs : 14 ≤ s) :
    uN (s+1) - uX s =
      if s%2=0 then F (s/2-6) else 2*F ((s+1)/2-6) := by
  unfold uN uX
  by_cases h : s%2=0
  · have h1 : (s+1)%2 ≠ 0 := by omega
    have h2 : (s+1)/2=s/2 := by omega
    simp only [if_pos h,if_neg h1,h2]
    exact rb (s/2) (by omega)
  · have h1 : (s+1)%2=0 := by omega
    have h2 : s/2+4=(s+1)/2+3 := by omega
    simp only [if_pos h1,if_neg h,h2]
    exact bl ((s+1)/2) (by omega)

lemma us {s : ℕ} (hs : 14 ≤ s) : uX s < uN (s+1) := by
  have h := bd s hs
  split at h
  · have hF := fp (s/2-6) (by omega)
    omega
  · have hF := fp ((s+1)/2-6) (by omega)
    omega

lemma mm {s t : ℕ} (hs : 14 ≤ s) (hst : s ≤ t) : uN s ≤ uN t := by
  induction t, hst using Nat.le_induction with
  | base => exact le_rfl
  | succ t ht ih =>
    have h0 : uN t ≤ uX t := ux (um (by omega))
    have h1 : uX t < uN (t+1) := us (by omega)
    exact ih.trans (h0.trans h1.le)

lemma uo {s t : ℕ} {x y : ℤ}
    (hx : ub s x) (hy : ub t y) (hst : s<t) : x<y := by
  have := ux hx
  have := us hx.1
  have h3 : uN (s+1) ≤ uN t := mm (by have := hx.1; omega) (by omega)
  have := un hy
  omega

lemma mg {s t : ℕ} {x y : ℤ} (hx : ub s x) (hy : ub t y)
    (hc : CB x y) : Both (y-x) := by
  by_cases he : s=t
  · subst t
    have hS := hx.2
    have hT := hy.2
    split at hS
    next h =>
      rw [if_pos h] at hT
      have hl : Cn x y := ⟨hc.1,mb hS,mb hT,
        λ z h0 h1 hz ↦ hc.2.2.2 z h0 h1 (oL hz)⟩
      exact sg hS hT hl
    next h =>
      rw [if_neg h] at hT
      exact oR (bg hS hT hc.1 (λ z h0 h1 hz ↦
        hc.2.2.2 z h0 h1 (oR hz)))
  have hs := hx.1
  have ht := hy.1
  have hst : s<t := by
    by_contra! h
    have hl := uo hy hx (by omega)
    have := hc.1
    omega
  have hsucc : t=s+1 := by
    by_contra h
    have hm := um (s:=s+1) (by omega)
    exact hc.2.2.2 _ (uo hx hm (by omega)) (uo hm hy (by omega))
      (mu hm)
  have hmax : x=uX s := by
    have hh := ux hx
    by_contra h
    have hm := mx hs
    exact hc.2.2.2 _ (by omega) (uo hm hy hst) (mu hm)
  have hmin : y=uN t := by
    have hh := un hy
    by_contra h
    have hm := um ht
    exact hc.2.2.2 _ (uo hx hm hst) (by omega) (mu hm)
  rw [hmax,hmin,hsucc,bd s hs]
  split
  · exact oR (fg _ (by omega))
  · exact oR ⟨3,(s+1)/2-6,by decide,by omega,rfl⟩

def Sm (x : ℤ) : Prop :=
    x ∈ ({1,2,3,4,5,6,7,8,9,10,11,12,13,15,16,18,21,24,25,26} : Finset ℤ)

private instance (x : ℤ) : Decidable (Sm x) := by unfold Sm; infer_instance

lemma sb {x : ℤ} (h : Sm x) : 1 ≤ x ∧ x ≤ 26 := by
  simp only [Sm,Finset.mem_insert,Finset.mem_singleton] at h
  omega

lemma eb {x : ℤ} (h : Both x) : Sm x ∨ ∃ s, ub s x := by
  rcases h with hL|hF
  · have ⟨s,hs⟩ := bm hL
    by_cases hs' : 7 ≤ s
    · refine oR ⟨2*s,by omega,?_⟩
      simp only [show 2*s%2=0 by omega,if_pos,show 2*s/2=s by omega]
      exact hs
    · left
      obtain ⟨hs0,rfl | ⟨i,hi,his,rfl⟩⟩ := hs
      · interval_cases s <;> decide
      · have htop : i ≤ 3 := by omega
        interval_cases s <;> interval_cases i <;> first | omega | decide
  · have ⟨s,hs⟩ := fm hF
    by_cases hs' : 11 ≤ s
    · refine oR ⟨2*(s-4)+1,by omega,?_⟩
      simp only [if_neg (show (2*(s-4)+1)%2≠0 by omega),
        show (2*(s-4)+1)/2+4=s by omega]
      exact hs
    · left
      obtain ⟨hs0,i,hi,his,rfl⟩ := hs
      have htop : i ≤ 5 := by omega
      interval_cases s <;> interval_cases i <;> first | omega | decide

lemma sm {x : ℤ} (hx : Sm x) : Both x := by
  have h : ∀ n : Fin 27, Sm n.val →
      ∃ i j : Fin 7, (n.val : ℤ)=L (i.val+1)*L (j.val+1) ∨
        (n.val : ℤ)=F (i.val+1)*F (j.val+1) := by decide +kernel
  have := sb hx
  let n : Fin 27 := ⟨x.toNat,by omega⟩
  have e : (n.val : ℤ)=x := by dsimp [n]; omega
  obtain ⟨i,j,p|p⟩ := h n (e.symm ▸ hx)
  · exact oL ⟨i.val+1,j.val+1,by omega,by omega,e.symm.trans p⟩
  · exact oR ⟨i.val+1,j.val+1,by omega,by omega,e.symm.trans p⟩

lemma sc :
    ∀ x y : Fin 27, Sm (x.val : ℤ) → Sm (y.val : ℤ) → x < y →
      (∀ z : Fin 27, x < z → z < y → ¬ Sm (z.val : ℤ)) →
      Sm ((y.val : ℤ)-x.val) := by decide +kernel

lemma gs {x y : ℤ} (hx : Sm x) (hy : Sm y)
    (hc : CB x y) : Both (y-x) := by
  have := sb hx
  have := sb hy
  let a : Fin 27 := ⟨x.toNat,by omega⟩
  let b : Fin 27 := ⟨y.toNat,by omega⟩
  have ha : (a.val : ℤ)=x := Int.toNat_of_nonneg (by omega)
  have hb : (b.val : ℤ)=y := Int.toNat_of_nonneg (by omega)
  have := hc.1
  have p := sc a b (ha.symm ▸ hx) (hb.symm ▸ hy)
    (by omega) (λ z hz hz' h => hc.2.2.2 _ (by omega) (by omega) (sm h))
  rw [ha,hb] at p
  exact sm p

lemma lb {s : ℕ} {x : ℤ} (h : ub s x) : 28 ≤ x := by
  have hmin : uN 14 ≤ uN s := mm (by decide) h.1
  have hu : uN 14=28 := by decide
  rw [hu] at hmin
  exact hmin.trans (un h)

lemma tg {x y : ℤ} {s : ℕ} (hx : Sm x) (hy : ub s y)
    (hc : CB x y) : Both (y-x) := by
  have := sb hx
  have := lb hy
  have x26 : x=26 := by
    by_contra h
    exact hc.2.2.2 26 (by omega) (by omega) (sm (by decide))
  have y28 : y=28 := by
    by_contra h
    have h28 : ub 14 28 := by
      change 14≤14 ∧ (if 14%2=0 then bk 7 28 else fb 11 28)
      refine ⟨by decide,?_⟩
      norm_num
      exact ⟨by decide,oR ⟨3,by decide,by decide,by decide⟩⟩
    exact hc.2.2.2 28 (by omega) (by omega) (mu h28)
  rw [x26,y28]
  exact oR ⟨1,3,by decide,by decide,by decide⟩

lemma main : ∀ x y : ℤ, CB x y → Both (y-x) := by
  intro x y hc
  rcases eb hc.2.1 with hx|⟨s,hx⟩ <;> rcases eb hc.2.2.1 with hy|⟨t,hy⟩
  · exact gs hx hy hc
  · exact tg hx hy hc
  · have h1 := lb hx
    have := sb hy
    have := hc.1
    omega
  · exact mg hx hy hc

end OpenMath.A272917

theorem OMA.solution : type_of% @OMA.S_oeis_a272917.main :=
  OpenMath.A272917.main
