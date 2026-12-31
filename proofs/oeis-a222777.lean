import OMAStatements.S_oeis_a222777
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_oeis_a222777 Finset

-- The two parities have equally many blocked colours. After either
-- choice, one new predecessor is remembered, up to a maximum of two.
def T (k d : ℕ) (g : ℕ → ℤ) :=
  ((k-d:ℕ):ℤ)*g k + if k < 7 then g (k+1) else 0
def nextD (d : ℕ) := if d=0 then 1 else 2
def F : ℕ → ℕ → ℕ → ℤ
  | 0,_,_ => 1
  | n+1,k,d => T k d fun j => T j d fun l => F n l (nextD d)

def Good (k d : ℕ) (s : List ℕ) := s.toFinset ⊆ range k ∧ s.toFinset.card=d

lemma Good.mono {k d l s} (p : Good k d s) (h : k≤l) : Good l d s :=
  ⟨p.1.trans (range_mono h),p.2⟩

lemma reduce {k d s} {f : ℕ → ℕ → ℤ} {g : ℕ → ℤ} (p : Good k d s)
    (h : ∀ c j, k≤j → Good j (nextD d) (remember c s) → f c j=g j) :
    choices k s f = T k d g := by
  have keep (c j) (hj : k≤j) (hc : c<j) (fresh : c∉s.toFinset) : f c j=g j := by
    apply h c j hj
    constructor
    · intro x hx
      rcases List.mem_cons.mp (List.mem_toFinset.mp hx) with rfl|hx
      · exact mem_range.mpr hc
      exact (p.mono hj).1 (List.mem_toFinset.mpr (List.mem_of_mem_take hx))
    rw [← p.2]
    cases s with
    | nil => rfl
    | cons x t =>
      have e : c ≠ x := fun r => fresh (by simp [r])
      simp [remember,nextD,e]
  have e : ∀ c ∈ range k \ s.toFinset, f c k=g k := fun c hc =>
    keep c k le_rfl (mem_range.mp (mem_sdiff.mp hc).1) (mem_sdiff.mp hc).2
  rw [choices,T,sum_congr rfl e,sum_const,card_sdiff_of_subset p.1,card_range,p.2,nsmul_eq_mul,
    keep k (k+1) (Nat.le_succ k) (by omega) (fun h => lt_irrefl _ (mem_range.mp (p.1 h)))]

lemma count (n) {l r k d} (hl : Good k d l) (hr : Good k d r) : rows n k l r = F n k d := by
  induction n generalizing l r k d with
  | zero => rfl
  | succ n ih =>
    rw [rows,F]
    refine reduce hl fun c j u h => reduce (hr.mono u) fun e i v p => ih p (h.mono v)

lemma F_all (n : ℕ) :
    F n 7 2 = 25 ^ n ∧ F n 6 2 = 25 ^ n ∧ 2 * F n 5 2 = 9 ^ n + 25 ^ n ∧
    6 * F n 4 2 = 2 * 4 ^ n + 3 * 9 ^ n + 25 ^ n ∧
    24 * F n 3 2 = 9 + 8 * 4 ^ n + 6 * 9 ^ n + 25 ^ n := by
  induction n with
  | zero => norm_num [F]
  | succ n ih =>
    obtain ⟨h7, h6, h5, h4, h3⟩ := ih
    simp only [F, T, nextD, pow_succ]
    norm_num
    refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

lemma four_mul_coeff (t : ℕ) :
    4 * coeff (t + 3) = 9 + 32 * 4 ^ t + 60 * 9 ^ t + 35 * 25 ^ t := by
  have hc : coeff (t + 3) = F (t + 3) 0 0 := by
    exact count _ (by simp [Good]) (by simp [Good])
  have hstart : F (t + 3) 0 0 = 6 * F t 3 2 + 18 * F t 4 2 + 9 * F t 5 2 + F t 6 2 := by
    simp [F, T, nextD]; ring
  obtain ⟨_, h6, h5, h4, h3⟩ := F_all t
  linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a222777.main := by
  refine ⟨fun m => ?_,fun t => ?_⟩
  · have h := four_mul_coeff
    have a : coeff 1 = 2 := by decide +kernel
    have b : coeff 2 = 7 := by decide +kernel
    obtain _|_|_|_|_|_|_|t := m
    rotate_left 7
    · simp [shift,numerator]
      have e := h t
      have f := h (t+1)
      have g := h (t+2)
      have i := h (t+3)
      have j := h (t+4)
      simp only [pow_succ] at f g i j
      linarith
    all_goals
      have c := h 0
      have d := h 1
      have e := h 2
      have f := h 3
      norm_num [shift,numerator,show coeff 0=0 by rfl,a,b] at c d e f ⊢ <;> omega
  · rw [four_mul_coeff]
    simp only [pow_add,pow_mul]
    norm_num
    ring
