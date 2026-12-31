import OMAStatements.S_oeis_a288625_c2

open OMA.S_oeis_a288625_c2 Filter Topology

namespace ZeroBlocks

def B : ℕ → List Bool
  | 0 => [true, false, false]
  | 1 => [true, false, false, true, false]
  | k+2 => B (k+1) ++ (B k ++ [true])

lemma starts (k : ℕ) : ∃ s, B k = true :: s := by
  induction k using Nat.twoStepInduction with
  | zero => exact ⟨_, rfl⟩
  | one => exact ⟨_, rfl⟩
  | more k _ ih =>
    obtain ⟨s, hs⟩ := ih
    rw [B, hs]
    exact ⟨_, rfl⟩

-- A following one prevents a pair from crossing the right boundary.
lemma expand (k : ℕ) (s : List Bool) :
    step (B k ++ true :: s) = B (k+1) ++ step (true :: s) := by
  induction k using Nat.twoStepInduction generalizing s with
  | zero => rfl
  | one => rfl
  | more k ih jh =>
    have aux (r : List Bool) :
        step (B (k+1) ++ (B k ++ r)) = B (k+2) ++ step (B k ++ r) := by
      obtain ⟨u, hu⟩ := starts k
      rw [hu]
      exact jh (u ++ r)
    rw [B, List.append_assoc, List.append_assoc, aux]
    change B (k+2) ++ step (B k ++ true :: true :: s) = _
    rw [ih, B.eq_3 (k+1), List.append_assoc, List.append_assoc]
    rfl

lemma front (k : ℕ) : ∃ s, word (k+2) = B k ++ true :: true :: s := by
  induction k with
  | zero => exact ⟨[false,false,false], rfl⟩
  | succ k ih =>
    obtain ⟨s, hs⟩ := ih
    rw [word, hs, expand]
    match s with
    | [] => exact ⟨_, rfl⟩
    | true :: _ => exact ⟨_, rfl⟩
    | false :: _ => exact ⟨_, rfl⟩

lemma nested (k m : ℕ) (h : k ≤ m) : ∃ s, B m = B k ++ s := by
  induction m, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ m _ ih =>
    obtain ⟨s, hs⟩ := ih
    have hnext : ∃ u, B (m+1) = B m ++ u := by
      cases m with
      | zero => exact ⟨[true,false], rfl⟩
      | succ j => exact ⟨_, B.eq_3 j⟩
    obtain ⟨u, hu⟩ := hnext
    exact ⟨s ++ u, by rw [hu, hs, List.append_assoc]⟩

def z (k : ℕ) := (B k).count false

lemma counts (k : ℕ) : z (k+2) = z (k+1) + z k := by
  simp [z, B.eq_3 k]

lemma size (k : ℕ) : k+2 ≤ z k ∧ z k < z (k+1) ∧ (B k).length + 1 = 2 * z k := by
  induction k using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more k ih jh =>
    rw [counts (k+1), counts k, B.eq_3 k, List.length_append, List.length_append,
      List.length_singleton]
    omega

def Good (n d : ℕ) : Prop :=
  d^2 < n ∧ (n = 1 → d = 0) ∧ (n = 2 → d = 1) ∧
  (2 ≤ n → 0 < d) ∧ (3 ≤ n → 2*d < n)

lemma shift {n d m : ℕ} (g : Good n d) (hm : n < m) (h : 3 ≤ m) :
    Good (m+n) (d+1) := by
  unfold Good at *
  refine ⟨?_, by omega, by omega, by omega, by omega⟩
  have hd : 2*d ≤ d^2+1 := by
    have aux : 2*(d : ℤ) ≤ (d : ℤ)^2+1 := by nlinarith [sq_nonneg ((d : ℤ)-1)]
    exact_mod_cast aux
  nlinarith [g.1]

def Hits (k n : ℕ) : Prop :=
  ∃ (l r : List Bool) (d : ℕ), B k = l ++ false :: r ∧
    l.count false + 1 = n ∧ l.length + 1 + d = 2*n ∧ Good n d

lemma hits (k n : ℕ) (hn : 1 ≤ n) (hk : n ≤ z k) : Hits k n := by
  induction k using Nat.twoStepInduction generalizing n with
  | zero =>
    change n ≤ 2 at hk
    interval_cases n
    · exact ⟨[true], [false], 0, rfl, rfl, rfl, by unfold Good; omega⟩
    · exact ⟨[true,false], [], 1, rfl, rfl, rfl, by unfold Good; omega⟩
  | one =>
    change n ≤ 3 at hk
    interval_cases n
    · exact ⟨[true], [false,true,false], 0, rfl, rfl, rfl, by unfold Good; omega⟩
    · exact ⟨[true,false], [true,false], 1, rfl, rfl, rfl, by unfold Good; omega⟩
    · exact ⟨[true,false,false,true], [], 1, rfl, rfl, rfl, by unfold Good; omega⟩
  | more k ih jh =>
    rw [counts] at hk
    by_cases h : n ≤ z (k+1)
    · obtain ⟨l,r,d,e,c,a,g⟩ := jh n hn h
      refine ⟨l, r ++ (B k ++ [true]), d, ?_, c, a, g⟩
      rw [B.eq_3 k, e, List.append_assoc]
      rfl
    · have hs := size k
      have ht := size (k+1)
      obtain ⟨l,r,d,e,c,a,g⟩ := ih (n - z (k+1)) (by omega) (by omega)
      refine ⟨B (k+1) ++ l, r ++ [true], d+1, ?_, ?_, ?_, ?_⟩
      · rw [B.eq_3 k, e, List.append_assoc, List.append_assoc]
        rfl
      · rw [List.count_append]
        change z (k+1) + _ + 1 = n
        omega
      · rw [List.length_append]
        omega
      · have t := shift (m := z (k+1)) g (by omega) (by omega)
        rwa [Nat.add_sub_of_le (by omega : z (k+1) ≤ n)] at t

lemma positions (n : ℕ) : ∃ p : ℕ, 1 ≤ n → isPosition n p ∧
    ∃ d : ℕ, p + d = 2*n ∧ Good n d := by
  by_cases hn : 1 ≤ n
  · obtain ⟨l,r,d,e,c,a,g⟩ := hits n n hn (by have := size n; omega)
    refine ⟨l.length+1, fun _ => ⟨?_, d, a, g⟩⟩
    filter_upwards [eventually_ge_atTop (n+2)] with t ht
    obtain ⟨u, hu⟩ := nested n (t-2) (by omega)
    obtain ⟨s, hs⟩ := front (t-2)
    rw [Nat.sub_add_cancel (by omega : 2 ≤ t), hu, e] at hs
    refine ⟨l, r ++ (u ++ true :: true :: s), ?_, c, rfl⟩
    rw [hs]
    simp only [List.append_assoc, List.cons_append]
  · exact ⟨0, fun h => (hn h).elim⟩

lemma gap {n p d : ℕ} (hn : 1 ≤ n) (e : p + d = 2*n) :
    2 - (p : ℝ) / n = (d : ℝ) / n := by
  have h : (0 : ℝ) < n := by exact_mod_cast hn
  have he : (p : ℝ) + d = 2*n := by exact_mod_cast e
  field_simp
  linarith

end ZeroBlocks

open ZeroBlocks

theorem OMA.solution : type_of% @OMA.S_oeis_a288625_c2.main := by
  choose a ha using positions
  refine ⟨a, fun n hn => (ha n hn).1, ?_, ?_, ?_, ?_⟩
  · obtain ⟨d,e,g⟩ := (ha 1 le_rfl).2
    have := g.2.1 rfl
    omega
  · obtain ⟨d,e,g⟩ := (ha 2 (by decide)).2
    have := g.2.2.1 rfl
    omega
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N,hN⟩ := exists_nat_gt (1 / ε^2)
    refine ⟨N+1, ?_⟩
    intro n hn
    have h : 1 ≤ n := by omega
    have hp : (0 : ℝ) < n := by exact_mod_cast h
    obtain ⟨d,e,g⟩ := (ha n h).2
    rw [dist_comm, Real.dist_eq, gap h e, abs_of_nonneg (by positivity)]
    apply (div_lt_iff₀ hp).2
    have h₁ : 1 / ε^2 < (n : ℝ) := hN.trans_le (by exact_mod_cast Nat.le_of_succ_le hn)
    have h₂ := (div_lt_iff₀ (by positivity : 0 < ε^2)).1 h₁
    have h₃ : (d : ℝ)^2 < n := by exact_mod_cast g.1
    have h₄ : (d : ℝ)^2 < (ε*n)^2 := by
      nlinarith [mul_lt_mul_of_pos_right h₂ hp]
    by_contra! hbad
    exact (not_le_of_gt h₄) (pow_le_pow_left₀ (by positivity) hbad 2)
  · intro n hn
    have h : 1 ≤ n := by omega
    have hp : (0 : ℝ) < n := by exact_mod_cast h
    obtain ⟨d,e,g⟩ := (ha n h).2
    rw [gap h e]
    have hd : (0 : ℝ) < d := by exact_mod_cast g.2.2.2.1 (by omega)
    have hu : 2*(d : ℝ) < n := by exact_mod_cast g.2.2.2.2 hn
    exact ⟨div_pos hd hp, (div_lt_iff₀ hp).2 (by linarith)⟩
