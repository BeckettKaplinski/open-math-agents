import OMAStatements.S_oeis_a285964_c2

open OMA.S_oeis_a285964_c2 Filter
namespace A285964Proof

lemma even_tm (i : ℕ) : tm (2*i) = tm i := by
  by_cases h : i = 0
  · simp [h]
  rw [tm, if_neg (by omega), if_pos (by omega), Nat.mul_div_cancel_left _ (by decide)]

lemma odd_tm (i : ℕ) : tm (2*i+1) = !tm i := by
  rw [tm, if_neg (by omega), if_neg (by omega), show (2*i+1)/2 = i by omega]

lemma zeros_even (i : ℕ) : zeros (2*i) = i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Nat.mul_succ, zeros, zeros, ih, odd_tm, even_tm]
    cases tm i <;> simp

lemma four (i : ℕ) : pairs (4*i) = pairs i + zeros i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Nat.mul_succ, pairs, pairs, pairs, pairs, ih, pairs, zeros]
    rw [show 4*i+1+1+1+1 = 2*(2*(i+1)) by omega,
        show 4*i+1+1+1 = 2*(2*i+1)+1 by omega,
        show 4*i+1+1 = 2*(2*i+1) by omega,
        show 4*i = 2*(2*i) by omega]
    simp only [even_tm, odd_tm]
    cases tm i <;> cases tm (i+1) <;> simp <;> omega

lemma zbound (i : ℕ) : i ≤ 2 * zeros i + 1 ∧ 2 * zeros i ≤ i + 1 := by
  have h := zeros_even (i/2)
  by_cases he : i = 2*(i/2)
  · have : zeros i = i/2 := (congrArg zeros he).trans h
    omega
  have e := congrArg zeros (show i = 2*(i/2)+1 by omega)
  rw [zeros, h] at e
  split at e <;> omega

lemma pbound (i : ℕ) : pairs i ≤ i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [pairs]; split <;> omega

lemma gap (i r : ℕ) : pairs i ≤ pairs (i+r) ∧ pairs (i+r) ≤ pairs i + r := by
  induction r with
  | zero => simp
  | succ r ih => rw [← Nat.add_assoc, pairs]; split <;> omega

lemma step (i : ℕ) :
    6 * pairs i + i/4 ≤ i + 6 * pairs (i/4) + 21 ∧
    i + 6 * pairs (i/4) ≤ 6 * pairs i + i/4 + 21 := by
  have h := gap (4*(i/4)) (i%4)
  rw [Nat.div_add_mod, four] at h
  have := zbound (i/4)
  omega

lemma endpoint_spec (n : ℕ) (hn : 0 < n) :
    endpoint n ≤ 2*n ∧ outputZeros (endpoint n) = n := by
  have h : 2*n ∈ {k : ℕ | n ≤ outputZeros k} := by
    change n ≤ zeros (2*n+1) + pairs (2*n)
    rw [zeros, zeros_even]
    omega
  refine ⟨Nat.sInf_le h, ?_⟩
  have lo : n ≤ outputZeros (endpoint n) :=
    Nat.sInf_mem (s := {k : ℕ | n ≤ outputZeros k}) ⟨_, h⟩
  apply le_antisymm _ lo
  cases he : endpoint n with
  | zero =>
    have : outputZeros 0 = 1 := by simp [outputZeros, zeros, pairs, tm]
    omega
  | succ k =>
    have prev : outputZeros k < n := by
      by_contra! h'
      have : endpoint n ≤ k := Nat.sInf_le (s := {j : ℕ | n ≤ outputZeros j}) h'
      omega
    unfold outputZeros at *
    rw [zeros, pairs]
    cases tm (k+1) <;> cases tm k <;> simp <;> omega

-- The discrepancy at i differs from that at floor(i/4) by at most 21.
-- Absorb this cost in any positive linear slope outside a finite interval.
lemma discrepancy (δ : ℝ) (hd : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i : ℕ,
      |6 * (pairs i : ℝ) - i| ≤ δ * i + C := by
  obtain ⟨M, hM⟩ := exists_nat_gt (42 / δ)
  rw [div_lt_iff₀ hd] at hM
  refine ⟨6 * M, by positivity, ?_⟩
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases small : i ≤ M
    · have pi : (pairs i : ℝ) ≤ i := by exact_mod_cast pbound i
      have im : (i : ℝ) ≤ M := by exact_mod_cast small
      have di : 0 ≤ δ * i := by positivity
      have pp : (0 : ℝ) ≤ pairs i := by positivity
      rw [abs_le]
      constructor <;> linarith
    have recb := ih (i/4) (by omega)
    have save : (M : ℝ) ≤ 2 * ((i : ℝ) - ↑(i/4 : ℕ)) := by
      have : (M : ℝ) + 2 * ↑(i/4 : ℕ) ≤ 2 * i := by
        exact_mod_cast (show M + 2 * (i/4) ≤ 2*i by omega)
      linarith
    have gain := mul_le_mul_of_nonneg_right save hd.le
    obtain ⟨s,t⟩ := step i
    have s' : 6 * (pairs i : ℝ) + ↑(i/4 : ℕ) ≤ i + 6 * (pairs (i/4) : ℝ) + 21 := by
      exact_mod_cast s
    have t' : (i : ℝ) + 6 * (pairs (i/4) : ℝ) ≤ 6 * (pairs i : ℝ) + ↑(i/4 : ℕ) + 21 := by
      exact_mod_cast t
    rw [abs_le] at recb ⊢
    constructor <;> linarith
end A285964Proof

open A285964Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a285964_c2.main := by
  rw [Metric.tendsto_atTop]
  intro ε he
  obtain ⟨C, hc, bound⟩ := discrepancy (ε/2) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt ((2*C+5)/ε)
  rw [div_lt_iff₀ he] at hN
  refine ⟨N+1, ?_⟩
  intro n hn
  have hn' : 0 < n := by omega
  have pos : (0 : ℝ) < n := by exact_mod_cast hn'
  have large : 2*C+5 < (n : ℝ)*ε :=
    hN.trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast (show N ≤ n by omega)) he.le)
  let k := endpoint n
  obtain ⟨hk, hz⟩ := endpoint_spec n hn'
  have ks : (k : ℝ) ≤ 2*n := by exact_mod_cast hk
  have gain := mul_le_mul_of_nonneg_left ks he.le
  have eqn : (zeros (k+1) : ℝ) + pairs k = n := by
    exact_mod_cast (show zeros (k+1) + pairs k = n from hz)
  have eqa : (a n : ℝ) + pairs k = k + (1 : ℝ) := by
    exact_mod_cast (show a n + pairs k = k+1 from Nat.sub_add_cancel (by
      have := pbound k
      omega : pairs k ≤ k+1))
  obtain ⟨zl,zu⟩ := zbound (k+1)
  have zl' : (k : ℝ)+1 ≤ 2 * (zeros (k+1) : ℝ)+1 := by exact_mod_cast zl
  have zu' : 2 * (zeros (k+1) : ℝ) ≤ (k : ℝ)+1+1 := by exact_mod_cast zu
  have d := abs_le.mp (bound k)
  rw [Real.dist_eq, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add,
    lt_div_iff₀ pos, div_lt_iff₀ pos]
  constructor <;> linarith
