import OMAReductions.R_decision_tree_vs_degree_R1

-- Credit: @iKzN

/-!
It suffices to find arbitrarily large individual degree cutoffs M for
each k, considering at most M^k variables and allowing depth M^(2+1/k).
No spacing condition or uniform choice of the cutoffs is needed.
H1 and H2 are the two classical block composition inequalities.
-/

namespace OMA.R_decision_tree_vs_degree_R1_H2_R1
open OMA.S_decision_tree_vs_degree Finset


/-- The Walsh degree of a composition on disjoint blocks is at most
the product of the two Walsh degrees. -/
def H1 : Prop :=
  ∀ (n m : ℕ) (f : (Fin n → Bool) → Bool) (g : (Fin m → Bool) → Bool) (d e : ℕ),
    (∀ S : Finset (Fin n), d < S.card →
      ∑ x : Fin n → Bool, (if f x then (1:ℝ) else -1) *
        ∏ i ∈ S, (if x i then (-1:ℝ) else 1) = 0) →
    (∀ S : Finset (Fin m), e < S.card →
      ∑ x : Fin m → Bool, (if g x then (1:ℝ) else -1) *
        ∏ i ∈ S, (if x i then (-1:ℝ) else 1) = 0) →
    ∀ U : Finset (Fin (n*m)), d*e < U.card →
      ∑ x : Fin (n*m) → Bool,
        (if f (fun i => g (fun j => x (finProdFinEquiv (i,j)))) then (1:ℝ) else -1) *
        ∏ i ∈ U, (if x i then (-1:ℝ) else 1) = 0

/-- Depth lower bounds multiply for arbitrary total Boolean functions. -/
def H2 : Prop :=
  ∀ (n m : ℕ) (f : (Fin n → Bool) → Bool) (g : (Fin m → Bool) → Bool) (a b : ℕ),
    (∀ T : DTree n, (∀ x, T.eval x = f x) → a ≤ T.depth) →
    (∀ T : DTree m, (∀ x, T.eval x = g x) → b ≤ T.depth) →
    ∀ T : DTree (n*m),
      (∀ x, T.eval x = f (fun i => g (fun j => x (finProdFinEquiv (i,j))))) →
      a*b ≤ T.depth

/-- For each k, find arbitrarily large cutoffs M. Only dimension at
most M^k is tested, and the depth exponent can exceed two by 1/k. -/
def H3 : Prop :=
  ∀ k : ℕ, 0 < k → ∀ L : ℕ, ∃ M : ℕ, L ≤ M ∧
    ∀ (n : ℕ), n ≤ M^k → ∀ f : (Fin n → Bool) → Bool,
    (∀ S : Finset (Fin n), M < S.card →
      ∑ x : Fin n → Bool, (if f x then (1:ℝ) else -1) *
        ∏ i ∈ S, (if x i then (-1:ℝ) else 1) = 0) →
    ∃ T : DTree n, (∀ x, T.eval x = f x) ∧ T.depth^k ≤ M^(2*k+1)

/-- An elementary integral estimate for separating two exponential rates. -/
lemma dominate {a b k c : ℕ} (p : 0 < a) (lt : a < b) (large : a*c < k) :
    c * a^k < b^k := by
  have bound (m : ℕ) : (m+a) * a^m ≤ a * b^m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ,pow_succ,← mul_assoc,← mul_assoc]
      refine le_trans ?_ (Nat.mul_le_mul_right b ih)
      calc
        _ = ((m+1+a)*a) * a^m := by ring
        _ ≤ ((m+a)*(a+1)) * a^m := by
          apply Nat.mul_le_mul_right
          nlinarith
        _ ≤ ((m+a)*b) * a^m := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ lt)
        _ = _ := by ring
  apply Nat.lt_of_mul_lt_mul_left (a := a)
  rw [← mul_assoc]
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (show a*c < k+a by omega)
    (pow_pos p k)) (bound k)

/-- Select k, then bracket every sufficiently large cutoff by two powers.
The lower power fits the dimension limit. The strict depth gap survives
even comparison with the upper power. -/
lemma scales (n d q : ℕ) (d2 : 2 ≤ d) (gap : d^2 < q) :
    ∃ k L : ℕ, 0 < k ∧ ∀ M : ℕ, L ≤ M → ∃ t : ℕ,
      0 < t ∧ d^t ≤ M ∧ n^t ≤ M^k ∧ M^(2*k+1) < (q^t)^k := by
  let k := d^2*d+n+1
  have dp : 0 < d := by omega
  have nk : n ≤ d^k := by
    have e : k < 2^k := Nat.lt_two_pow_self
    exact (show n ≤ 2^k by unfold k at *; omega).trans (Nat.pow_le_pow_left d2 k)
  let a := d^(2*k+1)
  have aq : a < q^k := by
    unfold a
    rw [pow_succ,pow_mul,mul_comm]
    exact dominate (by positivity) gap (by unfold k; omega)
  let T := a*a+1
  refine ⟨k,d^T,by unfold k; omega,?_⟩
  intro M big
  let t := Nat.log d M
  have l : d^t ≤ M := Nat.pow_log_le_self _ (ne_of_gt ((pow_pos dp T).trans_le big))
  have u : M < d^(t+1) := Nat.lt_pow_succ_log_self d2 _
  have ge : T ≤ t := by
    by_contra! h
    exact (big.trans_lt u).not_ge (Nat.pow_le_pow_right dp h)
  refine ⟨t,by unfold T at ge; omega,l,?_,?_⟩
  · have j := Nat.pow_le_pow_left nk t
    rw [← pow_mul,mul_comm k t,pow_mul] at j
    exact j.trans (Nat.pow_le_pow_left l k)
  calc
    M^(2*k+1) ≤ (d^(t+1))^(2*k+1) := Nat.pow_le_pow_left u.le _
    _ = a * a^t := by rw [← pow_mul,mul_comm (t+1),pow_mul,pow_succ',show d^(2*k+1) = a from rfl]
    _ < (q^k)^t := dominate (by unfold a; positivity) aq ge
    _ = (q^t)^k := by rw [← pow_mul,mul_comm k t,pow_mul]

/-- Walsh synthesis with the denominator cleared. -/
lemma synthesis {n : ℕ} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    (∑ S : Finset (Fin n),
      (∑ y : Fin n → Bool, (if f y then (1:ℝ) else -1) *
        ∏ i ∈ S, (if y i then (-1:ℝ) else 1)) *
        ∏ i ∈ S, (if x i then (-1:ℝ) else 1)) =
    (if f x then (1:ℝ) else -1) * 2^n := by
  let c : Bool → ℝ := fun b => if b then -1 else 1
  have expand (y : Fin n → Bool) :
      (∑ S : Finset (Fin n), (∏ i ∈ S, c (y i)) * ∏ i ∈ S, c (x i)) =
        ∏ i, (1 + c (y i) * c (x i)) := by
    rw [prod_one_add]
    simp only [prod_mul_distrib,powerset_univ]
  simp only [sum_mul,mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum]
  change (∑ y, (if f y then (1:ℝ) else -1) * ∑ S : Finset (Fin n),
    (∏ i ∈ S, c (y i)) * ∏ i ∈ S, c (x i)) = _
  simp only [expand]
  rw [sum_eq_single x]
  · have m (i : Fin n) : 1 + c (x i) * c (x i) = 2 := by cases x i <;> norm_num [c]
    simp [m]
  · intro y _ h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    have e : 1 + c (y i) * c (x i) = 0 := by
      revert hi
      cases y i <;> cases x i <;> norm_num [c]
    rw [prod_eq_zero (mem_univ i) e,mul_zero]
  · simp

lemma trivial_case {n : ℕ} (f : (Fin n → Bool) → Bool)
    (hf : ∀ S : Finset (Fin n), 0 < S.card →
      ∑ y : Fin n → Bool, (if f y then (1:ℝ) else -1) *
        ∏ i ∈ S, (if y i then (-1:ℝ) else 1) = 0) :
    ∃ T : DTree n, (∀ x, T.eval x = f x) ∧ T.depth ≤ 0 := by
  let a := fun _ : Fin n => false
  have b (x) : (∑ y, if f y then (1:ℝ) else -1) =
      (if f x then (1:ℝ) else -1) * 2^n := by
    have q := synthesis f x
    rw [sum_eq_single ∅] at q
    · simpa only [prod_empty,mul_one] using q
    · intro s _ ne
      rw [hf _ (card_pos.mpr (nonempty_iff_ne_empty.mpr ne)),zero_mul]
    · simp
  refine ⟨.leaf (f a),?_,le_rfl⟩
  intro x
  have e := mul_right_cancel₀ (show (2:ℝ)^n ≠ 0 by positivity) ((b a).symm.trans (b x))
  change f a = f x
  revert e
  cases f a <;> cases f x <;> norm_num


lemma amplify (comp : H1) (depth : H2) {n d q : ℕ} (f : (Fin n → Bool) → Bool)
    (hf : (∀ S : Finset (Fin n), d < S.card →
      ∑ x : Fin n → Bool, (if f x then (1:ℝ) else -1) *
        ∏ i ∈ S, (if x i then (-1:ℝ) else 1) = 0))
    (hard : ∀ T : DTree n, (∀ x, T.eval x = f x) → q ≤ T.depth)
    (t : ℕ) (ht : 0 < t) :
    ∃ g : (Fin (n^t) → Bool) → Bool,
    (∀ S : Finset (Fin (n^t)), d^t < S.card →
      ∑ x : Fin (n^t) → Bool, (if g x then (1:ℝ) else -1) *
        ∏ i ∈ S, (if x i then (-1:ℝ) else 1) = 0) ∧
    ∀ T : DTree (n^t), (∀ x, T.eval x = g x) → q^t ≤ T.depth := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases h : t = 0
    · subst t
      rw [pow_one,pow_one,pow_one]
      exact ⟨f,hf,hard⟩
    obtain ⟨g,hg,u⟩ := ih (by omega)
    rw [pow_succ,pow_succ,pow_succ]
    exact ⟨_,comp _ _ g f _ _ hg hf,depth _ _ g f _ _ u hard⟩

lemma exact_bound (comp : H1) (depth : H2) (test : H3)
    {n d : ℕ} (f : (Fin n → Bool) → Bool) (d2 : 2 ≤ d)
    (hf : (∀ S : Finset (Fin n), d < S.card →
      ∑ x : Fin n → Bool, (if f x then (1:ℝ) else -1) *
        ∏ i ∈ S, (if x i then (-1:ℝ) else 1) = 0)) :
    ∃ T : DTree n, (∀ x, T.eval x = f x) ∧ T.depth ≤ d^2 := by
  by_contra! h
  let q := d^2 + 1
  obtain ⟨k,L,pos,bridge⟩ := scales n d q d2 (Nat.lt_succ_self _)
  obtain ⟨M,large,bound⟩ := test k pos L
  obtain ⟨t,pt,dk,sz,lt⟩ := bridge M large
  obtain ⟨g,hg,hard⟩ := amplify comp depth (q:=q) f hf h t pt
  obtain ⟨T,eq,hi⟩ := bound _ sz g (fun S hs => hg S (dk.trans_lt hs))
  exact lt.not_ge ((Nat.pow_le_pow_left (hard T eq) k).trans hi)

theorem main : H1 → H2 → H3 → OMA.R_decision_tree_vs_degree_R1.H2 := by
  intro comp depth test
  refine ⟨1,?_⟩
  intro n f d hf
  rw [one_mul]
  by_cases z : d = 0
  · subst d
    simpa using trivial_case f hf
  by_cases p : 2 ≤ d
  · exact exact_bound comp depth test f p hf
  have one : d = 1 := by omega
  subst d
  by_contra! h
  obtain ⟨g,hg,lo⟩ := amplify comp depth (q:=2) f hf h 3 (by decide)
  obtain ⟨T,e,hi⟩ := exact_bound comp depth test g (le_refl 2)
    (fun s hs => hg s (lt_of_le_of_lt (by norm_num) hs))
  have b := (lo T e).trans hi
  norm_num at b

end OMA.R_decision_tree_vs_degree_R1_H2_R1
