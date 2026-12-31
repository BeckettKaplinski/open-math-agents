import OMAStatements.S_mo_376909_c2

open OMA.S_mo_376909_c2

private theorem transferSum {f g : ℕ → ℝ} {a b : ℝ}
    (h : HasSum f a) (he : ∀ i, f i = g i) (hab : a = b) : HasSum g b := by
  rw [← funext he, ← hab]
  exact h

private theorem fromTail {f : ℕ → ℝ} {a : ℝ} (hz : f 0 = 0)
    (h : HasSum (fun i => f (i + 1)) a) : HasSum f a := by
  apply (hasSum_nat_add_iff' 1).mp
  simpa only [Finset.sum_range_one, hz, sub_zero] using h

private theorem trialSum {f w : ℕ → ℝ} {a b : ℝ} (p : ℝ)
    (h : HasSum (fun k => w k * f k) a)
    (hs : HasSum (fun k => w (k+1) * f k) b) :
    HasSum (fun k => w k * addTrial p f k) ((1-p)*a + p*b) := by
  let d : ℕ → ℝ := fun k => w k * addTrial p f k - (1-p) * (w k * f k)
  have hd : HasSum d (p*b) := by
    apply fromTail
    · simp only [d, addTrial]; ring
    apply transferSum (hs.mul_left p) _ rfl
    intro i
    simp only [d, addTrial]
    ring
  apply transferSum ((h.mul_left (1-p)).add hd) _ rfl
  intro i
  dsimp [d]
  ring

private theorem moments (p r : ℝ) (hp : 0 < p) (hp' : p < 1) (hr : 0 < r)
    (n : ℕ) :
    let f := mass p r n
    let μ := n * p + r
    (∀ k, 0 < f k) ∧ HasSum f 1 ∧
    HasSum (fun k : ℕ => (k : ℝ) * f k) μ ∧
    HasSum (fun k : ℕ => (k : ℝ)^2 * f k) (n*p*(1-p)+r + μ^2) := by
  dsimp only
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, zero_add]
    have h0 : HasSum (mass p r 0) 1 := by
      apply transferSum ((NormedSpace.expSeries_div_hasSum_exp r).mul_left (Real.exp (-r)))
      · intro i; rfl
      rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have step (k : ℕ) : (↑(k+1 : ℕ) : ℝ) * mass p r 0 (k+1) = r * mass p r 0 k := by
      simp only [mass, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
      have hk : (k.factorial : ℝ) ≠ 0 := by positivity
      field_simp
    have h1 : HasSum (fun k : ℕ => (k : ℝ) * mass p r 0 k) r := by
      apply fromTail (by simp)
      exact transferSum (h0.mul_left r) (fun k => (step k).symm) (mul_one r)
    refine ⟨?_, h0, h1, ?_⟩
    · intro k
      simp only [mass]
      positivity
    apply fromTail (by simp)
    apply transferSum ((h1.add h0).mul_left r)
    · intro k
      rw [sq, mul_assoc, step]
      push_cast
      ring
    · ring
  | succ n ih =>
    obtain ⟨hpos,h0,h1,h2⟩ := ih
    rw [show mass p r (n+1) = addTrial p (mass p r n) from rfl]
    push_cast
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hq := sub_pos.mpr hp'
      rintro (_|k)
      · exact mul_pos hq (hpos 0)
      · exact add_pos (mul_pos hq (hpos _)) (mul_pos hp (hpos _))
    · have hw : HasSum (fun k => (1 : ℝ) * mass p r n k) 1 := by simpa using h0
      apply transferSum (trialSum (w := fun _ => 1) p hw hw)
      · intro k; exact one_mul _
      · ring
    · have hs : HasSum (fun k : ℕ => (↑(k+1 : ℕ) : ℝ) * mass p r n k) (↑n*p+r+1) := by
        apply transferSum (h1.add h0) _ rfl
        intro k
        push_cast
        ring
      apply transferSum (trialSum (w := fun k => (k : ℝ)) p h1 hs) (fun _ => rfl)
      ring
    · have hs : HasSum (fun k : ℕ => (↑(k+1 : ℕ) : ℝ)^2 * mass p r n k)
          (↑n*p*(1-p)+r+(↑n*p+r)^2 + 2*(↑n*p+r) + 1) := by
        apply transferSum ((h2.add (h1.mul_left 2)).add h0) _ rfl
        intro k
        push_cast
        ring
      apply transferSum (trialSum (w := fun k => (k : ℝ)^2) p h2 hs) (fun _ => rfl)
      ring

theorem OMA.solution : type_of% @OMA.S_mo_376909_c2.main := by
  constructor
  · intro n p r hn hp hp' hr
    obtain ⟨ha,hb,hc,hd⟩ := moments p r hp hp' hr n
    exact ⟨ha,hb,hc,hd,add_lt_add_left (mul_lt_of_lt_one_right
      (by positivity : 0 < (n : ℝ)*p) (sub_lt_self 1 hp)) r⟩
  · intro ε hε
    let d := min (1/2 : ℝ) (ε/3)
    have hd : 0 < d := by unfold d; positivity
    have hl : d ≤ 1/2 := min_le_left _ _
    have he : d ≤ ε/3 := min_le_right _ _
    refine ⟨1-d,d,by linarith,by linarith,hd,?_⟩
    nlinarith [sq_nonneg d]
