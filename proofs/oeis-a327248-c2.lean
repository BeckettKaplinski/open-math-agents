import OMAStatements.S_oeis_a327248_c2

open OMA.S_oeis_a327248_c2 UniqueFactorizationMonoid

private theorem bounds (n : ℕ) :
    2 ^ n ≤ (pellPair n).1 ∧ (pellPair n).1 ≤ (pellPair n).2 ∧
    (pellPair n).2 ≤ 8 ^ n ∧ (pellPair n).2 ^ 2 + 1 = 2 * (pellPair n).1 ^ 2 := by
  induction n with
  | zero => norm_num [pellPair]
  | succ n ih =>
    obtain ⟨h, g, t, e⟩ := ih
    simp only [pellPair, pow_succ 2 n, pow_succ 8 n]
    refine ⟨by omega, by omega, by omega, ?_⟩
    nlinarith only [e]

private theorem descent (x z : ℕ) (hx : 0 < x) (hz : 0 < z)
    (e : z ^ 2 + 1 = 2 * x ^ 2) : ∃ n, pellPair n = (x,z) := by
  induction x using Nat.strong_induction_on generalizing z with
  | h x ih =>
    by_cases h : x ≤ 2
    · have : z ≤ 2 := by nlinarith
      interval_cases x <;> interval_cases z <;> norm_num at *
      exact ⟨0, rfl⟩
    have h₁ : 2 * z < 3 * x := by nlinarith
    have h₂ : 4 * x < 3 * z := by nlinarith
    let u := 3 * x - 2 * z
    let v := 3 * z - 4 * x
    have hu : u + 2 * z = 3 * x := by unfold u; omega
    have hv : v + 4 * x = 3 * z := by unfold v; omega
    have he : v ^ 2 + 1 = 2 * u ^ 2 := by
      zify at hu hv e ⊢
      linear_combination e + (v + 3 * z - 4 * x) * hv - 2 * (u + 3 * x - 2 * z) * hu
    obtain ⟨n, hn⟩ := ih u (by omega) v (by omega) (by omega) he
    exact ⟨n+1, by simp only [pellPair, hn, Prod.mk.injEq]; constructor <;> omega⟩

private theorem decomp (n : ℕ) :
    ∃ b : ℕ, b ^ 2 * a n = (pellPair n).1 ^ 2 - 1 ∧ Squarefree (a n) :=
  Classical.choose_spec (Nat.sq_mul_squarefree _)

private theorem uniquePart {b d y f : ℕ} (hb : 0 < b) (hy : 0 < y)
    (hd : Squarefree d) (hf : Squarefree f) (e : b ^ 2 * d = y ^ 2 * f) : d = f := by
  apply Nat.eq_of_factorization_eq hd.ne_zero hf.ne_zero
  intro p
  have h := congrArg (fun k : ℕ => k.factorization p) e
  simp only [Nat.factorization_mul (pow_ne_zero 2 hb.ne') hd.ne_zero,
    Nat.factorization_mul (pow_ne_zero 2 hy.ne') hf.ne_zero, Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at h
  have h₁ := (Nat.squarefree_iff_factorization_le_one hd.ne_zero).mp hd p
  have h₂ := (Nat.squarefree_iff_factorization_le_one hf.ne_zero).mp hf p
  omega

private theorem terms (n : ℕ) (hn : 0 < n) :
    ∃ y : ℕ, 0 < y ∧ Squarefree (a n) ∧
      (pellPair n).1 ^ 2 = 1 + a n * y ^ 2 ∧
      (pellPair n).2 ^ 2 = 1 + 2 * a n * y ^ 2 := by
  obtain ⟨y, h, hs⟩ := decomp n
  obtain ⟨l, _, _, e⟩ := bounds n
  have hl : 2 ^ 1 ≤ (pellPair n).1 := (Nat.pow_le_pow_right (by decide) hn).trans l
  have hp : 1 < (pellPair n).1 ^ 2 := by norm_num at hl; nlinarith
  rw [mul_comm] at h
  have hy : 0 < y := by
    by_contra! he
    rw [show y = 0 by omega] at h
    norm_num at h
    omega
  refine ⟨y, hy, hs, by omega, ?_⟩
  rw [mul_assoc]
  omega

private theorem growth (abc : ABC) :
    ∃ C : ℕ, ∀ n : ℕ, 0 < n → 2 ^ n ≤ C * a n ∧ a n ≤ 64 ^ n := by
  obtain ⟨C, hc⟩ := abc 7 (by decide)
  refine ⟨C * 256, ?_⟩
  intro n hn
  obtain ⟨y, hy, hs, ex, ez⟩ := terms n hn
  obtain ⟨h₁, h₂, h₃, _⟩ := bounds n
  let d := a n
  let x := (pellPair n).1
  let z := (pellPair n).2
  have hd : 0 < d := Nat.pos_of_ne_zero hs.ne_zero
  have hx : 0 < x := lt_of_lt_of_le (by positivity) h₁
  have hz : 0 < z := hx.trans_le h₂
  change x ≤ z at h₂
  change x ^ 2 = 1 + d * y ^ 2 at ex
  change z ^ 2 = 1 + 2 * d * y ^ 2 at ez
  have hxy : d * y ^ 2 ≤ z ^ 2 := by nlinarith [h₂]
  constructor
  · let v := 4 * d * y ^ 2 * x ^ 2
    have hv : 0 < v := by unfold v; positivity
    have he : 1 + v = z ^ 4 := by
      unfold v
      rw [show z ^ 4 = (z ^ 2) ^ 2 by ring, ez, ex]
      ring
    have hr : radical (1 * v * z ^ 4) ≤ 2 * d * y * x * z := by
      apply Nat.le_of_dvd (by positivity)
      apply (exists_dvd_pow_iff_radical_dvd (by positivity : 1 * v * z ^ 4 ≠ 0)).mp
      exact ⟨4, 4 * d ^ 3 * y ^ 2 * x ^ 2, by unfold v; ring⟩
    have hsq : (2 * d * y * x * z) ^ 2 ≤ 4 * d * z ^ 6 := by
      calc
        _ = 4 * d * (d * y ^ 2) * x ^ 2 * z ^ 2 := by ring
        _ ≤ 4 * d * z ^ 2 * z ^ 2 * z ^ 2 := by gcongr
        _ = _ := by ring
    have key : z ^ 4 ≤ (C * 256) * d ^ 4 := by
      apply le_of_mul_le_mul_right _ (show 0 < z ^ 24 by positivity)
      calc
        _ = (z ^ 4) ^ 7 := by ring
        _ ≤ _ := hc 1 v _ (by decide) hv (by simp) he
        _ ≤ C * (2 * d * y * x * z) ^ 8 := by gcongr
        _ = C * ((2 * d * y * x * z) ^ 2) ^ 4 := by ring
        _ ≤ C * (4 * d * z ^ 6) ^ 4 := by gcongr
        _ = _ := by ring
    have hzle : z ≤ C * 256 * d := by
      apply le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) (by positivity)
      rw [mul_pow]
      exact key.trans (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _))
    exact h₁.trans (h₂.trans hzle)
  · calc
      a n ≤ d * y ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
      _ ≤ z ^ 2 := hxy
      _ ≤ (8 ^ n) ^ 2 := Nat.pow_le_pow_left h₃ _
      _ = 64 ^ n := by rw [← pow_mul, mul_comm n, pow_mul]; rfl

theorem OMA.solution : type_of% @OMA.S_oeis_a327248_c2.main := by
  refine ⟨fun n hn => (terms n hn).choose_spec.2.1, ?_, growth⟩
  intro d hd hs
  constructor
  · rintro ⟨x, y, z, hx, hy, hz, ex, ez⟩
    obtain ⟨n, h⟩ := descent x z hx hz (by nlinarith)
    have hn : 0 < n := by
      by_contra! he
      rw [show n = 0 by omega] at h
      have hx1 : x = 1 := (congrArg Prod.fst h).symm
      rw [hx1] at ex
      have : 0 < d * y ^ 2 := by positivity
      norm_num at ex
      omega
    obtain ⟨b, hb, hf, e, _⟩ := terms n hn
    rw [h] at e
    simp only at e
    refine ⟨n, hn, uniquePart hb hy hf hs ?_⟩
    rw [mul_comm _ (a n), mul_comm _ d]
    omega
  · rintro ⟨n, hn, rfl⟩
    obtain ⟨y, hy, _, ex, ez⟩ := terms n hn
    obtain ⟨l, g, _⟩ := bounds n
    have hx : 0 < (pellPair n).1 := lt_of_lt_of_le (by positivity) l
    exact ⟨_, y, _, hx, hy, hx.trans_le g, ex, ez⟩
