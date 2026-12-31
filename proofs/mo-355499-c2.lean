import OMAStatements.S_mo_355499_c2

open Finset OMA.S_mo_355499_c2

namespace SliceEstimate

variable {L : ℕ → ℕ → ℂ} {p C Y : ℝ}

private lemma mem {k : ℕ} : k ∈ cut Y ↔ 0 < k ∧ (k : ℝ) < Y := by
  simp [cut, Nat.lt_ceil, and_comm]

private lemma axis (rs : RankinSelberg L p C) (hc : 0 < C) (hy : 0 < Y) :
    (∑ k ∈ cut Y, ‖L 1 k‖ ^ 2) ≤ C * Y ^ p := by
  by_cases h : 1 < Y
  · have ho : 1 ∈ cut Y := mem.mpr ⟨by decide, by simpa⟩
    have e := single_le_sum (f := fun n : ℕ =>
      ∑ m ∈ cut (Y / (n : ℝ) ^ 2), ‖L n m‖ ^ 2)
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) ho
    simpa using e.trans (rs Y hy)
  · have he : cut Y = ∅ := by
      apply eq_empty_of_forall_notMem
      intro k hk
      obtain ⟨hk, hlt⟩ := mem.mp hk
      exact h (lt_of_le_of_lt (by exact_mod_cast hk : (1 : ℝ) ≤ k) hlt)
    rw [he, sum_empty]
    positivity

private lemma multiples (rs : RankinSelberg L p C) (hc : 0 < C) (hy : 0 < Y)
    {d : ℕ} (hd : 0 < d) :
    (∑ k ∈ cut Y, if d ∣ k then ‖L 1 (k / d)‖ ^ 2 else 0) ≤
      C * Y ^ p * (1 / (d : ℝ) ^ p) := by
  let S := (cut Y).filter (d ∣ ·)
  have inj : Set.InjOn (fun k => k / d) (↑S : Set ℕ) := by
    intro a ha b hb hab
    have da := (mem_filter.mp ha).2
    have db := (mem_filter.mp hb).2
    exact (Nat.div_mul_cancel da).symm.trans
      ((congrArg (· * d) hab).trans (Nat.div_mul_cancel db))
  have sub : S.image (fun k => k / d) ⊆ cut (Y / d) := by
    intro j hj
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
    obtain ⟨hk, dk⟩ := mem_filter.mp hk
    obtain ⟨hk, lt⟩ := mem.mp hk
    refine mem.mpr ⟨Nat.div_pos (Nat.le_of_dvd hk dk) hd, ?_⟩
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < d), ← Nat.cast_mul, Nat.div_mul_cancel dk]
    exact lt
  rw [← sum_filter]
  calc
    _ = ∑ j ∈ S.image (fun k => k / d), ‖L 1 j‖ ^ 2 := (sum_image inj).symm
    _ ≤ ∑ j ∈ cut (Y / d), ‖L 1 j‖ ^ 2 :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)
    _ ≤ C * (Y / d) ^ p := axis rs hc (by positivity)
    _ = _ := by rw [Real.div_rpow hy.le (by positivity)]; ring

private lemma point (rs : RankinSelberg L p C) (hc : 0 < C)
    (sym : ∀ n m : ℕ, 0 < n → 0 < m → ‖L n m‖ = ‖L m n‖)
    {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (dn : d ∣ n) :
    ‖L (n / d) 1‖ ^ 2 ≤ (1 / (d : ℝ) ^ p) * (C * (2 : ℝ) ^ p * (n : ℝ) ^ p) := by
  have hq := Nat.div_pos (Nat.le_of_dvd hn dn) hd
  have hqr : (0 : ℝ) < ↑(n / d) := by exact_mod_cast hq
  have hmem : n / d ∈ cut (2 * (↑(n / d) : ℝ)) := mem.mpr ⟨hq, by linarith⟩
  rw [sym _ _ hq (by decide)]
  refine (single_le_sum (f := fun k => ‖L 1 k‖ ^ 2)
    (fun _ _ => sq_nonneg _) hmem).trans ((axis rs hc (by positivity)).trans_eq ?_)
  have eq : (↑(n / d) : ℝ) = n / (d : ℝ) := by
    rw [eq_div_iff (by positivity : (d : ℝ) ≠ 0), ← Nat.cast_mul, Nat.div_mul_cancel dn]
  rw [Real.mul_rpow (by norm_num) hqr.le, eq, Real.div_rpow (by positivity) (by positivity)]
  ring

private lemma rowTerm (rs : RankinSelberg L p C) (hc : 0 < C)
    (sym : ∀ n m : ℕ, 0 < n → 0 < m → ‖L n m‖ = ‖L m n‖)
    (hecke : Hecke L) {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    {Z : ℝ} (hz : 0 < Z)
    (major : ∀ s : Finset ℕ, (∑ d ∈ s, 1 / (d : ℝ) ^ p) ≤ Z) :
    ‖L n k‖ ^ 2 ≤ Z * (C * (2 : ℝ) ^ p * (n : ℝ) ^ p) *
      ∑ d ∈ n.divisors, if d ∣ k then ‖L 1 (k / d)‖ ^ 2 else 0 := by
  let A := C * (2 : ℝ) ^ p * (n : ℝ) ^ p
  have ha : 0 ≤ A := by unfold A; positivity
  let S := (n.gcd k).divisors
  let t := fun d : ℕ => (ArithmeticFunction.moebius d : ℂ) * L (n / d) 1 * L 1 (k / d)
  have sub : S ⊆ n.divisors.filter (· ∣ k) := by
    intro d hd
    obtain ⟨dn, dk⟩ := Nat.dvd_gcd_iff.mp (Nat.dvd_of_mem_divisors hd)
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dn, hn.ne'⟩, dk⟩
  rw [hecke n k hn hk, ← sum_filter]
  calc
    ‖∑ d ∈ S, t d‖ ^ 2 ≤ (∑ d ∈ S, ‖t d‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
    _ ≤ (∑ d ∈ S, 1 / (d : ℝ) ^ p) * ∑ d ∈ S, A * ‖L 1 (k / d)‖ ^ 2 := by
      apply sum_sq_le_sum_mul_sum_of_sq_le_mul
      · intros; positivity
      · intros; positivity
      intro d hd
      have dn := (Nat.dvd_gcd_iff.mp (Nat.dvd_of_mem_divisors hd)).1
      have mu : ‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast, ← Int.cast_abs]
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
      dsimp only [t]
      rw [norm_mul, norm_mul, mul_pow, mul_pow, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have hmu := pow_le_pow_left₀ (norm_nonneg _) mu 2
      rw [one_pow] at hmu
      exact (mul_le_of_le_one_left (sq_nonneg _) hmu).trans
        (point rs hc sym hn (Nat.pos_of_mem_divisors hd) dn)
    _ ≤ Z * (A * ∑ d ∈ n.divisors.filter (· ∣ k), ‖L 1 (k / d)‖ ^ 2) := by
      rw [← mul_sum]
      exact mul_le_mul (major S) (mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)) ha)
        (by positivity) hz.le
    _ = _ := (mul_assoc _ _ _).symm

private lemma row (rs : RankinSelberg L p C) (hc : 0 < C)
    (sym : ∀ n m : ℕ, 0 < n → 0 < m → ‖L n m‖ = ‖L m n‖)
    (hecke : Hecke L) {n : ℕ} (hn : 0 < n) (hy : 0 < Y)
    {Z : ℝ} (hz : 0 < Z)
    (major : ∀ s : Finset ℕ, (∑ d ∈ s, 1 / (d : ℝ) ^ p) ≤ Z) :
    (∑ k ∈ cut Y, ‖L n k‖ ^ 2) ≤
      (Z ^ 2 * C ^ 2 * (2 : ℝ) ^ p) * (n : ℝ) ^ p * Y ^ p := by
  refine (sum_le_sum fun k hk => rowTerm rs hc sym hecke hn (mem.mp hk).1 hz major).trans ?_
  rw [← mul_sum, sum_comm]
  have aux : (∑ d ∈ n.divisors, ∑ k ∈ cut Y,
      if d ∣ k then ‖L 1 (k / d)‖ ^ 2 else 0) ≤ C * Y ^ p * Z := by
    refine (sum_le_sum fun d hd => multiples rs hc hy (Nat.pos_of_mem_divisors hd)).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (major _) (by positivity)
  exact (mul_le_mul_of_nonneg_left aux (by positivity)).trans_eq (by ring)

end SliceEstimate

theorem OMA.solution : type_of% @OMA.S_mo_355499_c2.main := by
  intro ε C he hc
  let p := 1 + ε
  let Z := 1 + ∑' d : ℕ, 1 / (d : ℝ) ^ p
  have hz : 0 < Z := by
    unfold Z
    exact add_pos_of_pos_of_nonneg one_pos (tsum_nonneg fun _ => by positivity)
  have major : ∀ s : Finset ℕ, (∑ d ∈ s, 1 / (d : ℝ) ^ p) ≤ Z := by
    intro s
    have hs := Real.summable_one_div_nat_rpow.mpr (show 1 < p from lt_add_of_pos_right _ he)
    exact (hs.sum_le_tsum s (fun _ _ => by positivity)).trans
      (le_add_of_nonneg_left zero_le_one)
  refine ⟨Z ^ 2 * C ^ 2 * (2 : ℝ) ^ p, by positivity, ?_⟩
  intro L _ hecke sym rs x hx m n hm hn
  constructor
  · refine le_trans (le_of_eq ?_) (SliceEstimate.row rs hc sym hecke hm
      (Real.sqrt_pos.2 hx) hz major)
    exact sum_congr rfl fun k hk => by rw [sym k m (SliceEstimate.mem.mp hk).1 hm]
  · exact SliceEstimate.row rs hc sym hecke hn hx hz major
