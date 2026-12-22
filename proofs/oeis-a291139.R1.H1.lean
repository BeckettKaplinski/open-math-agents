import OMAReductions.R_oeis_a291139_R1

open OMA.S_oeis_a291139

private lemma sqrt_eq_of {n s : ℕ} (hlo : s * s ≤ n) (hhi : n < (s + 1) * (s + 1)) :
    Nat.sqrt n = s :=
  le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr hhi)) (Nat.le_sqrt.mpr hlo)

private lemma inSeq_iff_small {p : ℕ} (hp : p ≤ 31) :
    InSeq p ↔ p ∈ ({2, 5, 11, 31} : Finset ℕ) := by
  constructor
  · rintro ⟨hpr, k, rfl⟩
    have hkle10 : k ≤ 10 := by
      by_contra hgt
      have hk11 : 11 ≤ k := by omega
      have hcube : 32 ^ 2 ≤ k ^ 3 := le_trans (by norm_num : 32 ^ 2 ≤ 11 ^ 3) (Nat.pow_le_pow_left hk11 3)
      have hge32 : 32 ≤ Nat.sqrt (k ^ 3) := Nat.le_sqrt.mpr hcube
      omega
    have hkc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
    rcases hkc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [sqrt_eq_of (s := 0) (by norm_num) (by norm_num)] at hpr; norm_num at hpr
    · rw [sqrt_eq_of (s := 1) (by norm_num) (by norm_num)] at hpr; norm_num at hpr
    · rw [sqrt_eq_of (s := 2) (by norm_num) (by norm_num)]; decide
    · rw [sqrt_eq_of (s := 5) (by norm_num) (by norm_num)]; decide
    · rw [sqrt_eq_of (s := 8) (by norm_num) (by norm_num)] at hpr; norm_num at hpr
    · rw [sqrt_eq_of (s := 11) (by norm_num) (by norm_num)]; decide
    · rw [sqrt_eq_of (s := 14) (by norm_num) (by norm_num)] at hpr; norm_num at hpr
    · rw [sqrt_eq_of (s := 18) (by norm_num) (by norm_num)] at hpr; norm_num at hpr
    · rw [sqrt_eq_of (s := 22) (by norm_num) (by norm_num)] at hpr; norm_num at hpr
    · rw [sqrt_eq_of (s := 27) (by norm_num) (by norm_num)] at hpr; norm_num at hpr
    · rw [sqrt_eq_of (s := 31) (by norm_num) (by norm_num)]; decide
  · intro hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, 2, (sqrt_eq_of (by norm_num) (by norm_num)).symm⟩
    · exact ⟨by norm_num, 3, (sqrt_eq_of (by norm_num) (by norm_num)).symm⟩
    · exact ⟨by norm_num, 5, (sqrt_eq_of (by norm_num) (by norm_num)).symm⟩
    · exact ⟨by norm_num, 10, (sqrt_eq_of (by norm_num) (by norm_num)).symm⟩

private lemma nth_inSeq {p c : ℕ} (hp31 : p ≤ 31) (hP : InSeq p)
    (hc : ((Finset.range p).filter (fun x => x ∈ ({2, 5, 11, 31} : Finset ℕ))).card = c) :
    Nat.nth InSeq c = p := by
  classical
  have hcnt : Nat.count InSeq p = c := by
    rw [Nat.count_eq_card_filter_range]
    have hfilt : (Finset.range p).filter InSeq =
        (Finset.range p).filter (fun x => x ∈ ({2, 5, 11, 31} : Finset ℕ)) := by
      refine Finset.filter_congr (fun x hx => ?_)
      have hlt : x < p := Finset.mem_range.mp hx
      exact inSeq_iff_small (by omega)
    rw [hfilt, hc]
  rw [← hcnt, Nat.nth_count hP]

theorem OMA.solution : OMA.R_oeis_a291139_R1.H1 := by
  have ha1 : a 1 = 2 := nth_inSeq (by omega) ⟨by norm_num, 2, (sqrt_eq_of (by norm_num) (by norm_num)).symm⟩ (by decide)
  have ha2 : a 2 = 5 := nth_inSeq (by omega) ⟨by norm_num, 3, (sqrt_eq_of (by norm_num) (by norm_num)).symm⟩ (by decide)
  have ha3 : a 3 = 11 := nth_inSeq (by omega) ⟨by norm_num, 5, (sqrt_eq_of (by norm_num) (by norm_num)).symm⟩ (by decide)
  have ha4 : a 4 = 31 := nth_inSeq (by omega) ⟨by norm_num, 10, (sqrt_eq_of (by norm_num) (by norm_num)).symm⟩ (by decide)
  refine ⟨⟨ha1, ha2, ha3, ha4⟩, fun heq => ?_⟩
  rw [Asymptotics.isEquivalent_iff_exists_eq_mul] at heq ⊢
  obtain ⟨φ, hφ_tend, hφ_ev⟩ := heq
  refine ⟨fun n => φ (n - 5), ?_, ?_⟩
  · have hcomp : (fun n : ℕ => φ ((n + 5) - 5)) = φ := by funext n; simp
    rw [← Filter.tendsto_add_atTop_iff_nat 5, hcomp]
    exact hφ_tend
  · rw [Filter.EventuallyEq, Filter.eventually_atTop] at hφ_ev ⊢
    obtain ⟨N, hN⟩ := hφ_ev
    refine ⟨N + 5, fun n hn => ?_⟩
    have h := hN (n - 5) (by omega)
    have hsub : n - 5 + 5 = n := by omega
    have hsubR : ((n - 5 : ℕ) : ℝ) + 5 = (n : ℝ) := by exact_mod_cast hsub
    simpa [hsub, hsubR] using h
