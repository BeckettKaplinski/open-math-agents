import OMAReductions.R_oeis_a061060_R1

open OMA.S_oeis_a061060

private lemma nth_prime_at {k p : ℕ} (hp : p.Prime)
    (hcnt : ((Finset.range p).filter Nat.Prime).card = k) :
    Nat.nth Nat.Prime k = p := by
  rw [← hcnt, ← Nat.count_eq_card_filter_range, Nat.nth_count hp]

private lemma findGreatest_eq_of {P : ℕ → Prop} [DecidablePred P] {n m : ℕ}
    (hmn : m ≤ n) (hPm : P m) (hmax : ∀ k : ℕ, m < k → k ≤ n → ¬ P k) :
    Nat.findGreatest P n = m := by
  refine le_antisymm ?_ (Nat.le_findGreatest hmn hPm)
  by_contra hgt
  have hlt : m < Nat.findGreatest P n := by omega
  have hle : Nat.findGreatest P n ≤ n := Nat.findGreatest_le n
  exact hmax _ hlt hle (Nat.findGreatest_spec hmn hPm)

theorem OMA.solution : OMA.R_oeis_a061060_R1.H1 := by
  have p0 : Nat.nth Nat.Prime 0 = 2 := nth_prime_at (by norm_num) (by decide)
  have p1 : Nat.nth Nat.Prime 1 = 3 := nth_prime_at (by norm_num) (by decide)
  have p2 : Nat.nth Nat.Prime 2 = 5 := nth_prime_at (by norm_num) (by decide)
  have pr1 : primorial' 1 = 2 := by unfold primorial'; simp [p0]
  have pr2 : primorial' 2 = 6 := by unfold primorial'; simp [Finset.prod_range_succ, p0, p1]
  have pr3 : primorial' 3 = 30 := by unfold primorial'; simp [Finset.prod_range_succ, p0, p1, p2]
  have c1 : central 1 = 1 := by
    unfold central; rw [pr1]
    exact findGreatest_eq_of (by omega) ⟨by omega, by omega⟩ (fun k hk1 hk2 ⟨_, hsq⟩ => by
      have : k = 2 := by omega
      subst this; omega)
  have c2 : central 2 = 2 := by
    unfold central; rw [pr2]
    exact findGreatest_eq_of (by omega) ⟨by omega, by omega⟩ (fun k hk2 hk6 ⟨_, hsq⟩ => by nlinarith)
  have c3 : central 3 = 5 := by
    unfold central; rw [pr3]
    exact findGreatest_eq_of (by omega) ⟨by omega, by omega⟩ (fun k hk5 hk30 ⟨_, hsq⟩ => by nlinarith)
  have ha1 : a 1 = 1 := by unfold a; rw [pr1, c1]
  have ha2 : a 2 = 1 := by unfold a; rw [pr2, c2]
  have ha3 : a 3 = 1 := by unfold a; rw [pr3, c3]
  exact ⟨⟨ha1, ha2, ha3⟩, fun h2 => (Filter.tendsto_add_atTop_iff_nat 4).mp h2⟩
