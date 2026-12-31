import OMAStatements.S_oeis_a194828_c2

open OMA.S_oeis_a194828_c2
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_oeis_a194828_c2.main := by
  intro B
  let M := ∏ i ∈ Finset.range (B+1), (2*i+1)
  have oddProduct (k : ℕ) : Odd (∏ i ∈ Finset.range k, (2*i+1)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ]
      exact ih.mul (odd_iff_exists_bit1.mpr ⟨k,rfl⟩)
  have mo : Odd M := oddProduct (B+1)
  have mz : M ≠ 0 := by
    have := Nat.odd_iff.mp mo
    omega
  have co : IsCoprime (-4 : ℤ) (M : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime]
    change Nat.Coprime 4 M
    simpa only [show 4 = 2*2 by decide, Nat.coprime_mul_iff_left, and_self] using
      mo.coprime_two_left
  obtain ⟨Q,hQ,hp,hm⟩ := Nat.forall_exists_prime_gt_and_zmodEq (3*B+10) mz co
  let N := Q+4
  have hMN : M ∣ N := by
    have hh := hm.add_right 4
    have hd : (M : ℤ) ∣ (N : ℤ) :=
      Int.modEq_zero_iff_dvd.mp (by simpa [N] using hh)
    exact_mod_cast hd
  have ha : Admissible N Q := ⟨hp,2,Nat.prime_two,by dsimp [N]; omega⟩
  have hnodd : N % 2 = 1 := by
    dsimp [N]
    have := hp.eq_two_or_odd
    omega
  have hbig : ∀ r, Admissible N r → B < r := by
    intro r ⟨hr,p,hp',he⟩
    by_contra! h
    have hro : r % 2 = 1 := by omega
    have hrd : r ∣ M := by
      dsimp [M]
      have hh : (r/2) ∈ Finset.range (B+1) := by
        simp only [Finset.mem_range]
        omega
      have hd := Finset.dvd_prod_of_mem (fun i : ℕ => 2*i+1) hh
      rwa [show 2*(r/2)+1 = r by omega] at hd
    have hnd : r ∣ N := dvd_trans hrd hMN
    have hd : r ∣ 2*p := by
      have := Nat.dvd_sub hnd (dvd_refl r)
      rwa [he, Nat.add_sub_cancel] at this
    rcases hr.dvd_mul.mp hd with h2 | hd
    · have := (Nat.dvd_prime Nat.prime_two).mp h2
      have := hr.two_le
      omega
    · have := (Nat.dvd_prime hp').mp hd
      have := hr.two_le
      dsimp [N] at he
      omega
  have existsLeast : ∃ r, Least N r := by
    classical
    exact ⟨Nat.find ⟨Q, ha⟩, Nat.find_spec ⟨Q, ha⟩,
      fun r hr => Nat.find_min' ⟨Q, ha⟩ hr⟩
  have exRecord : ∃ n, 5 < n ∧ n % 2 = 1 ∧ ∃ q, Least n q ∧ B < q := by
    obtain ⟨q,hq⟩ := existsLeast
    exact ⟨N, by dsimp [N]; omega, hnodd, q, hq, hbig q hq.1⟩
  classical
  obtain ⟨hn, ho, q, hq, hb⟩ := Nat.find_spec exRecord
  refine ⟨Nat.find exRecord,q,?_,hb,hn,ho,hq,?_⟩
  · obtain ⟨_, p, _, he⟩ := hq.1
    omega
  · intro m hm hlt hodd r hr
    by_contra! h
    exact Nat.find_min exRecord hlt ⟨hm,hodd,r,hr,by omega⟩
