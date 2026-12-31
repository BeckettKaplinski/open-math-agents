import OMAStatements.S_oeis_a249596_c2

open OMA.S_oeis_a249596_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a249596_c2.main := by
  intro n hn
  let q := 2 * (n - 1) + 1
  have hq : q + 1 = 2 * n := by dsimp [q]; omega
  have hqp : 0 < q := by omega
  let P : Set ℕ := {d | 0 < d ∧ q ∣ 2 ^ d - 1}
  let M : Set ℕ := {m | 0 < m ∧ m = n * rotate m}
  have forward : ∀ m ∈ M, ∃ d ∈ P, q * rotate m + 1 = 2 ^ d := by
    intro m hm
    change 0 < m ∧ m = n * rotate m at hm
    let l := Nat.log 2 m
    have hlo : 2 ^ l ≤ m := Nat.pow_log_le_self 2 (by omega)
    have hr : rotate m + 2 * 2 ^ l = 2 * m + 1 := by
      unfold rotate
      change 2 * (m - 2 ^ l) + 1 + 2 * 2 ^ l = 2 * m + 1
      omega
    have he : q * rotate m + 1 = 2 ^ (l + 1) := by
      have hh := congrArg (fun x : ℕ => x * rotate m) hq
      simp only [add_mul, one_mul, mul_assoc] at hh
      rw [← hm.2] at hh
      rw [pow_succ]
      omega
    refine ⟨l + 1, ⟨by omega, ⟨rotate m, ?_⟩⟩, he⟩
    omega
  have backward : ∀ d ∈ P, n * ((2 ^ d - 1) / q) ∈ M := by
    intro d hd
    change 0 < d ∧ q ∣ 2 ^ d - 1 at hd
    let r := (2 ^ d - 1) / q
    let m := n * r
    let b := 2 ^ (d - 1)
    have hb : 0 < b := by dsimp [b]; positivity
    have hp : 2 ^ d = 2 * b := by
      have he : d - 1 + 1 = d := by omega
      rw [← he, pow_succ, mul_comm]
    have hqr : q * r = 2 ^ d - 1 := Nat.mul_div_cancel' hd.2
    have hqr' : q * r + 1 = 2 * b := by omega
    have hr : 0 < r := by
      by_contra! hh
      have hz : r = 0 := Nat.eq_zero_of_le_zero hh
      rw [hz, mul_zero] at hqr'
      omega
    have hmr : 2 * m = 2 * b - 1 + r := by
      have hh := congrArg (fun x : ℕ => x * r) hq
      simp only [add_mul, one_mul, mul_assoc] at hh
      change q * r + r = 2 * m at hh
      omega
    have hrl : r ≤ q * r := by
      simpa using (Nat.mul_le_mul_right r (show 1 ≤ q by omega))
    have hmlo : b ≤ m := by omega
    have hmhi : m < 2 * b := by omega
    have hlog : Nat.log 2 m = d - 1 := by
      apply Nat.log_eq_of_pow_le_of_lt_pow <;> first | decide | exact hmlo | simpa [pow_succ, mul_comm] using hmhi
    have hrot : rotate m = r := by
      unfold rotate
      rw [hlog]
      change 2 * (m - b) + 1 = r
      omega
    change 0 < m ∧ m = n * rotate m
    exact ⟨by omega, by rw [hrot]⟩
  change sInf M = n * ((2 ^ sInf P - 1) / q)
  by_cases hP : P.Nonempty
  · have hp : sInf P ∈ P := Nat.sInf_mem hP
    have hm := backward (sInf P) hp
    have hM : M.Nonempty := ⟨_, hm⟩
    apply le_antisymm (Nat.sInf_le hm)
    obtain ⟨d, hd, he⟩ := forward (sInf M) (Nat.sInf_mem hM)
    have hle : sInf P ≤ d := Nat.sInf_le hd
    have hpow : 2 ^ sInf P ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hle
    have hquot : (2 ^ d - 1) / q = rotate (sInf M) := by
      have hh : 2 ^ d - 1 = q * rotate (sInf M) := by omega
      rw [hh, Nat.mul_comm, Nat.mul_div_cancel _ hqp]
    have hh := Nat.div_le_div_right (Nat.sub_le_sub_right hpow 1) (c := q)
    rw [hquot] at hh
    have hmem := Nat.sInf_mem hM
    change 0 < sInf M ∧ sInf M = n * rotate (sInf M) at hmem
    rw [hmem.2]
    exact Nat.mul_le_mul_left n hh
  · have hPe : P = ∅ := Set.not_nonempty_iff_eq_empty.mp hP
    have hMe : M = ∅ := by
      apply Set.not_nonempty_iff_eq_empty.mp
      rintro ⟨m, hm⟩
      obtain ⟨d, hd, _⟩ := forward m hm
      exact hP ⟨d, hd⟩
    simp [hPe, hMe]
