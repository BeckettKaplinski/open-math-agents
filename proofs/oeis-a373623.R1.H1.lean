import OMAReductions.R_oeis_a373623_R1
import Mathlib

namespace OMA.P_oeis_a373623_R1_H1
open OMA.S_oeis_a373623

lemma terms_zero : terms 0 = [3, 2, 1] := by simp [terms]

lemma terms_succ (k : ℕ) :
    terms (k+1) = OMA.S_oeis_a373623.next (terms k) :: terms k := by simp [terms]

lemma target_spec (l s : List ℕ) (hl : l = s ++ [3, 2, 1]) (hs : ∀ x ∈ s, 1 < x) :
    1 < target l ∧ target l % 2 ≠ l.headD 0 % 2 := by
  unfold OMA.S_oeis_a373623.target
  generalize l.headD 0 = h
  subst hl
  rw [List.find?_append]
  cases hf : s.find? (fun x => x % 2 != h % 2) with
  | some t =>
    have h1 := List.find?_some hf
    have h2 := hs t (List.mem_of_find?_eq_some hf)
    simp at h1
    simp
    exact ⟨h2, h1⟩
  | none =>
    rcases Nat.mod_two_eq_zero_or_one h with e | e <;> simp [e, List.find?_cons]

lemma next_spec (l : List ℕ) (ht : 1 < target l) :
    0 < OMA.S_oeis_a373623.next l ∧ OMA.S_oeis_a373623.next l ∉ l ∧
      1 < (OMA.S_oeis_a373623.next l).gcd (target l) := by
  have hne : {v | 0 < v ∧ v ∉ l ∧ 1 < v.gcd (target l)}.Nonempty := by
    have hlt : l.sum < target l * (l.sum + 1) := by
      have h := Nat.mul_le_mul_right (l.sum + 1) (by omega : 1 ≤ target l)
      omega
    refine ⟨target l * (l.sum + 1), by omega, ?_, ?_⟩
    · intro h
      have := List.le_sum_of_mem h
      omega
    · rw [Nat.gcd_eq_right (Nat.dvd_mul_right _ _)]
      exact ht
  have := Nat.sInf_mem hne
  unfold OMA.S_oeis_a373623.next
  exact this

lemma terms_inv (k : ℕ) : ∃ s, terms k = s ++ [3, 2, 1] ∧ ∀ x ∈ s, 1 < x := by
  induction k with
  | zero => exact ⟨[], by simp [terms_zero], by simp⟩
  | succ k ih =>
    obtain ⟨s, hs, hs1⟩ := ih
    have ht := (target_spec _ s hs hs1).1
    obtain ⟨h0, hni, _⟩ := next_spec _ ht
    refine ⟨OMA.S_oeis_a373623.next (terms k) :: s, by rw [terms_succ, List.cons_append, ← hs], ?_⟩
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · have h1 : (1:ℕ) ∈ terms k := by rw [hs]; simp
      have : OMA.S_oeis_a373623.next (terms k) ≠ 1 := fun e => hni (e ▸ h1)
      omega
    · exact hs1 x hx

lemma tspec (k : ℕ) :
    1 < target (terms k) ∧ target (terms k) % 2 ≠ (terms k).headD 0 % 2 := by
  obtain ⟨s, hs, hs1⟩ := terms_inv k
  exact target_spec _ s hs hs1

lemma a_small (n : ℕ) (h : n ≤ 3) : OMA.S_oeis_a373623.a n = n := by
  simp [OMA.S_oeis_a373623.a, h]

lemma a_big (k : ℕ) :
    OMA.S_oeis_a373623.a (k+4) = OMA.S_oeis_a373623.next (terms k) := by
  have h : ¬ (k+4 ≤ 3) := by omega
  have e : k + 4 - 3 = k + 1 := by omega
  simp [OMA.S_oeis_a373623.a, h, e, terms_succ]

lemma mem_terms (k : ℕ) :
    ∀ x, x ∈ terms k ↔ ∃ n, 1 ≤ n ∧ n ≤ k + 3 ∧ OMA.S_oeis_a373623.a n = x := by
  induction k with
  | zero =>
    intro x
    rw [terms_zero]
    constructor
    · intro hx
      simp at hx
      exact ⟨x, by omega, by omega, a_small x (by omega)⟩
    · rintro ⟨n, h1, h3, rfl⟩
      rw [a_small n (by omega)]
      simp
      omega
  | succ k ih =>
    intro x
    rw [terms_succ, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨n, h1, h2, h3⟩)
      · exact ⟨k+4, by omega, by omega, a_big k⟩
      · exact ⟨n, h1, by omega, h3⟩
    · rintro ⟨n, h1, h2, h3⟩
      rcases Nat.lt_or_ge n (k+4) with h | h
      · exact Or.inr ⟨n, h1, by omega, h3⟩
      · have : n = k+4 := by omega
        subst this
        rw [a_big] at h3
        exact Or.inl h3.symm

lemma a_ne (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) :
    OMA.S_oeis_a373623.a i ≠ OMA.S_oeis_a373623.a j := by
  rcases Nat.lt_or_ge j 4 with h | h
  · rw [a_small i (by omega), a_small j (by omega)]
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 4 := ⟨j - 4, by omega⟩
    intro e
    have hni := (next_spec _ (tspec k).1).2.1
    apply hni
    rw [← a_big, ← e]
    exact (mem_terms k _).2 ⟨i, hi, by omega, rfl⟩

lemma a_inj : Set.InjOn OMA.S_oeis_a373623.a {n : ℕ | 1 ≤ n} := by
  intro i hi j hj e
  rcases lt_trichotomy i j with h | h | h
  · exact absurd e (a_ne i j hi h)
  · exact h
  · exact absurd e.symm (a_ne j i hj h)

lemma pigeon (m : ℕ) (hm : 1 ≤ m)
    (hnever : ∀ n, 1 ≤ n → OMA.S_oeis_a373623.a n ≠ m)
    (hinf : ∀ N, ∃ k, N ≤ k ∧ 1 < m.gcd (target (terms k))) : False := by
  let S : Set ℕ := {k | 1 < m.gcd (target (terms k))}
  have hS : S.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro N
    obtain ⟨k, hk, h⟩ := hinf (N+1)
    exact ⟨k, h, by omega⟩
  have hle : ∀ k ∈ S, OMA.S_oeis_a373623.a (k+4) ≤ m := by
    intro k hk
    rw [a_big]
    have hnm : m ∉ terms k := by
      intro h
      obtain ⟨n, h1, _, h3⟩ := (mem_terms k m).1 h
      exact hnever n h1 h3
    unfold OMA.S_oeis_a373623.next
    exact Nat.sInf_le ⟨hm, hnm, hk⟩
  apply hS
  refine Set.Finite.of_finite_image (f := fun k => OMA.S_oeis_a373623.a (k+4)) ?_ ?_
  · refine (Set.finite_Iic m).subset ?_
    rintro _ ⟨k, hk, rfl⟩
    exact hle k hk
  · intro i _ j _ hij
    have := a_inj (show 1 ≤ i+4 by omega) (show 1 ≤ j+4 by omega) hij
    omega

lemma odd_inf (N : ℕ) : ∃ k, N ≤ k ∧ (terms k).headD 0 % 2 = 1 := by
  by_contra hcon
  have heven : ∀ k, N ≤ k → (terms k).headD 0 % 2 = 0 := by
    intro k hk
    rcases Nat.mod_two_eq_zero_or_one ((terms k).headD 0) with h | h
    · exact h
    · exact absurd ⟨k, hk, h⟩ hcon
  have hstable : ∀ k, N ≤ k → target (terms k) = target (terms N) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      rw [← ih]
      have h1 := heven k hk
      have h2 := heven (k+1) (by omega)
      rw [terms_succ] at h2 ⊢
      simp only [List.headD_cons] at h2
      unfold OMA.S_oeis_a373623.target
      simp only [List.headD_cons]
      rw [h2, h1]
      rw [List.find?_cons_of_neg]
      simp [h2]
  have hodd : target (terms N) % 2 = 1 := by
    have h := (tspec N).2
    rw [heven N le_rfl] at h
    omega
  have ht := (tspec N).1
  have hlt : (terms N).sum < target (terms N) * (2 * (terms N).sum + 1) := by
    have h := Nat.mul_le_mul_right (2 * (terms N).sum + 1) (by omega : 1 ≤ target (terms N))
    omega
  have hw : (target (terms N) * (2 * (terms N).sum + 1)) % 2 = 1 := by
    rw [Nat.mul_mod, hodd]
    omega
  apply pigeon (target (terms N) * (2 * (terms N).sum + 1)) (by omega)
  · intro n hn e
    rcases Nat.lt_or_ge n (N+4) with h | h
    · have hmem : OMA.S_oeis_a373623.a n ∈ terms N :=
        (mem_terms N _).2 ⟨n, hn, by omega, rfl⟩
      have := List.le_sum_of_mem hmem
      omega
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
      have h2 := heven (k+1) (by omega)
      rw [terms_succ, List.headD_cons, ← a_big, e] at h2
      omega
  · intro M
    refine ⟨max M N, le_max_left _ _, ?_⟩
    rw [hstable _ (le_max_right _ _), Nat.gcd_eq_right (Nat.dvd_mul_right _ _)]
    exact ht

end OMA.P_oeis_a373623_R1_H1

open OMA.S_oeis_a373623 OMA.P_oeis_a373623_R1_H1 in
-- Target step: oeis-a373623.R1.H1 (OMA.R_oeis_a373623_R1.H1)
theorem OMA.solution : OMA.R_oeis_a373623_R1.H1 := by
  unfold OMA.R_oeis_a373623_R1.H1
  refine ⟨?_, a_inj, ?_⟩
  · intro n hn
    rcases Nat.lt_or_ge n 4 with h | h
    · rw [a_small n (by omega)]
      exact hn
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
      rw [a_big]
      exact (next_spec _ (tspec k).1).1
  · intro m hm hev
    by_contra hcon
    refine pigeon m hm (fun n hn e => hcon ⟨n, hn, e⟩) (fun N => ?_)
    obtain ⟨k, hk, hodd⟩ := odd_inf N
    refine ⟨k, hk, ?_⟩
    have h1 := (tspec k).2
    have h3 : target (terms k) % 2 = 0 := by omega
    have h4 : 2 ∣ m.gcd (target (terms k)) :=
      Nat.dvd_gcd (even_iff_two_dvd.1 hev) (Nat.dvd_of_mod_eq_zero h3)
    have h5 : 0 < m.gcd (target (terms k)) := Nat.gcd_pos_of_pos_left _ hm
    have := Nat.le_of_dvd h5 h4
    omega
