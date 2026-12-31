import OMAStatements.S_oeis_a245690

open OMA.S_oeis_a245690

open OMA.S_oeis_a245690 renaming lpnd → lq, sdiv → sd
open _root_ renaming primorial → pm, primorial_pos → pmPos

open Finset
namespace PrimeGap

lemma lpnd_spec (n : ℕ) (hn : 0 < n) :
    (lq n).Prime ∧ ¬ lq n ∣ n ∧ ∀ q, q.Prime → q < lq n → q ∣ n := by
  have hne : {p : ℕ | p.Prime ∧ ¬ p ∣ n}.Nonempty := by
    obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes (n + 1)
    exact ⟨p, hp2, Nat.not_dvd_of_pos_of_lt hn (by omega)⟩
  have hmem := Nat.sInf_mem hne
  refine ⟨hmem.1, hmem.2, ?_⟩
  intro q hq hlt
  by_contra hnd
  have h : lq n ≤ q := Nat.sInf_le ⟨hq, hnd⟩
  omega

lemma sdiv_spec (n m : ℕ) (h1 : lq n < m) (h2 : m ∣ n) :
    lq n < sd n ∧ sd n ∣ n ∧ sd n ≤ m := by
  have hmem : sd n ∈ {d : ℕ | lq n < d ∧ d ∣ n} := Nat.sInf_mem ⟨m, h1, h2⟩
  exact ⟨hmem.1, hmem.2, Nat.sInf_le ⟨h1, h2⟩⟩

lemma prim_dvd {n p m : ℕ} (hm : m < p)
    (hmin : ∀ q, q.Prime → q < p → q ∣ n) : pm m ∣ n := by
  unfold pm
  apply prod_primes_dvd
  · intro q hq
    exact Nat.prime_iff.1 (mem_filter.1 hq).2
  · intro q hq
    obtain ⟨h,hq⟩ := mem_filter.1 hq
    exact hmin q hq (lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp h)) hm)

/-- A small prime always admits a divisor within the next five integers. -/
lemma small : ∀ p : Fin 239, p.val.Prime → 7 ≤ p.val →
    ∃ j : Fin 5, p.val + (j.val + 1) ∣ pm (p.val - 1) := by
  decide +kernel

lemma lower (n : ℕ) (hn : 3 ≤ n) (ha : a n = 6) : 7 * pm 238 ≤ n := by
  have hn0 : 0 < n := by omega
  obtain ⟨hpr, hnd, hmin⟩ := lpnd_spec n hn0
  generalize hp : lq n = p at hpr hnd hmin
  unfold a at ha
  rw [hp] at ha
  have h7 : 7 ≤ p := by have := Nat.mod_lt (sd n) hpr.pos; omega
  rcases Nat.lt_or_ge p 239 with h239 | h239
  · obtain ⟨j,hj⟩ := small ⟨p,h239⟩ hpr h7
    have hd : p + (j.val + 1) ∣ n :=
      dvd_trans hj (prim_dvd (m := p-1) (by omega) hmin)
    obtain ⟨s1,_,s3⟩ := sdiv_spec n _ (by omega) hd
    obtain ⟨t,e⟩ := Nat.exists_eq_add_of_lt (show p < sd n by omega)
    rw [e, Nat.add_assoc, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at ha
    omega
  have hQ : pm 238 ∣ n := prim_dvd (by omega) hmin
  rcases Nat.eq_or_lt_of_le h239 with h | h
  · subst h
    have h246 : 246 ∣ n := dvd_trans (show 246 ∣ pm 238 by decide +kernel) hQ
    obtain ⟨s1, s2, s3⟩ := sdiv_spec n (2 * 3 * 41) (by rw [hp]; norm_num) h246
    rw [hp] at s1
    have hs : sd n = 245 := by omega
    rw [hs] at s2
    have h49 : 49 ∣ n := dvd_trans (by norm_num) s2
    exact (show 7 * pm 238 ≤ Nat.lcm (pm 238) 49 by decide +kernel).trans
      (Nat.le_of_dvd hn0 (Nat.lcm_dvd hQ h49))
  · exact (show 7 * pm 238 ≤ Nat.lcm (pm 238) 239 by decide +kernel).trans
      (Nat.le_of_dvd hn0 (Nat.lcm_dvd hQ (hmin 239 (by norm_num) h)))

lemma dvd_prim {q m : ℕ} (hq : q.Prime) (h : q ≤ m) : q ∣ pm m := by
  unfold pm
  exact dvd_prod_of_mem (λ p ↦ p)
    (mem_filter.2 ⟨mem_range.mpr (by omega), hq⟩)

lemma af : a (7 * pm 238) = 6 := by
  have hpos : 0 < 7 * pm 238 := by decide +kernel
  obtain ⟨hpr, hnd, hmin⟩ := lpnd_spec (7 * pm 238) hpos
  have hle : lq (7 * pm 238) ≤ 239 := by
    unfold lq
    apply Nat.sInf_le
    refine ⟨by norm_num, ?_⟩
    decide +kernel
  have hge : 239 ≤ lq (7 * pm 238) := by
    by_contra hlt
    apply hnd
    exact Dvd.dvd.mul_left (dvd_prim hpr (by omega)) 7
  have hp : lq (7 * pm 238) = 239 := by omega
  have h245 : 245 ∣ 7 * pm 238 := by
    decide +kernel
  obtain ⟨s1, s2, s3⟩ := sdiv_spec (7 * pm 238) 245 (by rw [hp]; norm_num) h245
  rw [hp] at s1
  have hs : sd (7 * pm 238) = 245 := by
    generalize sd (7 * pm 238) = d at s1 s2 s3
    interval_cases d <;> first | rfl | exact absurd s2 (by decide +kernel)
  unfold a
  rw [hs, hp]
end PrimeGap

open PrimeGap in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a245690.main) := by
  intro h
  have hleast : IsLeast {n | 3 ≤ n ∧ a n = 6} (7 * pm 238) :=
    ⟨⟨by decide +kernel, af⟩, λ n hn ↦ lower n hn.1 hn.2⟩
  obtain ⟨⟨m, hm⟩, _⟩ := h 6 (by norm_num) _ hleast
  rcases Nat.lt_or_ge m 239 with hlt | hge
  · have h1 : pm m ≤ pm 238 := primorial_mono (by omega)
    have h2 := pmPos 238
    omega
  · have h1 : 239 ∣ pm m := dvd_prim (by norm_num) hge
    rw [← hm] at h1
    exact absurd h1 (by decide +kernel)
