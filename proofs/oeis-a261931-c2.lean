import OMAStatements.S_oeis_a261931_c2
import Mathlib

namespace OMA_Helpers
open OMA.S_oeis_a261931_c2

def f (n : ℕ) : ℕ :=
  if n = 0 then 1 else if n = 1 then 2 else if n = 3 then 8 else if n = 5 then 20
  else if n % 2 = 0 then 3 * n - 2 else if n % 6 = 5 then 2 * (n - 4) else n - 2

lemma f_spec (n : ℕ) :
    (n = 0 ∧ f n = 1) ∨ (n = 1 ∧ f n = 2) ∨ (n = 3 ∧ f n = 8) ∨ (n = 5 ∧ f n = 20) ∨
    (n % 2 = 0 ∧ 2 ≤ n ∧ f n + 2 = 3 * n) ∨ (n % 6 = 5 ∧ 11 ≤ n ∧ f n + 8 = 2 * n) ∨
    (7 ≤ n ∧ (n % 6 = 1 ∨ n % 6 = 3) ∧ f n + 2 = n) := by
  unfold f
  split_ifs with h0 h1 h3 h5 h2 h6
  · exact Or.inl ⟨h0, rfl⟩
  · exact Or.inr (Or.inl ⟨h1, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h3, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h5, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, by omega, by omega⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h6, by omega, by omega⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)))))

lemma f_inj : Function.Injective f := by
  intro i j h
  have hi := f_spec i
  have hj := f_spec j
  rcases hi with hi | hi | hi | hi | hi | hi | hi <;>
  rcases hj with hj | hj | hj | hj | hj | hj | hj <;> omega

lemma f_adm (n : ℕ) (hn : 1 ≤ n) : admissible f n (f (2 * n + 1)) := by
  have h := f_spec (2 * n + 1)
  refine ⟨by omega, by omega, ?_⟩
  intro i hi he
  have := f_inj he
  omega

lemma f_short_mem (n : ℕ) (hn : 3 ≤ n) : f (2 * n + 1) ∈ shortCandidates f n := by
  refine ⟨f_adm n (by omega), ?_⟩
  have h := f_spec (2 * n + 1)
  have h1 : f (2 * n) + 2 = 3 * (2 * n) := by
    have := f_spec (2 * n)
    omega
  have h2 := f_spec (2 * n - 1)
  rcases h with h | h | h | h | h | h | h <;> omega

lemma f_lower (n : ℕ) (hn : 1 ≤ n) : f (2 * n + 1) ∈ lowerBounds (candidates f n) := by
  intro x hx
  have h := f_spec (2 * n + 1)
  have h1 : f (2 * n) + 2 = 3 * (2 * n) := by
    have := f_spec (2 * n)
    omega
  have h2 := f_spec (2 * n - 1)
  have h7 : f 0 = 1 := rfl
  rcases hx with ⟨⟨h3, h4, h5⟩, hx⟩ | ⟨⟨h3, h4, h5⟩, hx⟩
  · have h6 := h5 0 (by omega)
    rcases hx with hx | hx
    · have hx' : x = 2 * n - 1 := by omega
      clear hx h2
      omega
    · rcases h2 with h2 | h2 | h2 | h2 | h2 | h2 | h2 <;> omega
  · clear h2
    omega

lemma f_least (n : ℕ) (hn : 1 ≤ n) : IsLeast (candidates f n) (f (2 * n + 1)) := by
  refine ⟨?_, f_lower n hn⟩
  by_cases h3 : 3 ≤ n
  · exact Or.inl (f_short_mem n h3)
  · refine Or.inr ⟨f_adm n hn, ?_⟩
    have h : n = 1 ∨ n = 2 := by omega
    rcases h with rfl | rfl <;> rfl

lemma f_is : IsA261931 f := by
  refine ⟨rfl, rfl, fun n hn => ⟨?_, f_least n hn⟩⟩
  have h1 := f_spec (2 * n)
  omega

lemma cand_congr (a b : ℕ → ℕ) (n : ℕ) (h : ∀ i ≤ 2 * n, a i = b i) :
    candidates a n = candidates b n := by
  have hadm : ∀ x, admissible a n x ↔ admissible b n x := by
    intro x
    unfold admissible
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, fun i hi => h i hi ▸ h3 i hi⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, fun i hi => (h i hi).symm ▸ h3 i hi⟩
  unfold candidates shortCandidates
  simp only [hadm, h (2 * n) le_rfl, h (2 * n - 1) (by omega)]

lemma uniq (a b : ℕ → ℕ) (ha : IsA261931 a) (hb : IsA261931 b) : a = b := by
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨a0, a1, a2⟩ := ha
    obtain ⟨b0, b1, b2⟩ := hb
    rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n
      · rw [a0, b0]
      · rw [a1, b1]
    · rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · rw [(a2 k (by omega)).1, (b2 k (by omega)).1]
      · have h1 := (a2 k (by omega)).2
        have h2 := (b2 k (by omega)).2
        rw [cand_congr a b k (fun i hi => ih i (by omega))] at h1
        exact h1.unique h2

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_oeis_a261931_c2.main := by
  refine ⟨f, f_is, fun b hb => uniq b f hb f_is, ?_, f_inj, ?_, ?_, ?_⟩
  · intro t ht
    have h1 := f_spec (6 * t + 1)
    have h2 := f_spec (6 * t + 3)
    have h3 := f_spec (6 * t + 5)
    refine ⟨?_, ?_, ?_⟩
    · clear h2 h3
      omega
    · clear h1 h3
      omega
    · clear h1 h2
      omega
  · intro m
    constructor
    · rintro ⟨i, rfl⟩
      have h := f_spec i
      refine ⟨by omega, by omega, ?_⟩
      rintro ⟨s, hs, he⟩
      omega
    · rintro ⟨h0, h3, hs⟩
      have hs' : m % 12 = 8 → m < 32 := by
        intro h
        by_contra hc
        exact hs ⟨m / 12, by omega, by omega⟩
      by_cases c1 : m = 1
      · exact ⟨0, c1.symm⟩
      by_cases c2 : m = 2
      · exact ⟨1, c2.symm⟩
      by_cases c3 : m = 8
      · exact ⟨3, c3.symm⟩
      by_cases c4 : m = 20
      · exact ⟨5, c4.symm⟩
      by_cases c5 : m % 6 = 4
      · obtain ⟨t, rfl⟩ : ∃ t, m = 6 * t + 4 := ⟨m / 6, by omega⟩
        have h := f_spec (2 * t + 2)
        exact ⟨2 * t + 2, by omega⟩
      by_cases c6 : m % 2 = 1
      · have h := f_spec (m + 2)
        exact ⟨m + 2, by omega⟩
      · have c7 : m % 12 = 2 := by
          have hr : m % 12 = 0 ∨ m % 12 = 1 ∨ m % 12 = 2 ∨ m % 12 = 3 ∨ m % 12 = 4 ∨
              m % 12 = 5 ∨ m % 12 = 6 ∨ m % 12 = 7 ∨ m % 12 = 8 ∨ m % 12 = 9 ∨
              m % 12 = 10 ∨ m % 12 = 11 := by omega
          rcases hr with h | h | h | h | h | h | h | h | h | h | h | h <;> omega
        obtain ⟨t, rfl⟩ : ∃ t, m = 12 * t + 2 := ⟨m / 12, by omega⟩
        have h := f_spec (6 * t + 5)
        exact ⟨6 * t + 5, by omega⟩
  · intro n hn
    exact ⟨f_short_mem n hn, fun x hx => f_lower n (by omega) (Or.inl hx)⟩
  · intro m h5 h2 h3
    have h := f_spec (m + 2)
    have h' := f_spec (m + 1)
    constructor
    · clear h'
      omega
    · clear h
      omega
