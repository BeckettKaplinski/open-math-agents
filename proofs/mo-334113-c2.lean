import OMAStatements.S_mo_334113_c2

open OMA.S_mo_334113_c2

namespace OMA.P_mo_334113_c2

def weight (c : ℕ) (p : ℕ × ℕ) : ℕ :=
  if (p.1 + p.2) % 3 = c then 0 else 1

lemma aligned_data {p q r : ℕ × ℕ} (h : aligned p q r) (c : ℕ) (hc : c < 3) :
    q ≠ p ∧ weight c p + weight c q + weight c r = 2 := by
  rcases h with ⟨x, y, h | h | h | h⟩ <;>
    rcases h with ⟨rfl, rfl, rfl⟩ <;> constructor
  all_goals first
  | simp only [ne_eq, Prod.mk.injEq]; omega
  | simp only [weight, Prod.fst, Prod.snd]; split <;> split <;> split <;> omega

lemma step {s t : Finset (ℕ × ℕ)} (h : jump 2 s t) (c : ℕ) (hc : c < 3) :
    (∑ p ∈ t, weight c p) % 2 = (∑ p ∈ s, weight c p) % 2 := by
  rcases h with ⟨p, q, r, ha, hp, hq, _, hr, rfl⟩
  obtain ⟨hne, hweight⟩ := aligned_data ha c hc
  have hq' : q ∈ s.erase p := Finset.mem_erase.mpr ⟨hne, hq⟩
  have hr' : r ∉ (s.erase p).erase q := fun hm =>
    hr (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
  have h1 := Finset.sum_erase_add s (weight c) hp
  have h2 := Finset.sum_erase_add (s.erase p) (weight c) hq'
  rw [Finset.sum_insert hr']
  omega

lemma path {s t : Finset (ℕ × ℕ)} (h : Relation.ReflTransGen (jump 2) s t)
    (c : ℕ) (hc : c < 3) :
    (∑ p ∈ t, weight c p) % 2 = (∑ p ∈ s, weight c p) % 2 := by
  induction h with
  | refl => rfl
  | tail _ hj ih => exact (step hj c hc).trans ih

lemma start_zero : (∑ p ∈ start 2, weight 0 p) % 2 = 0 := by decide +kernel
lemma start_one : (∑ p ∈ start 2, weight 1 p) % 2 = 0 := by decide +kernel

end OMA.P_mo_334113_c2

open OMA.P_mo_334113_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334113_c2.main) := by
  intro h
  obtain ⟨p, hp⟩ := h 2 (by decide)
  have h0 := (path hp 0 (by decide)).trans start_zero
  have h1 := (path hp 1 (by decide)).trans start_one
  simp only [Finset.sum_singleton, weight] at h0 h1
  split at h0 <;> split at h1 <;> omega
