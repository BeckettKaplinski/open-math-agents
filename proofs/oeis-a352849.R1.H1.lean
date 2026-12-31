import OMAReductions.R_oeis_a352849_R1

-- Step oeis-a352849.R1.H1
-- Credit: @PBSZ
-- Source: https://oeis.org/A352849
-- The parallel R2.H1 proof also establishes a quantitative prime-power
-- bound. Here we use only eventual escape from every finite interval.

namespace GreedyWindows
open OMA.S_oeis_a352849 Filter

noncomputable def f (k : ℕ) := OMA.S_oeis_a352849.next (terms k)

lemma len (k : ℕ) : (terms k).length = k + 3 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

lemma bound {x : ℕ} {l : List ℕ} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · exact le_trans (ih h) (Nat.le_add_left _ _)

lemma pick (k : ℕ) (pos : ∀ x ∈ terms k, 0 < x) :
    0 < f k ∧ f k ∉ terms k ∧
    (f k).Coprime ((terms k).getD 0 0) ∧ (f k).Coprime ((terms k).getD 1 0) := by
  obtain ⟨p, h, hp⟩ := Nat.exists_infinite_primes ((terms k).sum + 1)
  have fresh : p ∉ terms k := fun e => by have := bound e; omega
  have cop (i : ℕ) (hi : i < 2) : p.Coprime ((terms k).getD i 0) := by
    have e : (terms k).getD i 0 ∈ terms k := by
      rw [List.getD_eq_getElem _ _ (show i < (terms k).length by rw [len]; omega)]
      exact List.getElem_mem ..
    exact Nat.coprime_of_lt_prime (pos _ e).ne' (by have := bound e; omega) hp
  exact Nat.sInf_mem (s := {x : ℕ | 0 < x ∧ x ∉ terms k ∧
    x.Coprime ((terms k).getD 0 0) ∧ x.Coprime ((terms k).getD 1 0)})
    ⟨p, hp.pos, fresh, cop 0 (by decide), cop 1 (by decide)⟩

lemma history (k : ℕ) : (terms k).Nodup ∧ ∀ x ∈ terms k, 0 < x := by
  induction k with
  | zero => simp [terms]
  | succ k ih =>
    have h := pick k ih.2
    change (f k :: terms k).Nodup ∧ ∀ x ∈ f k :: terms k, 0 < x
    refine ⟨List.nodup_cons.mpr ⟨h.2.1, ih.1⟩, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h'
    · exact h.1
    · exact ih.2 _ h'

lemma chosen (k : ℕ) : (f k).Coprime ((terms k).getD 0 0) ∧
    (f k).Coprime ((terms k).getD 1 0) :=
  (pick k (history k).2).2.2

lemma later (k i d : ℕ) (h : i < k + 3) :
    (terms (k+d)).reverse.getD i 0 = (terms k).reverse.getD i 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc, terms, List.reverse_cons, List.getD_append, ih]
    simp only [List.length_reverse, len]
    omega

lemma atIndex (k i : ℕ) (h : i < k + 3) :
    a (i+1) = (terms k).reverse[i]'(by simp only [List.length_reverse, len]; omega) := by
  unfold a
  rw [Nat.add_sub_cancel, ← later (i+1) i k (by omega), Nat.add_comm (i+1) k,
    later k i (i+1) h, List.getD_eq_getElem]

lemma occurs (k m : ℕ) (h : m ∈ terms k) : ∃ i : ℕ, 1 ≤ i ∧ a i = m := by
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mpr h)
  refine ⟨i+1, by omega, (atIndex k i ?_).trans e⟩
  simpa only [List.length_reverse, len] using hi

lemma freshBefore {i j : ℕ} (h : i < j) : f i ≠ f j := by
  have prev : f i ∈ terms j := by
    induction j with
    | zero => omega
    | succ j ih =>
      change f i ∈ f j :: terms j
      by_cases he : i = j
      · rw [he]; exact List.mem_cons_self ..
      · exact List.mem_cons.mpr (Or.inr (ih (by omega)))
  intro eq
  rw [eq] at prev
  exact (List.nodup_cons.mp (show (f j :: terms j).Nodup from
    (history (j+1)).1)).1 prev

lemma hit (p e : ℕ) (hp : p.Prime) : ∃ n : ℕ, 1 ≤ n ∧ a n = p ^ e := by
  have inj : Function.Injective f := by
    intro i j eq
    exact le_antisymm (le_of_not_gt fun h => freshBefore h eq.symm)
      (le_of_not_gt fun h => freshBefore h eq)
  obtain ⟨b, hb⟩ := eventually_atTop.1
    (inj.nat_tendsto_atTop.eventually (eventually_gt_atTop (p ^ e)))
  have pair (i : ℕ) (hi : b ≤ i) (h₀ : ¬ p ∣ f i) (h₁ : ¬ p ∣ f (i+1)) :
      ∃ n : ℕ, 1 ≤ n ∧ a n = p ^ e := by
    by_cases hm : p ^ e ∈ terms (i+2)
    · exact occurs _ _ hm
    exfalso
    apply (hb (i+2) (by omega)).not_ge
    unfold f OMA.S_oeis_a352849.next
    apply Nat.sInf_le
    exact ⟨pow_pos hp.pos _, hm, (hp.coprime_iff_not_dvd.mpr h₁).pow_left _,
      (hp.coprime_iff_not_dvd.mpr h₀).pow_left _⟩
  have after (i : ℕ) (h : p ∣ f i) : ¬ p ∣ f (i+1) ∧ ¬ p ∣ f (i+2) :=
    ⟨fun h' => Nat.not_coprime_of_dvd_of_dvd hp.one_lt h' h (chosen (i+1)).1,
     fun h' => Nat.not_coprime_of_dvd_of_dvd hp.one_lt h' h (chosen (i+2)).2⟩
  by_cases u : p ∣ f b
  · exact pair (b+1) (by omega) (after b u).1 (after b u).2
  by_cases v : p ∣ f (b+1)
  · exact pair (b+2) (by omega) (after _ v).1 (after _ v).2
  exact pair b le_rfl u v

end GreedyWindows

open GreedyWindows OMA.S_oeis_a352849

theorem OMA.solution : OMA.R_oeis_a352849_R1.H1 := by
  refine ⟨?_, ?_, fun p e hp _ => hit p e hp⟩
  · rintro (_ | i) hi
    · omega
    rw [atIndex i i (by omega)]
    exact (history i).2 _ (List.mem_reverse.mp (List.getElem_mem ..))
  · rintro (_ | i) hi (_ | j) hj h
    all_goals simp only [Set.mem_ofPred_eq] at hi hj
    all_goals try omega
    rw [atIndex (i+j) i (by omega), atIndex (i+j) j (by omega)] at h
    exact congrArg Nat.succ ((List.nodup_reverse.mpr (history (i+j)).1).getElem_inj_iff.mp h)
