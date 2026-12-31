import OMAStatements.S_mo_64383_c2

open OMA.S_mo_64383_c2

namespace SpliceProof

variable {V : Type} {N : Set (Set V)} {s : V} {E : V → V → Prop}

def Walk (E : V → V → Prop) (s : V) (p : ℕ → V) : Prop :=
  p 0 = s ∧ ∀ k, E (p k) (p (k+1))

lemma preserved {w : ℕ → ℕ → V} (hw : ∀ i, Walk E s (w i))
    {p} (hp : Generated w p) : Walk E s p := by
  induction hp with
  | single i => exact hw i
  | @join u v _ _ i j h hu hv =>
    constructor
    · simpa [splice] using hu.1
    intro k
    rcases lt_trichotomy k i with hki | rfl | hki
    · simpa [splice, hki.le, Nat.succ_le_of_lt hki] using hu.2 k
    · simpa [splice, h] using hv.2 j
    · have e : j + (k + 1 - i) = j + (k - i) + 1 := by omega
      simpa [splice, Nat.not_le.mpr hki, show ¬ k + 1 ≤ i by omega, e] using
        hv.2 (j + (k - i))

lemma safe (rep : ∀ X, X ∈ N ↔ HasPath E s X)
    {w : ℕ → ℕ → V} (hw : ∀ i, Walk E s (w i)) : ¬ Bad N w := by
  rintro ⟨p, hbad, approx⟩
  apply hbad
  apply (rep _).2
  refine ⟨p, ?_, ?_, fun k => ⟨k, rfl⟩⟩
  · obtain ⟨q, hq, eq⟩ := approx 0
    exact (eq 0 le_rfl).symm.trans (preserved hw hq).1
  · intro k
    obtain ⟨q, hq, eq⟩ := approx (k+1)
    rw [← eq k (by omega), ← eq (k+1) le_rfl]
    exact (preserved hw hq).2 k

lemma prefixes {p : ℕ → V} {w : ℕ → ℕ → V} (start : w 0 0 = p 0)
    (steps : ∀ n, ∃ j, w n j = p n ∧ w n (j+1) = p (n+1)) :
    ∀ n : ℕ, ∃ q, Generated w q ∧ ∀ k ≤ n, q k = p k := by
  intro n
  induction n with
  | zero =>
    refine ⟨w 0, .single 0, ?_⟩
    intro k hk
    obtain rfl : k = 0 := by omega
    exact start
  | succ n ih =>
    obtain ⟨q, hq, eq⟩ := ih
    obtain ⟨j, hj, hj'⟩ := steps n
    refine ⟨_, .join hq (.single n) n j ((eq n le_rfl).trans hj.symm), ?_⟩
    intro k hk
    by_cases h : k ≤ n
    · simpa [splice, h] using eq k h
    · obtain rfl : k = n + 1 := by omega
      simpa [splice] using hj'

end SpliceProof

open SpliceProof

theorem OMA.solution : type_of% @OMA.S_mo_64383_c2.main := by
  classical
  intro V N
  constructor
  · rintro ⟨s, E, serial, rep⟩
    choose nextV hn using serial
    let p : ℕ → V := Nat.rec s (fun _ v => nextV v)
    refine ⟨(rep _).2 ⟨p, rfl, fun k => hn (p k), fun _ => Set.mem_univ _⟩, ?_, s, ?_⟩
    · intro X
      constructor
      · intro hx
        obtain ⟨q, h0, hq, sub⟩ := (rep X).1 hx
        have hmem : Set.range q ∈ N :=
          (rep _).2 ⟨q, h0, hq, fun k => ⟨k, rfl⟩⟩
        refine ⟨⟨Set.range q, hmem, Set.countable_range q⟩, ?_⟩
        rintro _ ⟨k, rfl⟩
        exact sub k
      · rintro ⟨Y, sub⟩
        obtain ⟨q, h0, hq, hy⟩ := (rep _).1 Y.property.1
        exact (rep _).2 ⟨q, h0, hq, fun k => sub (hy k)⟩
    · have he : ∀ X : Index N, HasPath E s X.val := fun X => (rep _).1 X.property.1
      unfold HasPath at he
      choose f hf using he
      intro cover
      have hf' : f ∈ Boxes N s := fun X => ⟨(hf X).1, (hf X).2.2⟩
      obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (cover hf')
      obtain ⟨w, hw⟩ := Set.mem_iUnion.mp ha
      obtain ⟨bad, eq⟩ := Set.mem_iUnion.mp hw
      apply safe rep _ bad
      intro i
      rw [← show f (a i) = w i from eq i]
      exact ⟨(hf _).1, (hf _).2.1⟩
  · rintro ⟨top, base, s, nc⟩
    obtain ⟨f, box, good⟩ := Set.not_subset.mp nc
    change ∀ X, f X 0 = s ∧ ∀ k, f X k ∈ X.val at box
    let used : V → Prop := fun x => ∃ X k, f X k = x
    let E : V → V → Prop := fun x y =>
      (∃ X k, f X k = x ∧ f X (k+1) = y) ∨ (¬ used x ∧ y = x)
    refine ⟨s, E, ?_, ?_⟩
    · intro x
      by_cases h : used x
      · obtain ⟨X, k, rfl⟩ := h
        exact ⟨_, Or.inl ⟨X, k, rfl, rfl⟩⟩
      · exact ⟨x, Or.inr ⟨h, rfl⟩⟩
    intro X
    constructor
    · intro hx
      obtain ⟨Y, sub⟩ := (base X).1 hx
      exact ⟨f Y, (box Y).1, fun k => Or.inl ⟨Y, k, rfl, rfl⟩,
        fun k => sub ((box Y).2 k)⟩
    · rintro ⟨p, h0, hp, sub⟩
      obtain ⟨Y, _⟩ := (base _).1 top
      have usedp : ∀ n, used (p n) := by
        intro n
        induction n with
        | zero => exact ⟨Y, 0, (box Y).1.trans h0.symm⟩
        | succ n ih =>
          rcases hp n with ⟨Z, j, _, hj⟩ | ⟨h, _⟩
          · exact ⟨Z, j+1, hj⟩
          · exact (h ih).elim
      have edges : ∀ n, ∃ Z j, f Z j = p n ∧ f Z (j+1) = p (n+1) :=
        fun n => (hp n).resolve_right (fun h => h.1 (usedp n))
      choose a ha using edges
      have mem : Set.range p ∈ N := by
        by_contra hn
        apply good
        let w := fun n => f (a n)
        have bad : Bad N w :=
          ⟨p, hn, prefixes (w := w) ((box (a 0)).1.trans h0.symm) ha⟩
        exact Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨w,
          Set.mem_iUnion.mpr ⟨bad, fun _ => rfl⟩⟩⟩
      obtain ⟨Z, hz⟩ := (base _).1 mem
      apply (base _).2
      refine ⟨Z, hz.trans ?_⟩
      rintro _ ⟨k, rfl⟩
      exact sub k
