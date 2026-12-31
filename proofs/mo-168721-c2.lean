import OMAStatements.S_mo_168721_c2

open OMA.S_mo_168721_c2

namespace OMA.Wide

noncomputable section
open scoped BigOperators

def liftVec {q n : ℕ} (h : q ≤ n) (v : Fin q → ℝ) (j : Fin n) : ℝ :=
  if hj : j.val < q then v ⟨j.val, hj⟩ else 0

theorem build {X : Type} {q n : ℕ} (hqn : q ≤ n)
    (goal : X → (Fin n → ℝ) → Prop) (t : ℕ) :
    ∀ (P : X → Prop) (S : Set (X → ℝ)), (fun _ => 0) ∈ S →
    ∀ (a : Fin t → Fin q → X → ℝ) (v : Fin q → Fin q → X → ℝ)
      (s : Finset (Fin q)) (G : X → (Fin q → ℝ) → Prop),
      t < s.card → (∀ i j, a i j ∈ S) → (∀ i j, v i j ∈ S) →
      (∀ x, P x → ∀ i ∈ s, G x (fun j => v i j x)) →
      (∀ x, P x → ∀ u w, G x u → G x w → ∀ c d,
        G x (fun j => c * u j - d * w j)) →
      (∀ x, P x → ∀ i ∈ s, ∀ j ∈ s, if i = j then v i j x ≠ 0 else v i j x = 0) →
      (∀ x, P x → ∀ u, u ≠ 0 → G x u →
        (∀ i, ∑ j, a i j x * u j = 0) → goal x (liftVec hqn u)) →
      Tree goal P S (n + t * (4 * q * q + q + 7 * q * q)) := by
  classical
  induction t with
  | zero =>
    intro P S hz a v s G hs ha hv hg hc hd done
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hs
    simpa using (Tree.output (goal := goal) (P := P) (S := S)
      (fun j x => liftVec hqn (fun l => v p l x) j)
      (by
        intro j
        unfold liftVec
        split
        · exact hv _ _
        · exact hz)
      (by
        intro x hx
        apply done x hx _ (fun H => (if_pos rfl ▸ hd x hx p hp p hp)
          (congrFun H p)) (hg x hx p hp)
        intro i
        exact Fin.elim0 i))
  | succ t ih =>
    intro P S hz a v s G hs ha hv hg hc hd done
    let d (i : Fin q) (x : X) := ∑ j, a 0 j x * v i j x
    let U := S ∪ Set.range d
    have du (i) : d i ∈ U := Or.inr ⟨i, rfl⟩
    let F (x : X) (u : Fin q → ℝ) := G x u ∧ ∑ j, a 0 j x * u j = 0
    have finish (x) (hx : P x) (u) (hu : u ≠ 0) (hf : F x u)
        (hr : ∀ i : Fin t, ∑ j, a i.succ j x * u j = 0) :
        goal x (liftVec hqn u) :=
      done x hx u hu hf.1 (Fin.cases hf.2 hr)
    have calcDot (x) (u w : Fin q → ℝ) (c e : ℝ) :
        ∑ j, a 0 j x * (c * u j - e * w j) =
          c * (∑ j, a 0 j x * u j) - e * (∑ j, a 0 j x * w j) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have closed (x) (hx : P x) (u w) (hu : F x u) (hw : F x w) (c e) :
        F x (fun j => c * u j - e * w j) := by
      exact ⟨hc x hx u w hu.1 hw.1 c e, by rw [calcDot, hu.2, hw.2]; ring⟩
    apply Tree.weaken (b := 4 * q * q + (q + (7 * q * q +
      (n + t * (4 * q * q + q + 7 * q * q)))))
    · rw [Nat.succ_mul t]
      omega
    refine Tree.dots (fun _ j => a 0 j) v (fun _ j => ha 0 j) hv ?_
    refine Tree.test d du ?_
    intro z
    let Q (x : X) := P x ∧ ∀ i, z i ↔ d i x = 0
    by_cases H : ∀ i ∈ s, z i
    · apply Tree.weaken (Nat.le_add_left _ _)
      exact ih Q U (Or.inl hz) (fun i => a i.succ) v s F (by omega)
        (fun i j => Or.inl (ha i.succ j)) (fun i j => Or.inl (hv i j))
        (fun x hx i hi => ⟨hg x hx.1 i hi, (hx.2 i).mp (H i hi)⟩)
        (fun x hx => closed x hx.1) (fun x hx => hd x hx.1)
        (fun x hx => finish x hx.1)
    · push_neg at H
      obtain ⟨p, hp, hzp⟩ := H
      let w (i j : Fin q) (x : X) := d p x * v i j x - d i x * v p j x
      refine Tree.update (fun _ _ => d p) v (fun i _ => d i)
        (fun _ j => v p j) (fun i j => ⟨du p, Or.inl (hv i j), du i, Or.inl (hv p j)⟩) ?_
      refine ih Q _ (Or.inl (Or.inl hz)) (fun i => a i.succ) w (s.erase p) F ?_
        (fun i j => Or.inl (Or.inl (ha i.succ j))) (fun i j => Or.inr ⟨(i,j), rfl⟩)
        ?_ (fun x hx => closed x hx.1) ?_ (fun x hx => finish x hx.1)
      · rw [Finset.card_erase_of_mem hp]
        omega
      · intro x hx i hi
        refine ⟨hc x hx.1 _ _ (hg x hx.1 i (Finset.mem_of_mem_erase hi))
          (hg x hx.1 p hp) _ _, ?_⟩
        change (∑ j, a 0 j x * (d p x * v i j x - d i x * v p j x)) = 0
        rw [calcDot]
        change d p x * d i x - d i x * d p x = 0
        ring
      · intro x hx i hi j hj
        have hj' := Finset.mem_of_mem_erase hj
        have hpj : p ≠ j := Ne.symm (Finset.ne_of_mem_erase hj)
        have h0 : v p j x = 0 := by simpa [hpj] using hd x hx.1 p hp j hj'
        have hn : d p x ≠ 0 := fun he => hzp ((hx.2 p).mpr he)
        have hij := hd x hx.1 i (Finset.mem_of_mem_erase hi) j hj'
        by_cases he : i = j
        · simp [he, w, h0, hn] at hij ⊢
          exact hij
        · simp [he, w, h0, show v i j x = 0 by simpa [he] using hij]

theorem bounded (k n : ℕ) (h : k < n) :
    solves k n (n + k * (4 * (k+1) * (k+1) + (k+1) + 7 * (k+1) * (k+1))) := by
  classical
  let a (i : Fin k) (j : Fin (k+1)) (A : Matrix (Fin k) (Fin n) ℝ) :=
    A i (Fin.castLE h j)
  let v (i j : Fin (k+1)) (_ : Matrix (Fin k) (Fin n) ℝ) : ℝ :=
    if i = j then 1 else 0
  apply build h _ k _ _ (Or.inl ⟨0, rfl⟩) a v Finset.univ (fun _ _ => True)
  · simp
  · exact fun i j => Or.inr ⟨i, Fin.castLE h j, rfl⟩
  · exact fun i j => Or.inl ⟨_, rfl⟩
  · simp
  · simp
  · intro x hx i hi j hj
    by_cases e : i = j <;> simp [v, e]
  · intro A hA u hu hg hz
    constructor
    · intro H
      apply hu
      funext j
      have H' := congrFun H (Fin.castLE h j)
      simpa [liftVec, j.isLt] using H'
    · funext i
      change (∑ j, A i j * liftVec h u j) = 0
      let e : Fin (k+1) ↪ Fin n := ⟨Fin.castLE h, Fin.castLE_injective h⟩
      have he (j : Fin n) (hj : j ∉ Finset.univ.map e) : ¬ j.val < k+1 := by
        intro hlt
        apply hj
        exact Finset.mem_map.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e))
        (fun j _ hj => by simp [liftVec, he j hj]), Finset.sum_map]
      have hle (j : Fin (k+1)) : j.val ≤ k := Nat.le_of_lt_succ j.isLt
      simpa [a, e, liftVec, hle] using hz i

end
end OMA.Wide

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_168721_c2.main) := by
  rintro ⟨C, K, D, hC, H⟩
  let k := K + C + 2
  let B := k * (4 * (k+1) * (k+1) + (k+1) + 7 * (k+1) * (k+1))
  let n := D * k + k + B + 1
  have hk : K ≤ k := by dsimp [k]; omega
  have hd : D * k ≤ n := by dsimp [n]; omega
  have hn : k < n := by dsimp [n]; omega
  have hb : B ≤ n := by dsimp [n]; omega
  have hh := H k n hk hd hn (n+B) (OMA.Wide.bounded k n hn)
  have hcost : C * (n+B) ≤ n * (2*C) := by
    calc
      C * (n+B) ≤ C * (n+n) := Nat.mul_le_mul_left C (by omega)
      _ = n * (2*C) := by ring
  have hsq : 2*C < k^2 := by dsimp [k]; nlinarith
  exact (not_lt_of_ge (hh.trans hcost)) (Nat.mul_lt_mul_of_pos_left hsq (by omega))
