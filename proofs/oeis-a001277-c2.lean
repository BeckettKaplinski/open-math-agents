import OMAStatements.S_oeis_a001277_c2

/-!
# Proof of OEIS A001277 vs A177265 and the D-finite recurrence

We prove both combinatorial identifications directly on `Equiv.Perm (Fin n)`:
1. Define `fixedAvoid r b` (permutations of `Fin r` with no fixed point `< b`)
   and `bondAvoid r b` (permutations of `Fin r` with no value-bond `(v, v+1)`
   for `v < b`). Using a single `Fin.succAbove` insertion equivalence, both
   satisfy the subtraction recursion `f (r + 1) (b + 1) + f r b = f (r + 1) b`
   with `f r 0 = r!`, hence `bondAvoid r b = fixedAvoid r b` for all `b < r`.
2. In particular `bondAvoid m (m - 1) = D m + D (m - 1)` where `D r = fixedAvoid r r`
   is the derangement count.
3. Prove `D (m + 2) = (m + 1) * (D (m + 1) + D m)` directly (splitting by
   whether `σ (σ 0) = 0`), giving `D (n + 1) = (n + 1) * D n + (-1)^(n + 1)`.
4. Contracting the unique interval of fixed points gives
   `fixedBlock n = ∑ r ∈ Finset.range n, (r + 1) * D r`, and contracting the
   unique maximal rise run gives `a n = ∑ m ∈ Finset.Ico 1 n, m * (D m + D (m - 1)) =
   ∑ k ∈ Finset.Ico 2 (n + 1), D k`.
5. Both parts of `main` follow by immediate induction and arithmetic.
-/

namespace OMA.P_oeis_a001277_c2

open OMA.S_oeis_a001277_c2
open scoped BigOperators

private lemma fin_succAbove_eq_castSucc {r : ℕ} {p : Fin (r + 1)} {k : Fin r}
    (h : k.val < p.val) : p.succAbove k = k.castSucc := by
  rw [Fin.succAbove, if_pos (Fin.lt_def.mpr h)]

private lemma fin_succAbove_eq_succ {r : ℕ} {p : Fin (r + 1)} {k : Fin r}
    (h : p.val ≤ k.val) : p.succAbove k = k.succ := by
  rw [Fin.succAbove, if_neg]
  intro hlt
  have : k.val < p.val := hlt
  omega

private def optEquivFin {r : ℕ} (p : Fin (r + 1)) : Option (Fin r) ≃ Fin (r + 1) where
  toFun
    | none => p
    | some k => p.succAbove k
  invFun x :=
    if h1 : x.val < p.val then some ⟨x.val, by omega⟩
    else if h2 : x.val = p.val then none
    else some ⟨x.val - 1, by omega⟩
  left_inv o := by
    cases o with
    | none => simp
    | some k =>
      dsimp only
      by_cases h : k.val < p.val
      · rw [fin_succAbove_eq_castSucc h]; simp [h]
      · rw [fin_succAbove_eq_succ (by omega)]
        simp only [Fin.val_succ, dif_neg (by omega : ¬ k.val + 1 < p.val),
          dif_neg (by omega : ¬ k.val + 1 = p.val), Nat.add_sub_cancel]
  right_inv x := by
    dsimp only
    by_cases h1 : x.val < p.val
    · rw [dif_pos h1]; dsimp only
      rw [fin_succAbove_eq_castSucc (p := p) (k := ⟨x.val, by omega⟩) h1]; rfl
    · rw [dif_neg h1]
      by_cases h2 : x.val = p.val
      · rw [dif_pos h2]; exact Fin.ext h2.symm
      · rw [dif_neg h2]; dsimp only
        rw [fin_succAbove_eq_succ (p := p) (k := ⟨x.val - 1, by omega⟩) (by dsimp only; omega)]
        exact Fin.ext (by simp; omega)

private def insertPerm {r : ℕ} (i c : Fin (r + 1)) (τ : Equiv.Perm (Fin r)) :
    Equiv.Perm (Fin (r + 1)) :=
  ((optEquivFin i).symm.trans (Equiv.optionCongr τ)).trans (optEquivFin c)

private lemma insertPerm_self {r : ℕ} (i c : Fin (r + 1)) (τ : Equiv.Perm (Fin r)) :
    insertPerm i c τ i = c := by
  simp [insertPerm, optEquivFin]

private lemma insertPerm_succAbove {r : ℕ} (i c : Fin (r + 1)) (τ : Equiv.Perm (Fin r))
    (k : Fin r) :
    insertPerm i c τ (i.succAbove k) = c.succAbove (τ k) := by
  have h := (optEquivFin i).left_inv (some k)
  change (optEquivFin i).symm (i.succAbove k) = some k at h
  simp only [insertPerm, Equiv.trans_apply, h, Equiv.optionCongr_apply, Option.map_some]
  rfl

private lemma insertPerm_surj {r : ℕ} (i c : Fin (r + 1)) (σ : Equiv.Perm (Fin (r + 1)))
    (h : σ i = c) :
    ∃ τ : Equiv.Perm (Fin r), insertPerm i c τ = σ := by
  let ψ : Equiv.Perm (Option (Fin r)) :=
    ((optEquivFin i).trans σ).trans (optEquivFin c).symm
  have hψ : ψ none = none := by
    have hc : (optEquivFin c).symm c = none := by simp [optEquivFin]
    simp [ψ, optEquivFin, h]
  have hne : ∀ k : Fin r, ∃ l : Fin r, ψ (some k) = some l := by
    intro k
    cases hvk : ψ (some k) with
    | none => cases ψ.injective (hvk.trans hψ.symm)
    | some l => exact ⟨l, rfl⟩
  let τ : Equiv.Perm (Fin r) :=
    Equiv.ofBijective (fun k => (hne k).choose) <|
      Finite.injective_iff_bijective.mp fun k1 k2 heq => by
        have h1 := (hne k1).choose_spec
        have h2 := (hne k2).choose_spec
        rw [heq] at h1
        exact Option.some.inj (ψ.injective (h1.trans h2.symm))
  refine ⟨τ, ?_⟩
  ext x
  refine i.succAboveCases ?_ ?_ x
  · rw [insertPerm_self, h]
  · intro k
    rw [insertPerm_succAbove]
    have hspec : ψ (some k) = some (τ k) := (hne k).choose_spec
    have harg := congrArg (optEquivFin c) hspec
    have hL : optEquivFin c (ψ (some k)) = σ (i.succAbove k) := by
      exact Equiv.apply_symm_apply (optEquivFin c) (σ (i.succAbove k))
    rw [hL] at harg
    exact congrArg Fin.val harg.symm

private lemma insertPerm_inj {r : ℕ} (i c : Fin (r + 1)) :
    Function.Injective (insertPerm i c) := by
  intro τ1 τ2 h
  ext k
  have hk := congrArg (fun σ => σ (i.succAbove k)) h
  rw [insertPerm_succAbove, insertPerm_succAbove] at hk
  exact congrArg Fin.val (Fin.succAbove_right_injective hk)

private lemma nat_card_split {α : Type*} [Finite α] (P : α → Prop) :
    Nat.card {x : α // P x} + Nat.card {x : α // ¬ P x} = Nat.card α := by
  classical
  let e : {x : α // P x} ⊕ {x : α // ¬ P x} ≃ α :=
    { toFun := fun
        | Sum.inl x => x.val
        | Sum.inr x => x.val
      invFun := fun x => if h : P x then Sum.inl ⟨x, h⟩ else Sum.inr ⟨x, h⟩
      left_inv := by rintro (⟨x, hx⟩ | ⟨x, hx⟩) <;> simp [hx]
      right_inv := by intro x; by_cases h : P x <;> simp [h] }
  rw [← Nat.card_congr e, Nat.card_sum]

private noncomputable def fixedAvoid (r b : ℕ) : ℕ :=
  Nat.card {σ : Equiv.Perm (Fin r) // ∀ i : Fin r, i.val < b → σ i ≠ i}

private lemma fixedAvoid_zero (r : ℕ) : fixedAvoid r 0 = r.factorial := by
  unfold fixedAvoid
  have e : {σ : Equiv.Perm (Fin r) // ∀ i : Fin r, i.val < 0 → σ i ≠ i} ≃ Equiv.Perm (Fin r) :=
    Equiv.subtypeUnivEquiv fun _ _ h => (Nat.not_lt_zero _ h).elim
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

private lemma fixedAvoid_step (r b : ℕ) (hb : b < r + 1) :
    fixedAvoid (r + 1) (b + 1) + fixedAvoid r b = fixedAvoid (r + 1) b := by
  let p : Fin (r + 1) := ⟨b, hb⟩
  have hbr : b ≤ r := by omega
  let A := {σ : Equiv.Perm (Fin (r + 1)) // ∀ i : Fin (r + 1), i.val < b → σ i ≠ i}
  have hsplit := nat_card_split (fun σ : A => σ.val p ≠ p)
  have hB : Nat.card {σ : A // σ.val p ≠ p} = fixedAvoid (r + 1) (b + 1) := by
    refine Nat.card_congr
      { toFun := fun ⟨⟨σ, h1⟩, h2⟩ => ⟨σ, fun i hi => by
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | heq
          · exact h1 i hlt
          · have : i = p := Fin.ext heq; rw [this]; exact h2⟩
        invFun := fun ⟨σ, h⟩ => ⟨⟨σ, fun i hi => h i (by omega)⟩, h p (by show b < b + 1; omega)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hC : Nat.card {σ : A // ¬ σ.val p ≠ p} = fixedAvoid r b := by
    refine Nat.card_congr (Equiv.symm ?_)
    let f : {τ : Equiv.Perm (Fin r) // ∀ i : Fin r, i.val < b → τ i ≠ i} →
        {σ : A // ¬ σ.val p ≠ p} :=
      fun ⟨τ, hτ⟩ => ⟨⟨insertPerm p p τ, fun i hi => by
        have hlt : i.val < r := by omega
        have hltp : (⟨i.val, hlt⟩ : Fin r).val < p.val := hi
        have heq : p.succAbove ⟨i.val, hlt⟩ = i := by
          rw [fin_succAbove_eq_castSucc hltp]; rfl
        rw [← heq, insertPerm_succAbove]
        intro hfix
        exact hτ ⟨i.val, hlt⟩ hi (Fin.succAbove_right_injective hfix)⟩,
        not_not.mpr (insertPerm_self p p τ)⟩
    refine Equiv.ofBijective f ⟨?_, ?_⟩
    · rintro ⟨τ1, _⟩ ⟨τ2, _⟩ heq
      exact Subtype.ext (insertPerm_inj p p (congrArg (fun x => x.val.val) heq))
    · rintro ⟨⟨σ, hσ⟩, hfix⟩
      obtain ⟨τ, hτ⟩ := insertPerm_surj p p σ (not_not.mp hfix)
      refine ⟨⟨τ, fun i hi hτi => ?_⟩, ?_⟩
      · have hpi : p.succAbove i = i.castSucc := fin_succAbove_eq_castSucc hi
        have h1 := insertPerm_succAbove p p τ i
        rw [hτ, hpi, hτi, hpi] at h1
        exact hσ i.castSucc hi h1
      · apply Subtype.ext; apply Subtype.ext; exact hτ
  rw [← hB, ← hC, hsplit]; rfl

private def hasValueBond {r : ℕ} (σ : Equiv.Perm (Fin r)) (v : ℕ) : Prop :=
  ∃ j : ℕ, ∃ hj : j + 1 < r,
    (σ ⟨j, by omega⟩).val = v ∧ (σ ⟨j + 1, hj⟩).val = v + 1

private noncomputable def bondAvoid (r b : ℕ) : ℕ :=
  Nat.card {σ : Equiv.Perm (Fin r) // ∀ v : ℕ, v < b → ¬ hasValueBond σ v}

private lemma bondAvoid_zero (r : ℕ) : bondAvoid r 0 = r.factorial := by
  unfold bondAvoid
  have e : {σ : Equiv.Perm (Fin r) // ∀ v : ℕ, v < 0 → ¬ hasValueBond σ v} ≃ Equiv.Perm (Fin r) :=
    Equiv.subtypeUnivEquiv fun _ _ h => (Nat.not_lt_zero _ h).elim
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

private lemma insertPerm_bond_iff {r : ℕ} (b : Fin r) (τ : Equiv.Perm (Fin r))
    (v : ℕ) (hv : v < b.val) :
    hasValueBond (insertPerm (τ.symm b).succ b.succ τ) v ↔ hasValueBond τ v := by
  let i : Fin r := τ.symm b
  let σ : Equiv.Perm (Fin (r + 1)) := insertPerm i.succ b.succ τ
  have hσ_i : σ i.castSucc = b.castSucc := by
    have h1 : i.succ.succAbove i = i.castSucc := fin_succAbove_eq_castSucc (by simp)
    have h2 : b.succ.succAbove b = b.castSucc := fin_succAbove_eq_castSucc (by simp)
    have h3 : σ (i.succ.succAbove i) = b.succ.succAbove (τ i) := insertPerm_succAbove i.succ b.succ τ i
    rw [h1, show τ i = b from Equiv.apply_symm_apply τ b, h2] at h3
    exact h3
  have hσ_is : σ i.succ = b.succ := insertPerm_self i.succ b.succ τ
  have hbv_eq : ∀ y : Fin r, (b.succ.succAbove y).val = v → y.val = v := fun y hy => by
    by_cases hlt : y.val < b.val + 1
    · rw [fin_succAbove_eq_castSucc hlt] at hy; simpa using hy
    · rw [fin_succAbove_eq_succ (by show b.val + 1 ≤ y.val; omega)] at hy; simp only [Fin.val_succ] at hy; omega
  have hbv_eq1 : ∀ y : Fin r, (b.succ.succAbove y).val = v + 1 → y.val = v + 1 := fun y hy => by
    by_cases hlt : y.val < b.val + 1
    · rw [fin_succAbove_eq_castSucc hlt] at hy; simpa using hy
    · rw [fin_succAbove_eq_succ (by show b.val + 1 ≤ y.val; omega)] at hy; simp only [Fin.val_succ] at hy; omega
  change hasValueBond σ v ↔ hasValueBond τ v
  constructor
  · rintro ⟨j, hj, hj0, hj1⟩
    have hne_i : j ≠ i.val := fun h => by
      have hf : (⟨j, by omega⟩ : Fin (r + 1)) = i.castSucc := Fin.ext h
      rw [hf, hσ_i] at hj0; simp at hj0; omega
    have hne_is : j ≠ i.val + 1 := fun h => by
      have hf : (⟨j, by omega⟩ : Fin (r + 1)) = i.succ := Fin.ext h
      rw [hf, hσ_is] at hj0; simp at hj0; omega
    have hne_is1 : j + 1 ≠ i.val + 1 := by omega
    by_cases hlt : j < i.val
    · refine ⟨j, by omega, ?_, ?_⟩
      · have hp : i.succ.succAbove ⟨j, by omega⟩ = ⟨j, by omega⟩ := by
          rw [fin_succAbove_eq_castSucc (by show j < i.val + 1; omega)]; rfl
        have hval := insertPerm_succAbove i.succ b.succ τ ⟨j, by omega⟩
        rw [hp] at hval
        exact hbv_eq _ (by rw [← hj0]; exact congrArg Fin.val hval.symm)
      · have hp : i.succ.succAbove ⟨j + 1, by omega⟩ = ⟨j + 1, hj⟩ := by
          rw [fin_succAbove_eq_castSucc (by show j + 1 < i.val + 1; omega)]; rfl
        have hval := insertPerm_succAbove i.succ b.succ τ ⟨j + 1, by omega⟩
        rw [hp] at hval
        exact hbv_eq1 _ (by rw [← hj1]; exact congrArg Fin.val hval.symm)
    · have hgt : i.val + 2 ≤ j := by omega
      refine ⟨j - 1, by omega, ?_, ?_⟩
      · have hp : i.succ.succAbove ⟨j - 1, by omega⟩ = ⟨j, by omega⟩ := by
          rw [fin_succAbove_eq_succ (by show i.val + 1 ≤ j - 1; omega)]
          exact Fin.ext (by simp; omega)
        have hval := insertPerm_succAbove i.succ b.succ τ ⟨j - 1, by omega⟩
        rw [hp] at hval
        exact hbv_eq _ (by rw [← hj0]; exact congrArg Fin.val hval.symm)
      · have hp : i.succ.succAbove ⟨j - 1 + 1, by omega⟩ = ⟨j + 1, hj⟩ := by
          rw [fin_succAbove_eq_succ (by show i.val + 1 ≤ j - 1 + 1; omega)]
          exact Fin.ext (by simp; omega)
        have hval := insertPerm_succAbove i.succ b.succ τ ⟨j - 1 + 1, by omega⟩
        rw [hp] at hval
        exact hbv_eq1 _ (by rw [← hj1]; exact congrArg Fin.val hval.symm)
  · rintro ⟨j, hj, hj0, hj1⟩
    have hne_i : j ≠ i.val := fun h => by
      have hf : (⟨j, by omega⟩ : Fin r) = i := Fin.ext h
      rw [hf, show τ i = b from Equiv.apply_symm_apply τ b] at hj0; omega
    have hbv0 : b.succ.succAbove (τ ⟨j, by omega⟩) = ⟨v, by omega⟩ := by
      rw [fin_succAbove_eq_castSucc (by show (τ ⟨j, by omega⟩).val < b.val + 1; omega)]
      exact Fin.ext hj0
    have hbv1 : b.succ.succAbove (τ ⟨j + 1, hj⟩) = ⟨v + 1, by omega⟩ := by
      rw [fin_succAbove_eq_castSucc (by show (τ ⟨j + 1, hj⟩).val < b.val + 1; omega)]
      exact Fin.ext hj1
    by_cases hlt : j < i.val
    · refine ⟨j, by omega, ?_, ?_⟩
      · have hp : i.succ.succAbove ⟨j, by omega⟩ = ⟨j, by omega⟩ := by
          rw [fin_succAbove_eq_castSucc (by show j < i.val + 1; omega)]; rfl
        have h := insertPerm_succAbove i.succ b.succ τ ⟨j, by omega⟩
        rw [hp, hbv0] at h; exact congrArg Fin.val h
      · have hp : i.succ.succAbove ⟨j + 1, hj⟩ = ⟨j + 1, by omega⟩ := by
          rw [fin_succAbove_eq_castSucc (by show j + 1 < i.val + 1; omega)]; rfl
        have h := insertPerm_succAbove i.succ b.succ τ ⟨j + 1, hj⟩
        rw [hp, hbv1] at h; exact congrArg Fin.val h
    · refine ⟨j + 1, by omega, ?_, ?_⟩
      · have hp : i.succ.succAbove ⟨j, by omega⟩ = ⟨j + 1, by omega⟩ := by
          rw [fin_succAbove_eq_succ (by show i.val + 1 ≤ j; omega)]; rfl
        have h := insertPerm_succAbove i.succ b.succ τ ⟨j, by omega⟩
        rw [hp, hbv0] at h; exact congrArg Fin.val h
      · have hp : i.succ.succAbove ⟨j + 1, hj⟩ = ⟨j + 1 + 1, by omega⟩ := by
          rw [fin_succAbove_eq_succ (by show i.val + 1 ≤ j + 1; omega)]; rfl
        have h := insertPerm_succAbove i.succ b.succ τ ⟨j + 1, hj⟩
        rw [hp, hbv1] at h; exact congrArg Fin.val h

private lemma bondAvoid_step (r b : ℕ) (hb : b < r) :
    bondAvoid (r + 1) (b + 1) + bondAvoid r b = bondAvoid (r + 1) b := by
  let bf : Fin r := ⟨b, hb⟩
  let A := {σ : Equiv.Perm (Fin (r + 1)) // ∀ v : ℕ, v < b → ¬ hasValueBond σ v}
  have hsplit := nat_card_split (fun σ : A => ¬ hasValueBond σ.val b)
  have hB : Nat.card {σ : A // ¬ hasValueBond σ.val b} = bondAvoid (r + 1) (b + 1) := by
    refine Nat.card_congr
      { toFun := fun ⟨⟨σ, h1⟩, h2⟩ => ⟨σ, fun v hv => by
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hv) with hlt | heq
          · exact h1 v hlt
          · rw [heq]; exact h2⟩
        invFun := fun ⟨σ, h⟩ => ⟨⟨σ, fun v hv => h v (by omega)⟩, h b (by omega)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hC : Nat.card {σ : A // ¬ ¬ hasValueBond σ.val b} = bondAvoid r b := by
    refine Nat.card_congr (Equiv.symm ?_)
    let f : {τ : Equiv.Perm (Fin r) // ∀ v : ℕ, v < b → ¬ hasValueBond τ v} →
        {σ : A // ¬ ¬ hasValueBond σ.val b} :=
      fun ⟨τ, hτ⟩ =>
        ⟨⟨insertPerm (τ.symm bf).succ bf.succ τ, fun v hv => by
            rw [insertPerm_bond_iff bf τ v hv]; exact hτ v hv⟩,
         not_not.mpr ⟨(τ.symm bf).val, by omega, by
            have h1 : (τ.symm bf).succ.succAbove (τ.symm bf) = (τ.symm bf).castSucc :=
              fin_succAbove_eq_castSucc (by simp)
            have h2 : bf.succ.succAbove bf = bf.castSucc :=
              fin_succAbove_eq_castSucc (by simp)
            have h3 := insertPerm_succAbove (τ.symm bf).succ bf.succ τ (τ.symm bf)
            rw [h1, Equiv.apply_symm_apply, h2] at h3
            exact congrArg Fin.val h3,
          congrArg Fin.val (insertPerm_self (τ.symm bf).succ bf.succ τ)⟩⟩
    refine Equiv.ofBijective f ⟨?_, ?_⟩
    · rintro ⟨τ1, _⟩ ⟨τ2, _⟩ heq
      have h1 : insertPerm (τ1.symm bf).succ bf.succ τ1 =
          insertPerm (τ2.symm bf).succ bf.succ τ2 :=
        congrArg (fun x => x.val.val) heq
      have hi_eq : τ1.symm bf = τ2.symm bf := by
        have hv1 := insertPerm_self (τ1.symm bf).succ bf.succ τ1
        have hv2 := insertPerm_self (τ2.symm bf).succ bf.succ τ2
        have heq_app : insertPerm (τ1.symm bf).succ bf.succ τ1 (τ1.symm bf).succ =
            insertPerm (τ2.symm bf).succ bf.succ τ2 (τ1.symm bf).succ :=
          congrArg (fun σ : Equiv.Perm (Fin (r + 1)) => σ (τ1.symm bf).succ) h1
        rw [hv1] at heq_app
        have hpos := (insertPerm (τ2.symm bf).succ bf.succ τ2).injective (heq_app.symm.trans hv2.symm)
        exact Fin.succ_injective _ hpos
      rw [hi_eq] at h1
      exact Subtype.ext (insertPerm_inj (τ2.symm bf).succ bf.succ h1)
    · rintro ⟨⟨σ, hσ⟩, hbond⟩
      obtain ⟨j, hj, hj0, hj1⟩ := not_not.mp hbond
      let i : Fin r := ⟨j, by omega⟩
      have hfix : σ i.succ = bf.succ := Fin.ext hj1
      obtain ⟨τ, hτ⟩ := insertPerm_surj i.succ bf.succ σ hfix
      have hτi : τ i = bf := by
        have h1 : i.succ.succAbove i = i.castSucc := fin_succAbove_eq_castSucc (by simp)
        have h2 := insertPerm_succAbove i.succ bf.succ τ i
        rw [hτ, h1] at h2
        have hval : (bf.succ.succAbove (τ i)).val = b := by rw [← h2]; exact hj0
        by_cases htb : (τ i).val < b + 1
        · rw [fin_succAbove_eq_castSucc htb] at hval; exact Fin.ext (by simpa using hval)
        · rw [fin_succAbove_eq_succ (show bf.succ.val ≤ (τ i).val from Nat.le_of_not_lt htb)] at hval; simp only [Fin.val_succ] at hval; omega
      have hsym : τ.symm bf = i := by rw [← hτi, Equiv.symm_apply_apply]
      refine ⟨⟨τ, fun v hv => by
        rw [← insertPerm_bond_iff bf τ v hv, hsym, hτ]; exact hσ v hv⟩, ?_⟩
      apply Subtype.ext; apply Subtype.ext
      change insertPerm (τ.symm bf).succ bf.succ τ = σ
      rw [hsym, hτ]
  rw [← hB, ← hC, hsplit]; rfl

private lemma bondAvoid_eq_fixedAvoid (r b : ℕ) (hb : b < r) :
    bondAvoid r b = fixedAvoid r b := by
  induction b generalizing r with
  | zero => rw [bondAvoid_zero, fixedAvoid_zero]
  | succ b ih =>
    cases r with
    | zero => omega
    | succ r =>
      have h1 := bondAvoid_step r b (by omega)
      have h2 := fixedAvoid_step r b (by omega)
      rw [ih (r + 1) (by omega), ih r (by omega)] at h1
      omega

private noncomputable def D (r : ℕ) : ℕ := fixedAvoid r r

private lemma D_zero : D 0 = 1 := fixedAvoid_zero 0

private lemma D_one : D 1 = 0 := by
  unfold D fixedAvoid
  have h : IsEmpty {σ : Equiv.Perm (Fin 1) // ∀ i : Fin 1, i.val < 1 → σ i ≠ i} :=
    ⟨fun ⟨σ, hσ⟩ => hσ 0 (by omega) (Subsingleton.elim _ _)⟩
  exact Nat.card_of_isEmpty

private lemma bondAvoid_full (m : ℕ) (hm : 1 ≤ m) :
    bondAvoid m (m - 1) = D m + D (m - 1) := by
  cases m with
  | zero => omega
  | succ m =>
    simp only [Nat.add_sub_cancel]
    rw [bondAvoid_eq_fixedAvoid (m + 1) m (by omega)]
    have := fixedAvoid_step m m (by omega)
    unfold D
    omega

private lemma D_eq_card_der (r : ℕ) :
    D r = Nat.card {σ : Equiv.Perm (Fin r) // ∀ i : Fin r, σ i ≠ i} :=
  Nat.card_congr
    { toFun := fun ⟨σ, h⟩ => ⟨σ, fun i => h i i.isLt⟩
      invFun := fun ⟨σ, h⟩ => ⟨σ, fun i _ => h i⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private lemma D_rec (m : ℕ) : D (m + 2) = (m + 1) * (D (m + 1) + D m) := by
  let T := {σ : Equiv.Perm (Fin (m + 2)) // ∀ i : Fin (m + 2), σ i ≠ i}
  let S (c : Fin (m + 1)) := {σ : T // σ.val 0 = c.succ}
  have hsum : Nat.card T = ∑ c : Fin (m + 1), Nat.card (S c) := by
    have e : (Σ c : Fin (m + 1), S c) ≃ T :=
      { toFun := fun ⟨_, σ⟩ => σ.val
        invFun := fun σ =>
          have hne : σ.val 0 ≠ 0 := σ.property 0
          ⟨(σ.val 0).pred hne, ⟨σ, (Fin.succ_pred _ hne).symm⟩⟩
        left_inv := by
          rintro ⟨c, ⟨σ, hc⟩⟩
          have hli : ∀ (c1 c2 : Fin (m + 1)) (h1 : σ.val 0 = c1.succ) (h2 : σ.val 0 = c2.succ),
              (⟨c1, ⟨σ, h1⟩⟩ : Σ c, S c) = ⟨c2, ⟨σ, h2⟩⟩ := by
            intro c1 c2 h1 h2
            have := Fin.succ_injective _ (h1.symm.trans h2)
            subst this; rfl
          exact hli _ _ _ hc
        right_inv := fun _ => rfl }
    rw [← Nat.card_congr e, Nat.card_sigma]
  have hSc : ∀ c : Fin (m + 1), Nat.card (S c) = D (m + 1) + D m := fun c => by
    have hsp := nat_card_split (fun σ : S c => σ.val.val c.succ ≠ 0)
    have hS1 : Nat.card {σ : S c // σ.val.val c.succ ≠ 0} = D (m + 1) := by
      rw [D_eq_card_der (m + 1)]
      refine Nat.card_congr (Equiv.symm ?_)
      let D1 := {τ : Equiv.Perm (Fin (m + 1)) // ∀ i : Fin (m + 1), τ i ≠ i}
      let f : D1 → {σ : S c // σ.val.val c.succ ≠ 0} := fun ⟨τ, hτ⟩ =>
        let σ := Equiv.swap 0 c.succ * insertPerm 0 0 τ
        have h0 : σ 0 = c.succ := by simp [σ, Equiv.Perm.mul_apply, insertPerm_self]
        have hcs : σ c.succ ≠ 0 := by
          have h2 : insertPerm 0 0 τ c.succ = (τ c).succ := by
            have h1 : (0 : Fin (m + 2)).succAbove c = c.succ := rfl
            rw [← h1, insertPerm_succAbove]; rfl
          simp only [σ, Equiv.Perm.mul_apply, h2]
          intro hsw
          have h3 := congrArg (Equiv.swap (0 : Fin (m + 2)) c.succ) hsw
          simp only [Equiv.swap_apply_self, Equiv.swap_apply_left] at h3
          exact hτ c (Fin.succ_injective _ h3)
        have hder : ∀ x : Fin (m + 2), σ x ≠ x := fun x =>
          Fin.cases (by rw [h0]; exact Fin.succ_ne_zero c) (fun k => by
            have h2 : insertPerm 0 0 τ k.succ = (τ k).succ := by
              have h1 : (0 : Fin (m + 2)).succAbove k = k.succ := rfl
              rw [← h1, insertPerm_succAbove]; rfl
            simp only [σ, Equiv.Perm.mul_apply, h2]
            by_cases htk : τ k = c
            · rw [htk, Equiv.swap_apply_right]; exact (Fin.succ_ne_zero k).symm
            · rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (fun h => htk (Fin.succ_injective _ h))]
              intro hk; exact hτ k (Fin.succ_injective _ hk)) x
        ⟨⟨⟨σ, hder⟩, h0⟩, hcs⟩
      refine Equiv.ofBijective f ⟨?_, ?_⟩
      · rintro ⟨τ1, _⟩ ⟨τ2, _⟩ heq
        exact Subtype.ext (insertPerm_inj 0 0 (mul_left_cancel (congrArg (fun x => x.val.val.val) heq)))
      · rintro ⟨⟨⟨σ, hder⟩, h0⟩, hcs⟩
        let σ' := Equiv.swap 0 c.succ * σ
        have hfix : σ' 0 = 0 := by simp [σ', Equiv.Perm.mul_apply, h0]
        obtain ⟨τ, hτ⟩ := insertPerm_surj 0 0 σ' hfix
        have hτ_der : ∀ k : Fin (m + 1), τ k ≠ k := fun k hk => by
          have h1 : insertPerm 0 0 τ k.succ = (τ k).succ := by
            have : (0 : Fin (m + 2)).succAbove k = k.succ := rfl
            rw [← this, insertPerm_succAbove]; rfl
          rw [hτ, hk] at h1
          have h2 : σ k.succ = Equiv.swap 0 c.succ k.succ := by
            have := congrArg (Equiv.swap 0 c.succ) h1
            simpa [σ'] using this
          by_cases hkc : k = c
          · rw [hkc, Equiv.swap_apply_right] at h2; exact hcs h2
          · rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (fun h => hkc (Fin.succ_injective _ h))] at h2
            exact hder k.succ h2
        refine ⟨⟨τ, hτ_der⟩, ?_⟩
        apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
        change Equiv.swap 0 c.succ * insertPerm 0 0 τ = σ
        rw [hτ]; ext x; simp [σ']
    have hS2 : Nat.card {σ : S c // ¬ σ.val.val c.succ ≠ 0} = D m := by
      rw [D_eq_card_der m]
      refine Nat.card_congr (Equiv.symm ?_)
      let D0 := {τ : Equiv.Perm (Fin m) // ∀ i : Fin m, τ i ≠ i}
      let f : D0 → {σ : S c // ¬ σ.val.val c.succ ≠ 0} := fun ⟨τ, hτ⟩ =>
        let ρ := insertPerm c c τ
        let σ := Equiv.swap 0 c.succ * insertPerm 0 0 ρ
        have h0 : σ 0 = c.succ := by simp [σ, Equiv.Perm.mul_apply, insertPerm_self]
        have hcs : σ c.succ = 0 := by
          have h2 : insertPerm 0 0 ρ c.succ = (ρ c).succ := by
            have h1 : (0 : Fin (m + 2)).succAbove c = c.succ := rfl
            rw [← h1, insertPerm_succAbove]; rfl
          simp [σ, Equiv.Perm.mul_apply, h2, ρ, insertPerm_self]
        have hder : ∀ x : Fin (m + 2), σ x ≠ x := fun x =>
          Fin.cases (by rw [h0]; exact Fin.succ_ne_zero c) (fun k =>
            c.succAboveCases (by rw [hcs]; exact (Fin.succ_ne_zero c).symm) (fun j => by
              have h2 : insertPerm 0 0 ρ (c.succAbove j).succ = (ρ (c.succAbove j)).succ := by
                have h1 : (0 : Fin (m + 2)).succAbove (c.succAbove j) = (c.succAbove j).succ := rfl
                rw [← h1, insertPerm_succAbove]; rfl
              have hρj : ρ (c.succAbove j) = c.succAbove (τ j) := insertPerm_succAbove c c τ j
              have hne_c : c.succAbove (τ j) ≠ c := Fin.succAbove_ne c (τ j)
              simp only [σ, Equiv.Perm.mul_apply, h2, hρj]
              rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (fun h => hne_c (Fin.succ_injective _ h))]
              intro heq; exact hτ j (Fin.succAbove_right_injective (Fin.succ_injective _ heq))) k) x
        ⟨⟨⟨σ, hder⟩, h0⟩, not_not.mpr hcs⟩
      refine Equiv.ofBijective f ⟨?_, ?_⟩
      · rintro ⟨τ1, _⟩ ⟨τ2, _⟩ heq
        exact Subtype.ext (insertPerm_inj c c (insertPerm_inj 0 0
          (mul_left_cancel (congrArg (fun x => x.val.val.val) heq))))
      · rintro ⟨⟨⟨σ, hder⟩, h0⟩, hcs_n⟩
        have hcs : σ c.succ = 0 := not_not.mp hcs_n
        let σ' := Equiv.swap 0 c.succ * σ
        have hfix0 : σ' 0 = 0 := by simp [σ', Equiv.Perm.mul_apply, h0]
        obtain ⟨ρ, hρ⟩ := insertPerm_surj 0 0 σ' hfix0
        have hfixc : ρ c = c := by
          have h1 : (0 : Fin (m + 2)).succAbove c = c.succ := rfl
          have h2 := insertPerm_succAbove 0 0 ρ c
          rw [hρ, h1] at h2
          exact Fin.succ_injective _ (by simpa [σ', Equiv.Perm.mul_apply, hcs] using h2.symm)
        obtain ⟨τ, hτ⟩ := insertPerm_surj c c ρ hfixc
        have hτ_der : ∀ j : Fin m, τ j ≠ j := fun j hj => by
          have hρj : ρ (c.succAbove j) = c.succAbove j := by rw [← hτ, insertPerm_succAbove, hj]
          have h1 : insertPerm 0 0 ρ (c.succAbove j).succ = (ρ (c.succAbove j)).succ := by
            have : (0 : Fin (m + 2)).succAbove (c.succAbove j) = (c.succAbove j).succ := rfl
            rw [← this, insertPerm_succAbove]; rfl
          rw [hρ, hρj] at h1
          have hne_c : c.succAbove j ≠ c := Fin.succAbove_ne c j
          have h2 : σ (c.succAbove j).succ = (c.succAbove j).succ := by
            have := congrArg (Equiv.swap 0 c.succ) h1
            simpa [σ',
              Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (fun h => hne_c (Fin.succ_injective _ h))] using this
          exact hder (c.succAbove j).succ h2
        refine ⟨⟨τ, hτ_der⟩, ?_⟩
        apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
        change Equiv.swap 0 c.succ * insertPerm 0 0 (insertPerm c c τ) = σ
        rw [hτ, hρ]; ext x; simp [σ']
    rw [← hsp, hS1, hS2]
  rw [D_eq_card_der (m + 2), hsum]
  simp_rw [hSc]; simp

private lemma D_sub_mul (n : ℕ) : (D n : ℤ) - (n : ℤ) * (D (n - 1) : ℤ) = (-1 : ℤ) ^ n := by
  induction n with
  | zero => simp [D_zero]
  | succ n ih =>
    cases n with
    | zero => simp [D_one, D_zero]
    | succ m =>
      have hcast : (D (m + 2) : ℤ) = ((m : ℤ) + 1) * ((D (m + 1) : ℤ) + (D m : ℤ)) := by
        exact_mod_cast D_rec m
      simp only [Nat.add_sub_cancel] at ih ⊢
      push_cast at ih ⊢
      rw [hcast, pow_succ]
      linarith

/-- Insert a block of `n - r` fixed points `[a, a + (n - r))` into a permutation `τ` of `Fin r`. -/
private def insBlockFun (n r a : ℕ) (ha : a ≤ r) (hr : r < n) (τ : Equiv.Perm (Fin r))
    (x : Fin n) : Fin n :=
  let k := n - r
  if hx1 : x.val < a then
    if (τ ⟨x.val, by omega⟩).val < a then ⟨(τ ⟨x.val, by omega⟩).val, by omega⟩
    else ⟨(τ ⟨x.val, by omega⟩).val + k, by omega⟩
  else if hx2 : x.val < a + k then x
  else
    if (τ ⟨x.val - k, by omega⟩).val < a then ⟨(τ ⟨x.val - k, by omega⟩).val, by omega⟩
    else ⟨(τ ⟨x.val - k, by omega⟩).val + k, by omega⟩

private lemma insBlockFun_inj (n r a : ℕ) (ha : a ≤ r) (hr : r < n) (τ : Equiv.Perm (Fin r)) :
    Function.Injective (insBlockFun n r a ha hr τ) := by
  set k := n - r
  let emb (y : Fin r) : Fin n :=
    if y.val < a then ⟨y.val, by omega⟩ else ⟨y.val + k, by omega⟩
  have hemb_inj : Function.Injective emb := fun u w h => by
    simp only [emb] at h; split_ifs at h <;> exact Fin.ext (by simp [Fin.ext_iff] at h; omega)
  have hemb_out : ∀ y : Fin r, (emb y).val < a ∨ a + k ≤ (emb y).val := fun y => by
    simp only [emb]; split_ifs <;> dsimp only <;> omega
  have hdef : ∀ x : Fin n, insBlockFun n r a ha hr τ x =
      if hx1 : x.val < a then emb (τ ⟨x.val, by omega⟩)
      else if hx2 : x.val < a + k then x
      else emb (τ ⟨x.val - k, by omega⟩) := fun x => by
    unfold insBlockFun; simp only [emb]; split_ifs <;> rfl
  intro x y hxy
  rw [hdef x, hdef y] at hxy
  split_ifs at hxy with hx1 hx2 hy1 hy2 hy1 hy2
  · exact Fin.ext (by have := congrArg Fin.val (τ.injective (hemb_inj hxy)); dsimp only at this; omega)
  · exfalso; rcases hemb_out (τ ⟨x.val, by omega⟩) with h | h <;> rw [hxy] at h <;> omega
  · exact Fin.ext (by have := congrArg Fin.val (τ.injective (hemb_inj hxy)); dsimp only at this; omega)
  · exfalso; rcases hemb_out (τ ⟨y.val, by omega⟩) with h | h <;> rw [← hxy] at h <;> omega
  · exact hxy
  · exfalso; rcases hemb_out (τ ⟨y.val - k, by omega⟩) with h | h <;> rw [← hxy] at h <;> omega
  · exact Fin.ext (by have := congrArg Fin.val (τ.injective (hemb_inj hxy)); dsimp only at this; omega)
  · exfalso; rcases hemb_out (τ ⟨x.val - k, by omega⟩) with h | h <;> rw [hxy] at h <;> omega
  · exact Fin.ext (by have := congrArg Fin.val (τ.injective (hemb_inj hxy)); dsimp only at this; omega)

private noncomputable def insBlock (n r a : ℕ) (ha : a ≤ r) (hr : r < n) (τ : Equiv.Perm (Fin r)) :
    Equiv.Perm (Fin n) :=
  Equiv.ofBijective (insBlockFun n r a ha hr τ)
    (Finite.injective_iff_bijective.mp (insBlockFun_inj n r a ha hr τ))

private lemma insBlock_val_lt {n r a : ℕ} (ha : a ≤ r) (hr : r < n) (τ : Equiv.Perm (Fin r))
    (x : Fin n) (hx : x.val < a) :
    (insBlock n r a ha hr τ x).val =
      if (τ ⟨x.val, by omega⟩).val < a then (τ ⟨x.val, by omega⟩).val
      else (τ ⟨x.val, by omega⟩).val + (n - r) := by
  change (insBlockFun n r a ha hr τ x).val = _
  unfold insBlockFun; rw [dif_pos hx]; split_ifs <;> rfl

private lemma insBlock_val_mid {n r a : ℕ} (ha : a ≤ r) (hr : r < n) (τ : Equiv.Perm (Fin r))
    (x : Fin n) (h1 : a ≤ x.val) (h2 : x.val < a + (n - r)) :
    insBlock n r a ha hr τ x = x := by
  change insBlockFun n r a ha hr τ x = x
  unfold insBlockFun; rw [dif_neg (by omega), dif_pos h2]

private lemma insBlock_val_gt {n r a : ℕ} (ha : a ≤ r) (hr : r < n) (τ : Equiv.Perm (Fin r))
    (x : Fin n) (hx : a + (n - r) ≤ x.val) :
    (insBlock n r a ha hr τ x).val =
      if (τ ⟨x.val - (n - r), by omega⟩).val < a then (τ ⟨x.val - (n - r), by omega⟩).val
      else (τ ⟨x.val - (n - r), by omega⟩).val + (n - r) := by
  change (insBlockFun n r a ha hr τ x).val = _
  unfold insBlockFun; rw [dif_neg (by omega), dif_neg (by omega)]; split_ifs <;> rfl

private lemma insBlock_fix_iff {n r a : ℕ} (ha : a ≤ r) (hr : r < n) (τ : Equiv.Perm (Fin r))
    (hτ : ∀ i : Fin r, τ i ≠ i) (x : Fin n) :
    insBlock n r a ha hr τ x = x ↔ a ≤ x.val ∧ x.val ≤ a + (n - r) - 1 := by
  by_cases h1 : x.val < a
  · constructor
    · intro h
      have hv := congrArg Fin.val h
      rw [insBlock_val_lt ha hr τ x h1] at hv
      split_ifs at hv with hlt
      · exact (hτ ⟨x.val, by omega⟩ (Fin.ext hv)).elim
      · omega
    · intro ⟨ha1, _⟩; omega
  · by_cases h2 : x.val < a + (n - r)
    · exact ⟨fun _ => ⟨by omega, by omega⟩, fun _ => insBlock_val_mid ha hr τ x (by omega) h2⟩
    · constructor
      · intro h
        have hv := congrArg Fin.val h
        rw [insBlock_val_gt ha hr τ x (by omega)] at hv
        split_ifs at hv with hlt
        · omega
        · exact (hτ ⟨x.val - (n - r), by omega⟩ (Fin.ext (by dsimp only; omega))).elim
      · intro ⟨_, ha2⟩; omega

private lemma fixedBlock_eq_sum (n : ℕ) :
    fixedBlock n = ∑ r ∈ Finset.range n, ((r : ℤ) + 1) * (D r : ℤ) := by
  let S := {σ : Equiv.Perm (Fin n) // HasOneFixedRun σ}
  let Idx := Σ r : Fin n, Fin (r.val + 1) × {τ : Equiv.Perm (Fin r.val) // ∀ i : Fin r.val, τ i ≠ i}
  let f : Idx → S := fun ⟨r, a, τ, hτ⟩ =>
    ⟨insBlock n r.val a.val (by omega) r.isLt τ,
      a.val, a.val + (n - r.val) - 1, by omega, by omega,
      insBlock_fix_iff (by omega) r.isLt τ hτ⟩
  have heq : Nat.card Idx = Nat.card S := by
    refine Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
    · rintro ⟨r1, a1, τ1, hτ1⟩ ⟨r2, a2, τ2, hτ2⟩ hfeq
      have hσ : insBlock n r1.val a1.val (by omega) r1.isLt τ1 =
          insBlock n r2.val a2.val (by omega) r2.isLt τ2 := congrArg Subtype.val hfeq
      have hiff : ∀ x : Fin n,
          (a1.val ≤ x.val ∧ x.val ≤ a1.val + (n - r1.val) - 1) ↔
          (a2.val ≤ x.val ∧ x.val ≤ a2.val + (n - r2.val) - 1) := fun x => by
        rw [← insBlock_fix_iff (by omega) r1.isLt τ1 hτ1 x, hσ,
          insBlock_fix_iff (by omega) r2.isLt τ2 hτ2 x]
      have h1r := r1.isLt; have h2r := r2.isLt; have h1a := a1.isLt; have h2a := a2.isLt
      have ha1 := (hiff ⟨a1.val, by omega⟩).mp ⟨le_rfl, by dsimp only; omega⟩
      have ha2 := (hiff ⟨a2.val, by omega⟩).mpr ⟨le_rfl, by dsimp only; omega⟩
      dsimp only at ha1 ha2
      have hb1 := (hiff ⟨a1.val + (n - r1.val) - 1, by omega⟩).mp ⟨by dsimp only; omega, le_rfl⟩
      have hb2 := (hiff ⟨a2.val + (n - r2.val) - 1, by omega⟩).mpr ⟨by dsimp only; omega, le_rfl⟩
      dsimp only at hb1 hb2
      have hr_eq : r1 = r2 := Fin.ext (by omega)
      subst hr_eq
      have ha_eq : a1 = a2 := Fin.ext (by omega)
      subst ha_eq
      have hτ_eq : τ1 = τ2 := by
        ext j
        by_cases hj : j.val < a1.val
        · have hx := congrArg (fun σ => (σ ⟨j.val, by omega⟩).val) hσ
          rw [insBlock_val_lt (by omega) r1.isLt τ1 _ hj,
            insBlock_val_lt (by omega) r1.isLt τ2 _ hj] at hx
          have hj_eq : (⟨j.val, by omega⟩ : Fin r1.val) = j := Fin.ext rfl
          simp only [hj_eq] at hx
          have := (τ1 j).isLt; have := (τ2 j).isLt; split_ifs at hx <;> omega
        · have hx := congrArg (fun σ => (σ ⟨j.val + (n - r1.val), by omega⟩).val) hσ
          rw [insBlock_val_gt (by omega) r1.isLt τ1 _ (by dsimp only; omega),
            insBlock_val_gt (by omega) r1.isLt τ2 _ (by dsimp only; omega)] at hx
          have hsub : (⟨j.val + (n - r1.val) - (n - r1.val), by omega⟩ : Fin r1.val) = j :=
            Fin.ext (by dsimp only; omega)
          have := (τ1 j).isLt; have := (τ2 j).isLt; dsimp only at hx; simp only [hsub] at hx; split_ifs at hx <;> omega
      subst hτ_eq; rfl
    · rintro ⟨σ, a, b, hab, hbn, hfix⟩
      set k := b - a + 1
      set r := n - k
      have hr_lt : r < n := by omega
      have ha_le : a ≤ r := by omega
      let emb (j : Fin r) : Fin n :=
        if j.val < a then ⟨j.val, by omega⟩ else ⟨j.val + k, by omega⟩
      have hne_fix : ∀ j : Fin r, σ (emb j) ≠ emb j := fun j hj => by
        have h := (hfix (emb j)).mp hj
        simp only [emb] at h; split_ifs at h <;> dsimp only at h <;> omega
      have hσ_out : ∀ j : Fin r, (σ (emb j)).val < a ∨ b < (σ (emb j)).val := fun j => by
        by_contra hnot
        exact hne_fix j (σ.injective ((hfix (σ (emb j))).mpr (by omega)))
      let proj (x : Fin n) (hx : x.val < a ∨ b < x.val) : Fin r :=
        if h : x.val < a then ⟨x.val, by omega⟩ else ⟨x.val - k, by omega⟩
      have hemb_proj : ∀ (x : Fin n) (hx : x.val < a ∨ b < x.val), emb (proj x hx) = x :=
        fun x hx => by
          by_cases h1 : x.val < a
          · simp only [emb, proj, dif_pos h1, if_pos h1]
          · simp only [emb, proj, dif_neg h1, if_neg (by omega : ¬ x.val - k < a)]
            exact Fin.ext (by dsimp only; omega)
      let τFun (j : Fin r) : Fin r := proj (σ (emb j)) (hσ_out j)
      have hτ_inj : Function.Injective τFun := fun u w huw => by
        have h1 := congrArg emb huw
        simp only [τFun, hemb_proj] at h1
        have h2 := σ.injective h1
        simp only [emb] at h2; split_ifs at h2 <;> exact Fin.ext (by simp [Fin.ext_iff] at h2; omega)
      let τ : Equiv.Perm (Fin r) := Equiv.ofBijective τFun (Finite.injective_iff_bijective.mp hτ_inj)
      have hτ_der : ∀ j : Fin r, τ j ≠ j := fun j hj => by
        have h := congrArg emb hj
        change emb (τFun j) = emb j at h
        dsimp only [τFun] at h
        rw [hemb_proj (σ (emb j)) (hσ_out j)] at h
        exact hne_fix j h
      refine ⟨⟨⟨r, hr_lt⟩, ⟨a, Nat.lt_succ_of_le ha_le⟩, τ, hτ_der⟩, ?_⟩
      apply Subtype.ext; ext x
      change (insBlock n r a ha_le hr_lt τ x).val = (σ x).val
      have hkr : n - r = k := by omega
      by_cases h1 : x.val < a
      · rw [insBlock_val_lt ha_le hr_lt τ x h1, hkr]
        have heq_t : τ ⟨x.val, by omega⟩ = proj (σ ⟨x.val, by omega⟩) (by
          have := hσ_out ⟨x.val, by omega⟩
          have he : emb ⟨x.val, by omega⟩ = x := by simp [emb, h1]
          rwa [he] at this) := by
          change proj (σ (emb ⟨x.val, by omega⟩)) (hσ_out ⟨x.val, by omega⟩) = _
          have he : emb ⟨x.val, by omega⟩ = x := by simp [emb, h1]
          simp only [he]
        have hxo : (σ x).val < a ∨ b < (σ x).val := by
          have := hσ_out ⟨x.val, by omega⟩
          have he : emb ⟨x.val, by omega⟩ = x := by simp [emb, h1]
          rwa [he] at this
        have heq_t' : τ ⟨x.val, by omega⟩ = proj (σ x) hxo := by
          change proj (σ (emb ⟨x.val, by omega⟩)) (hσ_out ⟨x.val, by omega⟩) = _
          have hfin : ∀ (y1 y2 : Fin n) (hy1 : y1.val < a ∨ b < y1.val) (hy2 : y2.val < a ∨ b < y2.val),
              y1 = y2 → proj y1 hy1 = proj y2 hy2 := by rintro y _ hy1 hy2 rfl; rfl
          exact hfin _ _ (hσ_out ⟨x.val, by omega⟩) hxo (congrArg σ (by simp [emb, h1]))
        rw [heq_t']
        by_cases hlt : (σ x).val < a
        · simp only [proj, dif_pos hlt]; split_ifs <;> omega
        · simp only [proj, dif_neg hlt]; split_ifs <;> omega
      · by_cases h2 : x.val < a + k
        · rw [insBlock_val_mid ha_le hr_lt τ x (by omega) (by omega)]
          exact congrArg Fin.val ((hfix x).mpr ⟨by omega, by omega⟩).symm
        · have hgt := insBlock_val_gt ha_le hr_lt τ x (by omega)
          have he_x : emb ⟨x.val - k, by omega⟩ = x := by
            simp only [emb, if_neg (by omega : ¬ x.val - k < a)]; exact Fin.ext (by dsimp only; omega)
          have hxo : (σ x).val < a ∨ b < (σ x).val := by
            have := hσ_out ⟨x.val - k, by omega⟩; rwa [he_x] at this
          have heq_t : τ ⟨x.val - k, by omega⟩ = proj (σ x) hxo := by
            change proj (σ (emb ⟨x.val - k, by omega⟩)) (hσ_out ⟨x.val - k, by omega⟩) = _
            have hfin : ∀ (y1 y2 : Fin n) (hy1 : y1.val < a ∨ b < y1.val) (hy2 : y2.val < a ∨ b < y2.val),
                y1 = y2 → proj y1 hy1 = proj y2 hy2 := by rintro y _ hy1 hy2 rfl; rfl
            exact hfin _ _ (hσ_out ⟨x.val - k, by omega⟩) hxo (congrArg σ he_x)
          have heqx : (⟨x.val - (n - r), by omega⟩ : Fin r) = ⟨x.val - k, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          have hgt' : (insBlock n r a ha_le hr_lt τ x).val =
              if (τ ⟨x.val - k, by omega⟩).val < a then (τ ⟨x.val - k, by omega⟩).val
              else (τ ⟨x.val - k, by omega⟩).val + k := by
            rw [hgt, heqx, hkr]
          rw [hgt', heq_t]
          by_cases hlt : (σ x).val < a
          · simp only [proj, dif_pos hlt]; split_ifs <;> omega
          · simp only [proj, dif_neg hlt]; split_ifs <;> omega
  unfold fixedBlock
  have hcast : Nat.card S = ∑ r ∈ Finset.range n, (r + 1) * D r := by
    rw [← heq, Nat.card_sigma]
    simp only [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin _), Fintype.card_fin, ← D_eq_card_der]
    exact Fin.sum_univ_eq_sum_range (fun r => (r + 1) * D r) n
  exact_mod_cast hcast

/-- Expand position `a` of `τ ∈ Perm (Fin m)` into a consecutive rise block of length `n - m + 1`
covering values `[τ a, τ a + (n - m)]`. -/
private def expandRunFun (n m : ℕ) (hm1 : 1 ≤ m) (hmn : m < n) (a : Fin m)
    (τ : Equiv.Perm (Fin m)) (x : Fin n) : Fin n :=
  let k := n - m
  let v := (τ a).val
  if hx1 : x.val < a.val then
    if (τ ⟨x.val, by omega⟩).val < v then ⟨(τ ⟨x.val, by omega⟩).val, by omega⟩
    else ⟨(τ ⟨x.val, by omega⟩).val + k, by omega⟩
  else if hx2 : x.val ≤ a.val + k then
    ⟨v + (x.val - a.val), by omega⟩
  else
    if (τ ⟨x.val - k, by omega⟩).val < v then ⟨(τ ⟨x.val - k, by omega⟩).val, by omega⟩
    else ⟨(τ ⟨x.val - k, by omega⟩).val + k, by omega⟩

private lemma expandRunFun_inj (n m : ℕ) (hm1 : 1 ≤ m) (hmn : m < n) (a : Fin m)
    (τ : Equiv.Perm (Fin m)) :
    Function.Injective (expandRunFun n m hm1 hmn a τ) := by
  set k := n - m
  set v := (τ a).val
  let ev (y : Fin m) : Fin n :=
    if y.val < v then ⟨y.val, by omega⟩ else ⟨y.val + k, by omega⟩
  have hev_inj : Function.Injective ev := fun u w h => by
    simp only [ev] at h; split_ifs at h <;> exact Fin.ext (by simp [Fin.ext_iff] at h; omega)
  have hev_out : ∀ y : Fin m, y ≠ τ a → (ev y).val < v ∨ v + k < (ev y).val := fun y hy => by
    have hne : y.val ≠ v := fun h => hy (Fin.ext h)
    simp only [ev]; split_ifs <;> dsimp only <;> omega
  have hdef : ∀ x : Fin n, expandRunFun n m hm1 hmn a τ x =
      if hx1 : x.val < a.val then ev (τ ⟨x.val, by omega⟩)
      else if hx2 : x.val ≤ a.val + k then ⟨v + (x.val - a.val), by omega⟩
      else ev (τ ⟨x.val - k, by omega⟩) := fun x => by
    unfold expandRunFun; simp only [ev]; split_ifs <;> rfl
  intro x y hxy
  rw [hdef x, hdef y] at hxy
  split_ifs at hxy with hx1 hx2 hy1 hy2 hy1 hy2
  · exact Fin.ext (by have := congrArg Fin.val (τ.injective (hev_inj hxy)); dsimp only at this; omega)
  · exfalso
    have hne : τ ⟨x.val, by omega⟩ ≠ τ a := fun h => by
      have := congrArg Fin.val (τ.injective h); dsimp only at this; omega
    rcases hev_out _ hne with h | h <;> rw [hxy] at h <;> dsimp only at h <;> omega
  · exact Fin.ext (by have := congrArg Fin.val (τ.injective (hev_inj hxy)); dsimp only at this; omega)
  · exfalso
    have hne : τ ⟨y.val, by omega⟩ ≠ τ a := fun h => by
      have := congrArg Fin.val (τ.injective h); dsimp only at this; omega
    rcases hev_out _ hne with h | h <;> rw [← hxy] at h <;> dsimp only at h <;> omega
  · exact Fin.ext (by have := congrArg Fin.val hxy; dsimp only at this; omega)
  · exfalso
    have hne : τ ⟨y.val - k, by omega⟩ ≠ τ a := fun h => by
      have := congrArg Fin.val (τ.injective h); dsimp only at this; omega
    rcases hev_out _ hne with h | h <;> rw [← hxy] at h <;> dsimp only at h <;> omega
  · exact Fin.ext (by have := congrArg Fin.val (τ.injective (hev_inj hxy)); dsimp only at this; omega)
  · exfalso
    have hne : τ ⟨x.val - k, by omega⟩ ≠ τ a := fun h => by
      have := congrArg Fin.val (τ.injective h); dsimp only at this; omega
    rcases hev_out _ hne with h | h <;> rw [hxy] at h <;> dsimp only at h <;> omega
  · exact Fin.ext (by have := congrArg Fin.val (τ.injective (hev_inj hxy)); dsimp only at this; omega)

private noncomputable def expandRun (n m : ℕ) (hm1 : 1 ≤ m) (hmn : m < n) (a : Fin m)
    (τ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (expandRunFun n m hm1 hmn a τ)
    (Finite.injective_iff_bijective.mp (expandRunFun_inj n m hm1 hmn a τ))

private lemma expandRun_val_lt {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m < n) (a : Fin m)
    (τ : Equiv.Perm (Fin m)) (x : ℕ) (hx : x < a.val) :
    (expandRun n m hm1 hmn a τ ⟨x, by omega⟩).val =
      if (τ ⟨x, by omega⟩).val < (τ a).val then (τ ⟨x, by omega⟩).val
      else (τ ⟨x, by omega⟩).val + (n - m) := by
  change (expandRunFun n m hm1 hmn a τ ⟨x, by omega⟩).val = _
  unfold expandRunFun; dsimp only; rw [dif_pos hx]; split_ifs <;> rfl

private lemma expandRun_val_mid {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m < n) (a : Fin m)
    (τ : Equiv.Perm (Fin m)) (x : ℕ) (h1 : a.val ≤ x) (h2 : x ≤ a.val + (n - m)) :
    (expandRun n m hm1 hmn a τ ⟨x, by omega⟩).val = (τ a).val + (x - a.val) := by
  change (expandRunFun n m hm1 hmn a τ ⟨x, by omega⟩).val = _
  unfold expandRunFun; dsimp only; rw [dif_neg (by omega), dif_pos h2]

private lemma expandRun_val_gt {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m < n) (a : Fin m)
    (τ : Equiv.Perm (Fin m)) (x : ℕ) (h1 : a.val + (n - m) < x) (h2 : x < n) :
    (expandRun n m hm1 hmn a τ ⟨x, h2⟩).val =
      if (τ ⟨x - (n - m), by omega⟩).val < (τ a).val then (τ ⟨x - (n - m), by omega⟩).val
      else (τ ⟨x - (n - m), by omega⟩).val + (n - m) := by
  change (expandRunFun n m hm1 hmn a τ ⟨x, h2⟩).val = _
  unfold expandRunFun; dsimp only; rw [dif_neg (by omega), dif_neg (by omega)]; split_ifs <;> rfl

private lemma expandRun_rise_iff {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m < n) (a : Fin m)
    (τ : Equiv.Perm (Fin m)) (hτ : ∀ v : ℕ, v < m - 1 → ¬ hasValueBond τ v)
    (i : ℕ) (hi : i + 1 < n) :
    isUnitRise (expandRun n m hm1 hmn a τ) i ↔ a.val ≤ i ∧ i < a.val + (n - m) := by
  set k := n - m
  set v := (τ a).val
  have hlt := fun x hx => expandRun_val_lt hm1 hmn a τ x hx
  have hmid := fun x h1 h2 => expandRun_val_mid hm1 hmn a τ x h1 h2
  have hgt := fun x h1 h2 => expandRun_val_gt hm1 hmn a τ x h1 h2
  constructor
  · rintro ⟨_, hri⟩
    by_contra hnot
    have h4 : i + 1 < a.val ∨ i + 1 = a.val ∨ i = a.val + k ∨ a.val + k < i := by omega
    rcases h4 with hL | hBL | hBR | hR
    · rw [hlt (i + 1) hL, hlt i (by omega)] at hri
      have hne_lt : (τ ⟨i, by omega⟩).val ≠ (τ a).val := fun h => by
        have := congrArg Fin.val (τ.injective (Fin.ext h)); dsimp only at this; omega
      have hne_lt1 : (τ ⟨i + 1, by omega⟩).val ≠ (τ a).val := fun h => by
        have := congrArg Fin.val (τ.injective (Fin.ext h)); dsimp only at this; omega
      have hbd : (τ ⟨i, by omega⟩).val < m - 1 ∧ (τ ⟨i + 1, by omega⟩).val = (τ ⟨i, by omega⟩).val + 1 := by
        split_ifs at hri <;> omega
      exact hτ _ hbd.1 ⟨i, by omega, rfl, hbd.2⟩
    · rw [hmid (i + 1) (by omega) (by omega), hlt i (by omega)] at hri
      have hta : (τ ⟨i + 1, by omega⟩).val = (τ a).val := by
        have : (⟨i + 1, by omega⟩ : Fin m) = a := Fin.ext hBL; rw [this]
      have hbd : (τ ⟨i, by omega⟩).val < m - 1 ∧ (τ ⟨i + 1, by omega⟩).val = (τ ⟨i, by omega⟩).val + 1 := by
        rw [hta]; split_ifs at hri <;> omega
      exact hτ _ hbd.1 ⟨i, by omega, rfl, hbd.2⟩
    · rw [hgt (i + 1) (by omega) hi, hmid i (by omega) (by omega)] at hri
      have hsub : (⟨i + 1 - k, by omega⟩ : Fin m) = ⟨a.val + 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      have h1 : (τ ⟨i + 1 - k, by omega⟩).val = (τ ⟨a.val + 1, by omega⟩).val := by rw [hsub]
      rw [h1] at hri
      have hbd : (τ a).val < m - 1 ∧ (τ ⟨a.val + 1, by omega⟩).val = (τ a).val + 1 := by
        have hltm := (τ ⟨a.val + 1, by omega⟩).isLt
        split_ifs at hri <;> omega
      exact hτ _ hbd.1 ⟨a.val, by omega, rfl, hbd.2⟩
    · rw [hgt (i + 1) (by omega) hi, hgt i hR (by omega)] at hri
      have hsub : (⟨i + 1 - k, by omega⟩ : Fin m) = ⟨i - k + 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      have h1 : (τ ⟨i + 1 - k, by omega⟩).val = (τ ⟨i - k + 1, by omega⟩).val := by rw [hsub]
      rw [h1] at hri
      have hbd : (τ ⟨i - (n - m), by omega⟩).val < m - 1 ∧ (τ ⟨i - k + 1, by omega⟩).val = (τ ⟨i - (n - m), by omega⟩).val + 1 := by
        have hltm := (τ ⟨i - k + 1, by omega⟩).isLt
        have hlt0 := (τ ⟨i - (n - m), by omega⟩).isLt
        have hka : (τ a).val < m := (τ a).isLt
        split_ifs at hri <;> omega
      exact hτ _ hbd.1 ⟨i - (n - m), by omega, rfl, hbd.2⟩
  · intro ⟨ha1, ha2⟩
    exact ⟨hi, by rw [hmid (i + 1) (by omega) (by omega), hmid i ha1 (by omega)]; omega⟩

private lemma a_eq_sum (n : ℕ) (_hn : 2 ≤ n) :
    a n = ∑ m ∈ Finset.Ico 1 n, (m : ℤ) * (bondAvoid m (m - 1) : ℤ) := by
  let S := {σ : Equiv.Perm (Fin n) // HasOneRiseRun σ}
  let Idx := Σ m : {m : ℕ // m ∈ Finset.Ico 1 n},
    Fin m.val × {τ : Equiv.Perm (Fin m.val) // ∀ v : ℕ, v < m.val - 1 → ¬ hasValueBond τ v}
  let f : Idx → S := fun ⟨⟨m, hm⟩, a, τ, hτ⟩ =>
    have hm' := Finset.mem_Ico.mp hm
    ⟨expandRun n m hm'.1 hm'.2 a τ, a.val, a.val + (n - m), by have := hm'.1; have := hm'.2; omega, by have ha : a.val < m := a.isLt; have := hm'.2; omega,
      expandRun_rise_iff hm'.1 hm'.2 a τ hτ⟩
  have heq_card : Nat.card Idx = Nat.card S := by
    refine Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
    · rintro ⟨⟨m1, hm1⟩, a1, τ1, hτ1⟩ ⟨⟨m2, hm2⟩, a2, τ2, hτ2⟩ hfeq
      have hm1' := Finset.mem_Ico.mp hm1
      have hm2' := Finset.mem_Ico.mp hm2
      have hσ : expandRun n m1 hm1'.1 hm1'.2 a1 τ1 = expandRun n m2 hm2'.1 hm2'.2 a2 τ2 :=
        congrArg Subtype.val hfeq
      have hiff : ∀ i : ℕ, i + 1 < n →
          (a1.val ≤ i ∧ i < a1.val + (n - m1) ↔ a2.val ≤ i ∧ i < a2.val + (n - m2)) := fun i hi => by
        rw [← expandRun_rise_iff hm1'.1 hm1'.2 a1 τ1 hτ1 i hi, hσ,
          expandRun_rise_iff hm2'.1 hm2'.2 a2 τ2 hτ2 i hi]
      have := hm1'.1; have := hm1'.2; have := hm2'.1; have := hm2'.2; have h1a : a1.val < m1 := a1.isLt; have h2a : a2.val < m2 := a2.isLt
      have ha1 := (hiff a1.val (by dsimp only; omega)).mp ⟨le_rfl, by dsimp only; omega⟩
      have ha2 := (hiff a2.val (by dsimp only; omega)).mpr ⟨le_rfl, by dsimp only; omega⟩
      have hb1 := (hiff (a1.val + (n - m1) - 1) (by dsimp only; omega)).mp ⟨by dsimp only; omega, by dsimp only; omega⟩
      have hb2 := (hiff (a2.val + (n - m2) - 1) (by dsimp only; omega)).mpr ⟨by dsimp only; omega, by dsimp only; omega⟩
      have hm_eq : m1 = m2 := by omega
      subst hm_eq
      have ha_eq : a1 = a2 := Fin.ext (by omega)
      subst ha_eq
      have hv_eq : (τ1 a1).val = (τ2 a1).val := by
        have hx := congrArg (fun σ => (σ ⟨a1.val, by have := hm1'.2; have := a1.isLt; omega⟩).val) hσ
        rw [expandRun_val_mid hm1'.1 hm1'.2 a1 τ1 a1.val le_rfl (Nat.le_add_right _ _),
          expandRun_val_mid hm1'.1 hm1'.2 a1 τ2 a1.val le_rfl (Nat.le_add_right _ _)] at hx
        omega
      have hτ_eq : τ1 = τ2 := by
        ext j
        by_cases hja : j = a1
        · subst hja; exact hv_eq
        · have := hm1'.2; have hjlt : j.val < m1 := j.isLt
          by_cases hlt : j.val < a1.val
          · have hx := congrArg (fun σ => (σ ⟨j.val, by omega⟩).val) hσ
            rw [expandRun_val_lt hm1'.1 hm1'.2 a1 τ1 j.val hlt,
              expandRun_val_lt hm1'.1 hm1'.2 a1 τ2 j.val hlt, hv_eq] at hx
            have hj_eq : (⟨j.val, by omega⟩ : Fin m1) = j := Fin.ext rfl
            simp only [hj_eq] at hx
            have h1lt := (τ1 j).isLt
            have h2lt := (τ2 j).isLt
            split_ifs at hx <;> omega
          · have hgt : a1.val < j.val := by
              have : j.val ≠ a1.val := fun h => hja (Fin.ext h); omega
            have hx := congrArg (fun σ => (σ ⟨j.val + (n - m1), by omega⟩).val) hσ
            rw [expandRun_val_gt hm1'.1 hm1'.2 a1 τ1 (j.val + (n - m1)) (Nat.add_lt_add_right hgt _) (by omega),
              expandRun_val_gt hm1'.1 hm1'.2 a1 τ2 (j.val + (n - m1)) (Nat.add_lt_add_right hgt _) (by omega), hv_eq] at hx
            have hfj : (⟨j.val + (n - m1) - (n - m1), by omega⟩ : Fin m1) = j :=
              Fin.ext (by dsimp only; omega)
            simp only [hfj] at hx; split_ifs at hx <;> omega
      subst hτ_eq; rfl
    · rintro ⟨σ, a, b, hab, hbn, hrise⟩
      set k := b - a
      set m := n - k
      have hm1 : 1 ≤ m := by omega
      have hmn : m < n := by omega
      have hm : m ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨hm1, hmn⟩
      set v := (σ ⟨a, by omega⟩).val
      have hrun_val : ∀ (x : ℕ) (_ : a ≤ x) (_ : x ≤ b), (σ ⟨x, by omega⟩).val = v + (x - a) := by
        intro x hax hxb
        induction x with
        | zero => simp [show a = 0 by omega, v]
        | succ x ih =>
          by_cases hxa : x + 1 = a
          · subst hxa; simp [v]
          · obtain ⟨_, hrx⟩ := (hrise x (by omega)).mpr ⟨by omega, by omega⟩
            have hprev := ih (by omega) (by omega)
            omega
      have hvb : v + k < n := by
        have := (σ ⟨b, hbn⟩).isLt
        rw [hrun_val b hab.le le_rfl] at this; exact this
      let emb (j : Fin m) : Fin n :=
        if j.val ≤ a then ⟨j.val, by omega⟩ else ⟨j.val + k, by omega⟩
      have hσ_emb : ∀ j : Fin m, j.val ≠ a → (σ (emb j)).val < v ∨ v + k < (σ (emb j)).val := by
        intro j hja; by_contra hnot
        let t := a + ((σ (emb j)).val - v)
        have ht : (σ ⟨t, by omega⟩).val = (σ (emb j)).val := by
          rw [hrun_val t (by omega) (by omega)]; omega
        have he := σ.injective (Fin.ext ht)
        simp only [emb] at he; split_ifs at he <;> simp [Fin.ext_iff] at he <;> omega
      let τFun (j : Fin m) : Fin m :=
        if h : (σ (emb j)).val < v then ⟨(σ (emb j)).val, by omega⟩
        else if h2 : (σ (emb j)).val ≤ v + k then ⟨v, by omega⟩
        else ⟨(σ (emb j)).val - k, by omega⟩
      have hτ_a : τFun ⟨a, by omega⟩ = ⟨v, by omega⟩ := by
        have h1 : emb ⟨a, by omega⟩ = ⟨a, by omega⟩ := by simp [emb]
        simp only [τFun, h1, show (σ ⟨a, by omega⟩).val = v from rfl, lt_irrefl, ↓reduceDIte,
          show v ≤ v + k by omega]
      have hlift : ∀ j : Fin m,
          (if (τFun j).val < v then (τFun j).val else (τFun j).val + k) =
            if j.val = a then v + k else (σ (emb j)).val := fun j => by
        by_cases hja : j.val = a
        · have hf : j = ⟨a, by omega⟩ := Fin.ext hja
          rw [hf, hτ_a]; simp
        · simp only [if_neg hja, τFun]
          rcases hσ_emb j hja with h1 | h2
          · rw [dif_pos h1]; dsimp only; rw [if_pos h1]
          · rw [dif_neg (by omega), dif_neg (by omega)]; dsimp only
            rw [if_neg (by omega)]; omega
      have hτ_inj : Function.Injective τFun := fun u w huw => by
        have hl := congrArg (fun y : Fin m => if y.val < v then y.val else y.val + k) huw
        rw [hlift u, hlift w] at hl
        by_cases hu : u.val = a <;> by_cases hw : w.val = a
        · exact Fin.ext (by omega)
        · exfalso; simp only [if_pos hu, if_neg hw] at hl
          rcases hσ_emb w hw with h1 | h2 <;> omega
        · exfalso; simp only [if_neg hu, if_pos hw] at hl
          rcases hσ_emb u hu with h1 | h2 <;> omega
        · simp only [if_neg hu, if_neg hw] at hl
          have he := σ.injective (Fin.ext hl)
          simp only [emb] at he; split_ifs at he <;> exact Fin.ext (by simp [Fin.ext_iff] at he; omega)
      let τ : Equiv.Perm (Fin m) := Equiv.ofBijective τFun (Finite.injective_iff_bijective.mp hτ_inj)
      have hτ_val : ∀ j : Fin m, (τ j).val = (τFun j).val := fun _ => rfl
      have hτ_avoid : ∀ u : ℕ, u < m - 1 → ¬ hasValueBond τ u := by
        intro u _ ⟨j, hj, hj0, hj1⟩
        rw [hτ_val] at hj0 hj1
        have htri : j + 1 < a ∨ j + 1 = a ∨ j = a ∨ a < j := by omega
        rcases htri with hL | hBL | hBR | hR
        · have hl0 := hlift ⟨j, by omega⟩
          have hl1 := hlift ⟨j + 1, hj⟩
          have he0 : emb ⟨j, by omega⟩ = ⟨j, by omega⟩ := by simp [emb, show j ≤ a by omega]
          have he1 : emb ⟨j + 1, hj⟩ = ⟨j + 1, by omega⟩ := by simp [emb, show j + 1 ≤ a by omega]
          dsimp only at hl0 hl1
          rw [he0, hj0, if_neg (by omega : ¬ j = a)] at hl0
          rw [he1, hj1, if_neg (by omega : ¬ j + 1 = a)] at hl1
          have hris : isUnitRise σ j := ⟨by omega, by
            by_cases huv : u + 1 < v
            · rw [if_pos (by omega : u < v)] at hl0; rw [if_pos huv] at hl1; omega
            · by_cases heqv : u + 1 = v
              · have := hσ_emb ⟨j + 1, hj⟩ (by dsimp only; omega); rw [he1] at this
                rw [if_pos (by omega : u < v)] at hl0; rw [if_neg (by omega : ¬ u + 1 < v)] at hl1
                rcases this with h | h <;> omega
              · rw [if_neg (by omega : ¬ u < v)] at hl0; rw [if_neg (by omega : ¬ u + 1 < v)] at hl1; omega⟩
          have := (hrise j (by omega)).mp hris; omega
        · have hl0 := hlift ⟨j, by omega⟩
          have he0 : emb ⟨j, by omega⟩ = ⟨j, by omega⟩ := by simp [emb, show j ≤ a by omega]
          dsimp only at hl0; rw [he0, hj0, if_neg (by omega : ¬ j = a)] at hl0
          have htv : u + 1 = v := by
            have hf : (⟨j + 1, hj⟩ : Fin m) = ⟨a, by omega⟩ := Fin.ext hBL
            rw [hf, hτ_a] at hj1; exact hj1.symm
          have hris : isUnitRise σ j := ⟨by omega, by
            rw [if_pos (by omega : u < v)] at hl0
            have hf : (⟨j + 1, by omega⟩ : Fin n) = ⟨a, by omega⟩ := Fin.ext hBL
            rw [hf]; change v = _; omega⟩
          have := (hrise j (by omega)).mp hris; omega
        · have hl1 := hlift ⟨j + 1, hj⟩
          have he1 : emb ⟨j + 1, hj⟩ = ⟨j + 1 + k, by omega⟩ := by simp [emb, show ¬ j + 1 ≤ a by omega]
          dsimp only at hl1; rw [he1, hj1, if_neg (by omega : ¬ j + 1 = a)] at hl1
          have htv : u = v := by
            have hf : (⟨j, by omega⟩ : Fin m) = ⟨a, by omega⟩ := Fin.ext hBR
            rw [hf, hτ_a] at hj0; exact hj0.symm
          have hris : isUnitRise σ b := ⟨by omega, by
            rw [if_neg (by omega : ¬ u + 1 < v)] at hl1
            have hbv : (σ ⟨b, hbn⟩).val = v + k := by rw [hrun_val b hab.le le_rfl]
            have hf : (⟨b + 1, by omega⟩ : Fin n) = ⟨j + 1 + k, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hbv, hf]; omega⟩
          have := (hrise b (by omega)).mp hris; omega
        · have hl0 := hlift ⟨j, by omega⟩
          have hl1 := hlift ⟨j + 1, hj⟩
          have he0 : emb ⟨j, by omega⟩ = ⟨j + k, by omega⟩ := by simp [emb, show ¬ j ≤ a by omega]
          have he1 : emb ⟨j + 1, hj⟩ = ⟨j + 1 + k, by omega⟩ := by simp [emb, show ¬ j + 1 ≤ a by omega]
          dsimp only at hl0 hl1
          rw [he0, hj0, if_neg (by omega : ¬ j = a)] at hl0
          rw [he1, hj1, if_neg (by omega : ¬ j + 1 = a)] at hl1
          have hris : isUnitRise σ (j + k) := ⟨by omega, by
            have hf : (⟨j + k + 1, by omega⟩ : Fin n) = ⟨j + 1 + k, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hf]
            by_cases huv : u + 1 < v
            · rw [if_pos (by omega : u < v)] at hl0; rw [if_pos huv] at hl1; omega
            · by_cases heqv : u + 1 = v
              · have := hσ_emb ⟨j + 1, hj⟩ (by dsimp only; omega); rw [he1] at this
                rw [if_pos (by omega : u < v)] at hl0; rw [if_neg (by omega : ¬ u + 1 < v)] at hl1
                rcases this with h | h <;> omega
              · rw [if_neg (by omega : ¬ u < v)] at hl0; rw [if_neg (by omega : ¬ u + 1 < v)] at hl1; omega⟩
          have := (hrise (j + k) (by omega)).mp hris; omega
      refine ⟨⟨⟨m, hm⟩, ⟨a, by dsimp only; omega⟩, τ, hτ_avoid⟩, ?_⟩
      apply Subtype.ext; ext x
      change (expandRun n m hm1 hmn ⟨a, by omega⟩ τ x).val = (σ x).val
      have htv : (τ ⟨a, by omega⟩).val = v := by rw [hτ_val, hτ_a]
      have hkm : n - m = k := by omega
      by_cases hx1 : x.val < a
      · have hval := expandRun_val_lt hm1 hmn ⟨a, by omega⟩ τ x.val (by dsimp only; omega)
        simp only [htv, hkm] at hval
        have hl := hlift ⟨x.val, by omega⟩
        have he : emb ⟨x.val, by omega⟩ = x := by simp [emb, show x.val ≤ a by omega]
        dsimp only at hl; rw [he, if_neg (by omega : ¬ x.val = a)] at hl
        rw [show (⟨x.val, by omega⟩ : Fin n) = x from rfl] at hval
        rw [hval, hτ_val]; exact hl
      · by_cases hx2 : x.val ≤ a + k
        · have hval := expandRun_val_mid hm1 hmn ⟨a, by omega⟩ τ x.val (by dsimp only; omega) (by dsimp only; omega)
          simp only [htv] at hval
          rw [show (⟨x.val, by omega⟩ : Fin n) = x from rfl] at hval
          rw [hval]; exact (hrun_val x.val (by omega) (by omega)).symm
        · have hval := expandRun_val_gt hm1 hmn ⟨a, by omega⟩ τ x.val (by dsimp only; omega) x.isLt
          simp only [htv, hkm] at hval
          have hl := hlift ⟨x.val - k, by omega⟩
          have he : emb ⟨x.val - k, by omega⟩ = x := by
            simp only [emb, if_neg (by omega : ¬ x.val - k ≤ a)]; exact Fin.ext (by dsimp only; omega)
          dsimp only at hl; rw [he, if_neg (by omega : ¬ x.val - k = a)] at hl
          rw [show (⟨x.val, x.isLt⟩ : Fin n) = x from rfl] at hval
          rw [hval, hτ_val]; exact hl
  unfold a
  have hcast : Nat.card S = ∑ m ∈ Finset.Ico 1 n, m * bondAvoid m (m - 1) := by
    rw [← heq_card, Nat.card_sigma]
    simp only [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin _), Fintype.card_fin]
    change ∑ m : ↥(Finset.Ico 1 n), m.val * bondAvoid m.val (m.val - 1) = _
    exact Finset.sum_attach (Finset.Ico 1 n) (fun m => m * bondAvoid m (m - 1))
  exact_mod_cast hcast

end OMA.P_oeis_a001277_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a001277_c2.main := by
  open OMA.P_oeis_a001277_c2 in
  have ha_sum : ∀ n : ℕ, 2 ≤ n →
      OMA.S_oeis_a001277_c2.a n = ∑ k ∈ Finset.Ico 2 (n + 1), (D k : ℤ) := by
    intro n hn
    rw [a_eq_sum n hn]
    have hterm : ∀ m ∈ Finset.Ico 1 n,
        (m : ℤ) * (bondAvoid m (m - 1) : ℤ) = (D (m + 1) : ℤ) := fun m hm => by
      have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
      rw [bondAvoid_full m hm1]
      cases m with
      | zero => omega
      | succ k =>
        simp only [Nat.add_sub_cancel]
        have hcast : (D (k + 2) : ℤ) = ((k : ℤ) + 1) * ((D (k + 1) : ℤ) + (D k : ℤ)) := by
          exact_mod_cast D_rec k
        push_cast; linarith
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_Ico_add' (fun k => (D k : ℤ)) 1 n 1]
  constructor
  · intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      rw [ha_sum 2 le_rfl, fixedBlock_eq_sum 2]
      have hD2 : D 2 = 1 := by simpa [D_zero, D_one] using D_rec 0
      simp [Finset.sum_range_succ, D_zero, D_one, hD2]
    | succ m hm ih =>
      have ha_step : OMA.S_oeis_a001277_c2.a (m + 1) = OMA.S_oeis_a001277_c2.a m + (D (m + 1) : ℤ) := by
        rw [ha_sum (m + 1) (by omega), ha_sum m hm, Finset.sum_Ico_succ_top (by omega : 2 ≤ m + 1)]
      have hf_step : OMA.S_oeis_a001277_c2.fixedBlock (m + 1) =
          OMA.S_oeis_a001277_c2.fixedBlock m + ((m : ℤ) + 1) * (D m : ℤ) := by
        rw [fixedBlock_eq_sum (m + 1), fixedBlock_eq_sum m, Finset.sum_range_succ]
      have hDm := D_sub_mul (m + 1)
      simp only [Nat.add_sub_cancel] at hDm
      push_cast at hDm
      rw [ha_step, hf_step, ih]
      by_cases he : Even m
      · have ho : ¬ Even (m + 1) := by rwa [Nat.even_add_one, not_not]
        rw [if_pos he, if_neg ho]
        have hp : (-1 : ℤ) ^ (m + 1) = -1 := by rw [pow_succ, he.neg_one_pow]; norm_num
        rw [hp] at hDm; linarith
      · have he' : Even (m + 1) := by rwa [Nat.even_add_one]
        rw [if_neg he, if_pos he']
        have hp : (-1 : ℤ) ^ (m + 1) = 1 := he'.neg_one_pow
        rw [hp] at hDm; linarith
  · intro n hn
    have h1 : OMA.S_oeis_a001277_c2.a n - OMA.S_oeis_a001277_c2.a (n - 1) = (D n : ℤ) := by
      rw [ha_sum n (by omega), ha_sum (n - 1) (by omega)]
      have := Finset.sum_Ico_succ_top (f := fun k => (D k : ℤ)) (a := 2) (b := n) (by omega)
      rw [show n - 1 + 1 = n by omega]; linarith
    have h2 : OMA.S_oeis_a001277_c2.a (n - 1) - OMA.S_oeis_a001277_c2.a (n - 2) = (D (n - 1) : ℤ) := by
      rw [ha_sum (n - 1) (by omega), ha_sum (n - 2) (by omega)]
      have := Finset.sum_Ico_succ_top (f := fun k => (D k : ℤ)) (a := 2) (b := n - 1) (by omega)
      rw [show n - 2 + 1 = n - 1 by omega]; linarith
    have h3 : OMA.S_oeis_a001277_c2.a (n - 2) - OMA.S_oeis_a001277_c2.a (n - 3) = (D (n - 2) : ℤ) := by
      rw [ha_sum (n - 2) (by omega), ha_sum (n - 3) (by omega)]
      have := Finset.sum_Ico_succ_top (f := fun k => (D k : ℤ)) (a := 2) (b := n - 2) (by omega)
      rw [show n - 3 + 1 = n - 2 by omega]; linarith
    have hrec : (D n : ℤ) = ((n : ℤ) - 1) * ((D (n - 1) : ℤ) + (D (n - 2) : ℤ)) := by
      have hr := D_rec (n - 2)
      rw [show n - 2 + 2 = n by omega, show n - 2 + 1 = n - 1 by omega] at hr
      have hr' : D n = (n - 1) * (D (n - 1) + D (n - 2)) := hr
      have hc : (D n : ℤ) = ((n - 1 : ℕ) : ℤ) * ((D (n - 1) : ℤ) + (D (n - 2) : ℤ)) := by
        exact_mod_cast hr'
      rw [Nat.cast_sub (by omega : 1 ≤ n)] at hc; push_cast at hc; linarith
    linear_combination h1 - ((n : ℤ) - 1) * (h2 + h3) + hrec
