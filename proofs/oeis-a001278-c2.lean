import OMAStatements.S_oeis_a001278_c2

open scoped BigOperators

namespace OMA.P_oeis_a001278_c2

open OMA.S_oeis_a001278_c2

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


private lemma expandRun_rise_iff_gen {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m < n) (a : Fin m)
    (τ : Equiv.Perm (Fin m)) (i : ℕ) (hi : i + 1 < n) :
    isUnitRise (expandRun n m hm1 hmn a τ) i ↔
      (a.val ≤ i ∧ i < a.val + (n - m)) ∨
      (i < a.val ∧ isUnitRise τ i) ∨
      (a.val + (n - m) ≤ i ∧ isUnitRise τ (i - (n - m))) := by
  set k := n - m
  have hk1 : 1 ≤ k := by omega
  have hlt := fun x hx => expandRun_val_lt hm1 hmn a τ x hx
  have hmid := fun x h1 h2 => expandRun_val_mid hm1 hmn a τ x h1 h2
  have hgt := fun x h1 h2 => expandRun_val_gt hm1 hmn a τ x h1 h2
  have hne_val : ∀ x : Fin m, x ≠ a → (τ x).val ≠ (τ a).val := fun x hx h =>
    hx (τ.injective (Fin.ext h))
  have hcase : i + 1 < a.val ∨ i + 1 = a.val ∨ (a.val ≤ i ∧ i < a.val + k) ∨
      i = a.val + k ∨ a.val + k < i := by omega
  rcases hcase with hL | hBL | hM | hBR | hR
  · have hni : ¬ (a.val ≤ i ∧ i < a.val + k) := by omega
    have hni2 : ¬ a.val + k ≤ i := by omega
    have hil : i < a.val := by omega
    simp only [hni, hni2, hil, false_or, true_and, false_and, or_false, isUnitRise]
    constructor
    · rintro ⟨_, hri⟩
      rw [hlt (i + 1) hL, hlt i hil] at hri
      have h1 := hne_val ⟨i, by omega⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
      have h2 := hne_val ⟨i + 1, by omega⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
      refine ⟨by omega, ?_⟩
      split_ifs at hri <;> omega
    · rintro ⟨hτi, hri⟩
      refine ⟨hi, ?_⟩
      rw [hlt (i + 1) hL, hlt i hil]
      have h1 := hne_val ⟨i, by omega⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
      have h2 := hne_val ⟨i + 1, by omega⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
      split_ifs <;> omega
  · have hni : ¬ (a.val ≤ i ∧ i < a.val + k) := by omega
    have hni2 : ¬ a.val + k ≤ i := by omega
    have hil : i < a.val := by omega
    simp only [hni, hni2, hil, false_or, true_and, false_and, or_false, isUnitRise]
    have hta : (τ ⟨i + 1, by omega⟩).val = (τ a).val := by
      have : (⟨i + 1, by omega⟩ : Fin m) = a := Fin.ext hBL; rw [this]
    constructor
    · rintro ⟨_, hri⟩
      rw [hmid (i + 1) (by omega) (by omega), hlt i hil] at hri
      refine ⟨by omega, ?_⟩
      rw [hta]; split_ifs at hri <;> omega
    · rintro ⟨hτi, hri⟩
      refine ⟨hi, ?_⟩
      rw [hmid (i + 1) (by omega) (by omega), hlt i hil]
      rw [hta] at hri; split_ifs <;> omega
  · simp only [hM, and_self, true_or, iff_true, isUnitRise]
    exact ⟨hi, by rw [hmid (i + 1) (by omega) (by omega), hmid i hM.1 (by omega)]; omega⟩
  · have hni : ¬ (a.val ≤ i ∧ i < a.val + k) := by omega
    have hni1 : ¬ i < a.val := by omega
    have hge : a.val + k ≤ i := by omega
    simp only [hni, hni1, hge, false_or, true_and, false_and, isUnitRise]
    have hsub1 : (⟨i + 1 - k, by omega⟩ : Fin m) = ⟨a.val + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    have hsub2 : (⟨i - k + 1, by omega⟩ : Fin m) = ⟨a.val + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    have hsub0 : (⟨i - k, by omega⟩ : Fin m) = a := Fin.ext (by dsimp only; omega)
    constructor
    · rintro ⟨_, hri⟩
      rw [hgt (i + 1) (by omega) hi, hmid i (by omega) (by omega)] at hri
      rw [hsub1] at hri
      refine ⟨by omega, ?_⟩
      rw [hsub2, hsub0]; split_ifs at hri <;> omega
    · rintro ⟨hτi, hri⟩
      refine ⟨hi, ?_⟩
      rw [hgt (i + 1) (by omega) hi, hmid i (by omega) (by omega), hsub1]
      rw [hsub2, hsub0] at hri
      have hne := hne_val ⟨a.val + 1, by omega⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
      split_ifs <;> omega
  · have hni : ¬ (a.val ≤ i ∧ i < a.val + k) := by omega
    have hni1 : ¬ i < a.val := by omega
    have hge : a.val + k ≤ i := by omega
    simp only [hni, hni1, hge, false_or, true_and, false_and, isUnitRise]
    have hsub1 : (⟨i + 1 - k, by omega⟩ : Fin m) = ⟨i - k + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    have hsub0 : (⟨i - k, by omega⟩ : Fin m) = ⟨i - (n - m), by omega⟩ := Fin.ext rfl
    constructor
    · rintro ⟨_, hri⟩
      rw [hgt (i + 1) (by omega) hi, hgt i hR (by omega)] at hri
      rw [hsub1] at hri
      have h1 := hne_val ⟨i - (n - m), by omega⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
      have h2 := hne_val ⟨i - k + 1, by omega⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
      refine ⟨by omega, ?_⟩
      rw [hsub0]; split_ifs at hri <;> omega
    · rintro ⟨hτi, hri⟩
      refine ⟨hi, ?_⟩
      rw [hgt (i + 1) (by omega) hi, hgt i hR (by omega), hsub1]
      rw [hsub0] at hri
      have h1 := hne_val ⟨i - (n - m), by omega⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
      have h2 := hne_val ⟨i - k + 1, by omega⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
      split_ifs <;> omega

private lemma expandRun_inj_full {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m < n) (a : Fin m) :
    Function.Injective (expandRun n m hm1 hmn a) := by
  intro τ1 τ2 hσ
  have hv_eq : (τ1 a).val = (τ2 a).val := by
    have hx := congrArg (fun σ => (σ ⟨a.val, by have := a.isLt; omega⟩).val) hσ
    rw [expandRun_val_mid hm1 hmn a τ1 a.val le_rfl (Nat.le_add_right _ _),
      expandRun_val_mid hm1 hmn a τ2 a.val le_rfl (Nat.le_add_right _ _)] at hx
    omega
  ext j
  by_cases hja : j = a
  · subst hja; exact hv_eq
  · have hjlt : j.val < m := j.isLt
    by_cases hlt : j.val < a.val
    · have hx := congrArg (fun σ => (σ ⟨j.val, by omega⟩).val) hσ
      rw [expandRun_val_lt hm1 hmn a τ1 j.val hlt,
        expandRun_val_lt hm1 hmn a τ2 j.val hlt, hv_eq] at hx
      have hj_eq : (⟨j.val, by omega⟩ : Fin m) = j := Fin.ext rfl
      simp only [hj_eq] at hx
      have h1lt := (τ1 j).isLt; have h2lt := (τ2 j).isLt
      split_ifs at hx <;> omega
    · have hgt : a.val < j.val := by
        have : j.val ≠ a.val := fun h => hja (Fin.ext h); omega
      have hx := congrArg (fun σ => (σ ⟨j.val + (n - m), by omega⟩).val) hσ
      rw [expandRun_val_gt hm1 hmn a τ1 (j.val + (n - m)) (Nat.add_lt_add_right hgt _) (by omega),
        expandRun_val_gt hm1 hmn a τ2 (j.val + (n - m)) (Nat.add_lt_add_right hgt _) (by omega), hv_eq] at hx
      have hfj : (⟨j.val + (n - m) - (n - m), by omega⟩ : Fin m) = j := Fin.ext (by dsimp only; omega)
      simp only [hfj] at hx
      split_ifs at hx <;> omega

private lemma contractRun_of_rise_run {n : ℕ} (σ : Equiv.Perm (Fin n)) (a b : ℕ)
    (hab : a < b) (hbn : b < n) (hrun : ∀ i : ℕ, a ≤ i → i < b → isUnitRise σ i) :
    ∃ (τ : Equiv.Perm (Fin (n - (b - a)))),
      expandRun n (n - (b - a)) (by omega) (by omega) ⟨a, by omega⟩ τ = σ := by
  set k := b - a
  set m := n - k
  have hm1 : 1 ≤ m := by omega
  have hmn : m < n := by omega
  set v := (σ ⟨a, by omega⟩).val
  have hrun_val : ∀ (x : ℕ) (_ : a ≤ x) (_ : x ≤ b), (σ ⟨x, by omega⟩).val = v + (x - a) := by
    intro x hax hxb
    induction x with
    | zero => simp [show a = 0 by omega, v]
    | succ x ih =>
      by_cases hxa : x + 1 = a
      · subst hxa; simp [v]
      · obtain ⟨_, hrx⟩ := hrun x (by omega) (by omega)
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
  refine ⟨τ, ?_⟩
  ext x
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

private lemma no_rise_iff_bondAvoid {r : ℕ} (τ : Equiv.Perm (Fin r)) :
    (∀ i : ℕ, ¬ isUnitRise τ i) ↔ (∀ v : ℕ, v < r - 1 → ¬ hasValueBond τ v) := by
  constructor
  · intro h v _ ⟨j, hj, _, hj1⟩
    exact h j ⟨hj, by omega⟩
  · intro h i ⟨hi, hri⟩
    have hlt : (τ ⟨i, by omega⟩).val < r - 1 := by
      have := (τ ⟨i + 1, hi⟩).isLt; omega
    exact h _ hlt ⟨i, hi, rfl, hri⟩

private lemma card_lt_pairs (r : ℕ) :
    2 * Nat.card {p : Fin r × Fin r // p.1 < p.2} = r * (r - 1) := by
  let L := {p : Fin r × Fin r // p.1 < p.2}
  let N := {p : Fin r × Fin r // p.1 ≠ p.2}
  let f : L ⊕ L → N := fun
    | Sum.inl ⟨p, hp⟩ => ⟨p, ne_of_lt hp⟩
    | Sum.inr ⟨p, hp⟩ => ⟨(p.2, p.1), ne_of_gt hp⟩
  have heq : Nat.card (L ⊕ L) = Nat.card N := by
    refine Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
    · rintro (⟨⟨a1, b1⟩, h1⟩ | ⟨⟨a1, b1⟩, h1⟩) (⟨⟨a2, b2⟩, h2⟩ | ⟨⟨a2, b2⟩, h2⟩) he
      · have hv := congrArg Subtype.val he
        simp only [f, Prod.mk.injEq] at hv; rcases hv with ⟨rfl, rfl⟩; rfl
      · have hv := congrArg Subtype.val he
        simp only [f, Prod.mk.injEq] at hv; rcases hv with ⟨rfl, rfl⟩; exact (lt_asymm h1 h2).elim
      · have hv := congrArg Subtype.val he
        simp only [f, Prod.mk.injEq] at hv; rcases hv with ⟨rfl, rfl⟩; exact (lt_asymm h1 h2).elim
      · have hv := congrArg Subtype.val he
        simp only [f, Prod.mk.injEq] at hv; rcases hv with ⟨rfl, rfl⟩; rfl
    · rintro ⟨⟨a, b⟩, hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨Sum.inl ⟨(a, b), hlt⟩, rfl⟩
      · exact ⟨Sum.inr ⟨(b, a), hgt⟩, rfl⟩
  have hsp := nat_card_split (fun p : Fin r × Fin r => p.1 ≠ p.2)
  have hdiag : Nat.card {p : Fin r × Fin r // ¬ p.1 ≠ p.2} = r := by
    refine Nat.card_congr
      { toFun := fun ⟨⟨a, _⟩, _⟩ => a
        invFun := fun a => ⟨(a, a), not_not.mpr rfl⟩
        left_inv := fun ⟨⟨a, b⟩, h⟩ => by
          have h1 : a = b := not_not.mp h; subst h1; rfl
        right_inv := fun _ => rfl } |>.trans (by simp [Nat.card_eq_fintype_card])
  have htot : Nat.card (Fin r × Fin r) = r * r := by
    simp [Nat.card_eq_fintype_card]
  have hN : Nat.card N = r * (r - 1) := by
    cases r with
    | zero =>
      have : IsEmpty N := ⟨fun ⟨⟨a, _⟩, _⟩ => a.elim0⟩
      simp
    | succ r =>
      have hmul : (r + 1) * (r + 1) = (r + 1) * r + (r + 1) := by ring
      have hsp' : Nat.card N + (r + 1) = (r + 1) * (r + 1) := by
        rw [hdiag, htot] at hsp; exact hsp
      rw [Nat.add_sub_cancel]; omega
  rw [Nat.card_sum] at heq
  calc 2 * Nat.card L = Nat.card L + Nat.card L := two_mul _
    _ = Nat.card N := heq
    _ = r * (r - 1) := hN

private lemma two_a_eq_sum (n : ℕ) (hn : 4 ≤ n) :
    2 * a n = ∑ r ∈ Finset.Ico 2 (n - 1), ((n : ℤ) - (r : ℤ) - 1) * ((r : ℤ) - 1) * (D (r + 1) : ℤ) := by
  let S := {σ : Equiv.Perm (Fin n) // HasTwoRiseRuns σ}
  let Idx := Σ r : {r : ℕ // r ∈ Finset.Ico 2 (n - 1)},
    {k1 : ℕ // k1 ∈ Finset.Ico 1 (n - r.val)} ×
    {p : Fin r.val × Fin r.val // p.1 < p.2} ×
    {τ : Equiv.Perm (Fin r.val) // ∀ v : ℕ, v < r.val - 1 → ¬ hasValueBond τ v}
  let mkPerm : Idx → Equiv.Perm (Fin n) := fun ⟨⟨r, hr⟩, ⟨k1, hk1⟩, ⟨⟨p1, p2⟩, _⟩, ⟨τ, _⟩⟩ =>
    have hr' : 2 ≤ r ∧ r < n - 1 := Finset.mem_Ico.mp hr
    have hk1' : 1 ≤ k1 ∧ k1 < n - r := Finset.mem_Ico.mp hk1
    have hp1l : p1.val < r := p1.isLt
    let m1 := n - k1
    let τ1 := expandRun m1 r (by omega) (by show r < n - k1; omega) p2 τ
    expandRun n m1 (by show 1 ≤ n - k1; omega) (by show n - k1 < n; omega) ⟨p1.val, by show p1.val < n - k1; omega⟩ τ1
  have hmk_rise : ∀ (x : Idx) (i : ℕ) (hi : i + 1 < n),
      isUnitRise (mkPerm x) i ↔
        (x.2.2.1.val.1.val ≤ i ∧ i < x.2.2.1.val.1.val + x.2.1.val) ∨
        (x.2.2.1.val.2.val + x.2.1.val ≤ i ∧ i < x.2.2.1.val.2.val + x.2.1.val + (n - x.1.val - x.2.1.val)) := by
    rintro ⟨⟨r, hr⟩, ⟨k1, hk1⟩, ⟨⟨p1, p2⟩, hp12⟩, ⟨τ, hτ⟩⟩ i hi
    have hr' : 2 ≤ r ∧ r < n - 1 := Finset.mem_Ico.mp hr
    have hk1' : 1 ≤ k1 ∧ k1 < n - r := Finset.mem_Ico.mp hk1
    have hp1l : p1.val < r := p1.isLt
    have hp2l : p2.val < r := p2.isLt
    have hp12v : p1.val < p2.val := hp12
    have hnr := (no_rise_iff_bondAvoid τ).mpr hτ
    dsimp only [mkPerm]
    rw [expandRun_rise_iff_gen (by omega) (by omega) ⟨p1.val, by omega⟩ _ i hi]
    rw [show n - (n - k1) = k1 by omega]
    have hτ1_rise : ∀ j : ℕ, j + 1 < n - k1 →
        (isUnitRise (expandRun (n - k1) r (by omega) (by omega) p2 τ) j ↔
          p2.val ≤ j ∧ j < p2.val + (n - r - k1)) := fun j hj => by
      rw [expandRun_rise_iff_gen (n := n - k1) (m := r) (by omega) (by omega) p2 τ j hj]
      simp [hnr, show n - k1 - r = n - r - k1 by omega]
    dsimp only
    constructor
    · rintro (hM | ⟨hL, hRL⟩ | ⟨hR, hRR⟩)
      · exact Or.inl ⟨hM.1, hM.2⟩
      · have := (hτ1_rise i (by omega)).mp hRL; omega
      · have h2 := (hτ1_rise (i - k1) (by
          rcases hRR with ⟨hRR, _⟩; exact hRR)).mp hRR
        exact Or.inr ⟨by omega, by omega⟩
    · rintro (h1 | h2)
      · exact Or.inl ⟨h1.1, h1.2⟩
      · right; right; refine ⟨by omega, (hτ1_rise (i - k1) (by omega)).mpr ⟨by omega, by omega⟩⟩
  let f : Idx → S := fun x =>
    have hr' := Finset.mem_Ico.mp x.1.property
    have hk1' := Finset.mem_Ico.mp x.2.1.property
    have hp12 : x.2.2.1.val.1.val < x.2.2.1.val.2.val := x.2.2.1.property
    have hp2l : x.2.2.1.val.2.val < x.1.val := x.2.2.1.val.2.isLt
    ⟨mkPerm x, x.2.2.1.val.1.val, x.2.2.1.val.1.val + x.2.1.val,
      x.2.2.1.val.2.val + x.2.1.val, x.2.2.1.val.2.val + x.2.1.val + (n - x.1.val - x.2.1.val),
      by omega, by omega, by omega, by omega, fun i hi => hmk_rise x i hi⟩
  have heq_card : Nat.card Idx = Nat.card S := by
    refine Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
    · rintro ⟨⟨r1, hr1⟩, ⟨k1, hk1⟩, ⟨⟨p1, q1⟩, hpq1⟩, ⟨τ1, hτ1⟩⟩
             ⟨⟨r2, hr2⟩, ⟨k2, hk2⟩, ⟨⟨p2, q2⟩, hpq2⟩, ⟨τ2, hτ2⟩⟩ hfeq
      have hr1' : 2 ≤ r1 ∧ r1 < n - 1 := Finset.mem_Ico.mp hr1
      have hr2' : 2 ≤ r2 ∧ r2 < n - 1 := Finset.mem_Ico.mp hr2
      have hk1' : 1 ≤ k1 ∧ k1 < n - r1 := Finset.mem_Ico.mp hk1
      have hk2' : 1 ≤ k2 ∧ k2 < n - r2 := Finset.mem_Ico.mp hk2
      have hp1l : p1.val < r1 := p1.isLt; have hq1l : q1.val < r1 := q1.isLt
      have hp2l : p2.val < r2 := p2.isLt; have hq2l : q2.val < r2 := q2.isLt
      have hpq1v : p1.val < q1.val := hpq1; have hpq2v : p2.val < q2.val := hpq2
      have hσ : mkPerm ⟨⟨r1, hr1⟩, ⟨k1, hk1⟩, ⟨⟨p1, q1⟩, hpq1⟩, ⟨τ1, hτ1⟩⟩ =
          mkPerm ⟨⟨r2, hr2⟩, ⟨k2, hk2⟩, ⟨⟨p2, q2⟩, hpq2⟩, ⟨τ2, hτ2⟩⟩ := congrArg Subtype.val hfeq
      have hiff : ∀ i : ℕ, i + 1 < n →
          ((p1.val ≤ i ∧ i < p1.val + k1) ∨ (q1.val + k1 ≤ i ∧ i < q1.val + k1 + (n - r1 - k1)) ↔
           (p2.val ≤ i ∧ i < p2.val + k2) ∨ (q2.val + k2 ≤ i ∧ i < q2.val + k2 + (n - r2 - k2))) :=
        fun i hi => by
          have hm1 := hmk_rise ⟨⟨r1, hr1⟩, ⟨k1, hk1⟩, ⟨⟨p1, q1⟩, hpq1⟩, ⟨τ1, hτ1⟩⟩ i hi
          have hm2 := hmk_rise ⟨⟨r2, hr2⟩, ⟨k2, hk2⟩, ⟨⟨p2, q2⟩, hpq2⟩, ⟨τ2, hτ2⟩⟩ i hi
          dsimp only at hm1 hm2
          rw [← hm1, hσ, hm2]
      have hp_eq : p1.val = p2.val := by
        have h1 := (hiff p1.val (by omega)).mp (Or.inl ⟨le_rfl, by omega⟩)
        have h2 := (hiff p2.val (by omega)).mpr (Or.inl ⟨le_rfl, by omega⟩)
        omega
      have hk_eq : k1 = k2 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hgap := (hiff (p1.val + k1) (by omega)).mpr (Or.inl ⟨by omega, by omega⟩)
          omega
        · have hgap := (hiff (p2.val + k2) (by omega)).mp (Or.inl ⟨by omega, by omega⟩)
          omega
      have hq_eq : q1.val = q2.val := by
        have h1L : q1.val + k1 < q1.val + k1 + (n - r1 - k1) := by have := hk1'.2; omega
        have h2L : q2.val + k2 < q2.val + k2 + (n - r2 - k2) := by have := hk2'.2; omega
        have h1 := (hiff (q1.val + k1) (by have := hq1l; have := hk1'.2; omega)).mp (Or.inr ⟨le_rfl, h1L⟩)
        have h2 := (hiff (q2.val + k2) (by have := hq2l; have := hk2'.2; omega)).mpr (Or.inr ⟨le_rfl, h2L⟩)
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega
      have hr_eq : r1 = r2 := by
        have h1lo : q1.val + k1 ≤ q1.val + (n - r1) - 1 := by have := hk1'.2; omega
        have h1hi : q1.val + (n - r1) - 1 < q1.val + k1 + (n - r1 - k1) := by have := hk1'.2; omega
        have h2lo : q2.val + k2 ≤ q2.val + (n - r2) - 1 := by have := hk2'.2; omega
        have h2hi : q2.val + (n - r2) - 1 < q2.val + k2 + (n - r2 - k2) := by have := hk2'.2; omega
        have h1 := (hiff (q1.val + (n - r1) - 1) (by have := hq1l; have := hr1'.2; omega)).mp (Or.inr ⟨h1lo, h1hi⟩)
        have h2 := (hiff (q2.val + (n - r2) - 1) (by have := hq2l; have := hr2'.2; omega)).mpr (Or.inr ⟨h2lo, h2hi⟩)
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega
      subst hr_eq; subst hk_eq
      have hp12 : p1 = p2 := Fin.ext hp_eq
      have hq12 : q1 = q2 := Fin.ext hq_eq
      subst hp12; subst hq12
      dsimp only [mkPerm] at hσ
      have hmid := expandRun_inj_full (n := n) (m := n - k1) (by omega) (by omega) ⟨p1.val, by omega⟩ hσ
      have hτ_eq := expandRun_inj_full (n := n - k1) (m := r1) (by omega) (by omega) q1 hmid
      subst hτ_eq; rfl
    · rintro ⟨σ, a1, b1, a2, b2, h1, h2, h3, h4, hrise⟩
      set k1 := b1 - a1
      set k2 := b2 - a2
      set m1 := n - k1
      set r := m1 - k2
      have hr_mem : r ∈ Finset.Ico 2 (n - 1) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hk1_mem : k1 ∈ Finset.Ico 1 (n - r) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hrun1 : ∀ i : ℕ, a1 ≤ i → i < b1 → isUnitRise σ i := fun i hi1 hi2 =>
        (hrise i (by omega)).mpr (Or.inl ⟨hi1, hi2⟩)
      obtain ⟨τ1, hτ1⟩ := contractRun_of_rise_run σ a1 b1 h1 (by omega) hrun1
      have hτ1_rise : ∀ (j : ℕ) (_ : j + 1 < m1),
          (isUnitRise τ1 j ↔ a2 - k1 ≤ j ∧ j < b2 - k1) := fun j hj => by
        by_cases hlt : j < a1
        · have h := expandRun_rise_iff_gen (n := n) (m := m1) (by omega) (by omega) ⟨a1, by omega⟩ τ1 j (by omega)
          dsimp only at h
          rw [hτ1, hrise j (by omega)] at h
          simp only [show ¬ (a1 ≤ j ∧ j < a1 + (n - m1)) by omega,
            show ¬ (a1 + (n - m1) ≤ j) by omega, hlt, true_and, false_or, false_and, or_false] at h
          constructor <;> intro hx
          · rcases h.mpr hx with h' | h' <;> omega
          · exact h.mp (Or.inr ⟨by omega, by omega⟩)
        · have h := expandRun_rise_iff_gen (n := n) (m := m1) (by omega) (by omega) ⟨a1, by omega⟩ τ1 (j + k1) (by omega)
          dsimp only at h
          rw [hτ1, hrise (j + k1) (by omega)] at h
          simp only [show ¬ (a1 ≤ j + k1 ∧ j + k1 < a1 + (n - m1)) by omega,
            show ¬ (j + k1 < a1) by omega,
            show a1 + (n - m1) ≤ j + k1 by omega,
            show j + k1 - (n - m1) = j by omega,
            true_and, false_or, false_and] at h
          constructor <;> intro hx
          · rcases h.mpr hx with h' | h' <;> omega
          · exact h.mp (Or.inr ⟨by omega, by omega⟩)
      have hrun2 : ∀ j : ℕ, a2 - k1 ≤ j → j < b2 - k1 → isUnitRise τ1 j := fun j hj1 hj2 =>
        (hτ1_rise j (by omega)).mpr ⟨hj1, hj2⟩
      obtain ⟨τ0, hτ0⟩ := contractRun_of_rise_run τ1 (a2 - k1) (b2 - k1) (by omega) (by omega) hrun2
      have hm_eq : m1 - (b2 - k1 - (a2 - k1)) = r := by omega
      let τ : Equiv.Perm (Fin r) := hm_eq ▸ τ0
      have hτ : expandRun m1 r (by omega) (by omega) ⟨a2 - k1, by omega⟩ τ = τ1 := by
        have hgen : ∀ (r' : ℕ) (he : m1 - (b2 - k1 - (a2 - k1)) = r') (ρ : Equiv.Perm (Fin (m1 - (b2 - k1 - (a2 - k1)))))
            (hρ : expandRun m1 _ (by omega) (by omega) ⟨a2 - k1, by omega⟩ ρ = τ1),
            expandRun m1 r' (by omega) (by omega) ⟨a2 - k1, by omega⟩ (he ▸ ρ) = τ1 := by
          rintro r' rfl ρ hρ; exact hρ
        exact hgen r hm_eq τ0 hτ0
      have hτ_no : ∀ j : ℕ, ¬ isUnitRise τ j := fun j ⟨hj, hrg⟩ => by
        by_cases hlt : j < a2 - k1
        · have h := expandRun_rise_iff_gen (n := m1) (m := r) (by omega) (by omega) ⟨a2 - k1, by omega⟩ τ j (by omega)
          dsimp only at h
          rw [hτ, hτ1_rise j (by omega)] at h
          have := h.mpr (Or.inr (Or.inl ⟨hlt, ⟨hj, hrg⟩⟩)); omega
        · have h := expandRun_rise_iff_gen (n := m1) (m := r) (by omega) (by omega) ⟨a2 - k1, by omega⟩ τ (j + k2) (by omega)
          dsimp only at h
          rw [hτ, hτ1_rise (j + k2) (by omega)] at h
          have hsub : j + k2 - (m1 - r) = j := by omega
          have : isUnitRise τ (j + k2 - (m1 - r)) := by rw [hsub]; exact ⟨hj, hrg⟩
          have := h.mpr (Or.inr (Or.inr ⟨by omega, this⟩)); omega
      have hτ_avoid := (no_rise_iff_bondAvoid τ).mp hτ_no
      refine ⟨⟨⟨r, hr_mem⟩, ⟨k1, hk1_mem⟩,
        ⟨⟨⟨a1, by dsimp only; omega⟩, ⟨a2 - k1, by dsimp only; omega⟩⟩, by show a1 < a2 - k1; omega⟩,
        ⟨τ, hτ_avoid⟩⟩, ?_⟩
      apply Subtype.ext
      dsimp only [f, mkPerm]
      rw [hτ, hτ1]
  have hcard : 2 * Nat.card S =
      ∑ r ∈ Finset.Ico 2 (n - 1), (n - r - 1) * (r * (r - 1)) * bondAvoid r (r - 1) := by
    rw [← heq_card, Nat.card_sigma, Finset.mul_sum]
    have hterm : ∀ r : {r : ℕ // r ∈ Finset.Ico 2 (n - 1)},
        2 * Nat.card ({k1 : ℕ // k1 ∈ Finset.Ico 1 (n - r.val)} ×
          {p : Fin r.val × Fin r.val // p.1 < p.2} ×
          {τ : Equiv.Perm (Fin r.val) // ∀ v : ℕ, v < r.val - 1 → ¬ hasValueBond τ v}) =
        (n - r.val - 1) * (r.val * (r.val - 1)) * bondAvoid r.val (r.val - 1) := fun r => by
      simp only [Nat.card_prod]
      have hk : Nat.card {k1 : ℕ // k1 ∈ Finset.Ico 1 (n - r.val)} = n - r.val - 1 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_Ico]
      have hp := card_lt_pairs r.val
      change 2 * (Nat.card {k1 : ℕ // k1 ∈ Finset.Ico 1 (n - r.val)} *
        (Nat.card {p : Fin r.val × Fin r.val // p.1 < p.2} * bondAvoid r.val (r.val - 1))) = _
      rw [hk]
      calc 2 * ((n - r.val - 1) * (Nat.card {p : Fin r.val × Fin r.val // p.1 < p.2} * bondAvoid r.val (r.val - 1)))
          = (n - r.val - 1) * (2 * Nat.card {p : Fin r.val × Fin r.val // p.1 < p.2}) * bondAvoid r.val (r.val - 1) := by ring
        _ = (n - r.val - 1) * (r.val * (r.val - 1)) * bondAvoid r.val (r.val - 1) := by rw [hp]
    rw [Finset.sum_congr rfl (fun r _ => hterm r)]
    exact Finset.sum_attach (Finset.Ico 2 (n - 1))
      (fun r => (n - r - 1) * (r * (r - 1)) * bondAvoid r (r - 1))
  unfold a
  have hcast : 2 * (Nat.card S : ℤ) =
      ∑ r ∈ Finset.Ico 2 (n - 1), (((n - r - 1) * (r * (r - 1)) * bondAvoid r (r - 1) : ℕ) : ℤ) := by
    exact_mod_cast hcard
  rw [hcast]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr' := Finset.mem_Ico.mp hr
  have hD : r * bondAvoid r (r - 1) = D (r + 1) := by
    rw [bondAvoid_full r (by omega)]
    have hrec := D_rec (r - 1)
    rw [show r - 1 + 2 = r + 1 by omega, show r - 1 + 1 = r by omega] at hrec
    rw [show r = (r - 1) + 1 by omega] at hrec ⊢
    exact hrec.symm
  push_cast
  have h1 : ((n - r - 1 : ℕ) : ℤ) = (n : ℤ) - (r : ℤ) - 1 := by omega
  have h2 : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
  have hD' : (r : ℤ) * (bondAvoid r (r - 1) : ℤ) = (D (r + 1) : ℤ) := by exact_mod_cast hD
  rw [h1, h2]; linear_combination ((n : ℤ) - (r : ℤ) - 1) * ((r : ℤ) - 1) * hD'

private lemma a_lt_four (n : ℕ) (hn : n < 4) : a n = 0 := by
  unfold a
  have hE : IsEmpty {σ : Equiv.Perm (Fin n) // HasTwoRiseRuns σ} :=
    ⟨fun ⟨_, a1, b1, a2, b2, h1, h2, h3, h4, _⟩ => by omega⟩
  simp [Nat.card_of_isEmpty]

private lemma diff2_two_a (m : ℕ) (hm : 2 ≤ m) :
    2 * a m - 4 * a (m - 1) + 2 * a (m - 2) = ((m : ℤ) - 3) * (D (m - 1) : ℤ) := by
  have hD2 : D 2 = 1 := by simpa [D_zero, D_one] using D_rec 0
  have hD3 : D 3 = 2 := by simpa [D_one, hD2] using D_rec 1
  have hD4 : D 4 = 9 := by simpa [hD2, hD3] using D_rec 2
  by_cases h2 : m = 2
  · subst h2; simp [a_lt_four, D_one]
  · by_cases h3 : m = 3
    · subst h3; simp [a_lt_four]
    · by_cases h4 : m = 4
      · subst h4
        rw [two_a_eq_sum 4 le_rfl, show Finset.Ico 2 (4 - 1) = {2} by decide]
        simp [a_lt_four, hD3]
      · by_cases h5 : m = 5
        · subst h5
          have h5' := two_a_eq_sum 5 (by omega)
          have h4' := two_a_eq_sum 4 le_rfl
          rw [show Finset.Ico 2 (5 - 1) = {2, 3} by decide] at h5'
          rw [show Finset.Ico 2 (4 - 1) = {2} by decide] at h4'
          simp [hD3, hD4] at h5' h4'
          simp [show (5 - 1 : ℕ) = 4 by omega, show (5 - 2 : ℕ) = 3 by omega,
            a_lt_four, hD4]; linarith
        · have hm6 : 6 ≤ m := by omega
          have hA := two_a_eq_sum m (by omega)
          have hB := two_a_eq_sum (m - 1) (by omega)
          have hC := two_a_eq_sum (m - 2) (by omega)
          have hlin : 2 * a m - 4 * a (m - 1) + 2 * a (m - 2) =
              (2 * a m) - 2 * (2 * a (m - 1)) + (2 * a (m - 2)) := by ring
          rw [hlin, hA, hB, hC]
          have hs1 : ∑ r ∈ Finset.Ico 2 (m - 1), ((m : ℤ) - (r : ℤ) - 1) * ((r : ℤ) - 1) * (D (r + 1) : ℤ) =
              ∑ r ∈ Finset.Ico 2 (m - 3), ((m : ℤ) - (r : ℤ) - 1) * ((r : ℤ) - 1) * (D (r + 1) : ℤ) +
              2 * ((m : ℤ) - 4) * (D (m - 2) : ℤ) + ((m : ℤ) - 3) * (D (m - 1) : ℤ) := by
            rw [show m - 1 = (m - 2) + 1 by omega, Finset.sum_Ico_succ_top (by omega : 2 ≤ m - 2),
              show m - 2 = (m - 3) + 1 by omega, Finset.sum_Ico_succ_top (by omega : 2 ≤ m - 3)]
            rw [show m - 3 + 1 = m - 2 by omega, show m - 2 + 1 = m - 1 by omega]
            push_cast [show ((m - 3 : ℕ) : ℤ) = (m : ℤ) - 3 by omega,
              show ((m - 2 : ℕ) : ℤ) = (m : ℤ) - 2 by omega]
            ring
          have hs2 : ∑ r ∈ Finset.Ico 2 (m - 1 - 1), (((m - 1 : ℕ) : ℤ) - (r : ℤ) - 1) * ((r : ℤ) - 1) * (D (r + 1) : ℤ) =
              ∑ r ∈ Finset.Ico 2 (m - 3), ((m : ℤ) - (r : ℤ) - 2) * ((r : ℤ) - 1) * (D (r + 1) : ℤ) +
              ((m : ℤ) - 4) * (D (m - 2) : ℤ) := by
            rw [show m - 1 - 1 = (m - 3) + 1 by omega, Finset.sum_Ico_succ_top (by omega : 2 ≤ m - 3)]
            have hcongr : ∑ r ∈ Finset.Ico 2 (m - 3), (((m - 1 : ℕ) : ℤ) - (r : ℤ) - 1) * ((r : ℤ) - 1) * (D (r + 1) : ℤ) =
                ∑ r ∈ Finset.Ico 2 (m - 3), ((m : ℤ) - (r : ℤ) - 2) * ((r : ℤ) - 1) * (D (r + 1) : ℤ) := by
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [show ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 by omega]; ring
            rw [hcongr, show m - 3 + 1 = m - 2 by omega,
              show ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 by omega,
              show ((m - 3 : ℕ) : ℤ) = (m : ℤ) - 3 by omega]
            ring
          have hs3 : ∑ r ∈ Finset.Ico 2 (m - 2 - 1), (((m - 2 : ℕ) : ℤ) - (r : ℤ) - 1) * ((r : ℤ) - 1) * (D (r + 1) : ℤ) =
              ∑ r ∈ Finset.Ico 2 (m - 3), ((m : ℤ) - (r : ℤ) - 3) * ((r : ℤ) - 1) * (D (r + 1) : ℤ) := by
            rw [show m - 2 - 1 = m - 3 by omega]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [show ((m - 2 : ℕ) : ℤ) = (m : ℤ) - 2 by omega]; ring
          rw [hs1, hs2, hs3]
          have hzero :
              (∑ r ∈ Finset.Ico 2 (m - 3), ((m : ℤ) - (r : ℤ) - 1) * ((r : ℤ) - 1) * (D (r + 1) : ℤ)) -
              2 * (∑ r ∈ Finset.Ico 2 (m - 3), ((m : ℤ) - (r : ℤ) - 2) * ((r : ℤ) - 1) * (D (r + 1) : ℤ)) +
              (∑ r ∈ Finset.Ico 2 (m - 3), ((m : ℤ) - (r : ℤ) - 3) * ((r : ℤ) - 1) * (D (r + 1) : ℤ)) = 0 := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_eq_zero fun r _ => by ring
          linarith

end OMA.P_oeis_a001278_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a001278_c2.main := by
  open OMA.P_oeis_a001278_c2 in
  open OMA.S_oeis_a001278_c2 in
  intro n hn
  have h0 := diff2_two_a n (by omega)
  have h1 := diff2_two_a (n - 1) (by omega)
  have h2 := diff2_two_a (n - 2) (by omega)
  have h3 := diff2_two_a (n - 3) (by omega)
  have h4 := diff2_two_a (n - 4) (by omega)
  simp only [show n - 1 - 1 = n - 2 by omega, show n - 1 - 2 = n - 3 by omega,
    show n - 2 - 1 = n - 3 by omega, show n - 2 - 2 = n - 4 by omega,
    show n - 3 - 1 = n - 4 by omega, show n - 3 - 2 = n - 5 by omega,
    show n - 4 - 1 = n - 5 by omega, show n - 4 - 2 = n - 6 by omega] at h1 h2 h3 h4
  have hcast1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  have hcast2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
  have hcast3 : ((n - 3 : ℕ) : ℤ) = (n : ℤ) - 3 := by omega
  have hcast4 : ((n - 4 : ℕ) : ℤ) = (n : ℤ) - 4 := by omega
  rw [hcast1] at h1; rw [hcast2] at h2; rw [hcast3] at h3; rw [hcast4] at h4
  have hrec : ∀ k : ℕ, 2 ≤ k → (D k : ℤ) = ((k : ℤ) - 1) * ((D (k - 1) : ℤ) + (D (k - 2) : ℤ)) := by
    intro k hk
    have hr := D_rec (k - 2)
    rw [show k - 2 + 2 = k by omega, show k - 2 + 1 = k - 1 by omega] at hr
    have hc : (D k : ℤ) = ((k - 1 : ℕ) : ℤ) * ((D (k - 1) : ℤ) + (D (k - 2) : ℤ)) := by exact_mod_cast hr
    rw [show ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 by omega] at hc; exact hc
  have hd1 := hrec (n - 1) (by omega)
  have hd2 := hrec (n - 2) (by omega)
  have hd3 := hrec (n - 3) (by omega)
  simp only [show n - 1 - 1 = n - 2 by omega, show n - 1 - 2 = n - 3 by omega,
    show n - 2 - 1 = n - 3 by omega, show n - 2 - 2 = n - 4 by omega,
    show n - 3 - 1 = n - 4 by omega, show n - 3 - 2 = n - 5 by omega,
    hcast1, hcast2, hcast3] at hd1 hd2 hd3
  have h2L : 2 * (a n + (-(n : ℤ) - 3) * a (n - 1) + 3 * ((n : ℤ) - 2) * a (n - 2) +
      2 * ((n : ℤ) - 1) * a (n - 3) + (-6 * (n : ℤ) + 17) * a (n - 4) +
      (-(n : ℤ) + 5) * a (n - 5) + 3 * ((n : ℤ) - 4) * a (n - 6)) = 0 := by
    linear_combination h0 + (-(n : ℤ) - 1) * h1 + ((n : ℤ) - 9) * h2 +
      (5 * (n : ℤ) - 19) * h3 + (3 * (n : ℤ) - 12) * h4 +
      ((n : ℤ) - 3) * hd1 +
      (-2 * (n : ℤ) + 10) * hd2 +
      (-3 * (n : ℤ) + 21) * hd3
  omega
