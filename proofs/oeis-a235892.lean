import OMAStatements.S_oeis_a235892

/-! The row-transfer counting framework is from @jleguina, PR #29537. -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/19555dc63ab3656539900ad4586e8c1b3a56d035/proofs/oeis-a235882.lean (row transfer and palette counts)
open OMA.S_oeis_a235892
namespace Palette

open PowerSeries Finset

/-! ## The window condition, rows and the transfer -/

/-- The colors available for a row. -/
abbrev Cs := Finset (Fin 4)

/-- A row. -/
abbrev Rw := Fin 8 → Fin 4

/-- The window condition on the 2 X 2 block with top row (p, q) and bottom row (r, s). -/
def bO (p q r s : Fin 4) : Prop :=
  medEq p.val q.val r.val s.val = true

instance (p q r s : Fin 4) : Decidable (bO p q r s) := by unfold bO; infer_instance

/-- Row s may follow row r: every block between them satisfies blockOK. -/
def fw (r s : Rw) : Prop :=
  ∀ j j' : Fin 8, j'.val = j.val + 1 → bO (r j) (r j') (s j) (s j')

instance : DecidableRel fw := λ r s ↦ by unfold fw; infer_instance

/-- Consecutive rows allowed. -/
def vd {m : ℕ} (x : Fin m → Rw) : Prop :=
  ∀ i i' : Fin m, i'.val = i.val + 1 → fw (x i) (x i')

instance {m : ℕ} : DecidablePred (@vd m) := λ x ↦ by unfold vd; infer_instance

/-- The number of valid arrays with n + 1 rows. -/
def wy (n : ℕ) (r : Rw) : ℕ :=
  ∑ y : Fin n → Rw, if vd (Fin.cons r y) then 1 else 0

lemma vC {n : ℕ} (r : Rw) (g : Fin (n + 1) → Rw) :
    vd (Fin.cons r g : Fin (n + 2) → Rw) ↔ fw r (g 0) ∧ vd g := by
  simp [vd,Fin.forall_fin_succ (n := n+1),Fin.val_eq_zero_iff]

lemma ct (n : ℕ) : a n = ∑ r : Rw, wy n r := by
  rw [a,card_filter,← (Fin.consEquiv λ _ ↦ Rw).sum_comp,Fintype.sum_prod_type]
  rfl

lemma wZ (r : Rw) : wy 0 r = 1 := by
  simp [wy, vd]

lemma wS (n : ℕ) (r : Rw) :
    wy (n + 1) r = ∑ s : Rw, if fw r s then wy n s else 0 := by
  unfold wy
  rw [← (Fin.consEquiv (λ _ : Fin (n + 1) => Rw)).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl λ s _ ↦ ?_
  change (∑ y : Fin n → Rw, if vd (Fin.cons r (Fin.cons s y)) then 1 else 0) = _
  by_cases hr : fw r s <;> simp [vC,hr]

def eg (x y : Fin 4) : Cs := if x = y then ∅ else {x,y}

lemma bI : ∀ p q r s, bO p q r s ↔ eg p r = eg q s := by decide

lemma fI (r s : Rw) : fw r s ↔
    ∀ j, eg (r j) (s j) = eg (r 0) (s 0) := by
  constructor
  · intro h j
    induction j using Fin.induction with
    | zero => rfl
    | succ i ih => exact ((bI _ _ _ _).1 (h i.castSucc i.succ rfl)).symm.trans ih
  · intro h j j' _
    exact (bI _ _ _ _).2 ((h j).trans (h j').symm)

def pl (r : Rw) : Cs := univ.image r
def al (p : Fin 4) (s : Cs) : Cs :=
  univ.filter λ t ↦ ∀ x ∈ s, t = p ∨ x = p ∨ x = t
def exC (r : Rw) (t : Fin 4) : Rw := Equiv.swap (r 0) t ∘ r
def nR (r : Rw) : Finset Rw := univ.filter (fw r)
def ch (k : ℕ) := if k = 1 then 4 else if k = 2 then 2 else 1
def dg (r : Rw) := ch (pl r).card

lemma eE : ∀ x y p t : Fin 4, eg x y = eg p t ↔
    (t = p ∨ x = p ∨ x = t) ∧ Equiv.swap p t x = y := by decide

lemma nE (r : Rw) :
    nR r = (al (r 0) (pl r)).image (exC r) := by
  ext s
  simp only [nR, mem_filter, mem_univ, true_and, fI, eE, mem_image,
    al, pl, forall_and]
  constructor
  · rintro ⟨h,g⟩
    exact ⟨s 0,by rintro x ⟨j,rfl⟩; exact h j,funext g⟩
  · rintro ⟨t,h,rfl⟩
    simpa [exC] using h

lemma nc (r : Rw) : (nR r).card = dg r := by
  have size : ∀ (p : Fin 4) (s : Cs), p ∈ s →
      (al p s).card = ch s.card := by decide
  rw [nE, card_image_of_injective]
  · exact size _ _ (mem_image_of_mem r (mem_univ 0))
  · intro t u h
    simpa [exC] using congrFun h 0

lemma cC {r s : Rw} (h : fw r s) :
    (pl s).card = (pl r).card := by
  have hs : s ∈ nR r := mem_filter.2 ⟨mem_univ _, h⟩
  rw [nE] at hs
  obtain ⟨v, _, rfl⟩ := mem_image.1 hs
  unfold pl exC
  rw [← image_image, card_image_of_injective _ (Equiv.swap _ _).injective]

lemma wE (n : ℕ) (r : Rw) : wy n r = dg r ^ n := by
  induction n generalizing r with
  | zero => simp [wZ]
  | succ n ih =>
    rw [wS, ← sum_filter]
    calc
      _ = ∑ s ∈ nR r, dg r ^ n := by
        apply sum_congr rfl
        intro s hs
        have h := cC (mem_filter.1 hs).2
        simpa only [dg, h] using ih s
      _ = _ := by rw [sum_const, smul_eq_mul, nc, pow_succ, Nat.mul_comm]

def cP (s : Cs) : ℕ :=
  ((univ : Finset Rw).filter (λ r ↦ pl r = s)).card

lemma cS (s : Cs) :
    ∑ t ∈ s.powerset, cP t = s.card ^ 8 := by
  have h : (univ.filter λ r : Rw => pl r ∈ s.powerset) =
      Fintype.piFinset λ _ ↦ s := by ext; simp [pl,image_subset_iff]
  have e := sum_fiberwise_eq_sum_filter univ s.powerset pl (λ _ ↦ (1 : ℕ))
  rw [h] at e
  simpa [cP, Fintype.card_piFinset] using e

def sC : ℕ → ℕ
  | 1 => 1
  | 2 => 254
  | 3 => 5796
  | 4 => 40824
  | _ => 0

lemma sS : ∀ s : Cs,
    ∑ t ∈ s.powerset, sC t.card = s.card ^ 8 := by decide

lemma cE (s : Cs) : cP s = sC s.card := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have h : ∑ t ∈ s.powerset.erase s, cP t =
        ∑ t ∈ s.powerset.erase s, sC t.card := by
      apply sum_congr rfl
      intro t ht
      exact ih t (ssubset_of_subset_of_ne (mem_powerset.1 (mem_erase.1 ht).2) (mem_erase.1 ht).1)
    have hs := mem_powerset_self s
    have h₁ := (sum_erase_add _ cP hs).trans (cS s)
    have h₂ := (sum_erase_add _ (λ t ↦ sC t.card) hs).trans (sS s)
    rw [h] at h₁
    exact Nat.add_left_cancel (h₁.trans h₂.symm)

lemma wC (n : ℕ) :
    ∑ s : Cs, sC s.card * ch s.card ^ n = 64008 + 1524 * 2 ^ n + 4 * 4 ^ n := by
  have h (s : Cs) : sC s.card * ch s.card ^ n =
      (if ch s.card = 1 then sC s.card else 0) +
      (if ch s.card = 2 then sC s.card else 0) * 2 ^ n +
      (if ch s.card = 4 then sC s.card else 0) * 4 ^ n := by
    unfold ch
    split_ifs <;> simp_all
  simp only [h, sum_add_distrib, ← sum_mul]
  rfl

lemma aF (n : ℕ) : a n = 64008 + 1524 * 2 ^ n + 4 * 4 ^ n := by
  rw [ct]
  simp only [wE, dg]
  rw [← sum_fiberwise' univ pl
    (λ s ↦ ch s.card ^ n)]
  simp only [sum_const, smul_eq_mul]
  change (∑ s : Cs, cP s * ch s.card ^ n) = _
  simp only [cE]
  exact wC n

end Palette

open PowerSeries Palette in
theorem OMA.solution : type_of% @OMA.S_oeis_a235892.main := by
  constructor
  · ring_nf
    ext (_|_|_|_|m) <;>
      simp [← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,coeff_X,aF,pow_add] <;>
      norm_num; ring
  · intro n _
    simp [aF]
    ring
