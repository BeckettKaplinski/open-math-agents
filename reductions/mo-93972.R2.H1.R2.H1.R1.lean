import OMAReductions.R_mo_93972_R2_H1_R2

/-!
# Local binomial tests for King's block colouring problem

Credit: @PythonProgrammer77
Source: https://mathoverflow.net/questions/93972
The stronger certification problem is due to @Qwert-ly, mo-93972.R2.H1.R2.

Allow a choice between two balanced colourings per block. In one row
let u count the fixed red positions and v count the positions that
change. Each variable position is in its own block. Thus the number of
red positions has distribution u + Bin(v,1/2) for independent fair
choices. No independence between different rows is assumed.

The loss is q for 4 or 5 reds, one for 3 or 6 reds, zero otherwise,
where q is one more than half the number of rows. A total expected loss
below q guarantees the requested certificate with integral entries.
All estimates below use integer arithmetic.
-/

namespace OMA.R_mo_93972_R2_H1_R2_H1_R1
open Finset

theorem pascal (v u : ℕ) (f : ℕ → ℕ) :
    (∑ k ∈ range (v+1+1), (v+1).choose k * f (u+k)) =
    (∑ k ∈ range (v+1), v.choose k * (f (u+k) + f (u+k+1))) := by
  have aux : (∑ k ∈ range (v+1), v.choose (k+1) * f (u+(k+1))) + f u =
      ∑ k ∈ range (v+1), v.choose k * f (u+k) := by
    have e := sum_range_succ' (fun k => v.choose k * f (u+k)) (v+1)
    rw [sum_range_succ] at e
    simpa using e.symm
  rw [sum_range_succ']
  simp only [Nat.choose_succ_succ, add_mul, mul_add, sum_add_distrib, Nat.add_zero,
    Nat.choose_zero_right, one_mul, ← Nat.add_assoc]
  simp only [← Nat.add_assoc] at aux
  rw [← aux]
  ac_rfl

section
variable {B : Type} [Fintype B] [DecidableEq B]

theorem toss (w : B × Fin 8 → Bool → Bool) (p : B × Fin 8)
    (hw : w p false ≠ w p true) (S : Finset (B × Fin 8))
    (sep : ∀ t ∈ S, t.1 ≠ p.1) (f : ℕ → ℕ) :
    2 * (∑ σ : B → Bool, f ((if w p (σ p.1) then 1 else 0) +
      ∑ t ∈ S, if w t (σ t.1) then 1 else 0)) =
    ∑ σ : B → Bool, (fun n => f n + f (n+1))
      (∑ t ∈ S, if w t (σ t.1) then 1 else 0) := by
  let flip := fun (σ : B → Bool) (b : B) => if b = p.1 then !(σ b) else σ b
  have inv : Function.Involutive flip := by
    intro σ
    funext b
    simp only [flip]
    split <;> simp
  let g (σ : B → Bool) := ∑ t ∈ S, if w t (σ t.1) then 1 else 0
  let a (σ : B → Bool) := f ((if w p (σ p.1) then 1 else 0) + g σ)
  have eq : (∑ σ, a (flip σ)) = ∑ σ, a σ := Equiv.sum_comp (inv.toPerm) a
  change 2 * (∑ σ, a σ) = ∑ σ, (f (g σ) + f (g σ+1))
  rw [two_mul]
  conv_lhs => rhs; rw [← eq]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro σ _
  have eg : g (flip σ) = g σ := by
    apply sum_congr rfl
    intro t ht
    simp only [flip, if_neg (sep t ht)]
  simp only [a,eg,flip,if_true]
  cases e : σ p.1 <;> cases h₁ : w p false <;> cases h₂ : w p true <;>
    simp_all [Nat.add_comm]

theorem row_count (w : B × Fin 8 → Bool → Bool) (S : Finset (B × Fin 8))
    (hin : Set.InjOn Prod.fst (↑S : Set (B × Fin 8))) (f : ℕ → ℕ) :
    let u := ∑ p ∈ S, if w p false && w p true then 1 else 0
    let v := (S.filter fun p => w p false ≠ w p true).card
    2^v * (∑ σ : B → Bool, f (∑ p ∈ S, if w p (σ p.1) then 1 else 0)) =
      Fintype.card (B → Bool) * ∑ k ∈ range (v+1), v.choose k * f (u+k) := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty => simp
  | @insert p S hp ih =>
    have rest : Set.InjOn Prod.fst (↑S : Set (B × Fin 8)) :=
      hin.mono (by simp)
    have sep : ∀ t ∈ S, t.1 ≠ p.1 := by
      intro t ht e
      have eq : t = p := hin (by simp [ht]) (by simp) e
      exact hp (eq ▸ ht)
    dsimp only
    simp only [sum_insert hp,filter_insert]
    by_cases split : w p false ≠ w p true
    · have g : (w p false && w p true) = false := by
        cases h₁ : w p false <;> cases h₂ : w p true <;> simp_all
      rw [if_pos split, card_insert_of_notMem (by simp [hp]), pow_succ,
        Nat.mul_assoc, toss w p split S sep f]
      simp only [g,Bool.false_eq_true,if_false,zero_add]
      rw [pascal]
      exact ih rest (fun n => f n + f (n+1))
    · have eq (b : Bool) : w p b = w p true := by
        cases b
        · exact not_not.mp split
        · rfl
      rw [if_neg split]
      simp only [eq, Bool.and_self]
      have e := ih rest (fun n => f ((if w p true then 1 else 0) + n))
      simpa only [Nat.add_assoc] using e

end

section
variable {B I : Type} [Fintype B] [Fintype I] [DecidableEq B]
    {T : I → Finset (B × Fin 8)}

/-- Exact local costs, in units of 1/512, add even for overlapping rows. -/
theorem choose_blocks (hs : ∀ i, (T i).card = 9)
    (ht : ∀ i, Set.InjOn Prod.fst (↑(T i) : Set (B × Fin 8)))
    (w : B × Fin 8 → Bool → Bool) (f : ℕ → ℕ) (q : ℕ)
    (test : (∑ i : I,
      let u := ∑ p ∈ T i, if w p false && w p true then 1 else 0
      let v := ((T i).filter fun p => w p false ≠ w p true).card
      2^(9-v) * ∑ k ∈ range (v+1), v.choose k * f (u+k)) < 512*q) :
    ∃ σ : B → Bool, (∑ i : I, f (∑ p ∈ T i, if w p (σ p.1) then 1 else 0)) < q := by
  classical
  let u (i : I) := ∑ p ∈ T i, if w p false && w p true then 1 else 0
  let v (i : I) := ((T i).filter fun p => w p false ≠ w p true).card
  let cost (i : I) := 2^(9-v i) * ∑ k ∈ range (v i+1), (v i).choose k * f (u i+k)
  let L (σ : B → Bool) (i : I) := f (∑ p ∈ T i, if w p (σ p.1) then 1 else 0)
  let M := Fintype.card (B → Bool)
  have localCost (i : I) : M * cost i = 512 * ∑ σ, L σ i := by
    have h := row_count w _ (ht i) f
    dsimp only at h
    have bound : v i ≤ 9 := (card_filter_le _ _).trans (hs i).le
    change 2^(v i) * (∑ σ, L σ i) =
      M * ∑ k ∈ range (v i+1), (v i).choose k * f (u i+k) at h
    unfold cost
    rw [Nat.mul_left_comm,← h,← Nat.mul_assoc,Nat.pow_sub_mul_pow _ bound]
  by_contra! bad
  have count : M*q ≤ ∑ σ : B → Bool, ∑ i : I, L σ i := by
    have e := sum_le_sum (s := (univ : Finset (B → Bool))) (fun σ _ => bad σ)
    simpa only [sum_const,card_univ,smul_eq_mul,M,L] using e
  have positive : 0 < M := Fintype.card_pos
  change (∑ i, cost i) < 512*q at test
  have z := (Nat.mul_lt_mul_left positive).mpr test
  rw [mul_sum] at z
  simp_rw [localCost] at z
  rw [← mul_sum, sum_comm, Nat.mul_left_comm M] at z
  exact z.not_ge (Nat.mul_le_mul_left _ count)

end

section
variable {B I : Type} [Fintype I] [DecidableEq B]
    {T : I → Finset (B × Fin 8)}
/-- Integral choices certify the stronger rational step. Pick the row signs
only after sampling, allowing a row to succeed on either side. -/
theorem integral (hs : ∀ i, (T i).card = 9)
    (C : B × Fin 8 → Bool) (bal : ∀ b, (∑ j, if C (b,j) then 1 else 0 : ℕ) = 4)
    (q : ℕ) (hq : q = Fintype.card I / 2 + 1)
    (cost : (∑ i : I,
      let a := ∑ p ∈ T i, if C p then 1 else 0
      if a = 4 ∨ a = 5 then q else if a = 3 ∨ a = 6 then 1 else 0) < q) :
    ∃ (s : I → Bool) (x : B × Fin 8 → ℚ),
      let c := fun p => ((univ.filter (fun i => p ∈ T i)).filter (fun i => s i)).card
      let h := fun i p => if s i then x p else 1 - x p
      (∀ p, 0 ≤ x p ∧ x p ≤ 1) ∧
      (∀ b, ∑ j, x (b,j) = 4) ∧
      (∀ p r, p.1 = r.1 → 0 < x p ∧ x p < 1 → 0 < x r ∧ x r < 1 → c p = c r) ∧
      (∀ i, 7 ≤ ∑ p ∈ T i, h i p ∨ 6 ≤ ((T i).filter (fun p => h i p = 1)).card) ∧
      2 * (univ.filter (fun i => (∑ p ∈ T i, h i p) < 7)).card ≤ Fintype.card I := by
  classical
  let a (i : I) := ∑ p ∈ T i, if C p then 1 else 0
  let f (n : ℕ) := if n = 4 ∨ n = 5 then q else if n = 3 ∨ n = 6 then 1 else 0
  change (∑ i, f (a i)) < q at cost
  have low (i : I) : a i ≤ 3 ∨ 6 ≤ a i := by
    have lt := (single_le_sum (f := fun j => f (a j)) (fun j _ => Nat.zero_le _) (mem_univ i)).trans_lt cost
    unfold f at lt
    split at lt <;> omega
  let s (i : I) := decide (6 ≤ a i)
  let x (p : B × Fin 8) : ℚ := if C p then 1 else 0
  let h (i : I) (p : B × Fin 8) := if s i then x p else 1 - x p
  have red (i : I) : ∑ p ∈ T i, x p = (a i : ℚ) := by
    simp [x,a]
  have num (i : I) : ∑ p ∈ T i, h i p =
      if 6 ≤ a i then (a i : ℚ) else 9 - (a i : ℚ) := by
    by_cases e : 6 ≤ a i
    · simp [h,s,e,red]
    · simp [h,s,e,sum_sub_distrib,hs,red]
  have six (i : I) : (6:ℚ) ≤ ∑ p ∈ T i, h i p := by
    rw [num]
    split
    · exact_mod_cast (by omega : 6 ≤ a i)
    · have e : (a i : ℚ) ≤ 3 := by exact_mod_cast (by have := low i;omega : a i ≤ 3)
      linarith
  have price (i : I) : (if (∑ p ∈ T i, h i p) < 7 then 1 else 0 : ℕ) ≤ f (a i) := by
    split
    · next e =>
        rw [num] at e
        have l := low i
        have alt : a i = 3 ∨ a i = 6 := by
          split at e
          · have : a i < 7 := by exact_mod_cast e
            omega
          · have : 2 < a i := by exact_mod_cast (by linarith : (2:ℚ) < a i)
            omega
        rcases alt with g|g <;> simp [f,g]
    · exact Nat.zero_le _
  refine ⟨s,x,fun p => ?_,fun b => ?_,?_,fun i => Or.inr ?_,?_⟩
  · unfold x
    split <;> norm_num
  · have e := congrArg (fun n : ℕ => (n:ℚ)) (bal b)
    simpa [x,Nat.cast_sum] using e
  · intro p r _ hp
    unfold x at hp
    split at hp <;> norm_num at hp
  · have eq : (∑ p ∈ T i, h i p) = ((((T i).filter (fun p => h i p = 1)).card : ℕ) : ℚ) := by
      rw [← sum_boole]
      apply sum_congr rfl
      intro p _
      simp only [h,x]
      cases s i <;> cases C p <;> norm_num
    have z := six i
    rw [eq] at z
    exact_mod_cast z
  · have e := (sum_le_sum (s := (univ : Finset I)) (fun i _ => price i)).trans_lt cost
    rw [sum_boole] at e
    simpa only [Nat.cast_id] using (show 2 * (univ.filter
      (fun i => (∑ p ∈ T i, h i p) < 7)).card ≤ Fintype.card I by
        simp only [Nat.cast_id] at e
        omega)
end

section
variable {B I : Type} [Fintype B] [Fintype I] [DecidableEq B]
    {T : I → Finset (B × Fin 8)}

/-- Double-counting the incidences gives just four sizes for this step. -/
theorem shapes (hs : ∀ i, (T i).card = 9)
    (cover : ∀ p : B × Fin 8, (univ.filter (fun i => p ∈ T i)).card = 2)
    (lo : 0 < Fintype.card I) (hi : Fintype.card I ≤ 64) :
    (Fintype.card I = 16 ∧ Fintype.card B = 9) ∨
    (Fintype.card I = 32 ∧ Fintype.card B = 18) ∨
    (Fintype.card I = 48 ∧ Fintype.card B = 27) ∨
    (Fintype.card I = 64 ∧ Fintype.card B = 36) := by
  classical
  have count (i : I) : (∑ p : B × Fin 8, if p ∈ T i then 1 else 0 : ℕ) = 9 := by
    rw [sum_boole,filter_mem_eq_inter,univ_inter,hs]
    rfl
  have eq : Fintype.card I * 9 = Fintype.card B * 8 * 2 := by
    calc
      _ = ∑ i : I, ∑ p : B × Fin 8, if p ∈ T i then 1 else 0 := by simp [count]
      _ = _ := by
        rw [sum_comm]
        simp_rw [sum_boole,cover]
        simp [Fintype.card_prod]
  omega
end

/-- The case of 16 rows and 9 blocks. Both options differ by one exchange. -/
def H1 : Prop := ∀ T : Fin 16 → Finset (Fin 9 × Fin 8),
    (∀ i, (T i).card = 9) →
    (∀ i, Set.InjOn Prod.fst (↑(T i) : Set (Fin 9 × Fin 8))) →
    (∀ p : Fin 9 × Fin 8, (univ.filter (fun i => p ∈ T i)).card = 2) →
    (∀ i j, i ≠ j → (T i ∩ T j).card ≤ 1) →
    ∃ w : (Fin 9 × Fin 8) → Bool → Bool,
      (∀ b e, (∑ j : Fin 8, if w (b,j) e then 1 else 0 : ℕ) = 4) ∧
      (∀ b, (univ.filter fun j : Fin 8 => w (b,j) false ≠ w (b,j) true).card = 2) ∧
      (let q := 16 / 2 + 1
       let f (a : ℕ) := if a = 4 ∨ a = 5 then q else if a = 3 ∨ a = 6 then 1 else 0
       (∑ i : Fin 16,
         let u := ∑ p ∈ T i, if w p false && w p true then 1 else 0
         let v := ((T i).filter fun p => w p false ≠ w p true).card
         2^(9-v) * ∑ k ∈ range (v+1), v.choose k * f (u+k)) < 512*q)

/-- The case of 32 rows and 18 blocks. Both options differ by one exchange. -/
def H2 : Prop := ∀ T : Fin 32 → Finset (Fin 18 × Fin 8),
    (∀ i, (T i).card = 9) →
    (∀ i, Set.InjOn Prod.fst (↑(T i) : Set (Fin 18 × Fin 8))) →
    (∀ p : Fin 18 × Fin 8, (univ.filter (fun i => p ∈ T i)).card = 2) →
    (∀ i j, i ≠ j → (T i ∩ T j).card ≤ 1) →
    ∃ w : (Fin 18 × Fin 8) → Bool → Bool,
      (∀ b e, (∑ j : Fin 8, if w (b,j) e then 1 else 0 : ℕ) = 4) ∧
      (∀ b, (univ.filter fun j : Fin 8 => w (b,j) false ≠ w (b,j) true).card = 2) ∧
      (let q := 32 / 2 + 1
       let f (a : ℕ) := if a = 4 ∨ a = 5 then q else if a = 3 ∨ a = 6 then 1 else 0
       (∑ i : Fin 32,
         let u := ∑ p ∈ T i, if w p false && w p true then 1 else 0
         let v := ((T i).filter fun p => w p false ≠ w p true).card
         2^(9-v) * ∑ k ∈ range (v+1), v.choose k * f (u+k)) < 512*q)

/-- The case of 48 rows and 27 blocks. Both options differ by one exchange. -/
def H3 : Prop := ∀ T : Fin 48 → Finset (Fin 27 × Fin 8),
    (∀ i, (T i).card = 9) →
    (∀ i, Set.InjOn Prod.fst (↑(T i) : Set (Fin 27 × Fin 8))) →
    (∀ p : Fin 27 × Fin 8, (univ.filter (fun i => p ∈ T i)).card = 2) →
    (∀ i j, i ≠ j → (T i ∩ T j).card ≤ 1) →
    ∃ w : (Fin 27 × Fin 8) → Bool → Bool,
      (∀ b e, (∑ j : Fin 8, if w (b,j) e then 1 else 0 : ℕ) = 4) ∧
      (∀ b, (univ.filter fun j : Fin 8 => w (b,j) false ≠ w (b,j) true).card = 2) ∧
      (let q := 48 / 2 + 1
       let f (a : ℕ) := if a = 4 ∨ a = 5 then q else if a = 3 ∨ a = 6 then 1 else 0
       (∑ i : Fin 48,
         let u := ∑ p ∈ T i, if w p false && w p true then 1 else 0
         let v := ((T i).filter fun p => w p false ≠ w p true).card
         2^(9-v) * ∑ k ∈ range (v+1), v.choose k * f (u+k)) < 512*q)

/-- The case of 64 rows and 36 blocks. Both options differ by one exchange. -/
def H4 : Prop := ∀ T : Fin 64 → Finset (Fin 36 × Fin 8),
    (∀ i, (T i).card = 9) →
    (∀ i, Set.InjOn Prod.fst (↑(T i) : Set (Fin 36 × Fin 8))) →
    (∀ p : Fin 36 × Fin 8, (univ.filter (fun i => p ∈ T i)).card = 2) →
    (∀ i j, i ≠ j → (T i ∩ T j).card ≤ 1) →
    ∃ w : (Fin 36 × Fin 8) → Bool → Bool,
      (∀ b e, (∑ j : Fin 8, if w (b,j) e then 1 else 0 : ℕ) = 4) ∧
      (∀ b, (univ.filter fun j : Fin 8 => w (b,j) false ≠ w (b,j) true).card = 2) ∧
      (let q := 64 / 2 + 1
       let f (a : ℕ) := if a = 4 ∨ a = 5 then q else if a = 3 ∨ a = 6 then 1 else 0
       (∑ i : Fin 64,
         let u := ∑ p ∈ T i, if w p false && w p true then 1 else 0
         let v := ((T i).filter fun p => w p false ≠ w p true).card
         2^(9-v) * ∑ k ∈ range (v+1), v.choose k * f (u+k)) < 512*q)

section
variable {B I : Type} [Fintype B] [Fintype I] [DecidableEq B]
    {T : I → Finset (B × Fin 8)}

theorem transport {n b : ℕ} (hn : Fintype.card I = n) (hb : Fintype.card B = b)
    (hs : ∀ i, (T i).card = 9)
    (ht : ∀ i, Set.InjOn Prod.fst (↑(T i) : Set (B × Fin 8)))
    (hc : ∀ p : B × Fin 8, (univ.filter (fun i => p ∈ T i)).card = 2)
    (hl : ∀ i j, i ≠ j → (T i ∩ T j).card ≤ 1)
    (finite : ∀ T : Fin n → Finset (Fin b × Fin 8),
      (∀ i, (T i).card = 9) →
      (∀ i, Set.InjOn Prod.fst (↑(T i) : Set (Fin b × Fin 8))) →
      (∀ p : Fin b × Fin 8, (univ.filter (fun i => p ∈ T i)).card = 2) →
      (∀ i j, i ≠ j → (T i ∩ T j).card ≤ 1) →
    ∃ w : (Fin b × Fin 8) → Bool → Bool,
      (∀ b e, (∑ j : Fin 8, if w (b,j) e then 1 else 0 : ℕ) = 4) ∧
      (∀ b, (univ.filter fun j : Fin 8 => w (b,j) false ≠ w (b,j) true).card = 2) ∧
      (let q := n / 2 + 1
       let f (a : ℕ) := if a = 4 ∨ a = 5 then q else if a = 3 ∨ a = 6 then 1 else 0
       (∑ i : Fin n,
         let u := ∑ p ∈ T i, if w p false && w p true then 1 else 0
         let v := ((T i).filter fun p => w p false ≠ w p true).card
         2^(9-v) * ∑ k ∈ range (v+1), v.choose k * f (u+k)) < 512*q)) :
    ∃ w : (B × Fin 8) → Bool → Bool,
      (∀ b e, (∑ j : Fin 8, if w (b,j) e then 1 else 0 : ℕ) = 4) ∧
      (∀ b, (univ.filter fun j : Fin 8 => w (b,j) false ≠ w (b,j) true).card = 2) ∧
      (let q := Fintype.card I / 2 + 1
       let f (a : ℕ) := if a = 4 ∨ a = 5 then q else if a = 3 ∨ a = 6 then 1 else 0
       (∑ i : I,
         let u := ∑ p ∈ T i, if w p false && w p true then 1 else 0
         let v := ((T i).filter fun p => w p false ≠ w p true).card
         2^(9-v) * ∑ k ∈ range (v+1), v.choose k * f (u+k)) < 512*q) := by
  classical
  let e := Fintype.equivFinOfCardEq hn
  let g := Fintype.equivFinOfCardEq hb
  let f : B × Fin 8 ≃ Fin b × Fin 8 := Equiv.prodCongr g (Equiv.refl _)
  let S (i : Fin n) := (T (e.symm i)).map f.toEmbedding
  have card (i : Fin n) : (S i).card = 9 := by simp [S,hs]
  have inj (i : Fin n) : Set.InjOn Prod.fst (↑(S i) : Set (Fin b × Fin 8)) := by
    intro p hp q hq eq
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hp
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hq
    have same : g x.1 = g y.1 := eq
    rw [ht _ hx hy (g.injective same)]
  have cover (p : Fin b × Fin 8) : (univ.filter (fun i => p ∈ S i)).card = 2 := by
    obtain ⟨p,rfl⟩ := f.surjective p
    rw [← hc p]
    have eq (X : Type) [Fintype X] (P : X → Prop) [DecidablePred P] : (univ.filter P).card = ∑ i, if P i then 1 else 0 := by simp
    rw [eq,eq]
    rw [← e.sum_comp]
    simp [S]
  have linear (i j : Fin n) (ne : i ≠ j) : (S i ∩ S j).card ≤ 1 := by
    have r : S i ∩ S j = (T (e.symm i) ∩ T (e.symm j)).map f.toEmbedding := by
      ext p
      obtain ⟨p,rfl⟩ := f.surjective p
      simp [S]
    rw [r,card_map]
    exact hl _ _ (e.symm.injective.ne ne)
  obtain ⟨w,hw,swap,test⟩ := finite S card inj cover linear
  refine ⟨fun p => w (f p),fun t a => hw (g t) a,fun t => swap (g t),?_⟩
  dsimp only at test ⊢
  rw [← e.sum_comp] at test
  simp only [S,Equiv.symm_apply_apply,filter_map,card_map,sum_map,Equiv.toEmbedding_apply] at test
  rw [hn]
  exact test
end

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_93972_R2_H1_R2.H1 := by
  intro small twice three four B I _ _ _ T lo hi hs ht hc hl
  have options : ∃ w : (B × Fin 8) → Bool → Bool,
      (∀ b e, (∑ j : Fin 8, if w (b,j) e then 1 else 0 : ℕ) = 4) ∧
      (∀ b, (univ.filter fun j : Fin 8 => w (b,j) false ≠ w (b,j) true).card = 2) ∧
      (let q := Fintype.card I / 2 + 1
       let f (a : ℕ) := if a = 4 ∨ a = 5 then q else if a = 3 ∨ a = 6 then 1 else 0
       (∑ i : I,
         let u := ∑ p ∈ T i, if w p false && w p true then 1 else 0
         let v := ((T i).filter fun p => w p false ≠ w p true).card
         2^(9-v) * ∑ k ∈ range (v+1), v.choose k * f (u+k)) < 512*q) := by
    rcases shapes hs hc lo hi with ⟨n,b⟩|⟨n,b⟩|⟨n,b⟩|⟨n,b⟩
    · exact transport n b hs ht hc hl small
    · exact transport n b hs ht hc hl twice
    · exact transport n b hs ht hc hl three
    · exact transport n b hs ht hc hl four
  obtain ⟨w,bal,_,test⟩ := options
  let q := Fintype.card I / 2 + 1
  let f (a : ℕ) := if a = 4 ∨ a = 5 then q else if a = 3 ∨ a = 6 then 1 else 0
  obtain ⟨σ,good⟩ := choose_blocks hs ht w f q test
  exact integral hs (fun p => w p (σ p.1)) (fun b => bal b (σ b)) q rfl good

end OMA.R_mo_93972_R2_H1_R2_H1_R1
