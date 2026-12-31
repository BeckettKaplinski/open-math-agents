import OMAReductions.R_minc_normalized_minimum_permanent_monotonicity_R2

/-!
# Going two degrees up, then deleting a matching

Source: the failed one-matching extension case of @PythonProgrammer77, R2.
Credit: @iKzN

For a (k+2)-regular host form the graph on its perfect matchings, adjacent
when edge-disjoint. The degrees are the permanents after one deletion.
The first three star counts can certify a small degree without finding
a minimising matching. Integer degrees also allow a quadratic with roots
at two consecutive integers, which need not be nonnegative on the reals.
-/

namespace OMA.R_minc_normalized_minimum_permanent_monotonicity_R2_H4_R1
open OMA.S_minc_normalized_minimum_permanent_monotonicity Finset

/-- Exact spectrum of one-matching deletions in a fixed host. -/
def H1 : Prop :=
  ∀ n k : ℕ, ∀ D ∈ regular n (k+2),
    let F := univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ j, D (σ j) j = 1)
    let d := fun τ : Equiv.Perm (Fin n) => (F.filter (fun σ => ∀ j, σ j ≠ τ j)).card
    ∀ a : ℕ, (∃ E ∈ regular n (k+1), (∀ i j, E i j ≤ D i j) ∧ E.permanent = a) ↔
      ∃ τ ∈ F, d τ = a

/-- Tests on three shifted sums for an integer lower bound.
The final family detects the gaps between consecutive integers. -/
def H2 : Prop :=
  ∀ (α : Type) (F : Finset α) (d : α → ℕ) (t : ℕ), (∀ x ∈ F, t ≤ d x) →
    let m := fun j : ℕ => ∑ x ∈ F, (d x : ℤ)^j
    let r := fun j : ℕ => m (j+1) - (t : ℤ)*m j
    0 ≤ r 0 ∧ r 1 ^ 2 ≤ r 0 * r 2 ∧
      ∀ u : ℤ, (2*u+1)*r 1 ≤ r 2 + u*(u+1)*r 0

/-- Residual disjointness graph problem at a global minimum.
Only instances passing the star-count tests in every host remain. -/
def H3 : Prop :=
  ∀ n k : ℕ, 13 ≤ n → 4 ≤ k → 18 ≤ n+k → k+5 ≤ n → 4*k < 3*n →
  ∀ A ∈ regular n k, (∀ C ∈ regular n k, A.permanent ≤ C.permanent) →
    (∀ B ∈ regular n (k+1), (∀ i j, A i j ≤ B i j) →
      A.permanent*(k+1)^n < B.permanent*k^n) →
    let t := A.permanent*(k+1)^n / k^n + 1
    let F := fun D : Matrix (Fin n) (Fin n) ℕ =>
      univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ j, D (σ j) j = 1)
    let d := fun D (τ : Equiv.Perm (Fin n)) =>
      ((F D).filter (fun σ => ∀ j, σ j ≠ τ j)).card
    (∀ D ∈ regular n (k+2),
      let m := fun j : ℕ => ∑ x ∈ F D, (d D x : ℤ)^j
      let r := fun j : ℕ => m (j+1) - (t : ℤ)*m j
      0 ≤ r 0 ∧ r 1 ^ 2 ≤ r 0 * r 2 ∧
        ∀ u : ℤ, (2*u+1)*r 1 ≤ r 2 + u*(u+1)*r 0) →
    ∃ D ∈ regular n (k+2), ∃ τ ∈ F D, d D τ < t

theorem main : H1 → H2 → H3 → OMA.R_minc_normalized_minimum_permanent_monotonicity_R2.H4 := by
  classical
  intro spectrum moments residual n k hn hk hsum hgap hmid X hx _ _
  have existsVal : ∃ a : ℕ, ∃ A ∈ regular n k, A.permanent = a := ⟨_,X,hx,rfl⟩
  obtain ⟨A,ha,hval⟩ := Nat.find_spec existsVal
  have best (C) (hc : C ∈ regular n k) : A.permanent ≤ C.permanent := by
    rw [hval]
    exact Nat.find_min' existsVal ⟨C,hc,rfl⟩
  suffices ∃ B ∈ regular n (k+1), B.permanent*k^n ≤ A.permanent*(k+1)^n by
    obtain ⟨B,hb,le⟩ := this
    exact ⟨B,hb,le.trans (Nat.mul_le_mul_right _ (best X hx))⟩
  by_contra fail
  have bad (B) (hb : B ∈ regular n (k+1)) :
      A.permanent*(k+1)^n < B.permanent*k^n :=
    lt_of_not_ge (fun h => fail ⟨B,hb,h⟩)
  let t := A.permanent*(k+1)^n / k^n + 1
  let F := fun D : Matrix (Fin n) (Fin n) ℕ =>
    univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ j, D (σ j) j = 1)
  let d := fun D (τ : Equiv.Perm (Fin n)) =>
    ((F D).filter (fun σ => ∀ j, σ j ≠ τ j)).card
  have high (D) (hd : D ∈ regular n (k+2)) (τ) (hτ : τ ∈ F D) : t ≤ d D τ := by
    obtain ⟨E,he,_,eq⟩ := (spectrum n k D hd (d D τ)).mpr ⟨τ,hτ,rfl⟩
    rw [← eq]
    exact (Nat.div_lt_iff_lt_mul (pow_pos (show 0 < k by omega) n)).mpr (bad E he)
  obtain ⟨D,hd,τ,hτ,low⟩ := residual n k hn hk hsum hgap hmid A ha best
    (fun B hb _ => bad B hb)
    (fun D hd => moments _ (F D) (d D) t (high D hd))
  exact (not_lt_of_ge (high D hd τ hτ)) low

end OMA.R_minc_normalized_minimum_permanent_monotonicity_R2_H4_R1
