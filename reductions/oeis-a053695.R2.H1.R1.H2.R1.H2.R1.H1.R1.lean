import OMAReductions.R_oeis_a053695_R2_H1_R1_H2_R1_H2_R1

/-!
Bisect H1 band (321, 642] at m = 481.
-/

namespace OMA.R_oeis_a053695_R2_H1_R1_H2_R1_H2_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ m : ℕ, 321 < m → m ≤ 481 → let w := 2 * ((m^2+2)/3)
    let F := Finset.Ico (2^(m+3)) (2^(m+4))
    let S := fun x : ℕ => ((Finset.Ioc x (x+w)).filter (fun n => n^9 < n.minFac^19)).card
    let T := fun x : ℕ => ((Finset.Ioc w (Nat.sqrt (x+w))).filter (fun p =>
      p.Prime ∧ p ≤ x % p + w ∧ p ≤ x/p+1 ∧ (x/p+1)^9 < p^10 ∧ (x/p+1).Prime)).card
    ∀ j : ℕ, 2 ≤ j → j ≤ 8*m →
      (90*m)^j * (∑ x ∈ F, (16:ℕ)^(8*m-S x) * (T x).choose j) ≤
        m * 2^(m/20) * w.choose j * (∑ x ∈ F, (16:ℕ)^(8*m-S x))

def H2 : Prop :=
  ∀ m : ℕ, 481 < m → m ≤ 642 → let w := 2 * ((m^2+2)/3)
    let F := Finset.Ico (2^(m+3)) (2^(m+4))
    let S := fun x : ℕ => ((Finset.Ioc x (x+w)).filter (fun n => n^9 < n.minFac^19)).card
    let T := fun x : ℕ => ((Finset.Ioc w (Nat.sqrt (x+w))).filter (fun p =>
      p.Prime ∧ p ≤ x % p + w ∧ p ≤ x/p+1 ∧ (x/p+1)^9 < p^10 ∧ (x/p+1).Prime)).card
    ∀ j : ℕ, 2 ≤ j → j ≤ 8*m →
      (90*m)^j * (∑ x ∈ F, (16:ℕ)^(8*m-S x) * (T x).choose j) ≤
        m * 2^(m/20) * w.choose j * (∑ x ∈ F, (16:ℕ)^(8*m-S x))

theorem main : H1 → H2 → OMA.R_oeis_a053695_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 m hlo hhi
  by_cases h : m ≤ 481
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a053695_R2_H1_R1_H2_R1_H2_R1_H1_R1
