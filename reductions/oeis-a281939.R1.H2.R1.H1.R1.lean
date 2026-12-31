import OMAReductions.R_oeis_a281939_R1_H2_R1
import Mathlib

/-!
# Five square tests for the primitive even branch of A281939

Credit: @ckpxgfnksd-max
Source: https://oeis.org/A281939 (Zhi-Wei Sun, part (i), statement by @JeremyDevs).
Parent: @MonMothma1ABY, https://github.com/lefttosolve2/open-math-agents/pull/402158

Starting at |j|, move right by multiples of five until another step would
exceed the square root. The residue of the square is unchanged and the
right side of the desired inequality only decreases. Thus five tests
suffice, independently of the size of the modulus.

Write n = 2m, 4m or 8m with m odd. In the last two branches the lifted
quartic bases are even. For n = 4m we also halve the modulus and write
the odd root as 2k+1 before cancelling a factor of two.
-/

namespace OMA.R_oeis_a281939_R1_H2_R1_H1_R1

private theorem top_five (d : ℕ) (A B : ℤ) (hb : 0 ≤ B)
    (test : ∀ i : Fin 5, let y : ℤ := (Nat.sqrt d - i.val : ℕ);
                       ((d : ℤ)-y^2)%5 = 0 → A ≤ B*((d : ℤ)-y^2))
    (j : ℤ) (hj : j^2 ≤ d) (hm : ((d : ℤ)-j^2)%5 = 0) :
    A ≤ B*((d : ℤ)-j^2) := by
  obtain ⟨x, hx⟩ : ∃ x : ℕ, j^2 = (x : ℤ)^2 := by
    by_cases h : 0 ≤ j
    · exact ⟨j.toNat, by rw [Int.toNat_of_nonneg h]⟩
    · exact ⟨(-j).toNat, by rw [Int.toNat_of_nonneg (by omega), neg_sq]⟩
  rw [hx] at hj hm ⊢
  have bound : x ≤ Nat.sqrt d := Nat.le_sqrt.mpr (by
    rw [pow_two] at hj
    exact_mod_cast hj)
  let i : Fin 5 := ⟨(Nat.sqrt d - x)%5, by omega⟩
  let y := Nat.sqrt d - i.val
  have xy : x ≤ y := by dsimp [y, i]; omega
  have div : (5 : ℤ) ∣ (y : ℤ) - x := by dsimp [y, i]; omega
  obtain ⟨l, hl⟩ := div
  have diff : (d : ℤ)-(y : ℤ)^2 =
      (d : ℤ)-(x : ℤ)^2 - 5*(l*((y : ℤ)+x)) := by
    linear_combination -((y : ℤ)+x) * hl
  have match5 : ((d : ℤ)-(y : ℤ)^2)%5 = 0 := by omega
  have sq : (x : ℤ)^2 ≤ (y : ℤ)^2 := by
    exact_mod_cast Nat.pow_le_pow_left xy 2
  exact (test i match5).trans (mul_le_mul_of_nonneg_left (sub_le_sub_left sq _) hb)

def H1 : Prop :=
  ∀ m : ℕ, 262144 ≤ m → m % 2 = 1 →
    ∃ (t u s d : ℕ) (k : ℤ),
      20*m = 5*t^4 + u^4 + s^2*d ∧ 2*m ≤ u^4 ∧
      (d%4 = 1 ∨ d%8 = 6) ∧ (d : ℤ) ∣ k^2+5 ∧
      ∀ i : Fin 5, let y : ℤ := (Nat.sqrt d - i.val : ℕ);
                   ((d : ℤ)-y^2)%5 = 0 →
                     5*(t : ℤ)^4 ≤ (s : ℤ)^2*((d : ℤ)-y^2)

def H2 : Prop :=
  ∀ m : ℕ, 131072 ≤ m → m % 2 = 1 →
    ∃ (t u s d : ℕ) (k : ℤ),
      5*m = 10*t^4 + 2*u^4 + s^2*d ∧ m ≤ 4*u^4 ∧
      d%4 = 3 ∧ (d : ℤ) ∣ 2*k*(k+1)+3 ∧
      ∀ i : Fin 5, let y : ℤ := (Nat.sqrt (2*d) - i.val : ℕ);
                   (2*(d : ℤ)-y^2)%5 = 0 →
                     20*(t : ℤ)^4 ≤ (s : ℤ)^2*(2*(d : ℤ)-y^2)

def H3 : Prop :=
  ∀ m : ℕ, 65536 ≤ m → m % 2 = 1 →
    ∃ (t u s d : ℕ) (k : ℤ),
      5*m = 5*t^4 + u^4 + s^2*d ∧ m ≤ 2*u^4 ∧
      (d%4 = 1 ∨ d%8 = 6) ∧ (d : ℤ) ∣ k^2+5 ∧
      ∀ i : Fin 5, let y : ℤ := (Nat.sqrt d - i.val : ℕ);
                   ((d : ℤ)-y^2)%5 = 0 →
                     5*(t : ℤ)^4 ≤ (s : ℤ)^2*((d : ℤ)-y^2)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a281939_R1_H2_R1.H1 := by
  intro one two three n hn he h16
  by_cases h4 : n%4 = 0
  · by_cases h8 : n%8 = 0
    · obtain ⟨t,u,s,d,k,eq,lo,hd,hk,test⟩ := three (n/8) (by omega) (by omega)
      refine ⟨2*t,2*u,4*s,d,k,?_,?_,hd,hk,?_⟩
      · rw [show 10*n = 16*(5*(n/8)) by omega, eq]
        ring
      · rw [mul_pow, show (2 : ℕ)^4 = 16 by decide]
        omega
      · intro j hj hm
        have h := top_five d _ _ (sq_nonneg (s : ℤ)) test j hj hm
        push_cast
        linarith
    · obtain ⟨t,u,s,d,k,eq,lo,hd,hk,test⟩ := two (n/4) (by omega) (by omega)
      refine ⟨2*t,2*u,2*s,2*d,2*k+1,?_,?_,Or.inr (by omega),?_,?_⟩
      · rw [show 10*n = 8*(5*(n/4)) by omega, eq]
        ring
      · rw [mul_pow, show (2 : ℕ)^4 = 16 by decide]
        omega
      · obtain ⟨l,hl⟩ := hk
        refine ⟨l, ?_⟩
        push_cast
        linear_combination 2 * hl
      · intro j hj hm
        have test' : ∀ i : Fin 5, let y : ℤ := (Nat.sqrt (2*d) - i.val : ℕ);
                                  (((2*d : ℕ) : ℤ)-y^2)%5 = 0 →
                                    20*(t : ℤ)^4 ≤ (s : ℤ)^2*(((2*d : ℕ) : ℤ)-y^2) := by
          push_cast
          exact test
        have h := top_five (2*d) _ _ (sq_nonneg (s : ℤ)) test' j hj hm
        push_cast at h ⊢
        linarith
  · obtain ⟨t,u,s,d,k,eq,lo,hd,hk,test⟩ := one (n/2) (by omega) (by omega)
    exact ⟨t,u,s,d,k,by rw [show 10*n = 20*(n/2) by omega, eq],by omega,hd,hk,
      top_five d _ _ (sq_nonneg (s : ℤ)) test⟩

end OMA.R_oeis_a281939_R1_H2_R1_H1_R1
