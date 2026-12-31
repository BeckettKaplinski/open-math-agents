import OMAStatements.S_oeis_a279056_c2
import Mathlib

/-!
# A279056(i). Exact descent and two families of paired representations

Source: https://oeis.org/A279056
The descent follows @mattdax's desk note 3323571. The constructions with
a zero coordinate and with x = z build on @vavo's notes of December 30.

Multiplication of every coordinate by four gives a bijection between
representations of n and of 16n. In the reverse direction it matters that
the cubic is a square. The four-square equation alone would also allow
all four coordinates to be 2 modulo 4.

H1 asks for the exact count at the five bases. This gives the converse
to the proposed uniqueness restriction at every power of 16 as well.
H2 asks for two distinct witnesses on the remaining primitive inputs.
We remove two explicit families from H2 by constructing both witnesses.
-/

namespace OMA.R_oeis_a279056_c2_R2
open OMA.S_oeis_a279056_c2

/-- Exact singleton checks at the five listed bases. -/
def H1 : Prop :=
  ∀ m ∈ ({1, 79, 143, 184, 575} : Finset ℕ), ∃! v, Represents m v

/-- Residual inputs after removing factors of 16 and two constructive families. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → ¬ 16 ∣ m → m ∉ ({1, 79, 143, 184, 575} : Finset ℕ) →
    (¬ ∃ a b t : ℕ, 0 < a ∧ 0 < b ∧ m = a^2 + b^2 + t^4) →
    (¬ ∃ a b t : ℕ, 0 < a ∧ 0 < b ∧ a ≠ b ∧ m = a^2 + b^2 + 2*t^4) →
    ∃ v u, Represents m v ∧ Represents m u ∧ v ≠ u

private theorem sq4 {r : ℤ} (h : IsSquare (4*r)) : IsSquare r := by
  obtain ⟨s,hs⟩ := h
  rcases Int.even_or_odd s with ⟨t,ht⟩|⟨t,ht⟩
  · refine ⟨t, ?_⟩
    rw [ht] at hs
    nlinarith
  · rw [ht] at hs
    ring_nf at hs
    omega

private theorem mod8 (n : ℕ) :
    (n%2 = 0 ∧ (n^2%8 = 0 ∨ n^2%8 = 4)) ∨ (n%2 = 1 ∧ n^2%8 = 1) := by
  rw [Nat.pow_mod]
  have h : n%2 = n%8%2 := by omega
  rw [h]
  have : n%8 < 8 := Nat.mod_lt _ (by decide)
  interval_cases n%8 <;> decide

private theorem even_x {x y z : ℕ}
    (h : IsSquare (8 * ((x:ℤ)^3 + 4*y*z*(y-z)))) : x%2 = 0 := by
  rw [show (8:ℤ) = 4*2 by decide, mul_assoc] at h
  obtain ⟨s,hs⟩ := sq4 h
  by_contra hx
  obtain ⟨t,ht⟩ : Odd (x:ℤ) := by
    rcases Int.even_or_odd (x:ℤ) with ⟨u,hu⟩|ho
    · omega
    · exact ho
  rw [ht] at hs
  rcases Int.even_or_odd s with ⟨u,hu⟩|⟨u,hu⟩ <;> rw [hu] at hs <;> ring_nf at hs <;> omega

theorem scale {n w x y z : ℕ} :
    Represents (16*n) (4*w,4*x,4*y,4*z) ↔ Represents n (w,x,y,z) := by
  simp only [Represents, Nat.cast_mul, Nat.cast_ofNat]
  rw [show (4*w)^2 + (4*x)^2 + (4*y)^2 + (4*z)^2 = 16*(w^2+x^2+y^2+z^2) by ring]
  rw [show (4*(x:ℤ))^3+4*(4*y)*(4*z)*(4*y-4*z) =
    4*(4*(4*((x:ℤ)^3+4*y*z*(y-z)))) by ring]
  constructor
  · rintro ⟨hw,he,h⟩
    exact ⟨by omega,by omega,sq4 (sq4 (sq4 h))⟩
  · rintro ⟨hw,he,s,hs⟩
    refine ⟨by omega, by omega, 8*s, ?_⟩
    rw [hs]
    ring

private theorem halves (n : ℕ) (h : n%2 = 0) : ∃ a : ℕ, n = 2*a :=
  ⟨n/2, by omega⟩

theorem descend {n w x y z : ℕ} (h : Represents (16*n) (w,x,y,z)) :
    ∃ a b c d : ℕ, w = 4*a ∧ x = 4*b ∧ y = 4*c ∧ z = 4*d ∧ Represents n (a,b,c,d) := by
  have e := h.2.1
  have he : w%2 = 0 ∧ x%2 = 0 ∧ y%2 = 0 ∧ z%2 = 0 := by
    have := mod8 w
    have := mod8 x
    have := mod8 y
    have := mod8 z
    omega
  obtain ⟨a,rfl⟩ := halves w he.1
  obtain ⟨b,rfl⟩ := halves x he.2.1
  obtain ⟨c,rfl⟩ := halves y he.2.2.1
  obtain ⟨d,rfl⟩ := halves z he.2.2.2
  have hb : b%2 = 0 := by
    apply even_x (y := c) (z := d)
    have hs := h.2.2
    push_cast at hs
    convert hs using 1
    ring
  have e' : a^2+b^2+c^2+d^2 = 4*n := by nlinarith
  have he' : a%2 = 0 ∧ c%2 = 0 ∧ d%2 = 0 := by
    have := mod8 a
    have := mod8 b
    have := mod8 c
    have := mod8 d
    omega
  obtain ⟨i,rfl⟩ := halves a he'.1
  obtain ⟨j,rfl⟩ := halves b hb
  obtain ⟨k,rfl⟩ := halves c he'.2.1
  obtain ⟨l,rfl⟩ := halves d he'.2.2
  refine ⟨i,j,k,l, by ring,by ring,by ring,by ring, scale.mp ?_⟩
  convert h using 1; ring_nf

theorem unique_scale {n : ℕ} (h : ∃! v, Represents n v) :
    ∃! v, Represents (16*n) v := by
  obtain ⟨⟨w,x,y,z⟩,hv,only⟩ := h
  refine ⟨(4*w,4*x,4*y,4*z),scale.mpr hv,?_⟩
  rintro ⟨i,j,k,l⟩ hg
  obtain ⟨a,b,c,d,rfl,rfl,rfl,rfl,hu⟩ := descend hg
  exact congrArg (fun v : ℕ × ℕ × ℕ × ℕ => (4*v.1,4*v.2.1,4*v.2.2.1,4*v.2.2.2))
    (only _ hu)

/-- The five finite singleton checks imply exact uniqueness for all listed inputs. -/
theorem unique_family (base : H1) {n : ℕ} (listed : Listed n) :
    ∃! v, Represents n v := by
  obtain ⟨k,m,hm,rfl⟩ := listed
  induction k with
  | zero => simpa using base m hm
  | succ k ih =>
    rw [pow_succ',mul_assoc]
    exact unique_scale ih

theorem pair_one {m a b t : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hm : m = a^2+b^2+t^4) :
    ∃ v u, Represents m v ∧ Represents m u ∧ v ≠ u := by
  subst m
  refine ⟨(a,t^2,b,0),(a,t^2,0,b),⟨ha,by ring,t^3,?_⟩,⟨ha,by ring,t^3,?_⟩,?_⟩
  · push_cast; ring
  · push_cast; ring
  · simp [hb.ne']

theorem pair_two {m a b t : ℕ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b)
    (hm : m = a^2+b^2+2*t^4) :
    ∃ v u, Represents m v ∧ Represents m u ∧ v ≠ u := by
  subst m
  refine ⟨(a,t^2,b,t^2),(b,t^2,a,t^2),
    ⟨ha,by ring,(t:ℤ)*(2*b-(t:ℤ)^2),?_⟩,
    ⟨hb,by ring,(t:ℤ)*(2*a-(t:ℤ)^2),?_⟩,?_⟩
  · push_cast; ring
  · push_cast; ring
  · exact fun e => hne (congrArg Prod.fst e)

theorem unlisted_pair (rest : H2) (m : ℕ) (hm : 0 < m) (hu : ¬ Listed m) :
    ∃ v u, Represents m v ∧ Represents m u ∧ v ≠ u := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases d : 16 ∣ m
    · obtain ⟨r,rfl⟩ := d
      have hun : ¬ Listed r := by
        rintro ⟨k,b,hb,h⟩
        exact hu ⟨k+1,b,hb,by rw [h,pow_succ',mul_assoc]⟩
      obtain ⟨⟨a,b,c,e⟩,⟨w,x,y,z⟩,hv,hw,hne⟩ := ih r (by omega) (by omega) hun
      refine ⟨(4*a,4*b,4*c,4*e),(4*w,4*x,4*y,4*z),scale.mpr hv,scale.mpr hw,?_⟩
      simpa only [ne_eq, Prod.mk.injEq, Nat.mul_right_inj (by decide : (4:ℕ) ≠ 0)] using hne
    have notbase : m ∉ ({1,79,143,184,575} : Finset ℕ) :=
      fun h => hu ⟨0,m,h,by simp⟩
    by_cases h : ∃ a b t : ℕ, 0 < a ∧ 0 < b ∧ m = a^2+b^2+t^4
    · obtain ⟨a,b,t,ha,hb,he⟩ := h
      exact pair_one ha hb he
    by_cases g : ∃ a b t : ℕ, 0 < a ∧ 0 < b ∧ a ≠ b ∧ m = a^2+b^2+2*t^4
    · obtain ⟨a,b,t,ha,hb,ne,he⟩ := g
      exact pair_two ha hb ne he
    exact rest m hm d notbase h g

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a279056_c2.main := by
  intro base rest n hn
  by_cases listed : Listed n
  · exact ⟨(unique_family base listed).exists, fun _ => listed⟩
  obtain ⟨v,u,hv,hu,ne⟩ := unlisted_pair rest n hn listed
  exact ⟨⟨v,hv⟩, fun h => (ne (h.unique hv hu)).elim⟩

end OMA.R_oeis_a279056_c2_R2
