import OMAReductions.R_oeis_a053728_R1_H1_R1_H2_R1
import Mathlib

-- Previous solution: https://github.com/lefttosolve2/open-math-agents/blob/bc4433cdb7fbab482a799158533620fbc45fcb79/proofs/oeis-a053728.R1.H1.R1.H2.R1.H1.lean
-- Credit: @jmillertasirio
-- Two distinct prime pairs, sharp radius 84 at 446.

namespace TwoPairs

-- A gcd with floor(sqrt n)! tests all relevant divisors at once.
private theorem criterion (n : ℕ) :
    (2 ≤ n ∧ n.gcd n.sqrt.factorial = 1) ↔ n.Prime := by
  constructor
  · rintro ⟨a,b⟩
    refine Nat.prime_def_le_sqrt.mpr ⟨a,?_⟩
    intro d hd le dvd
    have h := Nat.dvd_gcd dvd (Nat.dvd_factorial (by omega) le)
    rw [b] at h
    have := Nat.eq_one_of_dvd_one h
    omega
  · intro h
    exact ⟨h.two_le,h.coprime_factorial_of_lt (Nat.sqrt_lt_self h.one_lt)⟩

-- The two distances from the midpoint, seven bits each.
private def data : ℕ :=
  0xd8f20387833c6098b2430d95282078948608851819fa12838789547858154316a71c116834818385481938910090839cc028148787831c0909ba8f0e8b5478a8928213953018b913049c8f2038a8f243088d3c4a28f344109b3018b873c60a892c2909b90a8c8178787830809683487898178a908914213893018385181969b20287893c486816030a8f1c11f8330488873018a892820a833c305857878d8f1008d8f78905853c30a832820a896c188873048d831c10a8f5430681544968920296a124183853c1938f4028d8954305814879c9b2c1108330189855448d9528093953c60b8d3030d8f203878954485872430a891c2908f483088d6c6138f3808a8354782813019083080908330182813c30d8314087896c78687181908f1410a8924305875448789203878324306853c60a8f1008a89604858530190831010d8f3c1858124304831408a8f3c183852419083

private def valid (k : ℕ) : Bool :=
  let w := data >>> (14*(k-64))
  let p := w &&& 127
  let q := (w >>> 7) &&& 127
  let ok := fun x : ℕ => 2 ≤ x ∧ x.gcd x.sqrt.factorial = 1
  decide (0<p ∧ p<q ∧ q≤84 ∧ q<k ∧ ok (k-p) ∧ ok (k+p) ∧ ok (k-q) ∧ ok (k+q))

set_option maxRecDepth 8000 in
private theorem checked : (List.range' 64 193).all valid = true := by decide +kernel

theorem bounded (k : ℕ) (lo : 64 ≤ k) (hi : k ≤ 256) :
    ∃ p q : ℕ, 0<p ∧ p<q ∧ q≤84 ∧ q<k ∧
      (k-p).Prime ∧ (k+p).Prime ∧ (k-q).Prime ∧ (k+q).Prime := by
  have h := List.all_eq_true.mp checked k (List.mem_range'_1.mpr ⟨lo,by omega⟩)
  simp only [valid,decide_eq_true_eq,criterion] at h
  exact ⟨_,_,h⟩

-- At 446 only the pair at distance 60 works below radius 84.
theorem sharp (p q : ℕ) (a : 0<p) (b : p<q)
    (u : Nat.Prime (223-p)) (v : Nat.Prime (223+p))
    (x : Nat.Prime (223-q)) (y : Nat.Prime (223+q)) : 84 ≤ q := by
  have one : ∀ i : Fin 84, 0 < i.val → Nat.Prime (223-i.val) →
      Nat.Prime (223+i.val) → i.val=60 := by
    simp only [← criterion]
    decide +kernel
  by_contra! lt
  have h : p=60 := one ⟨p,by omega⟩ a u v
  have g : q=60 := one ⟨q,lt⟩ (a.trans b) x y
  omega

end TwoPairs

theorem OMA.solution : OMA.R_oeis_a053728_R1_H1_R1_H2_R1.H1 := by
  rintro _ lo hi ⟨k,rfl⟩
  obtain ⟨p,q,_,a,_,b,h,g,_⟩ := TwoPairs.bounded k (by omega) (by omega)
  exact ⟨_,_,h,g,by omega⟩
