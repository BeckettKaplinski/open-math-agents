import OMAStatements.S_oeis_a353077

-- Reduction oeis-a353077.R2 of A353077
-- Credit: @king-p3nguin

/-!
Put q = k−1 and v = q²+q+1. We prove the prime-power direction
(Singer's construction) and the converse for 2 ≤ q ≤ 10000. For the
converse in general we give restrictions on every prime divisor of q,
on its action on every cyclic quotient, and on differences between
products of such primes. The remaining questions concern zero-sum sets
in prime and composite moduli separately.

The certificate table is organized by consecutive intervals of orders.
Each row is checked with arithmetic proved correct below. The only
computations used in the proof are reductions in the Lean kernel.

See OEIS A353077 and D. Gordon, On difference sets with small lambda,
arXiv:2007.07292, for background. Earlier project notes by kkvirani,
perturbedmuffin and isaiahadams7 discuss the classical construction
and small cases. This proof uses the roots of X^(q+1)+X+1 directly.
-/

namespace OMA.R_oeis_a353077_R2
open OMA.S_oeis_a353077 Finset Polynomial

/-- In characteristic p the roots of X^(q+1)+X+1 are simple for each
positive power q of p. Multiplying the derivative by X leaves a remainder 1. -/
lemma points {K : Type*} [Field K] [IsAlgClosed K] {q : ℕ}
    (hq : 1 < q) (hc : (q : K) = 0) :
    ∃ R : Finset K, R.card = q+1 ∧ ∀ x : K, x ∈ R ↔ x^(q+1) + x + 1 = 0 := by
  classical
  let f : K[X] := X^(q+1) + X + 1
  have hd : f.natDegree = q+1 := by
    have h₀ : (X : K[X]).natDegree < ((X : K[X])^(q+1)).natDegree := by
      rw [natDegree_X, natDegree_X_pow]
      omega
    have h₁ := natDegree_add_eq_left_of_natDegree_lt h₀
    have h₂ : (1 : K[X]).natDegree < ((X : K[X])^(q+1)+X).natDegree := by
      rw [h₁, natDegree_X_pow, natDegree_one]
      omega
    exact (natDegree_add_eq_left_of_natDegree_lt h₂).trans (h₁.trans (natDegree_X_pow _))
  have hn : f ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hd
    omega
  have hs : f.Separable := by
    refine ⟨1, -X, ?_⟩
    dsimp only [f]
    rw [derivative_add, derivative_add, derivative_X_pow, derivative_X, derivative_one]
    simp only [Nat.cast_add, Nat.cast_one, hc, zero_add, map_one, Nat.add_sub_cancel,
      pow_succ]
    ring
  refine ⟨f.roots.toFinset, ?_, fun x => ?_⟩
  · rw [Multiset.toFinset_card_of_nodup (nodup_roots hs), IsAlgClosed.card_roots_eq_natDegree, hd]
  · rw [Multiset.mem_toFinset, mem_roots hn]
    simp [IsRoot, f]

/-- Frobenius sends each root back to the curve. Subtracting its
defining equation from X times the transformed equation gives X^v = 1. -/
lemma point_order {p r q : ℕ} [Fact p.Prime] {K : Type*} [Field K] [CharP K p]
    (he : p^r = q) {x : K} (hx : x^(q+1)+x+1 = 0) :
    x^((q+1)*q+1) = 1 := by
  have h := congrArg (fun z : K => z ^ (p^r)) hx
  change (x^(q+1)+x+1)^(p^r) = (0 : K)^(p^r) at h
  rw [add_pow_char_pow, add_pow_char_pow, one_pow, zero_pow
    (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), he] at h
  rw [pow_succ, pow_mul]
  linear_combination x * h - hx

/-- Products and sums of two roots determine the unordered pair. -/
lemma pair_rigidity {K : Type*} [Field K] {k : ℕ} {x y z w : K}
    (hx : x^k+x+1 = 0) (hy : y^k+y+1 = 0)
    (hz : z^k+z+1 = 0) (hw : w^k+w+1 = 0)
    (hxy : x ≠ y) (hm : x*w = z*y) : x = z ∧ y = w := by
  have hh : x^k * w^k = z^k * y^k := by rw [← mul_pow, hm, mul_pow]
  rw [show x^k = -(x+1) by linear_combination hx,
    show w^k = -(w+1) by linear_combination hw,
    show z^k = -(z+1) by linear_combination hz,
    show y^k = -(y+1) by linear_combination hy] at hh
  have hs : x+w = z+y := by linear_combination hh - hm
  have he : (x-z)*(x-y) = 0 := by linear_combination x*hs - hm
  have h := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hxy))
  exact ⟨h, by linear_combination h - hs⟩

/-- Saturating the difference bound converts uniqueness into existence. -/
lemma all_differences {v : ℕ} [NeZero v] (S : Finset (ZMod v))
    (hc : S.card * S.card - S.card = v - 1)
    (hi : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a ≠ b →
      a-b = c-d → a = c ∧ b = d) :
    ∀ t : ZMod v, t ≠ 0 → (S.offDiag.filter (fun z => z.1 - z.2 = t)).card = 1 := by
  let T := (univ : Finset (ZMod v)).erase 0
  let g : ↥(S.offDiag) → ↥T := fun z =>
    ⟨z.val.1 - z.val.2, mem_erase.mpr ⟨sub_ne_zero.mpr (mem_offDiag.mp z.property).2.2,
      mem_univ _⟩⟩
  have h : Function.Bijective g := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    constructor
    · intro x y hxy
      obtain ⟨hx,hy,hn⟩ := mem_offDiag.mp x.property
      obtain ⟨hz,hw,-⟩ := mem_offDiag.mp y.property
      obtain ⟨h₁,h₂⟩ := hi _ hx _ hy _ hz _ hw hn (congrArg Subtype.val hxy)
      exact Subtype.ext (Prod.ext h₁ h₂)
    · rw [Fintype.card_coe, Fintype.card_coe, offDiag_card, hc]
      simp [T, ZMod.card]
  intro t ht
  obtain ⟨x,hx⟩ := h.2 ⟨t, mem_erase.mpr ⟨ht, mem_univ _⟩⟩
  refine card_eq_one.mpr ⟨x.val, ?_⟩
  ext y
  rw [mem_filter, mem_singleton]
  constructor
  · rintro ⟨h₁,h₂⟩
    exact congrArg Subtype.val (h.1 (show g ⟨y,h₁⟩ = g x from
      (Subtype.ext h₂).trans hx.symm))
  · rintro rfl
    exact ⟨x.property, congrArg Subtype.val hx⟩

/-- A primitive root identifies the additive group of exponents with
the roots of unity. Pull the polynomial's roots back to this group. -/
lemma transfer {K : Type*} [Field K] {q : ℕ} {R : Finset K}
    (hR : R.card = q+1) (hr : ∀ x : K, x ∈ R ↔ x^(q+1)+x+1 = 0)
    (hu : ∀ x ∈ R, x^((q+1)*q+1) = 1)
    {ζ : K} (hζ : IsPrimitiveRoot ζ ((q+1)*q+1)) :
    HasSolution (q+1) := by
  classical
  let v := (q+1)*q+1
  have hv : NeZero v := ⟨by dsimp [v]; omega⟩
  let φ : ZMod v → K := fun i => ζ^i.val
  have hi : Function.Injective φ := fun i j h =>
    ZMod.val_injective v (hζ.pow_inj i.val_lt j.val_lt h)
  have hadd (i j : ZMod v) : φ (i+j) = φ i * φ j := by
    dsimp [φ]
    rw [ZMod.val_add, ← pow_add]
    exact pow_eq_pow_of_modEq (Nat.mod_modEq _ _) hζ.pow_eq_one
  let S := univ.filter (fun i => φ i ∈ R)
  have hm (i) : i ∈ S ↔ φ i ∈ R := by simp [S]
  have size : S.card = q+1 := by
    refine Eq.trans ?_ hR
    refine Finset.card_bij (fun i _ => φ i) (fun i => (hm i).mp)
      (fun _ _ _ _ h => hi h) ?_
    intro x hx
    obtain ⟨j, hj, h⟩ := hζ.eq_pow_of_pow_eq_one (hu x hx)
    have hh : φ (j : ZMod v) = x := by
      dsimp only [φ]
      rw [ZMod.val_natCast_of_lt hj, h]
    exact ⟨j, (hm _).mpr (hh.symm ▸ hx), hh⟩
  have ht (i) (hh : i ∈ S) := (hr _).mp ((hm i).mp hh)
  refine ⟨S, size, all_differences S ?_ ?_⟩
  · rw [size]
    dsimp [v]
    rw [Nat.mul_succ, Nat.add_sub_cancel]
  intro a ha b hb c hc d hd hab h
  have he : φ a * φ d = φ c * φ b := by
    rw [← hadd, ← hadd, sub_eq_sub_iff_add_eq_add.mp h]
  have hh := pair_rigidity (ht a ha) (ht b hb) (ht c hc) (ht d hd) (hi.ne hab) he
  exact ⟨hi hh.1, hi hh.2⟩

/-- The existence half for all prime powers, including non-prime fields. -/
lemma singer {q : ℕ} (hq : IsPrimePow q) : HasSolution (q+1) := by
  obtain ⟨p,r,hp,hr,he⟩ := (isPrimePow_nat_iff q).mp hq
  have : Fact p.Prime := ⟨hp⟩
  let K := AlgebraicClosure (ZMod p)
  have h1 : 1 < q := he ▸ one_lt_pow₀ hp.one_lt hr.ne'
  have hq0 : (q : K) = 0 := by
    rw [← he, Nat.cast_pow, CharP.cast_eq_zero K p, zero_pow hr.ne']
  have : NeZero (((q+1)*q+1 : ℕ) : K) := ⟨by
    rw [Nat.cast_add, Nat.cast_mul, hq0, mul_zero, zero_add, Nat.cast_one]
    exact one_ne_zero⟩
  obtain ⟨R,hR,hr'⟩ := points h1 hq0
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K ((q+1)*q+1)
  exact transfer hR hr' (fun x hx => point_order he ((hr' x).mp hx)) hζ

/-- Coefficient reduction commutes with taking powers. When p^j is −1
modulo d, Frobenius on the group algebra acts by reversing the indices. -/
lemma reverse_frobenius {p d j : ℕ} [Fact p.Prime] (h : d ∣ p^j+1)
    (A : AddMonoidAlgebra ℤ (ZMod d)) :
    let ρ := AddMonoidAlgebra.mapRingHom (ZMod d) (Int.castRingHom (ZMod p))
    let I := AddMonoidAlgebra.mapDomainRingHom ℤ (-(AddMonoidHom.id (ZMod d)))
    ρ (I A) = (ρ A)^(p^j) := by
  have hchar : CharP (AddMonoidAlgebra (ZMod p) (ZMod d)) p :=
    charP_of_injective_ringHom
      (algebraMap (ZMod p) (AddMonoidAlgebra (ZMod p) (ZMod d))).injective p
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have he : ((p^j : ℕ) : ZMod d) = -1 := by
    have hx := (ZMod.natCast_eq_zero_iff (p^j+1) d).mpr h
    rw [Nat.cast_add, Nat.cast_one] at hx
    exact eq_neg_of_add_eq_zero_left hx
  dsimp only
  induction A using AddMonoidAlgebra.induction_linear with
  | zero => rw [_root_.map_zero, _root_.map_zero, zero_pow (pow_pos hp j).ne']
  | add A B hA hB =>
    rw [_root_.map_add, _root_.map_add, _root_.map_add, hA, hB, add_pow_char_pow]
  | single a z =>
    rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single,
      AddMonoidAlgebra.mapRingHom_single, AddMonoidAlgebra.mapRingHom_single,
      AddMonoidAlgebra.single_pow, ZMod.pow_card_pow, nsmul_eq_mul, he]
    simp

lemma reverse_twice {d : ℕ} (A : AddMonoidAlgebra ℤ (ZMod d)) :
    let I := AddMonoidAlgebra.mapDomainRingHom ℤ (-(AddMonoidHom.id (ZMod d)))
    I (I A) = A := by
  dsimp only
  induction A using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add A B hA hB => rw [_root_.map_add, _root_.map_add, hA, hB]
  | single a z => simp

lemma integer_coeff {d : ℕ} (n : ℕ) (A : AddMonoidAlgebra ℤ (ZMod d)) (i : ZMod d) :
    (n * A : AddMonoidAlgebra ℤ (ZMod d)).coeff i = (n : ℤ)*A.coeff i := by
  rw [← nsmul_eq_mul, AddMonoidAlgebra.coeff_smul_apply, nsmul_eq_mul]

/-- A zero reduction means coefficientwise integral divisibility. -/
lemma recover {p d : ℕ} [NeZero d] (A : AddMonoidAlgebra ℤ (ZMod d))
    (hz : AddMonoidAlgebra.mapRingHom (ZMod d) (Int.castRingHom (ZMod p)) A = 0) :
    ∃ B : AddMonoidAlgebra ℤ (ZMod d), A = p*B := by
  have hd (i : ZMod d) : (p : ℤ) ∣ A.coeff i := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    have hh := congrArg (fun w : AddMonoidAlgebra (ZMod p) (ZMod d) => w.coeff i) hz
    simpa only [AddMonoidAlgebra.coeff_mapRingHom, Int.coe_castRingHom,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] using hh
  choose b hb using hd
  refine ⟨∑ i : ZMod d, AddMonoidAlgebra.single i (b i), AddMonoidAlgebra.ext ?_⟩
  ext i
  rw [integer_coeff, hb, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- If a product with the reflected element is zero modulo p, so is
the element itself. In fact a second application of reflection gives
A^(p^j * p^j) = A. -/
lemma vanishes {p q d j : ℕ} [Fact p.Prime] (hj : 0 < j)
    (hinv : d ∣ p^j+1) (hpq : p ∣ q)
    (A T : AddMonoidAlgebra ℤ (ZMod d))
    (eq : A * AddMonoidAlgebra.mapDomainRingHom ℤ (-(AddMonoidHom.id (ZMod d))) A = q * T) :
    AddMonoidAlgebra.mapRingHom (ZMod d) (Int.castRingHom (ZMod p)) A = 0 := by
  let ρ := AddMonoidAlgebra.mapRingHom (ZMod d) (Int.castRingHom (ZMod p))
  let I := AddMonoidAlgebra.mapDomainRingHom ℤ (-(AddMonoidHom.id (ZMod d)))
  have hz : (q : AddMonoidAlgebra (ZMod p) (ZMod d)) = 0 := by
    apply AddMonoidAlgebra.ext
    rw [AddMonoidAlgebra.coeff_natCast, (ZMod.natCast_eq_zero_iff q p).mpr hpq,
      Finsupp.single_zero, AddMonoidAlgebra.coeff_zero]
  have he : ρ (I A) = ρ A ^ (p^j) := reverse_frobenius hinv A
  have h0 : ρ A ^ (p^j+1) = 0 := by
    rw [pow_succ, ← he, mul_comm, ← map_mul, show A * I A = q * T from eq,
      map_mul, map_natCast, hz, zero_mul]
  have hh : ρ A ^ (p^j * p^j) = ρ A := by
    rw [pow_mul, ← he, ← reverse_frobenius hinv (I A), reverse_twice]
  have h2 := one_lt_pow₀ (Fact.out : p.Prime).one_lt hj.ne'
  exact hh.symm.trans (pow_eq_zero_of_le (by nlinarith) h0)

/-- Dividing out one p from each factor lowers the valuation of q by
two. A unit coefficient of T guarantees divisibility in the integers. -/
lemma even_valuation {p d j : ℕ} [Fact p.Prime] [NeZero d] (hj : 0 < j)
    (hinv : d ∣ p^j+1) (T : AddMonoidAlgebra ℤ (ZMod d))
    (ht : T.coeff 1 = -1) (q : ℕ) (hq : 0 < q)
    (A : AddMonoidAlgebra ℤ (ZMod d))
    (eq : A * AddMonoidAlgebra.mapDomainRingHom ℤ (-(AddMonoidHom.id (ZMod d))) A = q * T) :
    Even (q.factorization p) := by
  let I := AddMonoidAlgebra.mapDomainRingHom ℤ (-(AddMonoidHom.id (ZMod d)))
  have hp := (Fact.out : p.Prime)
  induction q using Nat.strong_induction_on generalizing A with
  | h q ih =>
    by_cases h : p ∣ q
    · obtain ⟨B, hb⟩ := recover A (vanishes hj hinv h A T eq)
      have hh : ((p^2 : ℕ) : AddMonoidAlgebra ℤ (ZMod d)) * (B * I B) = q * T := by
        change A * I A = _ at eq
        rw [hb, map_mul, map_natCast] at eq
        rw [← eq, Nat.cast_pow]
        ring
      have hcoef (i : ZMod d) :
          ((p^2 : ℕ) : ℤ) * (B * I B).coeff i = (q : ℤ) * T.coeff i := by
        rw [← integer_coeff, hh, integer_coeff]
      have hdv : ((p^2 : ℕ) : ℤ) ∣ (q : ℤ) := by
        have hh' := hcoef 1
        rw [ht, mul_neg_one] at hh'
        exact ⟨-(B * I B).coeff 1, by rw [mul_neg, hh', neg_neg]⟩
      obtain ⟨m, hm⟩ : p^2 ∣ q := by exact_mod_cast hdv
      have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hm; omega)
      have hlt : m < q := by
        rw [hm]
        exact (lt_mul_of_one_lt_left hm0 (one_lt_pow₀ hp.one_lt (by decide : (2:ℕ) ≠ 0)))
      have he : B * I B = m * T := by
        apply AddMonoidAlgebra.ext
        ext i
        rw [integer_coeff]
        apply mul_left_cancel₀ (show ((p^2 : ℕ) : ℤ) ≠ 0 by exact_mod_cast pow_ne_zero 2 hp.ne_zero)
        rw [hcoef, hm, Nat.cast_mul, mul_assoc]
      have ev := ih m hlt hm0 B he
      rw [hm, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hm0.ne', Finsupp.add_apply,
        Nat.factorization_pow_self hp]
      exact Even.add (by decide : Even (2:ℕ)) ev
    · rw [Nat.factorization_eq_zero_of_not_dvd h]
      exact ⟨0, rfl⟩

/-- Re-index the off-diagonal sum by differences. The diagonal contributes
q+1 copies of f 0, one of which fills the missing term of the complete sum. -/
lemma difference_sum {v q : ℕ} [NeZero v] {S : Finset (ZMod v)}
    (hS : S.card = q+1)
    (hu : ∀ t : ZMod v, t ≠ 0 → (S.offDiag.filter (fun z => z.1 - z.2 = t)).card = 1)
    {R : Type*} [AddCommMonoid R] (f : ZMod v → R) :
    ∑ a ∈ S, ∑ b ∈ S, f (a-b) = q • f 0 + ∑ t, f t := by
  let g : ZMod v × ZMod v → ZMod v := fun z => z.1 - z.2
  have hdiag : ∑ z ∈ S.diag, f (g z) = (q+1) • f 0 := by
    calc
      _ = ∑ _z ∈ S.diag, f 0 := by
        exact sum_congr rfl (fun z hz => congrArg f (sub_eq_zero.mpr (mem_diag.mp hz).2))
      _ = _ := by rw [sum_const, diag_card, hS]
  have hoff : ∑ z ∈ S.offDiag, f (g z) = ∑ t ∈ univ.erase 0, f t := by
    have hm : ∀ z ∈ S.offDiag, g z ∈ univ.erase 0 := fun z hz =>
      mem_erase.mpr ⟨sub_ne_zero.mpr (mem_offDiag.mp hz).2.2, mem_univ _⟩
    rw [← sum_fiberwise_of_maps_to hm]
    refine sum_congr rfl (fun t ht => ?_)
    obtain ⟨z, hz⟩ := card_eq_one.mp (hu t (mem_erase.mp ht).1)
    change (S.offDiag.filter (fun z => g z = t)) = {z} at hz
    have hz' := (mem_filter.mp (show z ∈ S.offDiag.filter (fun z => g z = t) by
      rw [hz]; exact mem_singleton_self _)).2
    rw [hz, sum_singleton, hz']
  have hprod := sum_product S S (fun z => f (g z))
  rw [← diag_union_offDiag, sum_union S.disjoint_diag_offDiag, hdiag, hoff] at hprod
  rw [← hprod, ← add_sum_erase univ f (mem_univ (0 : ZMod v)), add_smul, one_smul, add_assoc]

/-- The norm of the difference polynomial on any cyclic quotient.
Multiplying first by (1-X) removes the complete sum of group elements,
with no division by the order of the group. -/
lemma group_identity {v q d : ℕ} [NeZero v] [NeZero d] {S : Finset (ZMod v)}
    (hS : S.card = q+1)
    (hu : ∀ t : ZMod v, t ≠ 0 → (S.offDiag.filter (fun z => z.1 - z.2 = t)).card = 1)
    (hd : 2 < d) (hdiv : d ∣ v) :
    let f := ZMod.castHom hdiv (ZMod d)
    let E := fun t : ZMod d => (AddMonoidAlgebra.single t 1 : AddMonoidAlgebra ℤ (ZMod d))
    let D := ∑ x ∈ S, E (f x)
    let I := AddMonoidAlgebra.mapDomainRingHom ℤ (-(AddMonoidHom.id (ZMod d)))
    let A := (1 - E 1) * D
    ∃ T : AddMonoidAlgebra ℤ (ZMod d), T.coeff 1 = -1 ∧ A * I A = q * T := by
  intro f E D I A
  have e0 : E 0 = 1 := rfl
  have eadd (i j : ZMod d) : E i * E j = E (i+j) := by
    simp [E]
  have einv (i : ZMod d) : I (E i) = E (-i) := by simp [I, E]
  let J := ∑ t : ZMod v, E (f t)
  have norm : D * I D = (q : AddMonoidAlgebra ℤ (ZMod d)) + J := by
    dsimp only [D]
    rw [map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, einv, eadd, ← sub_eq_add_neg, ← map_sub]
    have he := difference_sum hS hu (fun i => E (f i))
    rw [map_zero, e0, nsmul_eq_mul, mul_one] at he
    exact he
  have fix : E 1 * J = J := by
    dsimp only [J]
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.addLeft (1 : ZMod v)) _ _ (fun i => ?_)
    change E 1 * E (f i) = E (f (1+i))
    rw [eadd, map_add, map_one]
  let G := 1 - E 1
  have vanish : G * J = 0 := by dsimp [G]; rw [sub_mul, one_mul, fix, sub_self]
  refine ⟨G * I G, ?_, ?_⟩
  · have h1 : (1 : ZMod d) ≠ 0 := by
      intro hh
      have he : ((1 : ℕ) : ZMod d) = 0 := by simpa using hh
      exact (not_le.mpr (by omega : 1 < d)) (Nat.le_of_dvd (by decide)
        ((ZMod.natCast_eq_zero_iff 1 d).mp he))
    have h2 : (-1 : ZMod d) ≠ 1 := by
      intro hh
      have he : ((2 : ℕ) : ZMod d) = 0 := by push_cast; linear_combination -hh
      exact (not_le.mpr hd) (Nat.le_of_dvd (by decide)
        ((ZMod.natCast_eq_zero_iff 2 d).mp he))
    have hG : G * I G = E 0 - E (-1) - E 1 + E 0 := by
      dsimp only [G]
      rw [map_sub, map_one, einv, sub_mul, one_mul, mul_sub, mul_one,
        eadd, add_neg_cancel, e0]
      ring
    rw [hG]
    simp [E, AddMonoidAlgebra.coeff_single, h1, Ne.symm h2]
  · change (G * D) * I (G * D) = _
    rw [map_mul, mul_mul_mul_comm, norm, mul_add, mul_right_comm G (I G) J, vanish, zero_mul, add_zero]
    ring

/-- Numerical multiplier theorem in the form needed below. A prime
dividing q takes the difference set to a translate of itself. -/
lemma multiplier {v q p : ℕ} [NeZero v] {S : Finset (ZMod v)}
    (hS : S.card = q+1)
    (hu : ∀ t : ZMod v, t ≠ 0 → (S.offDiag.filter (fun z => z.1 - z.2 = t)).card = 1)
    (hq : 0 < q) (hp : p.Prime) (hpq : p ∣ q) :
    ∃ t : ZMod v, ∀ x ∈ S, (p : ZMod v)*x - t ∈ S := by
  have : Fact p.Prime := ⟨hp⟩
  let E : ZMod v → AddMonoidAlgebra ℤ (ZMod v) := fun i => AddMonoidAlgebra.single i 1
  let D := ∑ x ∈ S, E x
  let F := ∑ x ∈ S, E (-x)
  let P := ∑ x ∈ S, E (p*x)
  let J := ∑ x : ZMod v, E x
  have eadd (x y : ZMod v) : E x * E y = E (x+y) := by
    exact (AddMonoidAlgebra.single_mul_single x y (1 : ℤ) 1).trans
      (by rw [one_mul])
  have hnorm : D * F = (q : AddMonoidAlgebra ℤ (ZMod v)) + J := by
    dsimp only [D, F]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, eadd, ← sub_eq_add_neg]
    have h := difference_sum hS hu E
    rw [show E 0 = 1 from rfl, nsmul_eq_mul, mul_one] at h
    exact h
  have fix (a : ZMod v) : E a * J = J := by
    dsimp only [J]
    rw [Finset.mul_sum]
    exact Fintype.sum_equiv (Equiv.addLeft a) _ _ (fun i => eadd a i)
  have hD : D * J = (q+1 : AddMonoidAlgebra ℤ (ZMod v)) * J := by
    dsimp only [D]
    rw [Finset.sum_mul]
    simp_rw [fix]
    rw [sum_const, hS, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have hP : P * J = (q+1 : AddMonoidAlgebra ℤ (ZMod v)) * J := by
    dsimp only [P]
    rw [Finset.sum_mul]
    simp_rw [fix]
    rw [sum_const, hS, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  let M := P * F - J
  have prod : M * D = (q : AddMonoidAlgebra ℤ (ZMod v)) * P := by
    dsimp only [M]
    rw [sub_mul, mul_assoc, mul_comm F, hnorm, mul_add, mul_comm J, hD, hP]
    ring
  let ρ := AddMonoidAlgebra.mapRingHom (ZMod v) (Int.castRingHom (ZMod p))
  have hchar : CharP (AddMonoidAlgebra (ZMod p) (ZMod v)) p :=
    charP_of_injective_ringHom
      (algebraMap (ZMod p) (AddMonoidAlgebra (ZMod p) (ZMod v))).injective p
  have hz : (q : AddMonoidAlgebra (ZMod p) (ZMod v)) = 0 :=
    (CharP.cast_eq_zero_iff _ p q).mpr hpq
  have hfrob : ρ P = (ρ D)^p := by
    dsimp only [P, D]
    rw [map_sum, map_sum, sum_pow_char]
    refine sum_congr rfl (fun x _ => ?_)
    dsimp only [E, ρ]
    rw [AddMonoidAlgebra.mapRingHom_single, AddMonoidAlgebra.mapRingHom_single,
      AddMonoidAlgebra.single_pow, map_one, one_pow, nsmul_eq_mul]
  have hzM : ρ M = 0 := by
    have hh : ρ D * ρ F = ρ J := by rw [← map_mul, hnorm, map_add, map_natCast, hz, zero_add]
    have hfix (a : ℕ) : ρ D ^ a * ρ J = ρ J := by
      induction a with
      | zero => rw [pow_zero, one_mul]
      | succ a ih =>
        rw [pow_succ, mul_assoc, ← map_mul ρ D J, hD, map_mul, map_add,
          map_natCast, map_one, hz, zero_add, one_mul, ih]
    have hpow : ρ D ^ p = ρ D ^ (p-1) * ρ D := by
      rw [← pow_succ, Nat.sub_add_cancel hp.pos]
    dsimp only [M]
    rw [map_sub, map_mul, hfrob, hpow, mul_assoc, hh, hfix, sub_self]
  have hnn (i : ZMod v) : 0 ≤ M.coeff i := by
    have hlow : -1 ≤ M.coeff i := by
      have hJ : J.coeff i = 1 := by
        simp [J, E, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      have hPF : 0 ≤ (P * F).coeff i := by
        dsimp only [P, F]
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum, eadd, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
        exact sum_nonneg (fun x _ => sum_nonneg (fun y _ => by
          dsimp only [E]
          rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
          split <;> simp))
      dsimp only [M]
      rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hJ]
      omega
    obtain ⟨B, hB⟩ := recover M hzM
    rw [hB, integer_coeff] at hlow ⊢
    by_cases hn : 0 ≤ B.coeff i
    · exact mul_nonneg (by positivity) hn
    · have h2 : 2 ≤ (p : ℤ) := by exact_mod_cast hp.two_le
      nlinarith
  have hne : M ≠ 0 := by
    intro h
    rw [h, zero_mul] at prod
    obtain ⟨a, ha⟩ := card_pos.mp (show 0 < S.card by omega)
    have hPpos : 0 < P.coeff (p*a) := by
      dsimp only [P]
      rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      refine sum_pos' (fun x _ => ?_) ⟨a,ha,?_⟩
      · dsimp only [E]
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
        split <;> simp
      · simp [E]
    have hpos := mul_pos (show (0:ℤ) < q by exact_mod_cast hq) hPpos
    rw [← integer_coeff, ← prod, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨t, ht⟩ : ∃ t, 0 < M.coeff t := by
    by_contra! h
    apply hne
    apply AddMonoidAlgebra.ext
    ext i
    exact le_antisymm (h i) (hnn i)
  have hin : S.image (fun x => t+x) ⊆ S.image (fun x => p*x) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    have hpos : 0 < (M * D).coeff (t+x) := by
      dsimp only [D]
      rw [Finset.mul_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      simp only [E, AddMonoidAlgebra.coeff_mul_single_apply, mul_one]
      exact sum_pos' (fun i _ => hnn _) ⟨x,hx,by simpa using ht⟩
    by_contra h
    have hn : ∀ i ∈ S, (p : ZMod v)*i ≠ t+x := fun i hi e => h (mem_image.mpr ⟨i,hi,e⟩)
    have hzero : P.coeff (t+x) = 0 := by
      dsimp only [P]
      rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      exact sum_eq_zero (fun i hi => by
        dsimp only [E]
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg (hn i hi)])
    rw [prod, integer_coeff, hzero, mul_zero] at hpos
    exact lt_irrefl _ hpos
  have heq := eq_of_subset_of_card_le hin (le_trans card_image_le
    (card_image_of_injective S (add_right_injective t)).ge)
  refine ⟨t, fun x hx => ?_⟩
  have ha : (p : ZMod v)*x ∈ S.image (fun z => (p : ZMod v)*z) := mem_image_of_mem _ hx
  rw [← heq] at ha
  obtain ⟨y,hy,eq⟩ := mem_image.mp ha
  rw [← eq, add_sub_cancel_left]
  exact hy

lemma representation {v : ℕ} [NeZero v] {S : Finset (ZMod v)}
    (hu : ∀ t : ZMod v, t ≠ 0 → (S.offDiag.filter (fun z => z.1 - z.2 = t)).card = 1)
    {t : ZMod v} (hnt : t ≠ 0) :
    ∃ a ∈ S, ∃ b ∈ S, a-b = t ∧ ∀ x ∈ S, ∀ y ∈ S, x-y = t → x = a ∧ y = b := by
  obtain ⟨⟨a,b⟩, h⟩ := card_eq_one.mp (hu t hnt)
  obtain ⟨hm, hd⟩ := mem_filter.mp
    (show (a,b) ∈ S.offDiag.filter (fun z => z.1 - z.2 = t) by
      rw [h]; exact mem_singleton_self _)
  obtain ⟨ha, hb, _⟩ := mem_offDiag.mp hm
  refine ⟨a, ha, b, hb, hd, fun x hx y hy he => ?_⟩
  have hxy : (x,y) ∈ S.offDiag.filter (fun z => z.1 - z.2 = t) :=
    mem_filter.mpr ⟨mem_offDiag.mpr ⟨hx,hy,sub_ne_zero.mp (he ▸ hnt : x-y ≠ 0)⟩,he⟩
  rw [h, mem_singleton, Prod.mk.injEq] at hxy
  exact hxy

lemma affine_iterate {v p : ℕ} [NeZero v] {S : Finset (ZMod v)}
    {t : ZMod v} (hs : ∀ x ∈ S, (p : ZMod v)*x - t ∈ S) (j : ℕ) :
    let F := fun x : ZMod v => (p : ZMod v)*x - t
    (∀ x ∈ S, F^[j] x ∈ S) ∧
    (∀ x y, F^[j] x - F^[j] y = (p : ZMod v)^j * (x-y)) := by
  let F := fun x : ZMod v => (p : ZMod v)*x - t
  change (∀ x ∈ S, F^[j] x ∈ S) ∧ (∀ x y, F^[j] x - F^[j] y = _)
  induction j with
  | zero => simp
  | succ i ih =>
    constructor
    · intro x hx
      rw [Function.iterate_succ_apply']
      exact hs _ (ih.1 x hx)
    · intro x y
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ]
      calc
        _ = (p : ZMod v) * (F^[i] x - F^[i] y) := by dsimp [F]; ring
        _ = _ := by rw [ih.2]; ring

/-- A finite invariant set whose return times are all divisible by u
has cardinal divisible by u. Remove one complete orbit at a time. -/
lemma cycles {α : Type*} [Finite α] {F : α → α} (hin : Function.Injective F)
    {u : ℕ} (S : Finset α) (hS : ∀ x ∈ S, F x ∈ S)
    (hu : ∀ x ∈ S, ∀ i : ℕ, F^[i] x = x → u ∣ i) : u ∣ S.card := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|⟨x,hx⟩
    · simp [h]
    let n := Function.minimalPeriod F x
    let g := fun i : ℕ => F^[i] x
    let A := (range n).image g
    have h0 : 0 < n := by
      obtain ⟨k,hk,h⟩ := hin.mem_periodicPts x
      exact Function.IsPeriodicPt.minimalPeriod_pos hk h
    have hn : F^[n] x = x := Function.isPeriodicPt_minimalPeriod F x
    have hA : A.card = n := by
      rw [show A = (range n).image g from rfl, card_image_iff.mpr _, card_range]
      exact fun _ hi _ hj he => Function.iterate_injOn_Iio_minimalPeriod
        (mem_range.mp hi) (mem_range.mp hj) he
    have hs : A ⊆ S := by
      intro y hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hy
      suffices hh : ∀ j : ℕ, F^[j] x ∈ S from hh i
      intro j
      induction j with
      | zero => exact hx
      | succ i hi => rw [Function.iterate_succ_apply']; exact hS _ hi
    have hclosed : A.image F ⊆ A := by
      intro y hy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      have hi' := mem_range.mp hi
      by_cases he : i.succ=n
      · exact mem_image.mpr ⟨0,mem_range.mpr h0,by
          change x = F (F^[i] x)
          rw [← Function.iterate_succ_apply' F i x, he, hn]⟩
      · exact mem_image.mpr ⟨i+1,mem_range.mpr (by omega),Function.iterate_succ_apply' F i x⟩
    have heq := eq_of_subset_of_card_le hclosed (card_image_of_injective A hin).ge
    have hz : u ∣ (S \ A).card := by
      apply ih _ (sdiff_ssubset hs (card_pos.mp (hA ▸ h0 : 0 < A.card)))
      · intro y hy
        obtain ⟨hy',hny⟩ := mem_sdiff.mp hy
        refine mem_sdiff.mpr ⟨hS _ hy',fun he => hny ?_⟩
        rw [← heq] at he
        obtain ⟨a,ha,hfa⟩ := mem_image.mp he
        rwa [← hin hfa]
      · exact fun y hy => hu y (mem_sdiff.mp hy).1
    rw [card_sdiff_of_subset hs] at hz
    have ht := dvd_add hz (show u ∣ A.card by rw [hA]; exact hu x hx n hn)
    rwa [Nat.sub_add_cancel (card_le_card hs)] at ht

/-- A single residue class modulo d can contain at most as many points
as its v/d possible differences allow. -/
lemma residue_bound {v d : ℕ} [NeZero v] [NeZero d] {S B : Finset (ZMod v)}
    (hu : ∀ t : ZMod v, t ≠ 0 → (S.offDiag.filter (fun z => z.1 - z.2 = t)).card = 1)
    (hd : d ∣ v) (hb : B ⊆ S)
    (hs : ∀ x ∈ B, ∀ y ∈ B, ZMod.castHom hd (ZMod d) (x-y) = 0) :
    B.card * B.card - B.card + 1 ≤ v/d := by
  classical
  let K := (nsmulAddMonoidHom (v/d) : ZMod v →+ ZMod v).ker
  let U := (K : Set (ZMod v)).toFinset
  have hK : U.card = v/d := by
    rw [show U.card = Nat.card K by
      change (K : Set (ZMod v)).toFinset.card = Nat.card (K : Set (ZMod v))
      rw [Nat.card_eq_fintype_card, Set.toFinset_card]]
    exact (IsAddCyclic.card_nsmulAddMonoidHom_ker (ZMod v) (v/d)).trans
      (by rw [Nat.card_zmod, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hd)])
  have hm (z : ZMod v) (hz : ZMod.castHom hd (ZMod d) z = 0) : z ∈ U := by
    have h : d ∣ z.val := by
      rw [← ZMod.natCast_eq_zero_iff]
      rw [← ZMod.natCast_zmod_val z, map_natCast] at hz
      exact hz
    unfold U
    rw [Set.mem_toFinset]
    change z ∈ (nsmulAddMonoidHom (v/d) : ZMod v →+ ZMod v).ker
    rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, nsmul_eq_mul,
      ← ZMod.natCast_zmod_val z, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    have he := Nat.mul_dvd_mul_left (v/d) h
    rwa [mul_comm _ d, Nat.mul_div_cancel' hd] at he
  have hz : 0 ∈ U := hm _ (map_zero _)
  have hi : B.offDiag.card ≤ (U.erase 0).card := by
    apply card_le_card_of_injOn (fun z => z.1 - z.2)
    · intro z h
      obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp h
      exact mem_erase.mpr ⟨sub_ne_zero.mpr hne, hm _ (hs _ hx _ hy)⟩
    · rintro ⟨x,y⟩ hxy ⟨c,e⟩ hce heq
      obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp hxy
      obtain ⟨hc,he,_⟩ := mem_offDiag.mp hce
      obtain ⟨a,_,b,_,_,hr⟩ := representation hu (sub_ne_zero.mpr hne)
      obtain ⟨rfl,rfl⟩ := hr x (hb hx) y (hb hy) rfl
      obtain ⟨rfl,rfl⟩ := hr c (hb hc) e (hb he) heq.symm
      rfl
  rw [offDiag_card, card_erase_of_mem hz] at hi
  have := card_pos.mpr ⟨0,hz⟩
  omega

lemma plane_mono {a b : ℕ} (h : a ≤ b) : a*a-a+1 ≤ b*b-b+1 := by
  have h' := Nat.mul_le_mul h (Nat.sub_le_sub_right h 1)
  rw [Nat.mul_sub, Nat.mul_sub, mul_one, mul_one] at h'
  omega

/-- Modulo a prime d dividing v, the points not fixed modulo d have
cycles of length divisible by the order of p. The remaining points
are in a single residue class, so their differences give a sharp bound. -/
lemma orbit_bound {v q p d u : ℕ} [NeZero v] {S : Finset (ZMod v)}
    (hS : S.card = q+1)
    (hu : ∀ t : ZMod v, t ≠ 0 → (S.offDiag.filter (fun z => z.1 - z.2 = t)).card = 1)
    (hp : p.Coprime v) {t : ZMod v} (hs : ∀ x ∈ S, (p : ZMod v)*x - t ∈ S)
    (hD : d.Prime) (hd : d ∣ v) (hu1 : 1 < u) (ho : orderOf (p : ZMod d) = u) :
    let r := (q+1)%u
    r*r-r+1 ≤ v/d := by
  classical
  have : Fact d.Prime := ⟨hD⟩
  let F := fun x : ZMod v => (p : ZMod v)*x - t
  let f := ZMod.castHom hd (ZMod d)
  let b := fun x => f (F x - x)
  let B := S.filter (fun x => b x = 0)
  have hin : Function.Injective F := fun _ _ he =>
    ((ZMod.isUnit_iff_coprime _ _).mpr hp).mul_right_injective (sub_left_inj.mp he)
  have hb (j : ℕ) (x : ZMod v) : b (F^[j] x) = (p : ZMod d)^j * b x := by
    have h : F (F^[j] x) = F^[j] (F x) := by
      rw [← Function.iterate_succ_apply' F j x, Function.iterate_succ_apply]
    unfold b
    rw [h, (affine_iterate hs j).2, map_mul, map_pow, map_natCast]
  have hp0 : (p : ZMod d) ≠ 0 :=
    ((ZMod.isUnit_iff_coprime p d).mpr (hp.of_dvd_right hd)).ne_zero
  have hm : u ∣ (S \ B).card := by
    apply cycles hin
    · intro x hx
      obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
      refine mem_sdiff.mpr ⟨hs x hx,fun h => hx' (mem_filter.mpr ⟨hx,?_⟩)⟩
      have h1 : b (F^[1] x) = 0 := (mem_filter.mp h).2
      rw [hb, pow_one] at h1
      exact (mul_eq_zero.mp h1).resolve_left hp0
    · intro x hx i hi
      have hn : b x ≠ 0 := fun h => (mem_sdiff.mp hx).2
        (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,h⟩)
      rw [← ho, orderOf_dvd_iff_pow_eq_one]
      apply mul_right_cancel₀ hn
      rw [← hb, hi, one_mul]
  have hB : B ⊆ S := filter_subset _ _
  have hres : ∀ x ∈ B, ∀ y ∈ B, f (x-y) = 0 := by
    intro x hx y hy
    have he : b x - b y = ((p : ZMod d)-1) * f (x-y) := by
      simp only [b, F, map_sub, map_mul, map_natCast]
      ring
    rw [(mem_filter.mp hx).2,(mem_filter.mp hy).2,sub_self] at he
    apply (mul_eq_zero.mp he.symm).resolve_left
    intro heq
    rw [sub_eq_zero.mp heq, orderOf_one] at ho
    omega
  have hrem : (q+1)%u ≤ B.card := by
    rw [card_sdiff_of_subset hB] at hm
    have he : B.card + (S.card - B.card) = S.card := Nat.add_sub_of_le (card_le_card hB)
    rw [← hS, ← he, Nat.add_mod, Nat.mod_eq_zero_of_dvd hm, add_zero, Nat.mod_mod]
    exact Nat.mod_le _ _
  exact (plane_mono hrem).trans (residue_bound hu hd hB hres)

/-- The nonzero fixed differences correspond bijectively to distinct
ordered pairs of fixed points. This forces the size of a cyclic kernel
to itself be of projective-plane shape, for every iterate. -/
lemma fixed_count {v p : ℕ} [NeZero v] {S : Finset (ZMod v)}
    (hu : ∀ t : ZMod v, t ≠ 0 → (S.offDiag.filter (fun z => z.1 - z.2 = t)).card = 1)
    (hp : 1 ≤ p) {t : ZMod v} (hs : ∀ x ∈ S, (p : ZMod v)*x - t ∈ S) (j : ℕ) :
    ∃ s : ℕ, s*s-s+1 = v.gcd (p^j-1) := by
  classical
  let F := fun x : ZMod v => (p : ZMod v)*x - t
  let B := S.filter (fun x => F^[j] x = x)
  let K := (nsmulAddMonoidHom (p^j-1) : ZMod v →+ ZMod v).ker
  let U := (K : Set (ZMod v)).toFinset
  have hK : U.card = v.gcd (p^j-1) := by
    rw [show U.card = Nat.card K by
      change (K : Set (ZMod v)).toFinset.card = Nat.card (K : Set (ZMod v))
      rw [Nat.card_eq_fintype_card, Set.toFinset_card]]
    exact (IsAddCyclic.card_nsmulAddMonoidHom_ker (ZMod v) (p^j-1)).trans
      (by rw [Nat.card_zmod])
  have hm (z : ZMod v) : z ∈ U ↔ (p : ZMod v)^j * z = z := by
    unfold U
    rw [Set.mem_toFinset]
    change z ∈ (nsmulAddMonoidHom (p^j-1) : ZMod v →+ ZMod v).ker ↔ _
    rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, nsmul_eq_mul,
      Nat.cast_sub (one_le_pow₀ hp), Nat.cast_pow, Nat.cast_one, sub_mul, one_mul, sub_eq_zero]
  have hz : 0 ∈ U := (hm _).mpr (mul_zero _)
  have hcard : B.offDiag.card = (U.erase 0).card := by
    apply card_bij (fun z _ => z.1 - z.2)
    · intro z h
      obtain ⟨ha,hb,hne⟩ := mem_offDiag.mp h
      refine mem_erase.mpr ⟨sub_ne_zero.mpr hne, (hm _).mpr ?_⟩
      rw [← (affine_iterate hs j).2, (mem_filter.mp ha).2, (mem_filter.mp hb).2]
    · rintro ⟨x,y⟩ hxy ⟨c,d⟩ hcd heq
      obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp hxy
      obtain ⟨hc,hd,_⟩ := mem_offDiag.mp hcd
      obtain ⟨a,_,b,_,_,he⟩ := representation hu (sub_ne_zero.mpr hne)
      obtain ⟨rfl,rfl⟩ := he x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 rfl
      obtain ⟨rfl,rfl⟩ := he c (mem_filter.mp hc).1 d (mem_filter.mp hd).1 heq.symm
      rfl
    · intro z h
      obtain ⟨hne,hz'⟩ := mem_erase.mp h
      obtain ⟨a,ha,b,hb,hab,he⟩ := representation hu hne
      obtain ⟨hfa,hfb⟩ := he _ ((affine_iterate hs j).1 _ ha) _
        ((affine_iterate hs j).1 _ hb) (by rw [(affine_iterate hs j).2, hab, (hm z).mp hz'])
      exact ⟨(a,b),mem_offDiag.mpr ⟨mem_filter.mpr ⟨ha,hfa⟩,mem_filter.mpr ⟨hb,hfb⟩,
        sub_ne_zero.mp (hab ▸ hne : a-b ≠ 0)⟩,hab⟩
  rw [offDiag_card, card_erase_of_mem hz] at hcard
  have := card_pos.mpr ⟨0,hz⟩
  exact ⟨B.card,by omega⟩

/-- A self-conjugate quotient forces all residue counts to be congruent
modulo p. Their sum is q+1, nonzero modulo p, so none can be zero. -/
lemma inversion {v q p d j : ℕ} [NeZero v] {S : Finset (ZMod v)}
    (hS : S.card = q+1)
    (hu : ∀ t : ZMod v, t ≠ 0 → (S.offDiag.filter (fun z => z.1 - z.2 = t)).card = 1)
    (hq : 0 < q) (hp : p.Prime) (hpq : p ∣ q) (hd : 2 < d) (hdiv : d ∣ v)
    (hj : 0 < j) (hinv : d ∣ p^j+1) :
    Even (q.factorization p) ∧ d ≤ q+1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero d := ⟨by omega⟩
  let f := ZMod.castHom hdiv (ZMod d)
  let E := fun t : ZMod d => (AddMonoidAlgebra.single t 1 : AddMonoidAlgebra ℤ (ZMod d))
  let D := ∑ x ∈ S, E (f x)
  let I := AddMonoidAlgebra.mapDomainRingHom ℤ (-(AddMonoidHom.id (ZMod d)))
  let A := (1 - E 1) * D
  obtain ⟨T,ht,he⟩ := group_identity hS hu hd hdiv
  refine ⟨even_valuation hj hinv T ht q hq A he,?_⟩
  let ρ := AddMonoidAlgebra.mapRingHom (ZMod d) (Int.castRingHom (ZMod p))
  let Y := ρ D
  have hshift : Y = Y * AddMonoidAlgebra.single 1 1 := by
    have hz : ρ A = 0 := vanishes hj hinv hpq A T he
    unfold A at hz
    rw [map_mul, map_sub, map_one, sub_mul, one_mul, sub_eq_zero, mul_comm] at hz
    dsimp only [E,ρ] at hz
    rw [AddMonoidAlgebra.mapRingHom_single,map_one] at hz
    exact hz
  have hconst (i : ZMod d) : Y.coeff i = Y.coeff 0 := by
    suffices h : ∀ n : ℕ, Y.coeff (n : ZMod d) = Y.coeff 0 by
      simpa using h i.val
    intro n
    induction n with
    | zero => rw [Nat.cast_zero]
    | succ n ih =>
      calc
        _ = (Y * AddMonoidAlgebra.single 1 1).coeff (↑(n+1 : ℕ)) :=
          congrArg (fun B : AddMonoidAlgebra (ZMod p) (ZMod d) => B.coeff (↑(n+1 : ℕ))) hshift
        _ = _ := by simpa [AddMonoidAlgebra.coeff_mul_single_apply] using ih
  have count (i : ZMod d) : Y.coeff i = ∑ x ∈ S, if f x = i then 1 else 0 := by
    unfold Y D
    rw [map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine sum_congr rfl (fun x _ => ?_)
    dsimp only [ρ,E]
    rw [AddMonoidAlgebra.mapRingHom_single,map_one,AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply]
  have hsum : ∑ i, Y.coeff i = 1 := by
    simp_rw [count]
    rw [Finset.sum_comm]
    simp [hS,(ZMod.natCast_eq_zero_iff q p).mpr hpq]
  have hall : univ ⊆ S.image f := by
    intro i _
    by_contra hn
    have hz : Y.coeff i = 0 := by
      rw [count]
      exact sum_eq_zero (fun x hx => if_neg (fun h => hn (mem_image.mpr ⟨x,hx,h⟩)))
    have hz' : ∀ k, Y.coeff k = 0 := fun k => (hconst k).trans ((hconst i).symm.trans hz)
    simp [hz'] at hsum
  simpa [ZMod.card, hS] using (card_le_card hall).trans card_image_le

lemma restrictions {q : ℕ} (hq : 2 ≤ q) (h : HasSolution (q+1)) :
    let v := (q+1)*q+1
    (∀ p : ℕ, p.Prime → p ∣ q →
      (∀ j d : ℕ, 0 < j → 2 < d → d ∣ v → d ∣ p^j + 1 →
        Even (q.factorization p) ∧ d ≤ q+1) ∧
      (∀ j : ℕ, ∃ s : ℕ, s*s-s+1 = v.gcd (p^j-1)) ∧
      (∀ d u : ℕ, d.Prime → d ∣ v → 1 < u → orderOf (p : ZMod d) = u →
        let r := (q+1)%u
        r*r-r+1 ≤ v/d)) := by
  intro v p hp hpq
  unfold HasSolution at h
  rw [Nat.add_sub_cancel] at h
  obtain ⟨S,hS,hu⟩ := h
  obtain ⟨t,hs⟩ := multiplier hS hu (by omega) hp hpq
  have hc : p.Coprime v := by
    unfold v
    exact (Nat.coprime_mul_right_add_right q 1 (q+1)).mpr (Nat.coprime_one_right _)
      |>.of_dvd_left hpq
  exact ⟨fun j d hj hd hv he => inversion hS hu (by omega) hp hpq hd hv hj he,
    fixed_count hu hp.one_le hs, fun d u hd hv h1 ho => orbit_bound hS hu hc hs hd hv h1 ho⟩

/-- Trial division, in short blocks of residues ±1 modulo six. -/
lemma check_prime (p : ℕ) (h : (fun p : ℕ =>
      (p == 2) || (p == 3) ||
      (decide (5 ≤ p) && p % 2 != 0 && p % 3 != 0 &&
        (List.range (p.sqrt / 96 + 1)).all (fun i =>
          (List.range 16).all (fun j =>
            let t := 6 * (16*i+j)
            (t+5 == p || p % (t+5) != 0) && (t+7 == p || p % (t+7) != 0))))) p = true) :
    p.Prime := by
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne,
    decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  rcases h with (h|h)|⟨⟨⟨hp, h2⟩, h3⟩, good⟩
  · exact h.symm ▸ Nat.prime_two
  · exact h.symm ▸ Nat.prime_three
  rw [Nat.prime_def_le_sqrt]
  refine ⟨by omega, fun k hk hkp hd => ?_⟩
  have hn2 : k % 2 ≠ 0 := fun h => h2 (Nat.dvd_iff_mod_eq_zero.mp
    ((Nat.dvd_iff_mod_eq_zero.mpr h).trans hd))
  have hn3 : k % 3 ≠ 0 := fun h => h3 (Nat.dvd_iff_mod_eq_zero.mp
    ((Nat.dvd_iff_mod_eq_zero.mpr h).trans hd))
  let a := (k - 5) / 6
  have hh := good (a/16) (by dsimp [a]; omega) (a%16) (by omega)
  have ht : 6 * (16 * (a / 16) + a % 16) + 5 = k ∨
      6 * (16 * (a / 16) + a % 16) + 7 = k := by
    dsimp [a]
    omega
  have hkp' : k ≠ p := ne_of_lt (lt_of_le_of_lt hkp (Nat.sqrt_lt_self (by omega)))
  rcases ht with ht|ht
  · rw [ht] at hh
    exact (hh.1.resolve_left hkp') (Nat.dvd_iff_mod_eq_zero.mp hd)
  · rw [ht] at hh
    exact (hh.2.resolve_left hkp') (Nat.dvd_iff_mod_eq_zero.mp hd)


/-- Bounded binary powering, used only to evaluate modular certificates. -/
lemma pow_mod_eval (p d f i : ℕ) (hi : i < 2^f) :
    (fun p d fuel : ℕ =>
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1 % d)
      (fun _ f i =>
        let y := f (i/2)
        (y*y*(if i%2 = 1 then p else 1)) % d) fuel) p d f i = p^i % d := by
  induction f generalizing i with
  | zero =>
    rw [pow_zero] at hi
    simp [show i = 0 by omega]
  | succ f ih =>
    rw [pow_succ] at hi
    have hl : i / 2 < 2^f := by omega
    dsimp only at ih ⊢
    rw [ih (i/2) hl]
    have he : p^i = p^(i/2) * p^(i/2) * (if i%2 = 1 then p else 1) := by
      calc
        _ = p^(i/2+i/2+i%2) := by congr 1; omega
        _ = _ := by
          rw [pow_add, pow_add]
          rcases (show i%2 = 0 ∨ i%2 = 1 by omega) with h|h <;> simp [h]
    have hh := Nat.mod_modEq (p^(i/2)) d
    rw [he]
    exact (hh.mul hh).mul (Nat.ModEq.refl _)

/-- Every proper divisor of u is either small or paired with a small
divisor. Testing the two members certifies the exact order. -/
lemma order_checked (p d u : ℕ) (hd : d.Prime)
    (h : (fun p d u : ℕ =>
    let power := (fun p d fuel : ℕ =>
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1 % d)
      (fun _ f i =>
        let y := f (i/2)
        (y*y*(if i%2 = 1 then p else 1)) % d) fuel) p d 32
    decide (1 < u) && decide (u < 2^32) && (power u == 1) &&
      (List.range (u.sqrt / 64 + 1)).all (fun a =>
        (List.range 64).all (fun b =>
          let i := 64*a+b+1
          (u % i != 0) || ((power i != 1) && ((i == 1) || (power (u/i) != 1)))))) p d u = true) :
    1 < u ∧ orderOf (p : ZMod d) = u := by
  have : Fact (1 < d) := ⟨hd.one_lt⟩
  dsimp only at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq, bne_iff_ne, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨h1,hu⟩,he⟩,ht⟩ := h
  have congr (i : ℕ) (hi : i ≤ u) :
      (fun p d fuel : ℕ =>
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1 % d)
      (fun _ f i =>
        let y := f (i/2)
        (y*y*(if i%2 = 1 then p else 1)) % d) fuel) p d 32 i = 1 ↔ (p : ZMod d)^i = 1 := by
    rw [pow_mod_eval _ _ _ _ (lt_of_le_of_lt hi hu)]
    rw [← Nat.cast_pow, ← (ZMod.val_injective d).eq_iff, ZMod.val_natCast, ZMod.val_one]
  have good (i : ℕ) (hi : 0 < i) (hsi : i ≤ u.sqrt) (hdiv : i ∣ u) :
      (p : ZMod d)^i ≠ 1 ∧ (i=1 ∨ (p : ZMod d)^(u/i) ≠ 1) := by
    have hh := ht ((i-1)/64) (by omega) ((i-1)%64) (by omega)
    rw [show 64*((i-1)/64)+(i-1)%64+1 = i by omega,
      Nat.mod_eq_zero_of_dvd hdiv] at hh
    have hhi := hh.resolve_left (by simp)
    have h1' := congr i (Nat.le_of_dvd (by omega) hdiv)
    have h2' := congr (u/i) (Nat.div_le_self _ _)
    dsimp only at h1' h2'
    exact ⟨fun e => hhi.1 (h1'.mpr e),hhi.2.imp_right (fun h e => h (h2'.mpr e))⟩
  have heq : (p : ZMod d)^u = 1 := by
    have hh := congr u le_rfl
    dsimp only at hh
    exact hh.mp he
  refine ⟨h1,orderOf_eq_of_pow_and_pow_div_prime (by omega) heq ?_⟩
  intro ℓ hℓ hdiv
  by_cases hs : ℓ ≤ u.sqrt
  · exact (good ℓ hℓ.pos hs hdiv).2.resolve_left hℓ.ne_one
  · have he' := Nat.mul_div_cancel' hdiv
    have hg : u/ℓ ≤ u.sqrt := by
      rw [Nat.le_sqrt]
      by_contra! hh
      have hn := Nat.sqrt_lt.mp (lt_of_not_ge hs)
      rcases le_total ℓ (u/ℓ) with hle|hle
      · exact hn.not_ge ((Nat.mul_le_mul_left ℓ hle).trans_eq he')
      · exact hh.not_ge ((Nat.mul_le_mul_right (u/ℓ) hle).trans_eq he')
    exact (good _ (Nat.div_pos (Nat.le_of_dvd (by omega) hdiv) hℓ.pos) hg
      (Nat.div_dvd_of_dvd hdiv)).1

/-- The integer in position q−lo encodes p in radix q+1, followed by
a two-bit case number, then the case data k. The four cases certify
a prime power, an inversion obstruction, a gap between consecutive
possible kernel sizes, or a prohibited orbit remainder. No assumption
about the program that selects these witnesses is used. -/
lemma interval_checked {lo hi : ℕ} (L : List ℕ)
    (prime : ℕ → Bool) (power : ℕ → ℕ → ℕ → ℕ → ℕ) (orderCheck : ℕ → ℕ → ℕ → Bool)
    (hprime : ∀ p, prime p = true → p.Prime)
    (hpow : ∀ p d f i, i < 2^f → power p d f i = p^i % d)
    (horder : ∀ p d u : ℕ, d.Prime → orderCheck p d u = true →
      1 < u ∧ orderOf (p : ZMod d) = u)
    (h :
    let check := fun (q c : ℕ) =>
      let v := (q+1)*q+1
      let p := c%(q+1)
      let t := c/(q+1)%4
      let k := c/(q+1)/4
      prime p && (q%p == 0) &&
        if t = 0 then p^(k+1) == q
        else if t = 1 then
          let j := k/8+1
          let e := 2*(k%8)+1
          let d := v.gcd (power p v 32 j + 1)
          decide (j < 2^32) && decide (2 < d) &&
            (decide (q+1 < d) || ((q % p^e == 0) && (q % p^(e+1) != 0)))
        else if t = 2 then
          let j := k%v+1
          let x := k/v
          let g := v.gcd (p^j-1)
          decide (x*x-x+1 < g) && decide (g < (x+1)*(x+1)-(x+1)+1)
        else
          let d := k%(v+1)
          let u := k/(v+1)
          let r := (q+1)%u
          prime d && (v%d == 0) && orderCheck p d u && decide (v/d < r*r-r+1)
    lo + L.length = hi ∧ (L.zipIdx lo).all (fun z => check z.2 z.1) = true) :
    ∀ q : ℕ, lo ≤ q → q < hi → 2 ≤ q → HasSolution (q+1) → IsPrimePow q := by
  intro q hl hr hq hs
  have ha := restrictions hq hs
  let v := (q+1)*q+1
  have hmem : ∃ c, (c,q) ∈ L.zipIdx lo := by
    have he : lo+L.length = hi := h.1
    have hn : q-lo < (L.zipIdx lo).length := by rw [List.length_zipIdx]; omega
    refine ⟨L[q-lo]'(by omega),List.mem_iff_getElem.mpr ⟨q-lo,hn,?_⟩⟩
    rw [List.getElem_zipIdx, Nat.add_sub_of_le hl]
  obtain ⟨c,hc⟩ := hmem
  have ok := List.all_eq_true.mp h.2 (c,q) hc
  let p := c%(q+1)
  let t := c/(q+1)%4
  let k := c/(q+1)/4
  obtain ⟨hp',hrest⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hpcheck,hdiv⟩ := Bool.and_eq_true_iff.mp hp'
  have hp : p.Prime := hprime p hpcheck
  have hpq : p ∣ q := Nat.dvd_iff_mod_eq_zero.mpr (beq_iff_eq.mp hdiv)
  obtain ⟨hi',hf,ho⟩ := ha p hp hpq
  by_cases ht : t = 0
  · rw [if_pos ht] at hrest
    exact (isPrimePow_nat_iff _).mpr ⟨p,k+1,hp,Nat.succ_pos _,beq_iff_eq.mp hrest⟩
  rw [if_neg ht] at hrest
  by_cases ht1 : t = 1
  · rw [if_pos ht1] at hrest
    let j := k/8+1
    let e := 2*(k%8)+1
    obtain ⟨h12,h3⟩ := Bool.and_eq_true_iff.mp hrest
    obtain ⟨hj',hd'⟩ := Bool.and_eq_true_iff.mp h12
    have hj : j < 2^32 := of_decide_eq_true hj'
    let d := v.gcd (p^j+1)
    have hde : v.gcd (power p v 32 j + 1) = d := by
      rw [hpow _ _ _ _ hj, Nat.gcd_comm]
      exact ((Nat.mod_modEq (p^j) v).add (Nat.ModEq.refl 1)).gcd_eq.trans (Nat.gcd_comm _ _)
    have h2 : 2 < d := by rw [← hde]; exact of_decide_eq_true hd'
    obtain ⟨hev,hbound⟩ := hi' j d (Nat.succ_pos _) h2 (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    rcases Bool.or_eq_true_iff.mp h3 with h3|h3
    · have hu : q+1 < d := by rw [← hde]; exact of_decide_eq_true h3
      exact (hu.not_ge hbound).elim
    · obtain ⟨hlo,hhi⟩ := Bool.and_eq_true_iff.mp h3
      have ha' : e ≤ q.factorization p :=
        (hp.pow_dvd_iff_le_factorization (by omega)).mp
          (Nat.dvd_iff_mod_eq_zero.mpr (beq_iff_eq.mp hlo))
      have hb' : ¬ e+1 ≤ q.factorization p := fun h =>
        (bne_iff_ne.mp hhi) (Nat.dvd_iff_mod_eq_zero.mp
          ((hp.pow_dvd_iff_le_factorization (by omega)).mpr h))
      obtain ⟨m,hm⟩ := hev
      unfold e at ha' hb'
      omega
  rw [if_neg ht1] at hrest
  by_cases ht2 : t = 2
  · rw [if_pos ht2] at hrest
    obtain ⟨s,hg⟩ := hf (k%v+1)
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp hrest
    rcases le_or_gt s (k/v) with hle|hlt
    · exact (not_lt_of_ge (hg.ge.trans (plane_mono hle))
        (of_decide_eq_true h1)).elim
    · exact (not_lt_of_ge ((plane_mono (Nat.succ_le_of_lt hlt)).trans_eq hg)
        (of_decide_eq_true h2)).elim
  rw [if_neg ht2] at hrest
  let d := k%(v+1)
  let u := k/(v+1)
  obtain ⟨h123,h4⟩ := Bool.and_eq_true_iff.mp hrest
  obtain ⟨h12,h3⟩ := Bool.and_eq_true_iff.mp h123
  obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h12
  have hd := hprime d h1
  have hdv : d ∣ v := Nat.dvd_iff_mod_eq_zero.mpr (beq_iff_eq.mp h2)
  obtain ⟨hu,hord⟩ := horder p d u hd h3
  exact (not_lt_of_ge (ho d u hd hdv hu hord) (of_decide_eq_true h4)).elim

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
lemma from_2 : ∀ q : ℕ, 2 ≤ q → q < 502 → 2 ≤ q → HasSolution (q+1) → IsPrimePow q := by
  exact interval_checked
    [2,3,22,5,1353,7,74,43,13,11,15824,13,49937,30227,206,17,
      88790,19,69914,161945,25,23,4575178,109,6941,227,1524532,29,7969,31,530,609317,
      37,1193,7143,37,923561,2603,207,41,6925,43,66287,1527479,49,47,139799,207,
      664295759,3383,17566852,53,95097,61,7291556,3066173,61,59,3968,61,3935297,6199171,1302,4295,
      4738310,67,4502,5407433,73,71,873740,73,12077,1152849,1758557341,574165,2593809,79,1047575,987,
      85,83,21848,91,492857,22619,447,89,1322142,4299904011,44601500,6113,97,6245,100203,97,
      244037,3271620703,55047,101,26473,103,108047,18873197,109,107,14500,109,21681521,11135603,7623095,113,
      1718677,121,254738,8684921,121,6850687,19967,499,23741,8063,6676194877,1013,20449,127,3098,58373,
      133,131,98024,21581,159977,9387,687,137,42656462,139,44545568,45485585,145,2152091,116727,151,
      23669,8581787,6905078245,149,18236121,151,25247,6445981,157,91231527977,10208,157,86657,41123,1451,67599529,
      7647474,163,35714126,10793,169,167,1471148,693,941357,4414383,11288,173,95377,28903605,2000279,11573,
      181,179,1007991,181,47033,141499,927,6143,7426333,199,53718572,36383673,193,191,14297636,193,
      558191487167,50375,655815,197,32041,199,6149198,51917,205,349901253499,1751728,211,141223889,20460755,399788996,147463901,
      33974,211,7320599,260441,217,232970905517,56639,35105,998416416551,14303,226,235,1891265,223,38027,426917,
      229,227,14888,229,37193,14202347,1167,233,263437,241,106039784,1828081,241,239,15668,241,
      857420156,3907,583715433877,237215101,80036153,261,136703,16253,253,251,2493823,265,65537,188675,7198,257,
      66565,87357838627,3574919,302115,265,263,52207,271,43335442,686351,3684560,269,3477745,271,81080183,70421,
      277,7966745,13021496,277,346228121,29156151,1407,281,45565,283,839396,73505,289,190430503,16029387,1177,
      4145009624159,18983,1594215,293,56937,301,77519,96853,301,77113,48464,241909,48785,19763,1611927,19895,
      167317,307,49756,475108793,313,311,4979519,313,6163657758407,10433,302986548061,317,296353,331,29052107,13642821,
      325,186965,25980828,92094035,241001,1469771,1647,573239377,85069,331,294510944,10602867,337,54920729141,21794804,337,
      14786165,413783,346,55073,71519961,2759,327547487,22493,349,347,339083168,349,67745,115964643,3179,353,
      57157,361,4958462,732061673,361,359,59567,1467,162989,268271,374132,585971,3617521,367,1997399,269407733,
      373,452731,95864,373,816377,24443,1887,169735,289570026,379,24770,889540865,385,383,990607,391,
      62309,1738671,5907813147205,389,213097,409,4663886571017,252557,397,176413982585,25816,397,1013779601,39270803,2683895,401,
      1044602198,417,530116346,356034801,409,7588781243,2501855,409,105629,5023157563,516,384613,380259937,421,44505995,27173,
      421,419,323752,421,24635945,41175,2127,27707,1242741230,9530167873083,40635311,27953,433,431,99668375,433,
      1313964922,15683815355215,1454775,308809,70681,439,411455,3253565,445,443,114368,451,172097,717703619,6325963,449,
      34319750,463,211989959,1493914697,457,756872909,253948047,457,73901,31743,466,461,1496881,463,17620247,1238165,
      469,467,15968983,552524957,256697,30683,2367,80952101,441277,63761633,288795374,134115809,481,479,31268,817967,
      124133,589031,3570096,31595,125161,487,5134440344,1878527213,493,491,32048,511,1410257,1730549,653402423,80185,
      511477,499,1003990478,32633]
    _ _ _ check_prime pow_mod_eval order_checked (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
lemma from_502 : ∀ q : ℕ, 502 ≤ q → q < 1002 → 2 ≤ q → HasSolution (q+1) → IsPrimePow q := by
  exact interval_checked
    [505,503,113572988,511,519677,130559,3685224136,509,82273,2596257672711,16418,35469,517,33545,84854696,529,
      2232447881,83723,2607,521,100941,523,2310885152,92946833,529,34337,135956,2143,84114616802159,14152208135215,4315708,86519557229047,
      349334137,541,88607,2486886173,541,2514772447,28082772,541,87425,35363,4907,961511,403141,547,125822567,204371753,
      553,447694651,108943,905174513,2836835062487,36143,321079178221,557,143665,36584675934813,1409932694,288309,565,563,36728,571,
      2911386809,487792155,2847,569,2723101,571,1502415754,184257,577,37463,49859769008,577,221428709,13082765415103,586,93709,
      10858377,595,799421807,38095,589,587,8350256,364479009,322097,3031635,19152285856,593,95797,601,77162,38873,
      601,599,156863,601,328637,26707969959847,8402996,64614761,72879457,607,122411,3625723493,613,625,204399350,613,
      99017,158315,3087,617,337357,619,40370,142356521,625,579703,162483127,7517,193190475079439,40823,4362361864261,2964167,
      283321,631,651359,313125629,637,103734985279817,489856,230456459,164225,48456323,8335,641,4246928198,643,49825612,290057,
      649,647,8518128,661,2979629,417935,5308400,653,11759217,661,7873102203689,29352725,661,659,42968,661,
      665101049,149403,3327,746591,107389,691,2391745412,43553,673,17080304875883,113739,673,81072388352,1344567,953906,677,
      6627721,109487,1223759,44333,685,683,307584,691,5180310449,308915,13077911,13160383,376501717,691,45218,1199933,
      697,45245,901642687,715,112541,224703,611497026,701,792962209,180947,9797434352,144137669,709,725707,2496392,709,
      182729,63340235,3567,114977,183757,721,60068288,54224081,721,719,249501334,254873,6640757,47063,906,436692659,
      2046441753,727,102665264671433,14603,733,47597,47648,733,80274497,3185149667,6635,118829,260869,739,1115210,5746793,
      745,743,122927,751,237845549,77845878475159,760,72456757,120913,751,1077143159,49013,757,49261317677969,1941708,757,
      36942809,2384123,3807,761,7097780798,123011,1224956,49795,769,781,56746820,769,124133,198407,940934,773,
      794377,2488961805,128207,399117,781,50719,350672,793,7670945297,296142675,30920178172,119694829188275,202261,787,1121213975,201987993,
      793,23816214583,52135873371129,807,8677662176327,51743,52004,797,142977057,817,6287051,915897637,805,52271,3607208,811,
      749705,52523,4047,809,156525,811,4293629450,990641,817,26933,53108,4764869,735175289615951,489481787,826,821,
      132505,823,215327,1801183037,829,827,53908,829,1310055713,373571,3078988747,8621075,4944037,841,1561775896,57825,
      841,839,461711,3397,35902086956,216911,114758607,10179923,3236923153,85452119,150433463,55253,853,17296934255,3003416,853,
      137657,556852829,4287,857,2859613,859,5100261794,221537,865,863,143639307,871,222821,111975,3878702447941,27590321,
      4850601,1870453,144546145656113,56608109,877,73527090666137,1909232,877,10854033521,57203,886,881,32608310,883,898,227705,
      889,887,2788796,139068737,101874051847559,1620390255,1172732,58129,3819259457,901,183887,11573482373,901,5825492129,2826439,919,
      59093225,463755,4527,58895,146029,907,88400,140009873,913,911,59348,925,498677,2047268249,143777041462021,37778461,
      4134942169,919,3121502015,59933,925,237481,415328,6816323,149249,1064394759,8363,929,2026789,4802615,1166,60713,
      937,60845,10589039,937,241325,602543,946,941,242353,967,448584887,1040816637,949,947,1792664,963,
      13746865721,244667,4767,953,764957,961,2001218111,246209,961,7070485447,3546290852,3879,894629,2098631,556731356425477,31883,
      155370793,967,81195820110785,14587683533,973,971,257848,2245077,14814509777,63443,2597428235169,977,157621,991,15089904848,1681750617,
      985,983,162527,991,123905021,19286755,539018,286133,5185356961,991,7825262027,15697885157,997,638441,64808,997,
      108372521,261003,5007,16080097009]
    _ _ _ check_prime pow_mod_eval order_checked (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
lemma from_1002 : ∀ q : ℕ, 1002 ≤ q → q < 1502 → 2 ≤ q → HasSolution (q+1) → IsPrimePow q := by
  exact interval_checked
    [16128305198,1021,65576,65393,1009,28853632683811,910264308,1009,162773,46063391615695,1024,1013,260857,1021,542905800908105,29775485,
      1021,1019,8506286912,1021,2444660033,132099,36902,263723,559717,763888188437289,561752711,17466625673,1033,1031,1856303,1033,
      1060877,664081,166964,565727,200529,1039,67670,18084452885,1045,168091,870514,1051,570617,68123,5247,1049,
      976381,1051,11660132,107621252303,1057,75294162245,178635,573623273,18984397562,68903,1066,1061,171145,1063,1198127,1489467437,
      1069,9736333367,69488,1069,19637308721,1036393523,6582491255,1066511,19858226678,69983,38738615,20024998073,1081,484933,74592,1105,
      174365,278591,140236,6534469,870689,1087,70802,489158213,1093,1091,10436419784,1093,281417,809392715,5487,1097,
      7072848590,9654339295707,3770936,71633,1105,1103,5800148,1111,9211349,555646042192879,72362,1109,100968793,1123,88161382220,286301,
      1117,72545,3713087868,1117,22398621281,15340643,10091,180661,808525189,1123,96734513252,7607221097,1129,73343,294671,1129,
      738939310216343,73583,203905160,23311775225,182737,1141,90674615,2987253,1141,2007557,304401688,255955325,23871400697,3419115131,5727,74495,
      24122971070,37915,12124690372,24312804353,1153,1151,28203535,1153,222917,9841031,20734599,1171,4488809,75419,191567,1418805,
      1165,1163,75728,1171,187889,748691,349321751,6478297,300949,1171,526970,76313,1177,78000253301,1211135,1189,
      623758205,333119903,1186,1181,8822341985,142611623,126358737512,77093,1189,1187,7158972,1219,13454729,13537955243,5967,1193,
      651277,1201,13709079428,77877,1201,193211,4615650775,1201,5030799561368783,540599,11646332,39803,1121305,1225,315551,28321512893,
      1213,1707715,1097368352,1213,924917537,88771,274410379,1217,196261,1243,79370,29172758345,1225,1223,1770127,7729935,
      9236300452439,79823,5035215,1229,9940730001,1231,435256,820719829,1237,396761,80408,1237,199481,22142683,6207,80747,
      319453,1255,1556,559457,1249,200957,81188,1249,86075142572,79888871,2055754101258853,81517,10533728297,1261,15876298415,81773,
      1261,1259,410946036,324347,688337,16143081203,4899424,568445,1906837,1177979,326450,87633,1273,82711,2748382815,31514957,
      1949180482,307037899907335,1288,1277,4778468065,1279,12888143,33685628165,1285,1283,330248,1291,6302441,432357131,6447,1289,
      207853,1291,84062,2817041,1297,17400781589,4322904,1297,78523253,84503,29435138,1301,1335577,1303,362525087,711775,
      1309,1307,17929824608,210917,1343777,85283,11819,1327,12118368038,1321,212044,36604636073,1321,1319,85868,1321,
      213005,2061458739,2718521932098877,2662482083,256113,1327,3076014359,24686133,1333,10667,1081928119,12651401237,5434198937,1466309435,6687,2015564545,
      103136477,1353,19277530816,62184257,1345,6469049681,23329028,1351,930314981,2934599,1686,13112238169,3330217,601425568158591,9899896943,88013,
      1357,88145,348752,1381,740657,1117116391,1366,1361,3490645,1393,20331468896,40752436697,1369,1367,225887,5517,
      2019485,103230138875,3248097344882893,1373,221377,6885,1412440577629913,1130628333,1381,42018717487,21055014632,1381,266921,89963,6927,2218991,
      4740123826,223487,2040253487,624113,1393,3297661,3601435735,2097977,224597,90745,3542168700855061,2080180673,359545,1399,231167,44060935805,
      1405,2742035,96948,1411,41828705,572122499,18319,1409,10386374,1429,261606871589573,180809568551,1417,4539402893,777935,364439,
      1631510861,1046543,1426,45974057749,15357017425,1423,289162866752,92693,1429,1427,2836568,1429,505145,648699,7167,1433,
      47246813918,1441,18579332,93473,1441,1439,724847499,1453,48041604202,8023558577,376857447,305905643,232969,1447,24321738863,464187057,
      1453,1451,269445776,1453,49250424497,374195,5494832183,57621649,136377109,1459,94970,2761721,1465,14992835,8820767,1471,
      3616157,7226037695,2634284,801163,378049,1471,95768,51205582277,1477,6995911549567937,1939342,1373069,238121,96203,7407,1481,
      665870,1483,26180385172,4667529,1489,1487,96788,1489,812597,4966871,1646287669787077,1493,5936180057,1501,4270943,41322333,
      1501,1499,97568,21678385]
    _ _ _ check_prime pow_mod_eval order_checked (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
lemma from_1502 : ∀ q : ℕ, 1502 ≤ q → q < 2002 → 2 ≤ q → HasSolution (q+1) → IsPrimePow q := by
  exact interval_checked
    [7755433409,2976814563,13547,54614260201,821317,1519,387826,98153,1513,1511,394895,1531,1323747917,7996943066599255,535880,244435,
      8410705,1800673305710487,14065674134,1335270389,1525,1523,684728,312508780057,56931447929,392699,7647,57267730181,246493,1531,10107452,133226369,
      1537,99845,2419042803,1567,1429733,961178075283583,1546,840413,18468169,1543,67888847,213225869,1549,29656610323,9904679352,1549,
      249713,100883,32459255,1553,300117,1561,1946,5006740505,1561,1559,10136717215,20312449505,61054632806,101663,1582,101795,
      6836032801,1567,15440128907,403493,1573,1571,102248,357366780663029,16583177,2018996267,7887,102589,1618477,1579,861650,63308857265,
      1585,1583,233212148,1591,2286869,1170359,562685954,255997,21465213561,816733,32319454655,109989,1597,52673,32563572608,1597,
      1334053697,206403,13949515,1601,258085,1952075,10214177729117,104393,1609,1607,265487,1609,13714445,1207953005302007,1626,1613,
      43877937,1621,2760296742331361,726485,1621,1619,11351358874,1621,417113,8524379,8127,247212167,418141,1627,262280,639796193,
      1633,3239527,11605392971,1657,263237,106343,23365310,1637,893257,1651,323279,421997,1645,26463499,35589589808,1651,
      71439219569,113715,770895959,107267,5535421622,8192818520421177,583516,7411577,1657,30472061,10392599612,1657,25103763667947911,12589775398430023,1666,10486982345,
      17190433,1663,447887,8215594117,1669,1667,108488,1669,322505,3158411,8367,269521,1127277,430799,37707655664,109073,
      1681,216743,13342100,6769,1791575408,15521439,163866,27214673504159087,271609,595871,4332287,109853,1693,109999,12932463052,1693,
      1574657,39004148387,15275,1697,436645,1699,13116698486,26279766745,1705,1717,1754447,1711,274829,14518827154474135,1078625865472125,1709,
      1261009,1741,12780695,1098677,1717,1429433,3679161848,1735,81225914681,297988283,8607,1721,9209437,1723,3908492927,2108207169,
      1729,45731531,451272,27598456457,191048741,112583,113078,1733,4443337,1741,453359,366511181,1741,134079217,113168,1741,
      2567441,280787,42279607,113495,9473381782,1747,42777015788,449753,1753,113897,15098591,1753,6174063677,458319,112000404,86881880677,
      283201,1759,199332875,114533,1765,6267533,1118418727,1771,4201051337,44186593259,8847,1134599,88823954222,285299,2874928367,2840177,
      1777,4265584373,5233268,1777,457205,571383,1786,2681923,1656409,1783,294527,8688893,1789,1787,45780196928,1789,
      288353,729302787,991078959,8727821,116678,1801,13256283911,462089,1801,117007,7784586572,1801,982637,117263,1816,58024993,
      31450822353,2721053,1842992294111705,31607763933,1813,1811,465944,2381819,8691906137,118043,9087,4575486065,32081690270,1837,7926818,409953,
      1825,1823,2936427,1802921259,97520877038,17492139,13630208522396965,118981,211929097,1831,49242483695,295277,1837,98969598365,126756,1849,
      1884977,472883,1846,99943090489,296725,119879,665028407,119995,1849,1847,765754112,7443,475709,4742975,36647244,14587799323518035,
      476737,1861,17030816267,120773,1861,9048913,478280,1861,299945,250113387,9327,111663311,3716676109,1867,2336,480593,
      1873,1871,1329981716,1873,1106831748752,676742615,482456,1877,1384825,1879,361943903,303013,1885,374283884095,6275168,1891,
      107449706849,122723,17003,1889,19547269,1272600926199,189837002456,5032361,1897,12237836332722077,1527087,4860785,366509,22011503,177692175,1901,
      36735513905,1915,1769752,611829,1909,1907,15893144695,1933,361104473,491387,9567,1913,308317,1921,493148,22473209,
      1921,254671622419,332335,1939,117276547225463,711851909598079,74784338,140461261,495241,1969,380015,125453,1933,1931,57751114064,1933,
      1054577,18029973,1917647219932,1746019553329,1801333,18300787566073107,64058,126233,1945,3672245,4428767,1951,313469,874655,1409394015,1949,
      1063297,1951,14890627019,314601,1957,127145,59929416488,127289,553975817,1543666603,9807,4710799,39387597,19461397166872641,228004847,253617,
      1969,457094697895,506036,1981,59432331565367759,136071,1990,1973,41065718777,444679,4881215,123759632573,1981,1979,635906,17507013,
      124700687297,128963,13404736,129095,125456956550,1987,377510079728,893523,1993,4272851,328847,1993,63140706986163767,1534927,7050881380827181,1997,
      321841,1999,16015949975,1475477]
    _ _ _ check_prime pow_mod_eval order_checked (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
lemma from_2002 : ∀ q : ℕ, 2002 ≤ q → q < 2502 → 2 ≤ q → HasSolution (q+1) → IsPrimePow q := by
  exact interval_checked
    [2005,2003,130328,2011,515801,593855963,10047,2094518531,130058869022,2011,1027050719,130913,2017,65515744229,3124399563,2017,
      325061,6336743,2026,6958076113,2596045097,1193382626135,334127,27369237,2029,2027,2469296,2029,565237457,1822707,6398723159,44857740421,
      17519317,2041,4695794,10412910329,2041,2039,532703,2055,4447613,11881180914835207,329252,1115075,87777409,2071,81962,137774696453,
      2053,4073227,338748,2053,138785429897,133643,10287,133787,19942454798,2089,133970,3789331217,2065,2063,11735091447,2071,
      49543925,134423,2080,2069,333433,355647565635,1536095,142671291677,2077,38522889462765737,135008,605381693,534305,23985505443,18731,2081,
      535333,2083,2271086,20737445417,2089,2087,5206659116,2089,10443426317,40030747692183319,806328,4826677,4761937,2101,516151222436,1664572085,
      2101,2099,1346744,2113,338585,4176443,10527,6367496094765707,2159677,27723612970400043,744494,137153,2113,2111,37718303012,2113,
      2167877,69833,758660631472,85162806790137815,59130697,1155413,553583,273741,2125,2992727,5090754128,10635,57516209,4632659,342776,2129,
      11054402677,2131,2146,966705,2137,70493,13006100415,2137,89470142899025831,139103,2146,2141,17487979361,2143,60559787,31610822501,
      2149,911359312651,277224,2066157,472189673,1241943,10767,2153,346957,2161,140216,160721074673,2161,26861347457,149112,2161,
      161840991818,47411682223442575,405726364872,140795,3469369,2179,23981046968201033,210731,2173,3715016361357265,141248,2215,350177,977027,28303,5577865,
      217065445,2179,71978,141833,2185,8274018574311709,780047,2191,422093,52515,1719423867460,115984601,251353713,33706629423525111,26631943319,142613,
      2197,142745,41059736,17597,31808537,1410203,11007,170755413433,143198,2203,85727156474,57229218977,2209,2207,42786123,8887,
      1771013,568487,25637684,2213,24828203017,2221,12284399,21436973,2221,357427,161264592,2221,13375793,2237,2510326991252,441002089001,
      358549,2245,11486594,1429433,2233,1073615,368447,59436483713,574397,145343,37312166379019501,2237,59836542849,2239,719366,60077432397,
      2245,2243,145928,2251,1224617,12977328587,11247,2263,73835053,2251,147008,579281,2257,22953737429,146708,146807,
      363701,19635307886087023,2266,6154909,61781712665,147191,92918574047,147293,2269,2267,11256516,2269,2109761,365795,20459,2273,
      1676677,6983571433,94403475614,27007897393,2281,11967763,6326738991,2281,12714029,586991,2856,1465331,27329322961,2287,1027772,204453493,
      2293,589073,1689944,2293,234789977,7211739,11487,2297,27737437,523003919,27834370943,195095423105,2305,12225210671,6594607,2311,
      592901,150023,115859270,2309,372073,2311,137163215,1693628173,2317,1484561,31735952,373205,199450328081,150803,2326,4086127901,
      973134901,2347,100501307932,597785,2329,2609701,458815,2347,375293,2166435,2344,2333,1272577,2341,394955,186892709,
      2341,2339,152170,2341,1876745,609292331,11727,206499351601,654233293,2347,16389560,786903757972453,2353,2351,5734329239,496639871,
      26604437,6184503,153224,2357,455289,48764164500609807,105243116735,153533,2365,153677,105778997888,2371,483021857,2774919491,5062612262,154073,
      154118,2371,35618694998,213982866377,2377,163949,3434767,2377,1296557,687833,2386,2381,383665,2383,135250967,14482907861,
      2389,9899542363,214974168,2389,218613455321,155483,11967,2393,1305277,2401,10488660767,220539419873,2401,2399,3632715,28831,
      160117062948017183,165879,926526,156395,2775273,2437,397487,223867331693,2413,2411,517658544,336185729,388817,620915,138373788292489,2417,
      2866517,2461,226947459728,17479014521,2425,2423,632927,2253851,2254685,1080916207950407,2406651213080,229487958277,2320848961,2443,633432849224,158213,
      2437,25199977931777,6475112,2437,3904841,12227955083,12207,2441,21199144718,2451518922015,4060670700061277,158993,2449,2447,12963950484,2511281,
      235490043226,39296342951,631034,395105,155708377,2461,118611942815,1585413,2461,2459,1813760,2485,632993,119628740003,22187,2144057471236643,
      397189,2467,635150,41893673,2473,60398912431,3009644,2473,782102477,34681433519,8873419071584941,2477,81218071409,399317,161270,637877,
      2485,641629633,40904623308,2491,400409,161723,12447,161869,401054,2539,401380,82701521345,2497,1210061131106885,162308,2509,
      194766343237697471,3042503,688050355100,2543]
    _ _ _ check_prime pow_mod_eval order_checked (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
lemma from_2502 : ∀ q : ℕ, 2502 ≤ q → q < 3002 → 2 ≤ q → HasSolution (q+1) → IsPrimePow q := by
  exact interval_checked
    [3686921,2503,565656329552,1125197,2509,8108387,163088,4683461723,9162641,10563103215,166795351,254122362841,2336437,2521,1130150,163673,
      2521,255946587131,1615966,2521,14938685,42861157113,3073556,164291,1377217,22926068558477607,646748053940,5285719013,2533,2531,84300776,2551,
      651497,130426604267,12687,117846997,408781,2539,43733173996,262709398385,2545,2543,5540468,2551,8478965,42673009655,111261303,2549,
      37929903193,2551,1401599,656381,2557,133537220611,44564625988,2557,268016151041,166403,43539,220590494161630795,269275097798,2575,167366,7074465,
      2569,1153049,18635146563794329,90495829457,413933,167183,477881360,167341,6068268177,13521429,43217581079,7026351893,2581,2579,167768,2611,
      7358969,416031,12927,168095,499293,2601,225349151,277876254113,2593,2591,1593318120,2593,9981659717,667175,2608,280459464877,
      5658025,2623,1427951,393341741,2605,419263,141366392048,2611,13494418577,141855423539,561469847,2609,671029,80992001171446131,17228162,169913,
      2617,170045,431807,2617,287316454786,432303,2626,2621,422305,82869923977362411,15290666,11584990277,2629,508006270621,48436698702,2641,
      3687022889,1350219,13167,2633,6916877,2641,1184672,7935444305,2641,73571015767,1185812,171749,425525,171863,28746686289004357,11856731,
      32959006681,2647,437087,297641557853,2653,149157987431,681824,9599525,1956737,172645,23915,2657,300684827942,2659,9721295591,212792297,
      2665,2663,3088940207,2671,6830189,685679,2692,173567,2481361,2671,49725682679,101934273157,2677,50980157561,174008,2677,
      43931573465,8407163,13407,431809,34322312382,2683,154796396026,174593,2689,2687,3702078063,2689,691589,1208721,50847206,2693,
      433897,2701,156881439695,175373,2701,2699,12121496484,56204339,521681,158106300563,6331277907652,694903511,22661793973,2707,158985101882,2777757,
      2713,2711,6958847,2713,64017530738,1740959,2191946603205933,2785961,6702337,2719,459851,322570503845,2725,149870771756210659,700328,971985324169,
      439049,188235,13647,2729,325781123822,2731,15547405679,1227569,2737,16378618037,4263463455962993,262325049,100973237,178103,2746,2741,
      110031607545,705221,1858367,1760191,2749,706277,178688,2749,2205116321,2028227,178988,2753,47520997,2761,1767250,9181385,
      2761,91111,179468,2773,710093,233151999,711296,91283,711121,2767,18839137943,180053,2773,56779433189,446460,2821,
      54792377,535771,13887,2777,447421,12546147,13529570,191961,2785,5305475781979691,2876907,2791,4194437,168326534028157855,2806,2789,
      49675783753,2791,2605871,348853925357,2797,181745,404023856,2797,450641,8341046003,3083074712,2801,182198,2803,3506,6467833,
      2809,29835007,12868031,11293,4230557,182783,117340701419974573,5585819,23785266497,2821,16882495876723241,27532358789,2821,2819,3433160,119816162765,
      1538537,183563,14127,25784155643,1942717229,2839,181065236786,7247633,2833,1815331,184148,2833,24406517,12152069991,201453242,2837,
      729625,2857,183379427615,367146387485,2845,2843,20304844,2851,242886113,340122403,25643,370255951657,459013,2851,1011927719,2176714409,
      2857,3201581,471407,2857,8899315085,735023,2866,2861,41705071921,461111,15672148964,186293,2869,186467,188855669048,462089,
      1846262585,63149538883,14367,391887805341977107,554877,14385,187724,1292225,2881,2879,1293574,18231765485,464165,63944512355,133148663011916677,400138942062929087,
      4160169,2887,888532175,29697377013,2893,28879825682512315,9075344,2905,77614906577,188243,3674042116261609,2897,18556385946,745313,18594809495,5760473,
      2905,2903,290793407,2911,414912497700959399,189037,3636,2909,2983777,2953,1610891,20330981,2917,96233,5043495,2917,
      750185,1311083,14607,189953,399445677998,4760087825,13762142,44519584497,2929,2927,190388,2959,565685,35093111,16066869322142165,574503613,
      472537,2941,202606680575,190973,2941,2939,1508736,2959,2773391969,22673148291,38287,4433735,2590816741,474635,205100546576,191753,
      2953,2965,770735,2953,475757,13770895505,6722000,2957,1208032465,2971,97718,2990153817,2965,2963,26948888,2971,
      18163359833,12634779,14847,2969,1619197,2971,7043780,1906337,2977,2764711,49349732,2991,445947365,1052271,2986,1338929,
      141518295785,52540081495752107,2446106624912,958509,2989,1280082010421,2489920,86899849257657,768689,194483,3004,3035,769717,3001,10251373472,143664174993,
      3001,2999,36219071,3001]
    _ _ _ check_prime pow_mod_eval order_checked (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
lemma from_3002 : ∀ q : ℕ, 3002 ≤ q → q < 3502 → 2 ≤ q → HasSolution (q+1) → IsPrimePow q := by
  exact interval_checked
    [2789789,1925567,48660716,195395,484129,195551,15794288,773573,3013,3011,195848,3037,62623723817,72606559691,15087,636149137,
      16716205,3019,44098869266,196433,3025,3023,7378982328,143701725,5281125173,254385726003527215,4268618,875683,148461195801,4951263,500447,10531720925,
      3037,197345,391776,3037,489281,224681684963,27371,3041,2242693,3061,783326,3863403241,3049,1702591475,75561065007,3049,
      528392304546740759,796575,3129332,455601098137,65149711057,3061,194183888,492341,3061,198907,1668250,3061,119680601,199163,15327,7361471,
      788221,3067,3082,154266668041,3073,494629,9049988,30974020553,396704,199943,3145326698896,200087,117546985,3079,10959119,792077,
      3085,3083,200528,3091,474660209,8693241875,22449780119,3089,497653,3103,138434811800813,67677119513,3097,136920605,67874152412,498797,
      7044029,286107014279361703,1143651903,43402194469,598881,3133,822827,214317,3109,289818301387248745,799016,3109,500873,998955,15567,595399925,
      53716957038,3121,501856,202673,3121,3119,26569076,3121,87147317,5922707255,3136,50021,42530329,3181,245000915903,12576092733,
      3133,203611,2020788,3147,1708577,246649062467,1234426308048,3137,204038,1108463,204170,13746177737,3145,21928599085514815,82926268687,3151,
      808781,204623,104704,103997,10489681,3175,151965143,501842278997,3157,104153,1417496,593201885,2934713,230683,15807,812663,
      509245,3163,147568132,813665,3169,3167,535563,3169,128164503754336415,815207,3150802,206329,170644721577,206567,2820967696820,7829157546143,
      3181,17063527037,206768,3181,73687624529,3874931,2873211571525297,1430519,3266677,3187,208082,207353,3193,3191,1752959,24941977,
      514397,22216386117421831,3214,523141839893,26618881,2298678407,26230725743,208133,3205,3203,29254627934,3211,1747817,4212107,16047,3209,
      2161005,15185390555634081,37895513240,59003707977,3217,209045,47975124,3217,827285,415383,3226,3221,828313,3235,1770527,22507805,
      3229,519715,860105504,3229,57592577,2295031855683,29099,1758284553617,9845583398,3241,314798,832169,3241,18873041,534767,2804337,
      716963469074360663,210863,2869390906032,210995,522769,3265,29842072,14612419253,3253,3251,211448,3253,551619280697,276063896507,16287,3257,
      157269565,3259,470735138,2090945,3265,18072781,212228,3271,525989,16121047,6384376,99097357,37319548809,3271,540047,212813,
      3277,562366186205,1156788,3307,1472273,842963,3286,253709806753324991,1789237,5655240297716819,3998666,213595,3289,213739,4311185023,3301,
      716124893,1478111,214868,9279235,846817,3301,286625595083,33751260389,3301,3299,418622920,3301,576386926697,865366439731,16527,109103,
      9421645,3307,2854743791,4028273,3313,533239,19098374903,3313,61552168328149007,215543,170259122,215701,534361,3319,3417311,1612580102631,
      3325,3323,22614578528,1174085,105615617,216323,65567388111,3329,197057060102,3331,1923158,2457161,3337,19859213,870959,3385,
      829568157157648631,6593888214478583,3346,3355,186997393,3343,538556,599194616597,3349,3347,231084,3367,539513,861467,16767,26620705,
      199907677,3361,863588,1968412984247,3361,3359,675563,3361,1064656784516,1951553959,4805761767,10236011,8363523625,18648623,3143279,219053,
      3373,3371,31952432,3373,867377,113666547,281955863,219581,7356085,3464531,23776710074,618745831865,3385,219977,4891327,3391,
      46933661,1087551,3690628,3389,654465,3391,7603766,872271,3397,313231177291,1607626856,29884135793,628124326601,221003,17007,2507293,
      547885,3445,439268,632013439697,3409,3407,876116,549017,67350197,6050762327,619695850,3413,1861177,3421,28993247,638717780573,
      3421,467602411918941553,222370,3433,551105,321043775843,30827,25547819,88721605,3451,4286,456193,3433,646599514751,7487375,3433,
      46306771277,1542767,3413800,649996754677,216854649649,223619,15088790,223733,3445,326703023231,25152802808,3451,885881,46565243,17247,3449,
      886909,3469,2778535871,224513,3457,224645,2589295,3457,661981763146,495598106164826623,3466,3461,20836873,3463,249594981945333257,17526428623,
      3469,3467,14767536,3469,133779118865,299539859,74450246039,4441165097,559477,562503839,372181568,1561625,3481,255045081342768367,574367,13987,
      1024585241479959143,96634248207,895658,1029005869121354087,94738305,3499,924587,2237093,3493,3491,37871947910,562541,2519646857,227243,17487,3511,
      9296846,3499,129542,76331052337]
    _ _ _ check_prime pow_mod_eval order_checked (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
lemma from_3502 : ∀ q : ℕ, 3502 ≤ q → q < 4002 → 2 ≤ q → HasSolution (q+1) → IsPrimePow q := by
  exact interval_checked
    [3505,227791,227828,3511,564629,901559,371453090,4705312961,230763596281,3511,1583172095,1127997,3517,347626529729,228608,3517,
      30407681,228817,3526,3610057,905413,3537,455606,229193,3529,3527,940016204,3529,5588700845,4298447,4416,3533,
      47105660177,3541,1946413498088,244125,3541,3539,355095336152,3541,711394948697,355998716123,17727,117023,101971997150,3547,1388258783,20446185953,
      3553,1026581,600459,3565,1134968466130550687,44610025,379388279267698021,3557,573001,3559,929423,722902489325,3565,362060433907,38143578468,3571,
      65408081,231923,100520887,3177931933,1957940021,3571,232264,243411247865,3577,66831875,3734963900,40704820099,576221,232703,3586,3581,
      5392417,3583,634547,462597,3589,123141541397,233288,7357815335659567,23893540841,2776619,17967,3593,743183022158,3601,131797706,19103598993,
      3601,1962059,2957317652,1617311,925973,607691374180787695,3622,2311451,250216843353,3607,375950067743,17859857693,3613,376888451123,466080,3613,
      35983540097,929315,32555,3617,698469,3631,38820746,235433,3625,3623,2686127,18135,763207851634,7782073,4992580937369189,51006788929,
      584593,3631,4218514908176,76986293,3637,236345,236506,3637,770808907961,77144358203,18207,4082693,1985437,3643,1355600103752,258421979185,
      3649,3739207,2339012,3691,2690789,237383,3664,36368275,260340565897,3661,603407,4451789,3661,3659,3600201776,238037,
      589745,1645147,262483448087,238295,5870869,147467894939778719,590716,1178073,3673,3671,1663871,3673,944477,2709215,447858375267668941,3677,
      945505,3693,12519083,38414715,3685,475265,239528,3691,6737008073,401185128299,18447,4490737,9452653,3691,402819207994,240113,
      3697,121973,50637812,3697,4146581,187090503,9653277626,3701,2131628249,270953115279,729887,240893,3709,122375,3812,3709,
      2022497,409069174403,48271,819461717681,598117,3721,3335078,8094093,3721,3719,206025998732,14949,3816077,16687247,159289023518727277,633364115,
      2031217,3727,15993914,149203733,3733,1317403,416051872664,3733,601337,242845,18687,486265072897531531,22497565,3739,243170,838137354785,
      3745,5246764855507,140025763467,3751,1476443202840250079,243623,493462652034446245,40167723773,964009,3125447,10707311,7226453,3757,9258545,244208,26580347,
      4454417,35618483,3766,3761,284109514174,3817,2762610167,1690937,3769,3767,3516479,3769,61269643037,254394249345089095,3796,622717,
      33948577,1816407,49564694745635129,245573,3781,3779,4616604,4304827481,2788073,12596939,18927,1554904474963326587,609709,1337171,13827008,6795891,
      3793,246497,974804,3793,874260407962,489687,3810,3797,4501817,3829,2086751,879107568605,3805,3803,612608,3811,
      630686657,246655587,34283,1101103,247718,3849,248798,26366185,3817,4644079,24447887,3829,614861,248303,3826,3821,
      3297815377,3823,77936490586963577,248707,3829,6056563044355,64140716216,3558077,984569,249083,19167,3833,100244342058,3841,451806078662,986369,
      3841,56608239371,249668,3865,1675544581857972863,151427772171,240177927,249995,303565358153,3847,3960623,989453,3853,3851,21705278288,3853,
      9502577,458551698707,373870583,621145,2103157,3877,4328186,266481,3865,3863,637727,3871,11011487453,1984287,6965194335,1737683,
      623233,2358127,58080410411,251813,3877,267449,2485160,3877,2114057,25953665751,19407,3881,66893097229,3895,156325442936,187735461809,
      3889,3290450115181,39202150588,3889,626453,892567621507424719,227479676,3127290887,569608697,3901,643007,338537405,3901,901779716941767307,1751552,3949,
      1003073,253763,105834907147,136178037965,1004101,3907,64049942,1885812553,3913,3911,3149967,106568391953,319950591454,270207,3928,3917,
      320932369169,3919,34438178294,1007957,3925,3923,50746328,16981681371,4087225529,484723122779,19647,3929,38747869,3931,1011764,2144049,
      3937,129893,16161387,4792577,463860590,948988162156253983,3946,5932717,634825,3943,1029647,256493,3949,3947,1014896,3961,
      275625713,1974653687971,3966,2694164717,989576946998,3961,7854668,257273,3961,3997,6341566,3979,764861,1018751,1078992476,1961438154381201287,
      39102721,3967,686639,248001933,3973,143198929303,684122792,4003,639977,502712593547,19887,224426867,1022605,4003,258770,25896893201,
      3985,31493527,173176148,3991,2013925498999307759,9638293992363,36767610,3989,4090777,675528768472468917,786623,1793309,3997,102067434401,18915486740,17933304869,
      1022976196001,260003,36011,4001]
    _ _ _ check_prime pow_mod_eval order_checked (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
lemma from_4002 : ∀ q : ℕ, 4002 ≤ q → q < 4502 → 2 ≤ q → HasSolution (q+1) → IsPrimePow q := by
  exact interval_checked
    [1026049220198,4003,25251532,2567851,4009,4007,6434447,114604520829,61869680,208628015,4030,4013,23772817,4021,1036853731448,1037627867573,
      4021,4019,261368,4021,2192537,663963,20127,208767622081,648349,4027,9176841232,261953,4033,65531938781,21943560,649511,
      55267397,1037255,6464246,240475025,2976745,650447,198126191,154052442488123785,4045,4057,8029328,4051,651569,48229236179,4060,4049,
      75957485557,4051,5066,14274137,4057,263645,89011509055,4057,1043165,653671,4066,1072093737853,153269235649,4081,316972037431761497,11193701,
      4069,159072067243783267,179607617302,4083,383785385,264683,20367,4073,30926189678,120357436401,51619651247,1064361,4081,4079,1048820,15548345,
      2268371804429779343,265463,1150079666,265595,176824057,760765360221607557,156122111,1094419087613,4093,4091,266048,4093,3280097,28184581,180270,266387,
      659941,4099,529070,31507465,4105,52893795358738307,677327,4111,7363853,184822144817,780509306938705885,6185557,74090879825,4111,267602,26474943509,
      4117,1115425668845,1321560,4141,53231587577,111867958043,20607,428799209445427,212684957,50487421187583,269156,268193,4129,4127,37165131,4129,
      665093,5061703,1120212455,4133,1062697,4141,283146626639,931053,4141,4139,37862392900,4183,1137522235697,13397555,379723404407,30518711,
      269558,4159,269702,1143298796903,4153,572476036927,1120998527,4153,2264477,270143,5196,4157,383584374529,4159,270470,536901,
      4165,270683,2669768,4171,11236769705,528439883,20847,671381,2273197,8281463,3609652,19905809,4177,317347357720550837,124194743,4177,
      2547909979809625391,1876823,4186,41783871739,673465,4231,293117956607,54137541,4189,1076369,272288,4249,5426175713,1077347,37739,1180053369961,
      29671237,4201,591293779454,272873,4201,42325789813,6204879,4201,676685,437507992740276247,566233736,8483507,1081201,273527,30583490519,273653,
      4213,4211,197925008460,4225,91317977,1707450491,21087,4217,274238,4219,2705666,679749,4225,4265,50267279727,1207273748905,
      3385829,135841415,680876,4229,28301161,4231,3136655,20191949,4237,1363247873437362617,608362971728,275489,1218450025361,292563,4246,4241,
      10458997,4243,1092026,22263446681,4249,140215,1108991,31486044257,820445,276383,4768676,4253,685057,4261,3988811,12473696045,
      4261,4259,276968,4261,44885129,1095851,21327,277295,9289261,4285,56568284216,2190513,4273,4271,277748,4273,
      89268433877,208439473849,155756578,175915645,174861337,4291,706367,278333,4285,4283,209758501582,4291,690209,630598498499,3338699204,4289,
      1263846290822,323507085178335651,68280194,828795,4297,279245,2359055,4297,68375597,8152529103,30302304111,67030946201,2345137,1932509,53177293214,1106645,
      4309,280079,639909531608,280181,23870009,106874408119,21567,428093202541,2351677,4321,4330,557025,4321,695527,1145067,4351,
      1526021,281063,4348,281363,431975283753,4327,23155823,6516663,4333,292223785,13592624,434075276213,1946417,281843,3588565237124,4337,
      698581,4339,130854552698,88650617,4345,1311262125211,4053887,4351,3342884,6421999,148101110946329245,4349,439203728321,282899,27487980530,8224709,
      4357,2374025,5240394824,4357,701801,662902636043,21807,1327630886929,1121293,4363,5456,283795,4369,333279243035,5317076,4387,
      31806197813,703895,9029483914336,4373,63787364377,446818608509,2402975,284573,4381,2807609,672528225632,1126187,4358740097,10309830732132067,39467,190865293569637667,
      96470625733,4429,1852514606,1353363814313,4393,4391,2411759,4417,3278134957125092567,226486707249,2308394223,4397,194529133585,4453,3243548,13826685,
      4405,709051,683642472248,4411,1369148431289,286523,22047,4409,710173,4423,65464070399,1134401,4417,1377554816645,14704196,153269543177,
      1380364095026,2113048974574463,4426,4421,853641,4423,138599376527,8785613,4429,109776557204676775,305604,287993,1391640842321,696291598163,464508629015,10504157,
      1139797,4441,289514,466082314841,4441,1283183,288668,4441,715325,1732506645977594215,4456,7971683,156307856481,4447,704335395659,289253,
      4453,4451,2284392,61476626772912663,67351193417,147053,22287,4457,7994989,4589347,2250346991,290033,4465,4463,78483416948,4471,
      2434517,1779801337628748175,5586,1536111071,341946553,4489,1167455,477517683969,4477,291119,1150592,2513699676895,864449,5452163,58255,4481,
      25735867429,4483,291544,2301321,4489,2169067463383,740687,18027,9776909,1362554367,11402978858089261,4493,723697,4501,548152823,3315029,
      4501,15844511,2038958,724829]
    _ _ _ check_prime pow_mod_eval order_checked (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
lemma from_4502 : ∀ q : ℕ, 4502 ≤ q → q < 5002 → 2 ≤ q → HasSolution (q+1) → IsPrimePow q := by
  exact interval_checked
    [229405337,292763,22527,292895,1464489440990,4507,6820498276,12001113,4513,367342210477,293348,4513,726917,35077980329,19889735704449621,4517,
      4631977,4519,745967,2898605,4525,4523,294128,21504820676681,4640177,2340654515,1164236,78264343417,1488011432822,4555,7692512,294713,
      4537,373235728829,13832573472,124576454471,2617839227636,385583448680651143,4546,102617425,543856161,4555,248505515147,295495,4549,4547,1169096,4549,
      215400509321,2043851,22767,301204083386915507,107984405677,4561,252295939934,1514773198673,4561,296447,379441489652,4561,25835992383008,8639655,296732,11255195,
      735289,4567,38767967,2016654173,4573,1528775383903,297372,4591,306357230177,297443,41195,737081,2349030,737399,297770,512942954729,
      4585,4583,256975554607,4591,1178861,298223,4263212,4603,1179889,4591,739480,2062709,4597,25889273,298808,4597,
      740441,27678207,23007,222723992677,2066749,4603,260353295996,1183745,4609,1626641,83791445567788,4621,30842981,94163207,1391995216462175173,50686824781,
      2515177,4621,39913967,337117,4621,788718125611,3405680,4621,4294769,2418097683,15396642,4235165988943694387,176068533462,15406619,1189666,300953,
      4633,745763,265131713439,4675,89738237,2526625,301424,4637,12007221121,4639,399761524619,14679419813,4645,4643,2104188,4651,
      38667689,1194539,23247,4649,748813,4651,858837944,48864175033,4657,47035405428013397,15503156,4657,4388409792123864911,302903,4666,1620852836081,
      1198393,4663,3158207,24491837,4669,65281993,11957312,2728779077,752033,322371,4746,4673,5539877,4687,753004,42518345,
      4681,4679,922159,304361,4502620734737519543,604239,578247296,304595,769872561,27307643,22284702263,126940970453,4693,4691,305048,4549770156369,
      21500099897,165657603419,23487,3763105,553251411786,47333222903037,1661875359488,305633,4705,4703,1246827,4711,4720,770684773687146079,4720,306167,
      4376521,1547928277129755231,418658603663,306413,4717,306545,3476560,4771,13236308945,1213043,4726,4721,760405,4723,843729874706,1233489,
      4729,600649877,780287,4729,161085821,40356317839,1728723519,4733,34656871297,4741,971087,2127365,4741,6678667,1066728,4753,
      1218953,308377,23727,4813774122806387387,2587117,4795,309872,1714388852753,4753,4751,9453720,765491,765557,309143,4786,1222873,
      126860665,4759,28208927,20976271901,4765,8694311,309728,4771,920033,4276899,42923,310069,579076351142,4785,869707504334,170799401,
      4777,4333097645,1246799,4795,124712941709,467781054051223,4786,249896154037,352033585,4783,4381422773972,311093,4789,4787,7207452,4789,
      27923179289,880135834043,23967,4793,4914877,4801,294297873706,4811,4801,4799,136169769195,4801,1772422603414,2557609770844143295,774806,2157899,
      773929,4819,127076579471,3083213,4813,312797,891758497424,4813,1237457,9926821077,119197729559,4817,1238485,2686966618341,313370,1793541747545,
      4825,56349151,70739327,3402523,777149,313823,4846,7269161,19393416641,4831,816779,1261677,4837,2945129,1243112,31779704429,
      13786313,314603,24207,314777,11500308877,4873,181932933338,9619313,4849,303785303317,315188,1246463,12733877,101470307831,316658,118054157,
      3888857,4861,1267679,1248509,4861,1249063,354856,4861,262811930849,920409977603,1355257647,160583,4521445,316451,3092793671,952187273,
      4873,4871,2187980,4885,9953819424583127,1253135,4900,4877,785521,3908887,93009373238,317333,4885,317479,23907116728,4891,
      266722612697,2527099,24447,4889,1256989,787679,60449614367,631329,4897,318245,313090718475,4957,1880847600130,788903,259875085120552,68240771,
      12085897,4903,809327,125927997869,4909,5673702037087,3146672,4909,790673,319283,147964823,39329,42207370818,4921,30184877879,5420978617,
      4921,4919,5063711,5990081,121780253,25846079,1930916838355104877,15175395395,5677170241,4535812763244237,5052232,2529093,4933,4931,1829553574925645,4933,
      62019768617,5314142027,24687,4937,953229,4951,964820615962,643604354697,4945,4943,321428,4951,105773320157525351,1271639,1982456810,321851,
      2698297,4951,971867858015,322013,4957,5555681,14987910848,4957,92895484097,133329779,44651,16042187,799045,43211627,326316328502,322793,
      4969,4967,2727983,4969,1277549,84330095,4984,4973,30412177,323639,763139599738878161,76785657,4981,4993,988444627832,4999,
      802265,990231810683,24927,29362559,4632925,4987,803258,1282433,4993,3359623,307633711,4993,964037,344727,21432135,34391257,
      43036393,4999,13505402090312,51333170061]
    _ _ _ check_prime pow_mod_eval order_checked (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
lemma from_5002 : ∀ q : ℕ, 5002 ≤ q → q < 5502 → 2 ≤ q → HasSolution (q+1) → IsPrimePow q := by
  exact interval_checked
    [5005,5003,41646744,5011,556462961,325523,165610,5009,2012827144022,5011,1007619100828,420699673,5017,2252189,326108,5047,
      909588859528608359,2794980383,5026,5021,30705601,5023,1010027,2030958194597,5029,809519,326888,5077,291003509513,1454261,25167,54291697,
      810637,5041,6131288,327473,5041,5039,166358,20239,1296053,3263647703803720015,5058,5656571,1297081,5151,19560222861500,348453,
      5053,5051,78751008,166813,5181377,1033773063107,49256317904,608063455338619,2757157,5059,167018,1300937,5065,329221,346434517647,5071,
      815789,60659455,80135828,32615347,298000362673,5083,708459671,160746598229,5077,348536844761,675244,5077,16907993,330203,25407,5081,
      2100848960798,40189033,330556,140304598241,5089,5087,318861476,101479337,18577061,330983,819992,8155505,141050800297,5101,11120851640456,2119504027373,
      5101,5099,331568,5101,7680017,27712887667,5116,331895,12588757,5107,805673975,2294393,5113,13091851,843647,5113,
      23411357,3503345609170650055,1316348,2144548787077,824161,5119,6232262,50415564293,5125,581763635,39693128,25635,7716137,141127691,25647,40716833,
      720310986426,826259,1320464,333713,5137,333845,542130711092,5149,827381,1195433901278491183,5146,1321547,62175007609,800061759777764045,848927,133718813,
      5149,5147,154557544,334769,203078177,2313251,46379,5153,335078,5161,326354532913901,13230273,5161,549445721647,1347023,5175,
      252915444687370967,335663,337016,1050838735832818007,997233,5167,336002,1328693,5173,5171,4834815128,246191177213,30369720377,7147688507,25887,336601,
      2222152292222,5179,228632354,2226016406465,5185,834695,62080008,5191,2826917,10298183,366971271,5189,835753,5221,232672367,185602151885,
      5197,32760785,337808,5197,1336145,1124647518803,1381390806,2444861977,3834613,338303,348519650739917,338393,5209,160828289,376832421087,5209,
      47696285,1281546404773553575,3965865223816,1340011,49568577,5221,881675,339173,5221,339317,379442904874,5245,840905,1140292552043,26127,47499125,
      339758,5227,1143570091592,842037,5233,5231,1344884,5233,7860452609952664847,172793,5248,5237,328612382425,6329416781853,340670,2304242300285,
      5245,15586851431,2355008,5251,2310842608769,5883019,68239,7973722446810786779,463226254022,5311,5266,2320104197897,5257,173453,9222402415,47285201,
      29792237,341903,5266,5261,24088753,28136099,1858552,778679486301,5269,176334613752255299,342488,5281,1354649,221007515,26367,5273,
      849277,12554465132628937,1175354575364,21578158241,5281,5279,2920395,5281,1019621,457517520549196511,2747700323458016677,2362758105901,1866313,5305,218187119,343853,
      5293,65372089,56479808676,1360625,852497,2377907,1986104855,5297,527870485,7976507,1796917130,344649,5305,5303,30619467967,5311,
      38564827997,36694207,17997600255,5309,31446433,5359,94194260,168692933,5317,345545,6470792,5331,52429385,1218283,26607,54502619,
      5456077,5323,310154636,3413969,5329,9212119,201652967735,21393,5464277,346583,23897204,5333,809693211417,5341,412224672512375921,347563,
      5341,859759,1218642558752,27095997003,189617729,347363,48107,347495,860869,5347,6509740,14043753,5353,5351,883247,5407,
      2918477,31511110129,2940050884840349821,2405753,820670577329,5383,88354646,3589542645,5365,32713065641911,352898546167,5371,353293385561,112474292219,26847,130378965697,
      3958429,5413,349262,370809,5377,2951429,135591812,276476875989,866021,749245703,5386,5381,277248793481,3014898420101031615,1405487,350093,
      5389,5387,1384976,5407,2506382690321,287118611,39827979127,5393,6047797,5401,2595976,1732761,5401,5399,42005807615,5413,
      2771776,1388831,870212,2527363649717,12290113,5407,4430255113136,844325981093,5413,871339,1391144,5413,74169257,352043,27087,5417,
      498206605,5419,352370,24295985,5425,23784251,3477428,283946492153,1394741,30070278663,5452,353011,874393,5431,1282711833568,1423452605,
      5437,337270066396457,367299019711,5437,21065249,12539203,5446,5441,5056549,5443,30673046,67996757323,5449,1293366188629,681980495,5449,
      877613,8728655,5482,2595288959701,1052817,5461,878588,354773,5461,323380450003660193,1403480,2452481,124197857849,33213432155,27327,2978975,
      880190,355427,17329297631,355553,5473,5471,65024715,5786031,16616148677,103918055,27596768215956,5477,15609673,5479,3513326,2483349,
      5485,5483,1319898821168,5491,2990417,42647121779,1959580,883901,356920,58886899077,2036196050,4049081,5497,181373,42596255,5521,
      1413245,5513,27510,5501]
    _ _ _ check_prime pow_mod_eval order_checked (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
lemma from_5502 : ∀ q : ℕ, 5502 ≤ q → q < 6002 → 2 ≤ q → HasSolution (q+1) → IsPrimePow q := by
  exact interval_checked
    [885985,5503,82338287,2824581,5509,5507,358102,892019988557,1063625,358283,27567,9357295,2683352639438,5521,1343136517972,70214745617,
      5521,5519,358868,5521,2695047623006,2480279,1143646376977033477,5539,900302497753,5527,912287,2705308566173,5533,5531,359648,5545,
      891137,19514403,49835,714515,2718539433062,5569,3551786,360233,5545,715199,77569007,5551,23791085,52534683311,360704,546953659981,
      320631313,234373621999711191,1319538899388591281,1309860917,5557,361145,894680,5557,1962329,1428923,27807,2752547483389,15848989,5563,8375338,45067905,
      5569,361939,11054468,5569,10728522525311693759,1789693172568797695,3582598284345836293,5573,1432777,102068903,3061775,41059661,5581,51609427,184178,5581,
      54495665,362963,459828339088297,34157111420465,899509,1210358723729285937,32555936,43339273,5593,5591,3786463,900641,10961632752919996967,363743,10871261588,1438715,
      5201473,5611,14388971,2812365343205,5605,5525043577461313705,364328,5611,902729,11131887,28047,19034801,2825942719022,364811,364868,1442801,
      5617,25165301,387576,5659,66914833640,4321783,5626,2842596545149,3064537,5623,152668127,256393703,5629,268780638466987349,14776128,6311243,
      6672737,1447427,95763,33899821,3071077,5641,92432374919,366473,5641,5639,717878900492,5641,2874571653202,1908358888179615607,5662,186323,
      14461969,5647,480180212759,2885283064853,5653,5651,9774194,5653,1453337,119822363,28287,5657,911101,5659,367970,8521327,
      5665,1453392736807,957387,5671,90133637,368423,433556327537957605,5669,138932065321,5725,18363503,1458221,5677,197621519,143156912,914165,
      474679217,2369191,5686,5695,1096821,5683,113047458674,915449,5689,551783,1484831,5689,916253,5972716841216906119,47371455,5693,
      984925926657,5701,246490874234,227649806541,5701,74064213815441,370568,5701,165712073,38061474379,28527,17351951,31599661,5721,1468640,371153,
      5713,5711,3662036,5743,5225535338852,2033237266911754735,7146,5717,997431305369,2568299,5337695,371933,5725,372119,1494228,8259065646865,
      1471841,1503222049379,51563,372467,1472869,5743,6978494,14134323,5737,372845,946607,5737,1007932954366,786156143,5746,5741,
      924625,5743,1787437606118995337,1476725,5749,5339899,1519817051768,5749,78219353,31065062235,28767,3047572502405,609832217918,5761,15297788,2953857,
      5761,1528558208653,98667777092,9189888713,927845,374663,5776,374795,1022758724553,1418284061961078273,951887,20501451,5773,744617,375248,5797,
      3081063960977,929939,751790059107241,220418964935,343052194722,5779,1545338817434,745881,5785,5783,4286687,5791,221450625533,163258648991,377732,981433957,
      39325621249,5791,1554982694027,376613,5797,12617911,4643404,5809,3160457,1861803,29007,5801,1491373,487701190845062715,1564666518296,400617,
      5809,5807,749364,4839767,32175509,3725495,28095682,5813,936217,5821,1574390531135,450057772349,5821,378311,40452137248,5821,
      3173537,175277618883,5115940238,20811782855,84287557,5827,378916,156529673,5833,2082031,58732109524,379229,13523387029703733047,379343,4515526681711235101,6731227,
      1061548143249,5839,379670,24725032349,5845,5843,1502168,5851,941369,380123,29247,5849,9367453,5851,1603804041508,2628449,
      5857,8813285,3238923,5857,6005477,1529463,5866,5861,388183369,5875,447568946204300657,140392438637,5869,5867,461997919855,5869,
      462470417873,1619474493683,2245488695,6396793,8841877,29385,1623615193858,76962493817,5881,5879,12826463,5881,1511933,200909183,19215996,194243,
      407103713,182957831,543822938063,382853,5893,2028141214664119879,1076020552,5965,3277160478857,105768397067,29487,5897,949741,5917,33051560,1516817,
      5905,5903,1517626,5911,14378641090371020399,49983009311,257921948,3220969,67426641049,5935,412909156416102113,1102983928581,5917,106848455977,1520672,384731,
      952961,384803,53291,6638593,19717669,5923,7406,1902249,5929,5927,78387311,43650737,3232397,336374063,4899300697409962813,385727,
      12920497,5941,836927591896,15777269,5941,5939,409932,559362582851,3357871456697,49460027,29727,386495,3241117,386639,42633300287,8424379768703,
      5953,1686575296331,386948,5953,1530437,11441479,1666401846322247701,959245,1531465,6019,6896879,387533,5965,960271,769488,5971,
      161843567537,1557651,162006330167,3403848328577,961333,5062468160643927891,11079198299732,388313,5977,487731485021,986207,2684165,4406525,7644705009096303463,5986,5981,
      97889352769,197503,857392767947,963751,5989,5987,2689064,6043,846031049,772971,29967,15469234222713570787,337068877,6001,391304,44151281,
      6001,2003282286666007,1926324,6019]
    _ _ _ check_prime pow_mod_eval order_checked (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
lemma from_6002 : ∀ q : ℕ, 6002 ≤ q → q < 6502 → 2 ≤ q → HasSolution (q+1) → IsPrimePow q := by
  exact interval_checked
    [966485,494619708791,3272744,15624713074670982287,1155844071353,6007,13016241747944,11352893,6013,6011,27529347968,390917,3481405783937,391043,78223,166029211853,
      3488356237382,2702993,3281450,19301262753,6025,1321690221071014411,391628,869292923,1163213,7336079,6040,6029,1549969,380139670255685013,108696574,3514502823317,
      6037,199193,392408,6037,503320799225,2711971,30207,972769,3530253311198,6043,7169116355711117,392993,6049,6047,1022283,6073,
      223457390,8116169999150847199,6070,6053,974857,6061,1193231,451690541,6061,393973,21340784,6073,5972012561,1783593556403,9734327,3284195194668098579,
      255177249493,6067,6106,3890873,6073,6085,1585055,6073,978077,4526623,110072708,3591952523129,3313057,6079,395270,2730821,
      6085,2379288139,199788807,6091,5654825,395723,30447,6089,103286993486,6091,172314725519,23176706897,6097,362395989461,151072545296,1662955097,
      19961239216568,396503,93150659799,6101,1212153454105,6121,20347967,1341176797,6109,1822703043067,397088,6151,1570529,202920557543,55019,6113,
      3657954652838,6121,3751253537318621,3663341332073,6121,126714629,397870,6121,9802925,985967,5745097549848426877,3677732154305,986449,6139,920784314711,422973,
      6133,6131,2753720,6133,6288377,7467515,30687,411042912013,23425055005,988547,6884066,399233,6145,6143,1702167,6151,
      4530341,15235439407,6178,10436561,531848927593,6151,1015247,1752665357,6157,400145,622308191136,6205,991601,16958483,6166,10062607,
      53496621109,6163,535488946967,203483,6169,3753899830903,3386783,401081,17892334492531574759,401183,2180612,6173,5736577,23722029,856166246810655881,3772188353573,
      6181,225254857,921321320,4451441837,1589033,426699,30927,402095,1590061,6211,2184724,1590833,6193,996953,180937865012,6205,
      90800117,9919799,14276629079452,6197,1196409,6199,953619352574,1593927,6205,6203,403328,6211,546508579361,1913705500739,2787938,35179657,
      999973,6211,11510005518320,403913,6217,51723341,640680283407,6217,45806871629,3102352698886764343,6226,6221,1285074398225,404687,609306218327,404693,
      6229,6241,37023986264,6229,1003193,1935987657563,31167,36313073,276969081277,6241,7796,117671642085,6241,405617,158028363,25047,
      3402437,1604711,2110137084112464757,32785259,557143049161,6247,2721733188984386609,300432406253,6253,1954687706227,16013936,4436443771,9013457,406645,6274,6257,
      1608565,6271,406970,19643897,6265,6263,7449087,6271,62977096,407423,9804122012,6269,9237185,6271,987225952367,2299402195,
      6277,408191,408008,6277,68924585,1613963,31407,4629845,1011565,408521,1415696,3973507130897,6289,6287,408788,12083109,
      408920,49964775,409058,457806685,42107257,6301,1643519,409373,6301,6299,5692480927,6301,81751429025,2003870540963,56747,19937106115459450787,
      4013466015590,26449451,1015768,95058692393,6313,6311,4677935,6373,1016717,1623215,1625048,6317,18600715825,6391,4068530615,4506125621,
      6325,6323,2023964383928,6337,4051770313529,1018827,31647,6329,5881501,6783847995944187057,580472450879,168237377,6337,2033861,225731905611,6337,
      1629125,412103,6346,6837589858184412491,55925577673,6343,21147887,102176949,6349,1022039,2047092737168,14681206357,4098056224721,412883,151923132567,6353,
      1368601418198,6361,34588444,1634009,6361,6359,1049567,6361,54779069,3478509988962542887,994641136666753597,413795,1025089,6367,93931699787,12644453,
      6373,10501288156684780979,439740,6373,3474377,7759595,31887,4150547694577,4152500383022,6379,2865080,74256261939,6385,13527389402029,235791668,6391,
      1028309,697449719719375,7301107734136,6389,3483097,5938175,1054847,415613,6397,415745,2093876691008,6397,57750977,12407020803,580577103,177623527,
      6563077,84231831,17634566,107831948169,6409,617218552900493539,53991704015,6423,1647629,2878991,1032500,22161469654655,1648657,6421,3107826481702212713,1409711139241,
      6421,100707105307,2117533618712,6421,1730619545,417563,32127,417947,202235613258,6427,25724036,1652513,6433,1035611,1035716,8305528361,
      4412328963773695967,418345,5115826670,6479,1036681,6487,152670076175,4276758256685,6445,516659001781091525,419104,6451,4286724805169,2144359885619,1657406,6449,
      4294709183222,6451,834050,2923665,6457,1076175747389,1272031,6469,307907460509,11246779627073087623,6466,6623557,479857798721,6487,420326,420293,
      6469,1662305,18637192,6469,1041833,6331589963,32367,6473,15960877,445140819,1666208,421073,6481,213851,21331751351,6481,
      4358941419802,83864373719,10907443661832,3534875,1667161,4574053,29938513439,291538282977,6493,6491,150020768,208626770057,3539777,2192608709987,58475,7721002228399609447,
      711049094,17028134567,448574,1671017]
    _ _ _ check_prime pow_mod_eval order_checked (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
lemma from_6502 : ∀ q : ℕ, 6502 ≤ q → q < 7002 → 2 ≤ q → HasSolution (q+1) → IsPrimePow q := by
  exact interval_checked
    [6505,1047151,2920748,6511,7710797,449055,5840200,423173,1471888959281,6529,79829852,840309,6517,252533436705431537,6698,395284117,
      91794041,423803,32607,6521,1050205,6535,4444214601152,981308097,6529,61004221,1756303,6529,1539650597,17355527,6556,424757,
      4816297,6541,6726575,4470831276173,6541,11960683011596544193,425168,497671194989,1053425,235955077523,1495069042007,10480151,7758197,6547,8186,425753,
      6553,6551,375139466495,6553,321842535704,21824927,6568,173557549,434264833,218822878622292327,4887947,183739,6565,6563,12503758088,6571,
      1687721,2266330546859,32847,6569,427120,6571,81498430477967981,239215349681,6577,1690295,1025242003557477025,6577,16848821,117439011793396303,6586,6581,
      651969583129,6613,12561863594552,1692605,6589,1060675,34612020,6601,4580448464321,428483,1528206403147,1528901938261,1061797,6601,428822,10564131,
      6601,6599,1089167,6133265,25096026675721366583,429263,1697498,429395,5292209,6607,2292877240179665,30888533,6613,11643743,429848,6631,
      926133875417,4267323,33087,6631,28388893,6619,218498,2861982049,6625,6661,17019627,33135,1066949,776337540627,8156328231,11180202157,
      80639593,431099,1167143986703,1068085,6637,2979569,2338513930928,6637,1706225,2981363,6646,275251151,1707253,1725663889062111027,2346980834956,431993,
      6649,671474385929,18969599,3624311,21105917602,433119,8316,6653,673597810657,6661,24397907,1711109,6661,6659,9723148296,6661,
      6189929,687518219,33327,219983,169311938509,6727,86225168,175819952713,6673,433687,365657585015,6673,35250677,433943,1659321303,65183969,
      1075321,6679,1743743,4772812551965,6685,327041477,150606368,6691,3644417,683668554275,60203,6689,408746501,6691,2398211779220,11081843369,
      6697,1720885,6248303,89021677967,1078541,1721903,229220952882,6701,1605985182705,6703,1352646917775857,434984695,6709,3655879,436088,6709,
      15254105,13323323,33567,125884619975995,1725757,6721,3454349407022021,436673,6721,6719,110383344932,6733,23148425189,9726767166619,243828327,27522330158563005887,
      94722889,9187758343816077183,4986191,437453,6733,8541337330205,3023128,6733,4887291873617,10675435091,97832955413944,6737,5397941,6763,490036408538,17266269,
      6745,1085795,3703007,6751,2266135133,30237791,3110684575285217245,9338970251288297267,1086913,10809995,1789547,18593765,6757,55784297,1736552,6787,
      2000454473,100855313003,33807,6761,5200750,6763,439744,85095985,6769,1239871834291,820995906551,1089977,40741109,440183,508904594,6787,
      1658297569977,190385543,1118207,114338085,6781,6779,440768,6781,1092065,3046019,88207,441095,141827941,6799,2502899443622,128410313993,
      6793,6791,51169692239,6793,1746317,224273,12496048304,2399701,1675984183889,6813,819225642647,442133,6805,6803,2238848,6811,
      8898770681,2523973526939,34047,265915361381,1010924588894,3258616264347210891,2529538931434,114164270369,6817,443045,211166289227,6835,3716357,165432743,6826,1098361,
      121619977,6823,34329552006752,3064877,6829,6827,1755056,6829,1318385,81799539,44769604184,6833,1100437,6841,644983778,5114977615673,
      6841,2414527,82564031,6841,5126206707206,444863,6874,3073859,17973377,6889,110376606027041417,423071350853,6853,1760977,15796168,2419469,
      1103657,445643,34287,6857,12970211245,54899,226418,15377745,6865,6863,446228,6871,1764821,1105755,6886,6869,
      1765849,6871,18178746752180,4406237,6877,15365725276249308137,11988213532,95633919861,15182014913,887523,61931,102851497,5216631653798,6883,522117869726,447595,
      6889,227375,1307571446636,27643,447920,299505647,1773224,798354442479774319,80761137,6901,11809193906336,448373,6901,6899,91873016,116887640825,
      6412889,59436549,34527,6281555314842444491,1112029,6907,449096,1055652979073,6913,6911,50208870173480,449441,6322595590110870527,451941859174902463,449612,6917,
      24418652425,6931,5571407,1768604454029,6925,16846099,227146928,450467,19735025,450323,22455094391,1781051,7104277,6961,452378,190830617,
      6937,416166941,166300703,11639639777,1117181,478863,6946,8220889961,1784353,6997,2679440845067,1785125,6949,6947,7142,6949,
      17801513,5300656683,34767,452027,5382064773998,6961,897784716754,13079934451,6961,6959,452468,6961,584385322482214343,900497576255,8706,4465211,
      3797017,6967,1353658148831,453053,6973,6971,4469696,5139857,73439777,893701729091,12320216843,6977,5366854,11042347833968155107,2309880610,453833,
      6985,6983,1152527,6991,5456699441554,909840290397,12533024,58735122612929,1125553,6991,15223780,1824372289821,6997,454745,71432376,6997,
      41441081,1799003,35007,7001]
    _ _ _ check_prime pow_mod_eval order_checked (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
lemma from_7002 : ∀ q : ℕ, 7002 ≤ q → q < 7502 → 2 ≤ q → HasSolution (q+1) → IsPrimePow q := by
  exact interval_checked
    [1351581,7051,455342,2248929,7009,69696529255,171419115,87472245133,1128773,455799,205124990,7013,1840855879337,7021,1157807,3151085,
      7021,7019,91476612,5646144437,1804913,456563,1848739948727,9710033132249,5550958981430,7027,6529948,1131841,7033,3157447,10612799,2478958899897331,
      34453001578552589447,57871103,459164,457501,401849473,7039,3921839,1809797,7045,7043,457928,7051,15341321,933479358667,35247,1135057,
      3617166,7063,5649494,458513,7057,232853,123758612,7057,1362389,3506958723592627183,7066,9101964653,1137145,3907671277074519855,7269887,459295,
      7069,5887681,12785057024,7069,61553057,22184867,63659,3176237,213049477,460223,26956322,1819049,7081,7079,1419980468012,460403,
      926576813,5944960968407332567,7096,31072115,490087313,233795118363961315,24221587518092,914613,7093,17935818619120298323,14983600759,7135,1142297,461243,35487,5381540393,
      1824445,4008269706416588931,5687972,4580793,7105,7103,3190148,7111,5742722093198,462023,4033740157758530965,7109,1917474671881,44841173,1439319796463,1828301,
      7117,4860292049,462608,7129,5771861955281,958976288723,7126,7121,5781597102998,7141,3199138,18705753,7129,7127,828031218432,7129,
      3886397,4571615,293544351,1148581,195677377,7141,1891307,7151,7141,86911514351,36569064,136905035,5264393,2916443020523,35727,8010671,
      1150669,12587635,1839080,464753,7153,7151,243956448518,7177,400229237,1867719,6346951058,12524082660539442971,838529209945,7159,9412763670283238729,64407869,
      7165,7177,980746124484,7171,1153889,1842179,120905192,146389957,1842949,7243,1154864,81947977865,7177,6896143,39997423,7177,
      8507117,466703,7186,5926464600505,1976313387985,7195,10384316897552,15643925,7189,7187,1847576,34773378077,126569431001,467497,35967,7193,
      16584477,7201,2981838477662,3231905,7201,2985569056823,853374963044,44267301877,44953925,996849213627,1853486,468395,7387177,7207,1881551,496486865493,
      7213,7211,468848,7213,2546897,5549107,7228,469177,1162261,7219,3011770272314,469433,7225,9834188515631510887,1192127,844697727,
      469268015595467519,317951053631,7242,7229,1395585,1164359,48094520500504313,470213,7237,470345,5044398876,7237,6068700412361,5335883,36207,3946903,
      17367678253,7243,472736,3253459,7249,7247,3254804,7261,1167413,26694615,5368155639,7253,872718467257,7261,41270078920424,4316252765,
      7261,3259757,4654304,7315,3958337,501219,65387,2332391,1862452165,13516487082102221769,292593423527,1868393,7273,1538019397235,6785711,472817,
      40745121285660395927,472943,7294,473089,3967057,7309,17248696,707163,7285,7283,473528,7291,6190228390649,5371259,36447,1173727,
      71167453,7315,68154908,403803137,7297,1553298328709,1262383,7297,102076517,3109223303,521941262,6228535908109,1175785,1877195,5646767,474893,
      7309,7307,2580084,7309,5388209,3127080813203,33104173943,3284057,894551708438,7321,975231657061468661,504945,7321,7333,203618975,7321,
      1179005,8913311,16513018527,587728643,1883041,7345,1238603,5402213,7333,7331,2353896,7333,1262673430697,242093,36687,397785653,
      451692794509,7381,477170,1886897,7345,3168318406327,29348041922,7351,1417973,477623,7360,7349,11768953,7351,4036799,178150669,
      7357,636774913217,3185174194688,193119370373,6375545602241,478403,7366,478547,10610085,73293929,2599852,6393757306697,7369,2129405,478988,7369,
      24538061,7084499,243328,479383,1187377,36885,1069656538583,110264213,7381,6430285290647,479770,4023251,61433945,1897691,36927,4734431,
      696158269,7471,3226919833172,12171632993,7393,140537244596704051,146916305732,7393,6869957,23201255,25658957703,44308214117189067559,1901545,273274607,1221167,481133,
      7405,3324407,36025328,7411,1192529,719399,103275806935,15608905681,4038997,7411,35115398,122901881,7417,482045,76699199,7417,
      11165597,864826709998206343,7426,1907495,8796257,54004427892237,6446102994243566777,87350233485,7429,22606981570533682819,958344,7447,6564524957321,483083,37167,7433,
      3534784877,7441,24738206255,1197521,7441,483643,1912340,732635496665,11201717,942719601431,31933466,483995,139176985,7459,1653086407871,9066653,
      7453,7451,484468,7483,30266114657,1916195,67115,7457,1200901,7459,3322177742362,78102588542527,7465,4067897,485228,7471,
      7653677,1110512398399,207707288,1202677,102330289,485711,16691173291988,485813,7477,12686785,3357176,7477,1204121,223174753563,37407,7481,
      155890652606,15648098938888297515,9356,486593,7489,7487,364620665035,7489,93974597,43124918471,40060584566,1926017,528135177,7501,138866426120165249,487387,
      7501,7499,1927760,7515]
    _ _ _ check_prime pow_mod_eval order_checked (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
lemma from_7502 : ∀ q : ℕ, 7502 ≤ q → q < 8002 → 2 ≤ q → HasSolution (q+1) → IsPrimePow q := by
  exact interval_checked
    [6757202287697,3379952167763,1208312,451020535525,22588565,7507,7698602,6776133381593,7513,110103391,1960895,7525,47924695552679600807,488545,3377012,7517,
      1451169,5342705352665944553,488870,1933157,7525,7523,1136136306744,2273178816557,6822256029929,489323,37647,7529,1212493,7549,22666804,2478689,
      7537,6846759022565,489908,7537,25579829,1142944332667,7546,7541,91006297,490379,1509972593891297,982007229437,7549,7547,490688,7549,
      1940609,382271856003,98191,1216201,1941637,7561,493094,491273,7561,7559,9231984,7561,1217645,168715023,491756,12113171,
      4124017,5093271,69521276,969936533,7573,121543717323979,3474053294744,7573,4128377,3886491,37887,7577,1785734617040264607,7591,1161691585048,25240481,
      7585,7583,4194507,7591,100277381,25047991,1221836,7589,999681266953,7591,1981775,38888877,7597,250673,1164926175536,7669,
      50829713,494003,4142564,1223933,16551733,7603,5844056546,2346445896377,7609,7607,1255487,11696577,25337021,494783,7624,144113413973,
      1226017,7621,28279706052572,4883141,7621,1179713533399,495368,7621,7009264649,392781656523,38127,526199,1960141,7657,986048,223169873,
      7633,3426781,82394395604,7651,1229237,1718103,7660,89219485,7096633,7639,1260767,527301,7645,7643,40128608,7651,
      340656606017,4902371,68843,7649,21797701,27677291,3585323490014,497513,7657,497645,12297547823,37256183,5644685,243902083,7666,7195976327069,
      4738806865,17622718137600119007,1137541471607,93226229,7669,7859711,2001612,7669,7221365017721,20139003,38367,7673,498878,13517743,499024,2413717511681,
      7681,1236487,6275379,7681,117020825573,499463,7702,4188875,1237609,7687,346300757416,14280333,7693,7691,3946512,18216297303939,
      7289359991057,500245,29317886,5673469,5674165,7699,3653212462880,7309271946905,7705,7703,1045402079708,7711,1980701,27201689552309908135,7750,7723,
      30111457,7723,1303499,592216500389,7717,89389865,501608,7717,1242761,19770923,38607,387702971377,4209037,7723,2728856,502193,
      7729,7727,1846603536596,7789,502520,14220949559,44034804866,255233,7928377,7741,13858645622278078025,502973,7741,2644863667821117611,390571976960,7741,
      7936577,1990211,18580961948112,55757763668243792387,1495173,886187659803692697,3721953069778,205134753,7753,503903,621286507695,7753,56082456007529564087,3482447,6239424080044176301,7757,
      39237265,7759,504470,7481435376725,7765,7487220682639,288081010808,7771,59022497081,1071256674395,38847,18875657906700583607,1251133,6076095215,76665915194,125138081,
      7777,1833739610322386597,1563179,1252265,1999205,505703,7786,505861,2000233,506003,4273967,839005415277,7789,3778435558009,506288,7789,
      1254353,3784260733043,5980324823,7793,7241557,7801,9746,2004089,7801,3717550211,43225343,7831,4252637,29244186735,5754236,1026403141,
      11693020129,1381555633920555429,30587855,507653,7813,1369170253,181663633548,1272135210899,1100359817,288637067,39087,7817,29031950,508307,83848946,258137,
      7825,7823,25298228,1278005341835,17039381,140285591,508904,7829,4049574553,7873,1543103,2013341,7837,509345,37374656,7855,
      50177441,2014893,70571,7841,1262725,7855,9547402,7726975309097,7849,30685813435,1295087,7897,59640911116584572759,510383,298296218,7853,
      2018737,7861,4632434805179081,2587494852093,7861,29991781113408249449,3885689540792,1265789,1517561,511163,39327,511295,895461277,7867,1266916,7798103213633,
      7873,1300674823889,511748,7873,1267877,5080025,7888,7877,8091551785,7879,17188463,602601986381,7885,7883,544068,7891,
      1121249494961,3541715,7906,7857708857377,7860697052822,7905,767594,1702585817,7897,3937824653789,2061119,7951,234829373,3547103,9634171263,7901,
      9365057,84920848261191,43833227,513893,7909,7907,3957307260008,7921,255503536841,2065035,39567,1274195,9769017517,7921,1023272,587333489,
      7921,7919,261398,31777,62426454113017582223,9643511,20835095775511209877,62544736775108463887,1276249,7927,4353023,2659276405373,7933,39350659,3993443776064,7933,
      2039297,515843,888774949839,7937,2668341381906,7957,516170,3565961,7945,21584300821,4361807,7951,1279469,1147468409615,426330704,7949,
      536091794001,7951,1280440,2044181,7957,645144089,7970,1181808211663602883,184656761,21149723,39807,517549,699223069,7963,208789856436189197,2079129,
      7969,4013727242714171647,2111787,231584303,518120,32190485688699025759,520238,8111369700781,5367177,7987,16145784044870320265,518573,7981,20436859,141495152,8005,
      387564822929,678493614247,387856147607,263543,1164443778998,156967783081311,36579146423,519353,7993,519541,8992127,7993,6403997,119244351,87953976517640,7942025,
      1287841,1481992019,2048511815978,482176521]
    _ _ _ check_prime pow_mod_eval order_checked (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
lemma from_8002 : ∀ q : ℕ, 8002 ≤ q → q < 8502 → 2 ≤ q → HasSolution (q+1) → IsPrimePow q := by
  exact interval_checked
    [8005,3593849,5131208,8011,2057801,141461323,40047,8009,2058829,8011,11292320,135156113,8017,12064085,1030413088724,8017,
      4370357,230021623,8026,8992675,999481273,8095,1324127,2062685,8029,33337164483742522235,13625436,20760320357,1292993,522083,72299,4780276041755519243,
      1550757,8041,4152578257166,1294137,8041,8039,522668,8053,67299581898990618263,53377160559,73069720136,522995,17117071441,8061,1317222882551,8345524910453,
      8053,4175873365703,523448,8053,1834485977,4390525,40287,8370431746177,63190621,8059,837978232130,524033,8065,1298315,58279472367,8071,
      143277989,2073479,32027878,8069,400524093321,7613523288801387711,2104316228783,557109,8077,524957,2075792,8119,8436047858321,4219590354323,8086,8081,
      1301365,8143,89945051012,3630617,8089,8087,705617617663,8089,1561565,20723641,14510756,8093,5535433857,8101,23133131,219755429,
      8101,7524907,31492580796,8101,1304585,526763,40527,224234275823,8524068190190,135352495287,10136,37263965873,8113,8111,5979284,9874745,
      70366443506767981007,527543,22998782882,8117,951330647865,8143,2119583,6245821,8125,8123,528128,858666299,7549985,3681987,528512,528461,
      8599999730822,8179,1434391062512,5213897,8137,540238541,8372975,2874076765145,308050089101,2091983,8146,1310869,2879377836945,8161,1419244787927,529495,
      8149,8147,4328621553368,8179,4442297,9920987,40767,8673189324025,1312957,8161,14105492,530273,8161,8201,1379211,8161,
      2097893,1417114704359,8178,2624364605,4451017,8167,4360572245423,18831853,8173,8171,485062981296,8185,8740376206577,57043955,531512,2101759,
      2887189,8179,531770,230200414545,8185,1841567,8583421247,8191,1318109,532223,8212,56700229969,12327457,8191,393266,4203525,
      8197,4403954458889,2106632,979372963277,8817585041801,32310369803,41007,533189,8830497221198,4471193,2465971727,221110673,8209,209345069,566424,8209,
      74628462106441710959,2636055,10266,5169439873,12363577,8221,6584158847,269061272869,8221,8219,534368,8221,592590497,3367769123,74027,1324393,
      989803673062,534839,43194038,534953,8233,8231,1358447,8233,2116397,16381407,8266,8237,1326481,10028087,4491350,535733,
      8245,8243,2119194,8251,14220475289,4488314300219,41247,5288323,536318,1328609,3773411903,45702405,8257,536645,468213188,8281,
      1329701,7688209513622561983,8266,537041,1594761,8263,1363727,25930445,8269,38627563687395600379,4522685765648,8269,8477777,877237331,8284,8273,
      5947945877,3022787689305,2841736202,2127449,8281,504528626537,6136223,3169475954073741,7694909,538463,1333904,538595,49862881,8287,4555583281739,624510573,
      8293,8291,539048,8293,49114697,2132075,41487,8297,4522957,27099543,4575398049152,22324081,8305,539783,539828,8311,
      6122261,169561901687,10112084,7719997,1338073,8311,57149088371795537,540413,8317,4600247283329,353992586964,8317,16655045633,1415872643,108175,26603756828159749427,
      9223748892998,1340171,4615199924006,219704631305,8329,181631616887962307,87729359,8329,9339056,22138127,956430275418091957,2141851,1323385965937,8341,713105403383,2676501,
      8341,542131,2089662392,542249,1343225,42217744635,41727,2679071,142374781,8365,38482628,716446574753,8353,13980757787719,2213547,8353,
      100803077,543143,5433590037123074437,4241593123,165048457,60735413,543470,779138790701,8365,8363,3755888,8371,9370815103409,543923,14066306199784,8369,
      7776661,8383,4563298,9394355160377,8377,309917,544508,8377,1617149,82583634627,8386,17254858331,18249793,8467,1178928056996,9434801203397,
      8389,8387,8622,8389,2156489,5379275,41967,9461829623761,1351597,8401,2045920655,579465,8401,4309237,169384061972,277297,
      226006827509,1353047,8416,83354711387,102213255993,1353695,4756323378143,546653,8413,8425,2700576,8461,1354817,5751435493,75755,21558517,
      340950649861,8419,277898,5398505,8425,8423,2198927,2165819,12143309,9444762401,70137711,8429,1369643612113,8431,548162,738287808629,
      8437,4802287896569,18367352,8449,4599257,548603,42207,38639057,1103407229,8443,458825911487,37846529,8449,8447,172503236,99515657,
      2983205,583191,258063750,106221475093,28146697,8461,4642895,3797645,8461,1362071,549970,8461,2174993,4850266634003,26685925519172,550295,
      1363189,8467,1092530,1080130727833,8473,2719555,1398047,2426986898322060155,6246077,43737332686932608935,9502730,1018347331942911481,3250733565409,551261,4879551975179,551333,
      8485,4623797,4886459648168,8491,465706005257,1115263807,42447,26923073127673,6801293,29434481587223028411,1367384,552113,8497,552245,136311465644,8527,
      1368341,3816503,42510,8501]
    _ _ _ check_prime pow_mod_eval order_checked (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
lemma from_8502 : ∀ q : ℕ, 8502 ≤ q → q < 9002 → 2 ≤ q → HasSolution (q+1) → IsPrimePow q := by
  exact interval_checked
    [4546732665,8515,2219807,757358529421,8509,553067,10355456,31299924737,266568341441,65925443,3746818196,8513,705496232677,8521,41437334,9887395120073,
      8521,8398956367,4678031,8521,89927090946328970423,6207936383,10656,9915280742105,7921585,8527,8542,454213973,8533,1373671,1407948,21855581,
      21858137,554843,42687,8537,2194525,8539,142395560548,1107911895777,8545,8543,1444107,8551,8760677,100669799,1449321297218949445,8633,
      1376713,8569,22880255202701057417,1103469,8557,10412681,556208,556313,1432980107345,334479098163,8566,5682436729,10044933887798,8563,335065551506,556793,
      8569,10153093,559225596415,8581,1379933,6317567,40000392063,8573,3850177,12098926471,1483823,6633319344980388049,8581,4427370958106476403,2205320,8581,
      19783817,77838347147,42927,861905615,361772413818,7978283,28592800,780019287953,8593,13375258584806820347,3858260,8607,4684277,13762201,1384124,8597,
      1453165793785,8599,12978911,10182813634205,8605,47141249135272102699,1016087007,8611,1661153,559523,77483,8609,4692997,10524628216371991563,7850656910,2799553,
      8617,284333,17104748,31998641,2215085,560303,8626,1961079246390151,1388305,8623,256617632636,10268286620597,8629,8627,560888,8629,
      889623065,15434595224467,43167,561299,16297914877,8641,28752590,2219969,8641,6644213,596232,8641,27942821,3881159,12736246,10339878401101,
      3447822054153,8647,1427087,191554253,8653,5180710185461,2223824,8671,1393457,17182163,715319255,30484829,3462196835030,32463691890569732307,5274554,563033,
      8665,8663,173469738687,8671,21973141757,33302360655,8680,8669,1489976091073,2228717,8959211,10440664815077,8677,214340927,279894230,8677,
      143269885673,5563883,43407,8681,748085332429,10972019408866712007,8698,125642995,8689,1398775,437288322854,8689,2233589,564983,8734,8693,
      2234617,8701,4737597760985866961,22275581,8701,8699,3906752,1171344623045,10545738973697,2719556099,147987,565895,1401829,8707,84172796,2238473,
      8713,25099303,1511733111500,8713,18972557,1765511295249,28485493232,1514337252965,3534670332369,8719,2652827463734,2276445,8725,80409119,567128,7821297051,
      1405049,5318441860379,43647,1026656737,709856850974,8731,1406050,567713,8737,5599781,8186571,8737,254217658565,26977382183,8746,8741,
      4764937,17356847,5113284742450140137,568493,8749,8747,1785641617100,99408763,119022353,2249267,18774968608336,8753,383425023637,8761,767376058880,1194105244861,
      8761,569419,2689499168252,8761,103322510753069135303,1558738751,11493386706296275837,289283,2253121,8779,8988362,1973253,8773,570359,557269736,570341,
      831511707977,605547,43887,1545820696333,1413421,8779,570770,292273745,8785,8783,138927263828,8791,166750901,571223,34954833846419322805,11670034721,
      37704601,8851,76578239,3105259,8797,4793825,571808,1416497,351567221441,19157603,79211,8815,404202254066,8803,290596,46222697,
      8809,8807,2299151,8833,1418573,14108023,2725748748522716317,10954431255541,9035377,8821,4805284,573173,8821,8819,29365114,8821,
      395279225,2267771,44127,4283625294554839499,11002975556030,32183083139,5359340715792653,253782438393,8833,8831,4919983,700792459,74081477,96812597129,418811943,8837,
      225467200777,8839,3969622,1423565,8845,1423921,594958928,8851,2273681,152600119955,3094468760,8849,121232149,8905,1585784497559,2275481,
      8857,1173818525,1461407,8875,8230013,575903,8866,8861,1426945,8863,1781867,11149469561519,8869,8867,6536456,9051,
      87939296393,576683,44367,576829,4836877,44385,21029620,89215025,8881,929780413,577268,8965,1430165,1869585926331,10936664226,577595,
      3742961544953,8887,1466687,2853693,8893,3992525,8906,8893,1716737,131812035,3755611400011,3141001,240637861,8911,626779660958,578653,
      8905,2288357,4568268,8911,4854317,5710031,8926,2289929,68606439505,37470300214749493431,25427928151861673,579413,8917,579545,92175032,12565499,
      2292185,22708887715603,44607,1436453,2293213,8923,464965748,11377372096097,8929,4865839,949070490699,8929,3798834153718,64033511,34025804,8933,
      1438537,8941,7194287,2332821,8941,35482867,2870064,8941,11442504691697,581363,19187038,114571708321539074387,3819288497658,8971,20064717257336,1736165753,
      8953,8951,150741663,1441601,11488629992006,582145,94844734682596,47020595,2021732737,6603551,295718,10906757,8965,8963,618588,8971,
      1443689,141775115,44847,8969,1444334,8971,5779024912784,177875314193,8977,11569647962405,583508,9025,22133237,2307863,8986,11592864775069,
      146793727225,8997,3777129654718861697,584093,8989,10075559,5809995429728,9079,920975105,1938604783651,80939,23033651,2311717,9001,5825522096818,584873,
      9001,8999,648143764975,9001]
    _ _ _ check_prime pow_mod_eval order_checked (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
lemma from_9002 : ∀ q : ℕ, 9002 ≤ q → q < 9502 → 2 ≤ q → HasSolution (q+1) → IsPrimePow q := by
  exact interval_checked
    [11674370745202,59167196457615567895,3181016,297203,10673297,9007,1462215772580,640656057,9013,9011,50056624728,9013,8374937,4048187,45087,2317697,
      1452061,9049,586370,568755905,9025,586567,19647472,510086343,16185413,586837,39995470625183269765,9029,112224850377,9043,2357615,11795385930317,
      9037,5901610834769,2386355407,876693,1455281,587603,9046,9041,11830675346198,9043,1456252,1042723377,9049,9274283,588188,9049,
      121455411558683630759,2326367,63162854,1696271399849,4934977,9061,6747467,4067045,9061,9059,588968,8128627,340266791369,17416811387,45327,16255343,
      1749933,9067,1988836064456,589553,9073,1493107798943,5122451244736797057,19754141,2332277,2332535,81488223407037853,1171091,2215575609,590207,203750399,8824981507989516505,
      9085,590491,108738368,9091,1714887599297,30253955,118159,12016109268961,1463653,9091,2339174,2337161,9097,591245,1501007,9109,
      25923053,20796503606735283703,2367142810,11677947937,8456689,9103,17874598426928803817,12079674018197,9109,549437704603,4089952,9109,4965497,592283,45567,125741845416067090867,
      12115527919838,9121,592648,1347499189537,9121,4094891,4679076,72401321,1468805,593063,531449127,629699,4054480939753,9127,5011823,14617133,
      9133,6438083,593648,9133,12195457111217,301493,695826615218287561,9137,2798444053,9153,51558759287,2934585,9145,6115769678561,124852267967,9151,
      2350781,55043519,11436,9378757,2351809,9151,1997065180811,1473907,9157,302153,6141892054088,9157,332077865,1229585940683,45807,9161,
      124625965,9175,6158004275114,595793,9169,596009,189724993847,9223,4280004826,7210796044381743407,6391170794,9173,1477177,1477703,325380051551,951422327261,
      9181,4415647,2063437581396,9181,26162369,885197424611,82667,22879469159,5006917,9187,15515745959,10211,9193,6212591019253,14754767,9223,
      1480397,597743,11886359151,8544959,4151196973489,9199,598088,4131701,9205,9203,1247797407608,9211,11402547257,635355,46047,9209,
      3007953373,44216473637111674785,403565376767,4726785,9217,1744413701,223724243,2088486429647,12534999082190,11220743,9226,9221,2370313,9247,8606927,191910067,
      9229,9227,599888,9241,85605201617,6294051756563,31480488882096,1486681,95536078,9241,27205274,600473,9241,9239,420831600704,9241,
      22108023704756,4150569,60954596,12645461749025,1488769,45087268929340258023,186143533451,601253,9253,53847910170083,601702,1408701338105,10967177,6343268318507,46287,9257,
      8601613,9307,5047250,4237074886377,9265,602219,2381108,9271,40290256373,808475447,15200511884658502885,1195853,20182969,15225127826698164177,1530047,33544061,
      9277,9507907,2384192,9277,1493921,604231,9286,9281,62093989,9283,609816822407,1197897,9289,3182212072294813,1068559641264,4275619799057,
      12628633805,603983,9316,9293,1793937,9301,149356312,69513344981,9301,57907483509017,604568,9373,2390873,86945883,46527,604895,
      1433045110950,9349,496373762602,12909884749793,9313,9311,205416843,2393765,923620860677,90039145,9334,1500205,4315787257769,9319,1295569831727,605933,
      9325,9323,1501332,139532487795,80296145,14993761907,9340,28682369989,1502293,15724182848665001331,17996783753232533,606727,9337,606845,2436959,9337,
      12262109,1802623,9346,9341,9576577,9343,6528019099247,11374085,9349,9361,2103528,9349,1505513,363483072151,46767,60772985,
      467785333837,9361,11696,13110603526673,9361,13119012185767,39767035126,9373,13131630579826,608663,65341946,28182299,4382822606553,9385,6873598994304535985,1012392416133,
      9373,9371,2108928,14107877,2409377,609443,84395,9377,2410405,9463,6013226,624775529,9385,6916019,610028,9391,
      761783213,34621150895,6947282337246563245,9431,10060249617,9391,1104391114391,2414261,9397,310073,1896458345911,9397,61214718905,265758313403,47007,13296413711809,
      1513885,9403,6654572919596,611395,9409,2718935,2418116,37737,1816325,2294730311,9426,9413,3323497,9421,2457839,612173,
      9421,9419,103715792,9421,4922584625,6078483,612644,10566559,612758,9439,615242,4234073,9433,9431,7593567,9433,
      1519037,2425055,49886895726509690701,9437,274571306977,9439,613670,6530549861,9445,75108301994767309219,6960968,9451,121233353,614123,47247,4243061,
      2428909,50284648177288222977,614462,6060017,9457,75960053,11509172,3527162489,64313686508204,160425262583,9466,9461,4518968599865,9463,169963007,13569804531197,
      9469,9467,4251844,9487,6980129,606217475,4533310487439,9473,78841477,648229972233,27234338811968,9374358073,9481,9479,1564367,5167709,
      5168237,1241275407,33959043536,7901843,1527409,9541,2298055511,616853,9493,9491,2439704,9505,20670617,152213444637,47487,9497,
      5176957,1529507,136861910,617633]
    _ _ _ check_prime pow_mod_eval order_checked (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
lemma from_9502 : ∀ q : ℕ, 9502 ≤ q → q < 10001 → 2 ≤ q → HasSolution (q+1) → IsPrimePow q := by
  exact interval_checked
    [9505,9517,2289704094987,9511,1530629,2443559,226967044674052,618187,1966322410633,9511,1569647,50838258801,9517,618545,6895163049968,618701,
      1778006417,2446643,9526,9521,13132302710,9613,141072424706,165228473,9529,146969407,5231423,9543,2449469,657711,622028,9533,
      13739937,9541,23600803958,31141573,9541,9539,771939879162,14360717,448504824617,620363,47727,620495,5203117,9547,41789723122208,365030041553,
      9553,9551,620948,9595,3372932,2326760329049,2458538,621289,1539001,332811601319,6991244605694,13986877471325,9565,57358913701,621728,9571,
      2001261194561,3378567,86123,118218217,14026410461222,9589,2462654,622313,9577,3512101123949,780711226768,21085815456945,13803341,16134925836735222103,9586,14074829633273,
      1849521,41179927415,34957539767,661437,9589,9587,7067096,23639393,1544153,11745835643,47967,21191667238457,91767203677,9601,7070517439004,87236225,
      9601,23291509126928092829,589946703983,9601,2467973,1546255,35441075313192,32710149806307956351,2469001,54573689415092052549,82762319,2469773,9613,82031087499970231483,2368646939460,9613,
      20000748017,625043,21344448707368,521382221,9859477,9619,625370,14251839658919,9625,9623,8980127,48135,165346362251302222439,625823,9658,9629,
      5248897,9631,19121512,20973221,9637,15427241,626408,9661,1860329,161653167,48207,626761,1552525,9643,132777163897412,14358752866097,
      9649,3591921388475,133088724,9649,1027220640148,1245111,50977512,2056358234557,4799660859897,9661,7203966609215,343152303831,9661,2482633,313605035072,9661,
      1555745,2483651,3411896,51046151,14239493,1521597852683353443,12086,628553,9673,628699,2413277971599,9691,413944877,628983,9718,9677,
      2487505,9679,3628906285814,6206165,9685,1559147,2422270886434,9691,14542632783449,21090779,48447,9689,629918,9703,71350175,11836377,
      9697,1822900445669,7456996,9697,109569605,630503,1561958,1562111,4871604625705,131574011892591,5328047,14628375081197,9709,631037,4359344,5683078517,
      10264529,9725,176902871,698312892221,1564117,9721,14678170191248,1564601,9721,9719,1603967,9721,173756918024887906823,5113129852710916039,9736,5808221699,
      44520481,9799,2306794547,1154221273,9733,3284728498806529,632648,9733,14651177,2502155,48687,499841809,71737951213,9739,321458,633233,
      9745,9743,3128148,9751,1569269,3259306721802301743,88235793434,9749,4944263749721,128892383,10035839,634013,9757,634145,75051166252,9769,
      2508065,4382243,87851,3446029,31563781,19716844186601554761,2512046,130014763,9769,9767,2485847884500,9769,240713363021,844935983,1573460,2511947,
      2134655125777,9793,9790,2512949,9781,1574587,1497011950520,9781,33066549785,3301209659,48927,322943,57948829,9787,457354316,1364680270913,
      9793,9791,636562,5009964475913,5338277,636743,636836,9895,1577641,9841,537933461776,67800406260343,9805,9803,637328,9811,
      15701009,1265235,559224165399,637667,1893525,9811,15632982359,19975975001,9817,5349725,17641151,9817,1580861,715221151,9826,489005173669,
      27985729,9835,1660427,638693,9829,287459203,361704732924,9829,2526569,2526827,49167,9833,2527597,9841,57302984,27899633393,
      9841,9839,6308084,47881343,15256619142202,30880631,9868,1388233707905,29892350809,80219384269371,3821134071071,2531453,9853,9851,4424000,9913,
      633568097,84258947,128143,9857,7266085,9859,640970,15345142620425,9865,1588111,1279929028847,9871,187011201459915206519,641423,2538800,37609605461,
      1589233,9871,115763106935,3915485333,9877,7705294437353,8859672,5139984277853,10125977,642203,49407,9923,5147793838218,9883,25315492,15457450340897,
      9889,9887,642788,9901,6656645,815031803303,9023250321729495061,9907,54788617,9901,1633007,15513809107373,9901,31693269207637689319,316896009967,9901,
      1594385,12053171,3220363127,5398775,2546101,9907,7782795600482,683793,9913,21578441,371058072895,9937,58477070888972,327233,27305818127944,49203245,
      5204255223169,3501767,23820326,644933,9925,9923,1564111408328,39114614587417,5410217,3505687,49647,9929,645518,9931,3508822330,7639249,
      9937,645845,1639608,645989,1261070261,6371543,9946,9941,5418937,1661738577752337189,2595647,3192671,9949,7875055864915,2556896,9949,
      3152872939361,646883,89579,58875132871,1602757,9961,647224,15797658637673,9961,31244543,2635323288974,1603889,196287877492390567703,727375,10012,647795,
      5280177253553,9967,2641130445431,6390773,9973,98588048080438431769,2327149962,9973,1605977,1588348083707,49887,4105198661,527539837,9997,329378,13107475,
      9985,169019203,649028,9991,2566661,4484615,10000,15950450872717,9281641,10089,75832930384568,649613,9997,35195921,7992002329808,159888037615689,
      55364465,177759690011,1583888375]
    _ _ _ check_prime pow_mod_eval order_checked (by decide +kernel)

lemma first_orders {q : ℕ} (hq : 2 ≤ q) (hb : q ≤ 10000) (hs : HasSolution (q+1)) :
    IsPrimePow q := by
  have hl := hq
  rcases lt_or_ge q 502 with h|hl
  · exact from_2 q hl h hq hs
  rcases lt_or_ge q 1002 with h|hl
  · exact from_502 q hl h hq hs
  rcases lt_or_ge q 1502 with h|hl
  · exact from_1002 q hl h hq hs
  rcases lt_or_ge q 2002 with h|hl
  · exact from_1502 q hl h hq hs
  rcases lt_or_ge q 2502 with h|hl
  · exact from_2002 q hl h hq hs
  rcases lt_or_ge q 3002 with h|hl
  · exact from_2502 q hl h hq hs
  rcases lt_or_ge q 3502 with h|hl
  · exact from_3002 q hl h hq hs
  rcases lt_or_ge q 4002 with h|hl
  · exact from_3502 q hl h hq hs
  rcases lt_or_ge q 4502 with h|hl
  · exact from_4002 q hl h hq hs
  rcases lt_or_ge q 5002 with h|hl
  · exact from_4502 q hl h hq hs
  rcases lt_or_ge q 5502 with h|hl
  · exact from_5002 q hl h hq hs
  rcases lt_or_ge q 6002 with h|hl
  · exact from_5502 q hl h hq hs
  rcases lt_or_ge q 6502 with h|hl
  · exact from_6002 q hl h hq hs
  rcases lt_or_ge q 7002 with h|hl
  · exact from_6502 q hl h hq hs
  rcases lt_or_ge q 7502 with h|hl
  · exact from_7002 q hl h hq hs
  rcases lt_or_ge q 8002 with h|hl
  · exact from_7502 q hl h hq hs
  rcases lt_or_ge q 8502 with h|hl
  · exact from_8002 q hl h hq hs
  rcases lt_or_ge q 9002 with h|hl
  · exact from_8502 q hl h hq hs
  rcases lt_or_ge q 9502 with h|hl
  · exact from_9002 q hl h hq hs
  exact from_9502 q hl (Nat.lt_succ_of_le hb) hq hs

/-- The zero-sum translate is canonical because (q+1)(−q)=1 in this
group. On that translate every prime divisor acts without a shift. -/
lemma centered {q : ℕ} (hq : 2 ≤ q) (h : HasSolution (q+1)) :
    let v := (q+1)*q+1
    ∃ S : Finset (ZMod v), S.card = q+1 ∧ (∑ x ∈ S, x) = 0 ∧
      (∀ t : ZMod v, t ≠ 0 → (S.offDiag.filter (fun z => z.1-z.2 = t)).card = 1) ∧
      ∀ p : ℕ, p.Prime → p ∣ q → ∀ x ∈ S, (p : ZMod v)*x ∈ S := by
  intro v
  unfold HasSolution at h
  rw [Nat.add_sub_cancel] at h
  obtain ⟨B,hB,hu⟩ := h
  have hinv : ((q+1 : ℕ) : ZMod v) * (-(q : ZMod v)) = 1 := by
    have hv := (ZMod.natCast_eq_zero_iff ((q+1)*q+1) v).mpr dvd_rfl
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul] at hv
    rw [mul_neg, neg_eq_iff_add_eq_zero]
    exact hv
  let c : ZMod v := -(q : ZMod v) * ∑ x ∈ B, x
  let S := B.image (fun x => x-c)
  have hi : Function.Injective (fun x : ZMod v => x-c) := fun _ _ => sub_left_inj.mp
  have hS : S.card = q+1 := (card_image_of_injective _ hi).trans hB
  have hsum : ∑ x ∈ S, x = 0 := by
    unfold S
    rw [sum_image hi.injOn, sum_sub_distrib, sum_const, nsmul_eq_mul, hB]
    unfold c
    rw [← mul_assoc, hinv, one_mul, sub_self]
  have hU : ∀ t : ZMod v, t ≠ 0 → (S.offDiag.filter (fun z => z.1-z.2 = t)).card = 1 := by
    apply all_differences S
    · rw [hS]
      unfold v
      rw [Nat.add_sub_cancel, Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel]
    · intro x hx y hy z hz w hw hne he
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hz
      obtain ⟨e,he',rfl⟩ := mem_image.mp hw
      rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right] at he
      have hne' : a-b ≠ 0 := sub_ne_zero.mpr (fun h => hne (congrArg (fun x => x-c) h))
      obtain ⟨i,_,j,_,_,hr⟩ := representation hu hne'
      obtain ⟨rfl,rfl⟩ := hr a ha b hb rfl
      obtain ⟨rfl,rfl⟩ := hr d hd e he' he.symm
      exact ⟨rfl,rfl⟩
  refine ⟨S,hS,hsum,hU,fun p hp hpq => ?_⟩
  obtain ⟨t,ht⟩ := multiplier hS hU (by omega) hp hpq
  let F := fun x : ZMod v => (p : ZMod v)*x - t
  have hc : p.Coprime v := by
    unfold v
    exact (Nat.coprime_mul_right_add_right q 1 (q+1)).mpr (Nat.coprime_one_right _)
      |>.of_dvd_left hpq
  have hf : Function.Injective F := fun _ _ he =>
    ((ZMod.isUnit_iff_coprime _ _).mpr hc).mul_right_injective (sub_left_inj.mp he)
  have hfix : S.image F = S :=
    eq_of_subset_of_card_le (image_subset_iff.mpr ht) (card_image_of_injective S hf).ge
  have hh : ∑ x ∈ S.image F, x = 0 := by rw [hfix,hsum]
  rw [sum_image hf.injOn] at hh
  unfold F at hh
  rw [sum_sub_distrib, ← Finset.mul_sum, hsum, mul_zero, zero_sub, neg_eq_zero,
    sum_const, nsmul_eq_mul, hS] at hh
  have ht0 : t = 0 := by
    calc
      _ = (↑(q+1 : ℕ) * (-(q : ZMod v))) * t := by rw [hinv,one_mul]
      _ = _ := by rw [mul_comm _ (-_), mul_assoc, hh,mul_zero]
  simpa [ht0] using ht

lemma smooth_action {v q : ℕ} [NeZero v] {S : Finset (ZMod v)}
    (hq : 2 ≤ q) (hP : ∀ p : ℕ, p.Prime → p ∣ q → ∀ x ∈ S, (p : ZMod v)*x ∈ S)
    (i n : ℕ) (hn : n ∣ q^i) : ∀ x ∈ S, (n : ZMod v)*x ∈ S := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · simp [h1]
    obtain ⟨p,hp,hpn⟩ := Nat.exists_prime_and_dvd h1
    have hpq := hp.dvd_of_dvd_pow (hpn.trans hn)
    have hlt : n/p < n :=
      Nat.div_lt_self (Nat.pos_of_dvd_of_pos hn (pow_pos (by omega) i)) hp.one_lt
    intro x hx
    have hm := hP p hp hpq _ (ih (n/p) hlt ((Nat.div_dvd_of_dvd hpn).trans hn) x hx)
    rwa [← mul_assoc, ← Nat.cast_mul, Nat.mul_div_cancel' hpn] at hm

/-- Repeated differences between multipliers force a divisibility
relation even for composite moduli. No point need be a unit. -/
lemma weighted_differences {q v : ℕ} [NeZero v] (hv : 1 < v)
    (hq : 2 ≤ q) {S : Finset (ZMod v)}
    (hu : ∀ t : ZMod v, t ≠ 0 → (S.offDiag.filter (fun z => z.1-z.2 = t)).card = 1)
    (hP : ∀ p : ℕ, p.Prime → p ∣ q → ∀ x ∈ S, (p : ZMod v)*x ∈ S) :
    ∀ i a b c d : ℕ, a ∣ q^i → b ∣ q^i → c ∣ q^i → d ∣ q^i →
      b ≤ a → c ≤ a → a+d = b+c → v ∣ (a-b)*(a-c) := by
  have : Fact (1 < v) := ⟨hv⟩
  intro i a b c d ha hb hc hd hba hca he
  have action := smooth_action hq hP i
  let m : ZMod v := (a-b : ℕ) * ((a-c : ℕ) : ZMod v)
  have annihilate (x : ZMod v) (hx : x ∈ S) : m*x = 0 := by
    have had : (a : ZMod v)+(d : ZMod v) = b+c := by
      rw [← Nat.cast_add, ← Nat.cast_add, he]
    have hdiff : (a : ZMod v)*x - b*x = c*x - d*x := by
      rw [sub_eq_sub_iff_add_eq_add, ← add_mul, ← add_mul, had, add_comm (b : ZMod v)]
    unfold m
    rw [Nat.cast_sub hba, Nat.cast_sub hca]
    by_cases h0 : (a : ZMod v)*x - b*x = 0
    · rw [mul_comm (_-_) (_-_), mul_assoc, sub_mul _ _ x, h0, mul_zero]
    obtain ⟨u,_,w,_,_,hr⟩ := representation hu h0
    have h1 := (hr _ (action _ ha x hx) _ (action _ hb x hx) rfl).1
    have h2 := (hr _ (action _ hc x hx) _ (action _ hd x hx) hdiff.symm).1
    rw [mul_assoc, sub_mul _ _ x, h1,h2,sub_self,mul_zero]
  obtain ⟨x,hx,y,hy,hxy,_⟩ := representation hu (one_ne_zero : (1 : ZMod v) ≠ 0)
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul]
  change m = 0
  calc
    _ = m * (x-y) := by rw [hxy,mul_one]
    _ = _ := by rw [mul_sub,annihilate x hx,annihilate y hy,sub_self]

/-- When v is prime a nontrivial multiplier order divides one of q,q+1.
This leaves a question about unions of multiplicative orbits. -/
def H1 : Prop :=
  ∀ q : ℕ, 10000 < q →
    let v := (q+1)*q+1
    v.Prime →
    (∀ p : ℕ, p.Prime → p ∣ q → ∀ u : ℕ, 1 < u → orderOf (p : ZMod v) = u →
      u ∣ q ∨ u ∣ q+1) →
    (∀ i a b c d : ℕ, a ∣ q^i → b ∣ q^i → c ∣ q^i → d ∣ q^i →
      b ≤ a → c ≤ a → a+d = b+c → v ∣ (a-b)*(a-c)) →
    ∀ S : Finset (ZMod v), S.card = q+1 → (∑ x ∈ S, x) = 0 →
    (∀ t : ZMod v, t ≠ 0 → (S.offDiag.filter (fun z => z.1-z.2 = t)).card = 1) →
    (∀ i n : ℕ, n ∣ q^i → ∀ x ∈ S, (n : ZMod v)*x ∈ S) → IsPrimePow q

/-- For composite v, only orders passing all three quotient tests and
the difference obstruction remain. -/
def H2 : Prop :=
  ∀ q : ℕ, 10000 < q →
    let v := (q+1)*q+1
    ¬v.Prime →
    (∀ p : ℕ, p.Prime → p ∣ q →
      (∀ j d : ℕ, 0 < j → 2 < d → d ∣ v → d ∣ p^j + 1 →
        Even (q.factorization p) ∧ d ≤ q+1) ∧
      (∀ j : ℕ, ∃ s : ℕ, s*s-s+1 = v.gcd (p^j-1)) ∧
      (∀ d u : ℕ, d.Prime → d ∣ v → 1 < u → orderOf (p : ZMod d) = u →
        let r := (q+1)%u
        r*r-r+1 ≤ v/d)) →
    (∀ i a b c d : ℕ, a ∣ q^i → b ∣ q^i → c ∣ q^i → d ∣ q^i →
      b ≤ a → c ≤ a → a+d = b+c → v ∣ (a-b)*(a-c)) →
    ∀ S : Finset (ZMod v), S.card = q+1 → (∑ x ∈ S, x) = 0 →
    (∀ t : ZMod v, t ≠ 0 → (S.offDiag.filter (fun z => z.1-z.2 = t)).card = 1) →
    (∀ i n : ℕ, n ∣ q^i → ∀ x ∈ S, (n : ZMod v)*x ∈ S) → IsPrimePow q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a353077.main := by
  intro h₁ h₂ k hk
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  rw [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  have hq : 2 ≤ q := by omega
  constructor
  · intro hn hp
    exact hn (singer hp)
  intro hn hs
  apply hn
  by_cases hb : q ≤ 10000
  · exact first_orders hq hb hs
  let v := (q+1)*q+1
  have hv : 1 < v := by unfold v; nlinarith
  have tests := restrictions hq hs
  obtain ⟨S,hS,hzero,hu,hp⟩ := centered hq hs
  have hw := weighted_differences hv hq hu hp
  have hsm := smooth_action hq hp
  by_cases hprime : v.Prime
  · refine h₁ q (by omega) hprime ?_ hw S hS hzero hu hsm
    intro p hpp hpq u hu1 ho
    have h := (tests p hpp hpq).2.2 v u hprime dvd_rfl hu1 ho
    change (q+1)%u * ((q+1)%u) - (q+1)%u + 1 ≤ v/v at h
    rw [Nat.div_self (by omega)] at h
    have hle : (q+1)%u ≤ 1 := by
      by_contra! hgt
      have hh := plane_mono (show 2 ≤ (q+1)%u by omega)
      omega
    rcases (show (q+1)%u = 0 ∨ (q+1)%u = 1 by omega) with h0|h1
    · exact Or.inr (Nat.dvd_of_mod_eq_zero h0)
    · left
      have he := Nat.mod_add_div (q+1) u
      exact ⟨(q+1)/u,by omega⟩
  · exact h₂ q (by omega) hprime tests hw S hS hzero hu hsm

end OMA.R_oeis_a353077_R2
