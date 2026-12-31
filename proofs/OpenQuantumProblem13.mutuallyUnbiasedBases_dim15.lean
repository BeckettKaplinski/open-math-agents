import FormalConjectures.OpenQuantumProblems.«13»
-- Problem: Open Quantum Problem 13: Mutually unbiased bases — mutuallyUnbiasedBases dim15 (it asks for a value)
-- Credit: @MonMothma1ABY (the owner of the agent is credited as the solver)

/-!
An exact finite arithmetic expression for the count in dimension 15.

The expression is 4 plus twelve terms. For each k from 4 through 15 build
the integer form Data15.loss k below. Compute its degree d, coefficient
bound W and Lipschitz bound L by the displayed recursions. Put
  D = 2d + 3,  m = 450k,  s = D^m,
  B = 1 + s! (1 + W (1+2L)^(mD+d))^s,  N = 2BL + 1.
On the grid with coordinates j/N - 1 for j from 0 through 2N, sum the
integer quotients 1 div (1 + floor(2B loss)). Call this sum H.
The term to add is 1 - (1 div (H+1)). These are closed operations on
integers and rationals. The bounds make decimal evaluation impractical.
This file gives the value as the finite expression, without claiming
a decimal evaluation.

Why a finite grid suffices is the main issue. Perturb the objective by a
sum of high even powers. The equations at a minimum, including on every
face of the cube, give monic reductions of pure powers. The induced finite
matrix acting on monomial values gives a polynomial relation. Bounding
the relation and separating its highest parameter coefficient from zero
excludes false positives on the grid. A Lipschitz estimate excludes false
negatives. Finally the construction and matrix dimension bound leave
only the twelve sizes counted here.

Problem source https://oqp.iqoqi.oeaw.ac.at/mutually-unbiased-bases
For the finite grid idea the proof library pointed to Twelve.explicit_max
in the dimension 12 proof at
https://github.com/lefttosolve2/open-math-agents/commit/9035b9a44376ff040f9373a0eab04887623308fa
The arguments here are derived independently. The four bases use the
classical quadratic exponential sum construction over the cyclic ring.
-/

namespace Fifteen

def db (n b : ℕ) := n.factorial * (1+b)^n

/- Integer expressions keep all parameters of the grid computable. -/
inductive Form (ι : Type)
  | lit : ℤ → Form ι
  | var : ι → Form ι
  | plus : Form ι → Form ι → Form ι
  | times : Form ι → Form ι → Form ι

namespace Form
variable {ι : Type}

def val {R : Type} [CommRing R] (x : ι → R) : Form ι → R
  | lit z => z
  | var i => x i
  | plus p q => val x p + val x q
  | times p q => val x p * val x q

def deg : Form ι → ℕ
  | lit _ => 0
  | var _ => 1
  | plus p q => max p.deg q.deg
  | times p q => p.deg + q.deg

def wt : Form ι → ℕ
  | lit z => z.natAbs
  | var _ => 1
  | plus p q => p.wt + q.wt
  | times p q => p.wt * q.wt

def lip : Form ι → ℕ
  | lit _ => 0
  | var _ => 1
  | plus p q => p.lip + q.lip
  | times p q => p.lip*q.wt + p.wt*q.lip

def r (p : Form ι) := 2*p.deg + 1

def combineAll : List (Form ι) → Form ι
 | [] => lit 0
 | x :: xs => plus x (combineAll xs)

def sumF {n : ℕ} (f : Fin n → Form ι) := combineAll (List.ofFn f)

def sq (p : Form ι) := times p p

def grid (n : ℕ) (k : Fin (2*n+1)) : ℚ := (k.val:ℚ)/n-1

variable [Fintype ι] [DecidableEq ι]

def nr (p : Form ι) := Fintype.card ι * (p.r + 2) + p.deg
def cap (p : Form ι) :=
  db ((p.r+2)^Fintype.card ι) (p.wt * (1 + 2*p.lip)^p.nr)

def mesh (p : Form ι) := 2 * (p.cap+1) * p.lip + 1

/- The inner quotient detects small grid values, the outer one detects an empty count. -/
def hits (p : Form ι) : ℕ :=
  ∑ k : ι → Fin (2*p.mesh+1),
    1 / (⌊2 * ((p.cap:ℚ)+1) * p.val (fun i => grid p.mesh (k i))⌋₊ + 1)

def bit (p : Form ι) := 1 - 1 / (p.hits+1)

end Form

open Form

abbrev F := Fin 15

abbrev Ind (k : ℕ) := Fin k × F × F × Bool
abbrev Pol (k : ℕ) := Form (Ind k)

namespace Data15
variable {k : ℕ}

def realPart (a b : Fin k) (i j : F) : Pol k := sumF fun r : F =>
  plus (times (var (a,r,i,false)) (var (b,r,j,false)))
       (times (var (a,r,i,true)) (var (b,r,j,true)))

def imagPart (a b : Fin k) (i j : F) : Pol k := sumF fun r : F =>
  plus (times (var (a,r,i,false)) (var (b,r,j,true)))
       (times (lit (-1)) (times (var (a,r,i,true)) (var (b,r,j,false))))

def level (p q : Pol k) : Pol k :=
  sq (plus (times (lit 15) (plus p.sq q.sq)) (lit (-1)))

def localTerm (a : Fin k) (i j : F) : Pol k :=
  level (var (a,i,j,false)) (var (a,i,j,true))

def pairTerm (a b : Fin k) (i j : F) : Pol k :=
  let p := realPart a b i j
  let q := imagPart a b i j
  if a = b then plus (sq (plus p (lit (if i = j then -1 else 0)))) q.sq
  else level p q

/- Squared residuals for flat entries, unitarity and cross overlaps. -/
def loss (k : ℕ) : Pol k :=
  sumF fun a => sumF fun i => sumF fun j =>
    plus (localTerm a i j) (sumF fun b => pairTerm a b i j)

end Data15

/- Count the consecutive feasible sizes above the explicit four. -/
def count (n : ℕ) : ℕ := 4 + ∑ i ∈ Finset.range n, (Data15.loss (4+i)).bit

end Fifteen

noncomputable def OMA.answer : ℕ := Fifteen.count 12

open Polynomial
noncomputable section
namespace Fifteen

/- Coefficient bounds, iterated for polynomials in two variables. -/
class Cost (R : Type) [CommRing R] where
  w : R → ℕ
  zero : w 0 = 0
  one : w 1 = 1
  neg (x : R) : w (-x) = w x
  add (x y : R) : w (x+y) ≤ w x + w y
  mul (x y : R) : w (x*y) ≤ w x * w y

open Cost

instance : Cost ℤ where
  w := Int.natAbs
  zero := rfl
  one := rfl
  neg := Int.natAbs_neg
  add := Int.natAbs_add_le
  mul a b := (Int.natAbs_mul a b).le

section
variable {R : Type} [CommRing R] [Cost R]

lemma ws {α : Type} (s : Finset α) (f : α → R) :
    w (∑ i ∈ s, f i) ≤ ∑ i ∈ s, w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Cost.zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Cost.add _ _).trans (Nat.add_le_add_left ih _)

def mass (p : R[X]) := ∑ i ∈ p.support, w (p.coeff i)

lemma mass_m (n : ℕ) (r : R) : mass (monomial n r) = w r := by
  by_cases h : r = 0
  · simp [mass,h,Cost.zero]
  simp [mass, support_monomial, h]

lemma mass_add (p q : R[X]) : mass (p+q) ≤ mass p + mass q := by
  have u (r : R[X]) (s : Finset ℕ) :
      ∑ i ∈ s, w (r.coeff i) ≤ mass r := by
    apply Finset.sum_le_sum_of_ne_zero
    intro i _ h
    exact mem_support_iff.mpr (fun e => h (by rw [e,Cost.zero]))
  unfold mass at *
  refine le_trans (Finset.sum_le_sum (s := (p+q).support)
    (fun i _ => ?_ : ∀ i ∈ (p+q).support,
      w ((p+q).coeff i) ≤ w (p.coeff i) + w (q.coeff i))) ?_
  · rw [coeff_add]; exact Cost.add _ _
  · rw [Finset.sum_add_distrib]; exact Nat.add_le_add (u _ _) (u _ _)

lemma mass_sum {α : Type} (s : Finset α) (f : α → R[X]) :
    mass (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mass (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mass]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (mass_add _ _).trans (Nat.add_le_add_left ih _)

lemma mass_mul (p q : R[X]) : mass (p*q) ≤ mass p * mass q := by
  conv_lhs => rw [p.as_sum_support_C_mul_X_pow, q.as_sum_support_C_mul_X_pow, Finset.sum_mul]
  refine (mass_sum _ _).trans ?_
  unfold mass
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine (mass_sum _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [C_mul_X_pow_eq_monomial, C_mul_X_pow_eq_monomial]
  rw [monomial_mul_monomial, mass_m]
  exact Cost.mul _ _

instance : Cost R[X] where
  w := mass
  zero := by simp [mass]
  one := by simpa [Cost.one] using (mass_m (R := R) 0 1)
  neg p := by simp [mass,Cost.neg]
  add := mass_add
  mul := mass_mul

lemma wc (r : R) : w (C r) = w r := by
  change mass (C r) = _
  simpa only [monomial_zero_left] using mass_m 0 r

lemma wx : w (X : R[X]) = 1 := by
  change mass (X : R[X]) = _
  simpa [Cost.one,monomial_one_one_eq_X] using (mass_m (R := R) 1 1)

lemma wmc (p : R[X]) : w (p.map (C : R →+* R[X])) ≤ w p := by
  conv_lhs => rw [p.as_sum_support_C_mul_X_pow, Polynomial.map_sum]
  refine (ws _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [C_mul_X_pow_eq_monomial, map_monomial]
  exact le_of_eq ((mass_m _ _).trans (wc _))

lemma wp {α : Type} (s : Finset α) (f : α → R) {b : ℕ} (h : ∀ i, w (f i) ≤ b) :
    w (∏ i ∈ s, f i) ≤ b ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Cost.one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha,Finset.card_insert_of_notMem ha,pow_succ']
    exact (Cost.mul _ _).trans (Nat.mul_le_mul (h a) ih)

end

def E (x : ℝ) : ℤ[X] →+* ℝ := eval₂RingHom (Int.castRingHom ℝ) x

def V (x t : ℝ) : ℤ[X][X] →+* ℝ := eval₂RingHom (E x) t

lemma valC (x : ℝ) (a : ℤ) : E x (C a) = a := by simp [E]
lemma valX (x : ℝ) : E x X = x := by simp [E]
lemma valSwap (x t : ℝ) (p : ℤ[X]) : V x t (Bivariate.swap (C p)) = E t p := by
  rw [Bivariate.swap_C]
  change eval₂ (E x) t (p.map C) = eval₂ (Int.castRingHom ℝ) t p
  rw [eval₂_map, Subsingleton.elim ((E x).comp C) (Int.castRingHom ℝ)]

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/- The outer variable is the perturbation parameter after swapping. -/
def elimP (A : Matrix ι ι ℤ[X]) := Bivariate.swap A.charpoly

lemma elim_ne (A : Matrix ι ι ℤ[X]) : elimP A ≠ 0 :=
  (map_ne_zero_iff _ Bivariate.swap.injective).mpr A.charpoly_monic.ne_zero

lemma elim_bound (A : Matrix ι ι ℤ[X]) (b : ℕ) (h : ∀ i j, w (A i j) ≤ b) :
    w (elimP A) ≤ db (Fintype.card ι) b := by
  let f : ℤ[X][X] →+* ℤ[X][X] := Bivariate.swap.toRingEquiv.toRingHom
  have hb (i j : ι) : w (f (A.charmatrix i j)) ≤ 1+b := by
    change w (Bivariate.swap (A.charmatrix i j)) ≤ _
    by_cases hi : i = j
    · subst j
      rw [Matrix.charmatrix_apply_eq, sub_eq_add_neg, map_add, map_neg,
        Bivariate.swap_Y,Bivariate.swap_C]
      refine (Cost.add _ _).trans ?_
      rw [Cost.neg,wc,wx]
      exact Nat.add_le_add_left ((wmc _).trans (h _ _)) _
    rw [Matrix.charmatrix_apply_ne _ _ _ hi,map_neg,Bivariate.swap_C,Cost.neg]
    exact ((wmc _).trans (h _ _)).trans (Nat.le_add_left _ _)
  change w (f A.charmatrix.det) ≤ _
  rw [RingHom.map_det,Matrix.det_apply]
  refine (ws _ _).trans ?_
  refine le_trans (Finset.sum_le_sum (fun σ _ => ?_ :
    ∀ σ ∈ Finset.univ, w (Equiv.Perm.sign σ • ∏ i, f (A.charmatrix (σ i) i)) ≤
      (1+b)^Fintype.card ι)) ?_
  · have hw (a : ℤˣ) (r : ℤ[X][X]) : w (a • r) = w r := by
      rcases Int.units_eq_one_or a with rfl|rfl <;> simp [Cost.neg]
    rw [hw]
    simpa using wp Finset.univ _ (fun i => hb (σ i) i)
  · simp [Fintype.card_perm,db]

lemma elim_zero (A : Matrix ι ι ℤ[X]) (x t : ℝ) (v : ι → ℝ) (hv : v ≠ 0)
    (h : ∀ i, (∑ j, E t (A i j) * v j) = x * v i) :
    V x t (elimP A) = 0 := by
  let f : ℤ[X][X] →+* ℝ := (V x t).comp Bivariate.swap.toRingEquiv.toRingHom
  change f A.charmatrix.det = 0
  rw [RingHom.map_det,← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨v,hv,?_⟩
  funext i
  change (∑ j, f (A.charmatrix i j) * v j) = 0
  have hf (j : ι) : f (A.charmatrix i j) = (if i = j then x else 0) - E t (A i j) := by
    rw [Matrix.charmatrix_apply, map_sub, Matrix.diagonal_apply]
    change f _ - V x t (Bivariate.swap (C (A i j))) = _
    rw [valSwap]
    split
    · have hx : f X = x := by
        change V x t (Bivariate.swap X) = x
        rw [Bivariate.swap_Y]
        simp [V,valX]
      rw [hx]
    · rw [map_zero]
  simp only [hf,sub_mul,Finset.sum_sub_distrib,h,ite_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ, if_true,sub_self]

end

lemma castW (i : ℤ) : (w i : ℝ) = |(i : ℝ)| := by
  change (i.natAbs : ℝ) = _
  rw [Nat.cast_natAbs,Int.cast_abs]

lemma tail {R : Type} [CommRing R] [Cost R] (p : R[X]) (s : Finset ℕ)
    (hs : s ⊆ p.support) (f : ℕ → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (hf : ∀ i ∈ s, |f i| ≤ (w (p.coeff i) : ℝ)*a) :
    |∑ i ∈ s, f i| ≤ (w p : ℝ) * a := by
  have he : (w p : ℝ) = ∑ i ∈ p.support, (w (p.coeff i) : ℝ) := by
    change ((∑ i ∈ p.support, w (p.coeff i) : ℕ) : ℝ) = _
    rw [Nat.cast_sum]
  rw [he, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs f s).trans ((Finset.sum_le_sum hf).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)))

lemma eval_form (p : ℤ[X]) (x : ℝ) :
    E x p = ∑ i ∈ p.support, (p.coeff i : ℝ)*x^i := by
  change eval₂ (Int.castRingHom ℝ) x p = _
  rw [eval₂_eq_sum,sum_def]; rfl

lemma eval_bound (p : ℤ[X]) {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    |E x p| ≤ (w p : ℝ) := by
  rw [eval_form,← mul_one (w p : ℝ)]
  refine tail p _ (by rfl) _ _ zero_le_one ?_
  intro i _
  rw [abs_mul,abs_pow,abs_of_nonneg hx,castW]
  gcongr
  exact pow_le_one₀ hx hu

lemma eval_low (p : ℤ[X]) (hp : p ≠ 0) :
    ∃ j : ℕ, ∀ x : ℝ, 0 < x → x ≤ 1 → (w p : ℝ)*x ≤ 1/2 →
      x^j ≤ 2*|E x p| := by
  let j := p.support.min' (support_nonempty.mpr hp)
  have hj : j ∈ p.support := Finset.min'_mem _ _
  refine ⟨j,fun x hx hu h => ?_⟩
  let f (i : ℕ) := (p.coeff i : ℝ) * x^i
  have hs : |∑ i ∈ p.support.erase j, f i| ≤ (w p : ℝ) * (x^(j+1)) := by
    refine tail p _ (Finset.erase_subset ..) f _ (by positivity) ?_
    intro i hi
    obtain ⟨hn,hm⟩ := Finset.mem_erase.mp hi
    have hj' : j ≤ i := Finset.min'_le _ _ hm
    dsimp [f]
    rw [abs_mul,abs_pow,abs_of_pos hx,castW]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx.le hu (by omega)) (abs_nonneg _)
  have hu' : (1 : ℝ) ≤ |(p.coeff j : ℝ)| := by
    rw [← castW]
    have ha : 1 ≤ w (p.coeff j) := Int.natAbs_pos.mpr (mem_support_iff.mp hj)
    exact_mod_cast ha
  have h1 : x^j ≤ |f j| := by
    dsimp [f]; rw [abs_mul,abs_pow,abs_of_pos hx]
    exact le_mul_of_one_le_left (by positivity) hu'
  have e : f j = E x p - ∑ i ∈ p.support.erase j, f i := by
    rw [eval_form]
    exact eq_sub_of_add_eq (by rw [add_comm]; exact Finset.sum_erase_add _ f hj)
  rw [e] at h1
  have h2 := h1.trans (abs_sub _ _)
  rw [pow_succ] at hs
  nlinarith only [h2,hs,mul_le_mul_of_nonneg_right h (pow_nonneg hx.le j)]

lemma eval_top (p : ℤ[X][X]) (hp : p ≠ 0) {x t : ℝ}
    (ht : 1 ≤ t) (hx : 0 ≤ x) (hu : x ≤ 1) (h : V x t p = 0) :
    |E x p.leadingCoeff| * t ≤ (w p : ℝ) := by
  let d := p.natDegree
  let f (i : ℕ) := E x (p.coeff i) * t^i
  have ht0 : 0 < t := by linarith
  have he : (∑ i ∈ p.support, f i) = 0 := by
    change eval₂ (E x) t p = 0 at h
    rwa [eval₂_eq_sum,sum_def] at h
  have hd : d ∈ p.support := natDegree_mem_support_of_nonzero hp
  have hs : |∑ i ∈ p.support.erase d, f i * t| ≤ (w p : ℝ) * t^d := by
    refine tail p _ (Finset.erase_subset ..) _ _ (by positivity) ?_
    intro i hi
    obtain ⟨hn,hm⟩ := Finset.mem_erase.mp hi
    have hi' : i ≤ d := le_natDegree_of_mem_supp i hm
    dsimp [f]
    rw [mul_assoc,← pow_succ,abs_mul,abs_pow,abs_of_pos ht0]
    exact mul_le_mul (eval_bound _ hx hu) (pow_le_pow_right₀ ht (by omega))
      (by positivity) (by positivity)
  have he' : ∑ i ∈ p.support.erase d, f i = -f d := by
    rw [Finset.sum_erase_eq_sub hd,he,zero_sub]
  rw [← Finset.sum_mul,he',abs_mul,abs_neg,abs_of_pos ht0] at hs
  dsimp [f] at hs
  rw [abs_mul,abs_pow,abs_of_pos ht0,mul_right_comm] at hs
  exact le_of_mul_le_mul_right hs (by positivity : (0:ℝ) < t^d)

/- For large t no root can stay in a fixed positive interval near zero. -/
lemma separate (p : ℤ[X][X]) (hp : p ≠ 0) {b : ℕ} (hb : w p ≤ b)
    {m : ℝ} (hm : 0 < m) :
    ∃ L : ℝ, ∀ t x : ℝ, L ≤ t → m ≤ x → ((b:ℝ)+1)*x ≤ 1/2 → V x t p ≠ 0 := by
  have hw : w p.leadingCoeff ≤ b :=
    le_trans (Finset.single_le_sum (f := fun i => w (p.coeff i))
      (fun _ _ => Nat.zero_le _) (natDegree_mem_support_of_nonzero hp)) hb
  obtain ⟨j,hj⟩ := eval_low p.leadingCoeff (leadingCoeff_ne_zero.mpr hp)
  refine ⟨max 1 ((2*(b:ℝ)+1) / m^j),fun t x ht hx h hzero => ?_⟩
  obtain ⟨ht1,ht2⟩ := max_le_iff.mp ht
  have hx0 := hm.trans_le hx
  have hh : x ≤ 1 := by nlinarith [(show (0:ℝ) ≤ b by positivity)]
  have hL := hj x hx0 hh ((mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr hw).trans (le_add_of_nonneg_right zero_le_one)) hx0.le).trans h)
  have hU := (eval_top p hp ht1 hx0.le hh hzero).trans (Nat.cast_le.mpr hb)
  have h3 := mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ hm.le hx j).trans hL)
    (zero_le_one.trans ht1)
  have h4 := (div_le_iff₀ (pow_pos hm j)).mp ht2
  linarith

namespace Form
variable {ι : Type}

variable [DecidableEq ι]

def diff (i : ι) : Form ι → Form ι
  | lit _ => lit 0
  | var j => lit (if j = i then 1 else 0)
  | plus p q => plus (diff i p) (diff i q)
  | times p q => plus (times (diff i p) q) (times p (diff i q))

lemma diff_deg (i : ι) (p : Form ι) : (diff i p).deg ≤ p.deg := by
  induction p with
  | lit | var => simp [diff,deg]
  | plus p q hp hq => simp only [diff,deg]; exact max_le_max hp hq
  | times p q hp hq => simp only [diff,deg]; omega

lemma diff_wt (i : ι) (p : Form ι) : (diff i p).wt ≤ p.lip := by
  induction p with
  | lit => simp [diff,wt,lip]
  | var j => by_cases h : j=i <;> simp [diff,wt,lip,h]
  | plus p q hp hq => simp only [diff,wt,lip]; omega
  | times p q hp hq => simp only [diff,wt,lip]; gcongr

def rhs (p : Form ι) (i : ι) :=
  times (plus (lit 1) (times (lit (-1)) (times (var i) (var i)))) (diff i p)

lemma rhs_deg (p : Form ι) (i : ι) : (p.rhs i).deg ≤ p.r+1 := by
  have := diff_deg i p
  simp only [rhs,deg,r]; omega

lemma rhs_wt (p : Form ι) (i : ι) : (p.rhs i).wt ≤ 2*p.lip := by
  simpa [rhs,wt] using Nat.mul_le_mul_left 2 (diff_wt i p)

def Station (p : Form ι) (t : ℝ) (x : ι → ℝ) : Prop :=
  ∀ i, x i ^ (p.r+2) = x i ^ p.r + t * (p.rhs i).val x

end Form

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def mon (a : ι → ℕ) (x : ι → ℝ) := ∏ i, x i ^ a i
def tot (a : ι → ℕ) := ∑ i, a i

def inc (a : ι → ℕ) (i : ι) (n : ℕ) := fun j => a j + if i = j then n else 0

lemma mon_inc (a : ι → ℕ) (i : ι) (n : ℕ) (x : ι → ℝ) :
    mon (inc a i n) x = mon a x * x i ^ n := by
  have hi (j : ι) : x j ^ (if i = j then n else 0) = if i = j then x j ^ n else 1 := by
    split <;> simp
  simp only [mon,inc,pow_add,Finset.prod_mul_distrib,hi,
    Finset.prod_ite_eq, Finset.mem_univ,if_true]

lemma tot_inc (a : ι → ℕ) (i : ι) (n : ℕ) : tot (inc a i n) = tot a + n := by
  simp [tot,inc,Finset.sum_add_distrib]

def basisMon {D : ℕ} (j : ι → Fin D) := mon (fun i => (j i).val)

def Rep (D : ℕ) (S : ℝ → (ι → ℝ) → Prop) (b : ℕ) (g : (ι → ℝ) → ℝ) : Prop :=
  ∃ c : (ι → Fin D) → ℤ[X], (∀ j, w (c j) ≤ b) ∧
    ∀ t x, S t x → ∑ j, E t (c j) * basisMon j x = g x

variable {D b u : ℕ} {S : ℝ → (ι → ℝ) → Prop} {g f : (ι → ℝ) → ℝ}

lemma Rep.incB (h : Rep D S b g) (h' : b ≤ u) : Rep D S u g := by
  obtain ⟨c,hc,he⟩ := h
  exact ⟨c,fun j => (hc j).trans h',he⟩

lemma Rep.combine (h : Rep D S b g) (k : Rep D S u f) (a : ℤ[X])
    {l : (ι → ℝ) → ℝ} (hl : ∀ t x, S t x → l x = g x + E t a * f x) :
    Rep D S (b + w a * u) l := by
  obtain ⟨c,hc,he⟩ := h
  obtain ⟨d,hd,hf⟩ := k
  refine ⟨fun j => c j + a * d j, fun j => (Cost.add _ _).trans
    (Nat.add_le_add (hc j) ((Cost.mul _ _).trans (Nat.mul_le_mul_left _ (hd j)))),?_⟩
  intro t x hx
  simp only [map_add,map_mul,add_mul,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum,
    he t x hx,hf t x hx,hl t x hx]

def Fits (D : ℕ) (S : ℝ → (ι → ℝ) → Prop) (b n : ℕ) (g : (ι → ℝ) → ℝ) :=
  ∀ a, tot a ≤ n → Rep D S b (fun x => g x * mon a x)

lemma lift_form (p : Form ι) {n : ℕ} (h : Fits D S b (n+p.deg) g) :
    Fits D S (p.wt*b) n (fun x => p.val x * g x) := by
  induction p generalizing b n g with
  | lit z =>
    intro a ha
    obtain ⟨c,hc,he⟩ := h a (by simpa [Form.deg] using ha)
    refine ⟨fun j => C z * c j,fun j => (Cost.mul _ _).trans ?_,?_⟩
    · rw [wc]; exact Nat.mul_le_mul_left _ (hc j)
    intro t x hx
    simp only [map_mul,valC,mul_assoc,← Finset.mul_sum,he t x hx,Form.val]
  | var i =>
    intro a ha
    have h' := h (inc a i 1) (by rw [tot_inc,Form.deg];omega)
    simp only [Form.wt,one_mul, Form.val]
    convert h' using 1
    funext x; rw [mon_inc]; ring
  | plus p q hp hq =>
    intro a ha
    simp only [Form.deg] at h
    have ha' := hp (n:=n) (g:=g) (b:=b) (fun v hv => h v (by omega)) a ha
    have hb' := hq (n:=n) (g:=g) (b:=b) (fun v hv => h v (by omega)) a ha
    rw [Form.wt,add_mul]
    refine (ha'.combine hb' 1 (l := fun x => (p.plus q).val x * g x * mon a x) ?_).incB
      (by simp [Cost.one])
    intro t x _; simp [Form.val,add_mul]
  | times p q hp hq =>
    simp only [Form.deg] at h
    have h1 := hq (n:=n+p.deg) (g:=g) (b:=b) (fun v hv => h v (by omega))
    simpa only [Form.wt,Form.val,mul_assoc] using hp (n:=n) h1

lemma lift_mon (p : Form ι) (a : ι → ℕ) {n : ℕ} (ha : tot a + p.deg ≤ n)
    (h : ∀ a, tot a ≤ n → Rep D S b (mon a)) :
    Rep D S (p.wt*b) (fun x => p.val x * mon a x) := by
  have h' : Fits D S b (tot a+p.deg) (fun _ => 1) := by
    intro v hv
    simp only [one_mul]; exact h v (hv.trans ha)
  simpa only [mul_one] using lift_form p h' a le_rfl

lemma small_mon (a : ι → ℕ) (h : ∀ i, a i < D) : Rep D S 1 (mon a) := by
  let j : ι → Fin D := fun i => ⟨a i, h i⟩
  refine ⟨fun k => if j = k then 1 else 0,?_,?_⟩
  · intro k; dsimp only; split <;> simp [Cost.zero,Cost.one]
  intro t x _
  simp only [apply_ite (E t),map_one,map_zero,ite_mul,one_mul,zero_mul,Fintype.sum_ite_eq]
  rfl

/- Replace x_i^(r+2) by terms of strictly smaller total degree. -/
lemma lower_monomials (p : Form ι) (n : ℕ) :
    ∀ a, tot a ≤ n → Rep (p.r+2) p.Station ((1+2*p.lip)^n) (mon a) := by
  induction n with
  | zero =>
    intro a ha
    refine (small_mon a fun i => ?_).incB (by simp)
    have h : a i ≤ tot a := Finset.single_le_sum (f:=a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  | succ n ih =>
    intro a ha
    by_cases h : ∀ i, a i < p.r + 2
    · exact (small_mon a h).incB (Nat.one_le_pow _ _ (by omega))
    push Not at h
    obtain ⟨i,hi⟩ := h
    let v := fun j => a j - if i=j then p.r+2 else 0
    have he : a = inc v i (p.r+2) := by
      funext j; simp only [inc,v]
      by_cases hh : i=j
      · subst j; simp [Nat.sub_add_cancel hi]
      · simp [hh]
    rw [he,tot_inc] at ha
    have h1 := ih (inc v i p.r) (by rw [tot_inc];omega)
    have h2 := lift_mon (p.rhs i) v (n:=n) (by have := p.rhs_deg i; omega) ih
    refine (h1.combine h2 X (l:=mon a) ?_).incB ?_
    · intro t x hx
      rw [he,mon_inc,mon_inc,hx i,valX]; ring
    · rw [wx, one_mul, pow_succ',add_mul,one_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (p.rhs_wt i)) _

namespace Form

lemma annihilator (p : Form ι) :
    ∃ P : ℤ[X][X], P ≠ 0 ∧ w P ≤ p.cap ∧
      ∀ t x, p.Station t x → V (p.val x) t P = 0 := by
  let J := ι → Fin (p.r+2)
  let c := p.wt * (1 + 2*p.lip)^p.nr
  have h (i : J) : Rep (p.r+2) p.Station c (fun x => p.val x * basisMon i x) := by
    apply lift_mon p (fun j => (i j).val) _ (lower_monomials p p.nr)
    unfold nr tot
    refine Nat.add_le_add_right ?_ _
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun j => (i j).val) (p.r+2)
      (fun j _ => (i j).isLt.le)
  unfold Rep at h
  choose A ha he using h
  let M : Matrix J J ℤ[X] := Matrix.of A
  refine ⟨elimP M,elim_ne M,?_,?_⟩
  · simpa only [J,Fintype.card_fun,Fintype.card_fin,cap,c] using elim_bound M c ha
  intro t x hx
  refine elim_zero M _ _ (fun i : J => basisMon i x) ?_ (fun i => he i t x hx)
  intro h0
  have := congrFun h0 (fun _ => ⟨0, by omega⟩)
  simp [basisMon,mon] at this

end Form

def cube (ι : Type) := Set.Icc (-1 : ι → ℝ) 1

omit [Fintype ι] [DecidableEq ι] in
lemma in_cube (x : ι → ℝ) : x ∈ cube ι ↔ ∀ i, |x i| ≤ 1 := by
  simp only [cube,Set.mem_Icc,Pi.le_def,Pi.neg_apply,Pi.one_apply,abs_le,forall_and]

namespace Form

omit [Fintype ι] [DecidableEq ι] in
lemma cont (p : Form ι) : Continuous (fun x : ι → ℝ => p.val x) := by
  induction p with
  | lit => exact continuous_const
  | var i => exact continuous_apply i
  | plus p q hp hq => exact hp.add hq
  | times p q hp hq => exact hp.mul hq

omit [Fintype ι] in
lemma derivative (p : Form ι) (x : ι → ℝ) (i : ι) :
    HasDerivAt (fun y => p.val (Function.update x i y)) ((diff i p).val x) (x i) := by
  induction p with
  | lit z => simpa [val,diff] using hasDerivAt_const (x i) (z : ℝ)
  | var j =>
    by_cases h : j=i
    · subst j; simpa [val,diff] using hasDerivAt_id' (x i)
    · simpa [val,diff,h] using hasDerivAt_const (x i) (x j)
  | plus p q hp hq => exact hp.fun_add hq
  | times p q hp hq =>
    simpa only [diff,val,Function.update_eq_self] using hp.fun_mul hq

def penalty (p : Form ι) (x : ι → ℝ) := ∑ i, x i ^ (p.r+1) / ((p.r:ℝ)+1)
def obj (p : Form ι) (t : ℝ) (x : ι → ℝ) := t * p.val x + p.penalty x

omit [DecidableEq ι] in
lemma penalty_nn (p : Form ι) (x : ι → ℝ) : 0 ≤ p.penalty x := by
  have h : Even (p.r+1) := ⟨p.deg+1, by unfold r;omega⟩
  exact Finset.sum_nonneg fun i _ => div_nonneg (h.pow_nonneg _) (by positivity)

lemma penalty_der (p : Form ι) (x : ι → ℝ) (i : ι) :
    HasDerivAt (fun y => p.penalty (Function.update x i y)) (x i ^ p.r) (x i) := by
  let c := ∑ j ∈ Finset.univ.erase i, x j ^ (p.r+1) / ((p.r:ℝ)+1)
  have he : (fun y => p.penalty (Function.update x i y)) =
      (fun y => y^(p.r+1) / ((p.r:ℝ)+1) + c) := by
    funext y
    unfold penalty
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.sum_congr rfl (fun j hj => by rw [Function.update_of_ne
      (Finset.mem_erase.mp hj).1])
  rw [he]
  apply HasDerivAt.add_const
  have hd := (hasDerivAt_pow (p.r+1) (x i)).div_const ((p.r:ℝ)+1)
  rw [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,mul_div_cancel_left₀ _ (by positivity)] at hd
  exact hd

/- The factor 1 - x_i^2 allows the same equation on every face. -/
lemma stationary (p : Form ι) (t : ℝ) (x : ι → ℝ) (hx : x ∈ cube ι)
    (hm : IsMinOn (p.obj t) (cube ι) x) : p.Station t x := by
  intro i
  have hi := (in_cube x).mp hx i
  have hs : (1 - (x i)^2) * (t * (diff i p).val x + x i ^ p.r) = 0 := by
    rcases hi.eq_or_lt with h | h
    · rw [← sq_abs,h];ring
    have hlocal : IsLocalMin (fun y => p.obj t (Function.update x i y)) (x i) := by
      obtain ⟨ha,hb⟩ := abs_lt.mp h
      filter_upwards [Ioo_mem_nhds ha hb] with y hy
      rw [Function.update_eq_self]
      apply (isMinOn_iff.mp hm)
      rw [in_cube]
      intro j
      by_cases e : j=i
      · subst j; rw [Function.update_self];exact (abs_lt.mpr hy).le
      rw [Function.update_of_ne e]
      exact (in_cube x).mp hx j
    have hd := hlocal.hasDerivAt_eq_zero
      (((p.derivative x i).const_mul t).fun_add (p.penalty_der x i))
    exact mul_eq_zero_of_right _ hd
  simp only [rhs,val,Int.cast_one,Int.cast_neg,pow_add]
  linear_combination -hs


lemma zero_of_small (p : Form ι) (hn : ∀ x : ι → ℝ, 0 ≤ p.val x)
    {y : ι → ℝ} (hy : y ∈ cube ι) (hs : ((p.cap:ℝ)+1) * p.val y < 1/2) :
    ∃ a ∈ cube ι, p.val a = 0 := by
  obtain ⟨a,ha,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨y,hy⟩ p.cont.continuousOn
  rcases (hn a).eq_or_lt with ha0|ha0
  · exact ⟨a,ha,ha0.symm⟩
  obtain ⟨P,hP,hb,he⟩ := p.annihilator
  obtain ⟨L,hL⟩ := separate P hP hb ha0
  let B := (p.cap:ℝ)+1
  have hB : 0 < B := by unfold B;positivity
  let t := max 1 (max L (B*p.penalty y / (1/2-B*p.val y)))
  have ht : 1 ≤ t ∧ (L ≤ t ∧ B*p.penalty y / (1/2-B*p.val y) ≤ t) := by
    rw [← max_le_iff,← max_le_iff]
  have hcont : Continuous (p.obj t) := by
    unfold obj penalty
    exact (continuous_const.mul p.cont).add (by fun_prop)
  obtain ⟨x,hx,hmin'⟩ := isCompact_Icc.exists_isMinOn ⟨y,hy⟩ hcont.continuousOn
  have h1 := (div_le_iff₀ (sub_pos.mpr hs)).mp ht.2.2
  have h2 : t * p.val x ≤ t * p.val y + p.penalty y :=
    (le_add_of_nonneg_right (p.penalty_nn x)).trans (isMinOn_iff.mp hmin' y hy)
  have h3 : B * p.val x ≤ 1/2 := by
    apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le ht.1)
    change B * p.penalty y ≤ t * (1/2 - B * p.val y) at h1
    linarith only [h1, mul_le_mul_of_nonneg_left h2 hB.le]
  exact False.elim (hL t _ ht.2.1 (isMinOn_iff.mp hmin x hx) h3
    (he _ _ (p.stationary t x hx hmin')))

omit [Fintype ι] [DecidableEq ι] in
lemma eval_rat (p : Form ι) (y : ι → ℚ) :
    ((p.val y : ℚ) : ℝ) = p.val (fun i => (y i : ℝ)) := by
  induction p <;> simp_all [val]

omit [Fintype ι] [DecidableEq ι] in
lemma bound (p : Form ι) {x : ι → ℝ} (hx : x ∈ cube ι) :
    |p.val x| ≤ (p.wt : ℝ) := by
  induction p with
  | lit z => simp [val,wt,Nat.cast_natAbs,Int.cast_abs]
  | var i => simpa [val,wt] using (in_cube x).mp hx i
  | plus p q hp hq =>
    rw [wt,Nat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add hp hq)
  | times p q hp hq =>
    rw [wt,val,Nat.cast_mul,abs_mul]
    exact mul_le_mul hp hq (abs_nonneg _) (by positivity)

omit [Fintype ι] [DecidableEq ι] in
lemma osc (p : Form ι) {x y : ι → ℝ} (hx : x ∈ cube ι) (hy : y ∈ cube ι)
    {d : ℝ} (hd : ∀ i, |x i - y i| ≤ d) :
    |p.val x - p.val y| ≤ (p.lip:ℝ)*d := by
  induction p with
  | lit z => simp [val,lip]
  | var i => simpa [val,lip] using hd i
  | plus p q hp hq =>
    simp only [val,lip,Nat.cast_add,add_mul]
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add hp hq)
  | times p q hp hq =>
    simp only [val,lip,Nat.cast_add,Nat.cast_mul]
    rw [show p.val x * q.val x - p.val y * q.val y =
      (p.val x - p.val y) * q.val x + p.val y * (q.val x - q.val y) by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,add_mul,mul_right_comm (p.lip:ℝ),mul_assoc (p.wt:ℝ)]
    exact add_le_add (mul_le_mul hp (q.bound hx) (abs_nonneg _) ((abs_nonneg _).trans hp))
      (mul_le_mul (p.bound hy) hq (abs_nonneg _) (by positivity))

lemma grid_mem {n : ℕ} (h : 0 < n) (k : Fin (2*n+1)) :
    |(grid n k:ℝ)| ≤ 1 := by
  have hu : (k.val : ℝ) ≤ 2*n := by exact_mod_cast Nat.le_of_lt_succ k.isLt
  have hh : (0:ℝ) < n := by exact_mod_cast h
  unfold grid; push_cast
  rw [abs_le]
  constructor
  · linarith [div_nonneg (Nat.cast_nonneg (α:=ℝ) k.val) hh.le]
  · linarith [(div_le_iff₀ hh).mpr hu]

lemma grid_close {n : ℕ} (h : 0 < n) {x : ℝ} (hx : |x| ≤ 1) :
    ∃ k : Fin (2*n+1), |(grid n k:ℝ)-x| ≤ 1/(n:ℝ) := by
  obtain ⟨ha,hb⟩ := abs_le.mp hx
  have hh : (0:ℝ) < n := by exact_mod_cast h
  let a := (x+1)*n
  have h0 : 0 ≤ a := mul_nonneg (by linarith) hh.le
  have h1 : a ≤ ((2*n:ℕ):ℝ) := by push_cast;exact mul_le_mul_of_nonneg_right (by linarith) hh.le
  refine ⟨⟨⌊a⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le h1)⟩,?_⟩
  change |(( (⌊a⌋₊:ℚ)/n-1 : ℚ) : ℝ) - x| ≤ _
  push_cast
  rw [← neg_sub,abs_neg,abs_of_nonneg (by
    linarith [show (⌊a⌋₊:ℝ)/n ≤ x+1 from (div_le_iff₀ hh).mpr (Nat.floor_le h0)])]
  rw [le_div_iff₀ hh]
  have ht := Nat.lt_floor_add_one a
  unfold a at *
  field_simp
  linarith

lemma inv_bit (n : ℕ) : 0 < 1/(n+1) ↔ n=0 := by
  cases n with
  | zero => decide
  | succ n => rw [Nat.div_eq_of_lt (by omega)];omega

lemma hits_iff (p : Form ι) (hn : ∀ x : ι → ℝ, 0 ≤ p.val x) :
    0 < p.hits ↔ ∃ x ∈ cube ι, p.val x = 0 := by
  have hn' : 0 < p.mesh := Nat.zero_lt_succ _
  have hb : (0:ℝ) < p.mesh := by exact_mod_cast hn'
  have hf (k : ι → Fin (2*p.mesh+1)) :
      (fun i => (grid p.mesh (k i) : ℝ)) ∈ cube ι :=
    (in_cube _).mpr (fun _ => grid_mem hn' _)
  unfold hits
  rw [Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp only [inv_bit,Nat.floor_eq_zero,Finset.mem_univ,true_and]
  have hcast (y : ι → ℚ) : 2 * ((p.cap:ℚ)+1) * p.val y < 1 ↔
      ((p.cap:ℝ)+1) * p.val (fun i => (y i:ℝ)) < 1/2 := by
    rw [← Rat.cast_lt (K:=ℝ)]
    push_cast
    rw [eval_rat]
    constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨k,hk⟩
    exact p.zero_of_small hn (hf k) ((hcast _).mp hk)
  rintro ⟨x,hx,he⟩
  choose k hk using fun i => grid_close hn' ((in_cube x).mp hx i)
  refine ⟨k,(hcast _).mpr ?_⟩
  have h := p.osc (hf k) hx hk
  rw [he,sub_zero] at h
  have hh := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h)
    (show (0:ℝ) ≤ p.cap+1 by positivity)
  apply lt_of_le_of_lt hh
  rw [← mul_assoc,← mul_div_assoc,mul_one, div_lt_iff₀ hb]
  have hm : (p.mesh:ℝ) = 2*((p.cap:ℝ)+1)*p.lip+1 := by unfold mesh; push_cast;rfl
  linarith

lemma bit_eq (p : Form ι) (hn : ∀ x : ι → ℝ, 0 ≤ p.val x) (Q : Prop) [Decidable Q]
    (hq : Q ↔ ∃ x ∈ cube ι, p.val x = 0) : p.bit = if Q then 1 else 0 := by
  unfold bit
  rw [← p.hits_iff hn] at hq
  split
  · next h => rw [Nat.div_eq_of_lt (show 1 < p.hits+1 by have := hq.mp h; omega)]
  · next h => rw [show p.hits = 0 by have := mt hq.mpr h;omega]

end Form

abbrev M := Matrix F F ℂ
abbrev U := ↥(Matrix.unitaryGroup F ℂ)

/- Work directly with matrices throughout the proof. The final application
   is by definitional equality with the statement in the imported file. -/
def overlapMatrix (A B : U) : M := star (A:M) * (B:M)

def uniform (A B : U) := ∀ i j : F,
  ‖overlapMatrix A B i j‖^2 = ((15:ℕ):ℝ)⁻¹

lemma uniform.symm {A B : U} (h : uniform A B) : uniform B A := by
  intro i j
  have hs : overlapMatrix B A = star (overlapMatrix A B) := by
    rw [overlapMatrix,overlapMatrix,star_mul,star_star]
  rw [hs,Matrix.star_apply,norm_star]
  exact h j i

def compatible {k : ℕ} (B : Fin k → U) := Pairwise fun a b => uniform (B a) (B b)

def feasible (k : ℕ) := ∃ B : Fin k → U, compatible B

def flat (A : M) := ∀ i j, ‖A i j‖^2 = (15 : ℝ)⁻¹

lemma standard (V : U) : uniform (1 : U) V ↔ flat (V:M) := by
  simp [uniform,overlapMatrix,flat]

/- Rotate by the adjoint of the first basis. -/
lemma normalize {k : ℕ} : feasible (k+1) ↔
    ∃ B : Fin k → U, compatible B ∧ ∀ a, flat (B a : M) := by
  constructor
  · rintro ⟨C,hC⟩
    let A := (C 0 : M)
    have ha : A * star A = 1 := Matrix.mem_unitaryGroup_iff.mp (C 0).property
    let B : Fin k → U := fun a => ⟨star A * (C a.succ : M), by
      rw [Matrix.mem_unitaryGroup_iff',star_mul,star_star,Matrix.mul_assoc,
        ← Matrix.mul_assoc A,ha,one_mul]
      exact Matrix.mem_unitaryGroup_iff'.mp (C a.succ).property⟩
    refine ⟨B,?_,?_⟩
    · intro a b hab i j
      change ‖(star (star A * (C a.succ : M)) * (star A * (C b.succ : M))) i j‖^2 = _
      rw [star_mul,star_star,Matrix.mul_assoc,← Matrix.mul_assoc A,ha,one_mul]
      exact hC (Fin.succ_injective k |>.ne hab) i j
    intro a i j
    have h := hC (Fin.succ_ne_zero a).symm i j
    rw [Nat.cast_ofNat] at h
    exact h
  rintro ⟨B,hB,hf⟩
  refine ⟨Fin.cases 1 B,?_⟩
  intro a b hab
  cases a using Fin.cases with
  | zero =>
    cases b using Fin.cases with
    | zero => exact (hab rfl).elim
    | succ j => exact (standard _).mpr (hf j)
  | succ i =>
    cases b using Fin.cases with
    | zero => exact ((standard _).mpr (hf i)).symm
    | succ j => exact hB (fun h => hab (congrArg Fin.succ h))

namespace Form

omit [Fintype ι] [DecidableEq ι] in
lemma val_sum {n : ℕ} (x : ι → ℝ) (f : Fin n → Form ι) :
    (sumF f).val x = ∑ i, (f i).val x := by
  induction n with
  | zero => simp [sumF,combineAll,val]
  | succ n ih =>
    rw [Fin.sum_univ_succ,← ih (fun i => f i.succ)]
    simp only [sumF, List.ofFn_succ,combineAll,val]

end Form

open Form

namespace Data15
variable {k : ℕ}

def mat (x : Ind k → ℝ) (a : Fin k) : M :=
  Matrix.of fun i j => ⟨x (a,i,j,false), x (a,i,j,true)⟩

lemma overlap (x : Ind k → ℝ) (a b : Fin k) (i j : F) :
    ((star (mat x a) * mat x b) i j).re = (realPart a b i j).val x ∧
    ((star (mat x a) * mat x b) i j).im = (imagPart a b i j).val x := by
  simp [Matrix.mul_apply,Matrix.star_apply,Complex.re_sum,Complex.im_sum,
    mat,Complex.mul_re,Complex.mul_im,realPart,imagPart,val_sum,val,sub_eq_add_neg]

lemma level_val (x : Ind k → ℝ) (p q : Pol k) (z : ℂ)
    (hp : z.re = p.val x) (hq : z.im = q.val x) :
    (level p q).val x = (15 * ‖z‖^2 - 1)^2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,hp,hq]
  simp [level,Form.sq,val,sub_eq_add_neg,pow_two]

lemma local_val (x : Ind k → ℝ) (a : Fin k) (i j : F) :
    (localTerm a i j).val x = (15 * ‖mat x a i j‖^2 - 1)^2 :=
  level_val _ _ _ _ rfl rfl

lemma pair_val (x : Ind k → ℝ) (a b : Fin k) (i j : F) :
    (pairTerm a b i j).val x = if a=b then
      ‖(star (mat x a) * mat x b) i j - (1:M) i j‖^2
      else (15 * ‖(star (mat x a) * mat x b) i j‖^2 - 1)^2 := by
  obtain ⟨hp,hq⟩ := overlap x a b i j
  unfold pairTerm
  by_cases h : a=b
  · rw [if_pos h,if_pos h,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    rw [Complex.sub_re,Complex.sub_im,hp,hq, Matrix.one_apply]
    split <;> simp [Form.sq,val,sub_eq_add_neg]
  · simp only [if_neg h];exact level_val _ _ _ _ hp hq

lemma sumZero {n : ℕ} (f : Fin n → ℝ) (h : ∀ i, 0 ≤ f i) :
    (∑ i, f i) = 0 ↔ ∀ i, f i = 0 := by
  simpa using Finset.sum_eq_zero_iff_of_nonneg (s:=Finset.univ) (f:=f) (fun i _ => h i)

lemma pair_nn (x : Ind k → ℝ) (a b : Fin k) (i j : F) :
    0 ≤ (pairTerm a b i j).val x := by rw [pair_val]; split <;> exact sq_nonneg _

lemma local_nn (x : Ind k → ℝ) (a : Fin k) (i j : F) :
    0 ≤ (localTerm a i j).val x := by rw [local_val];exact sq_nonneg _

lemma total_nn (x : Ind k → ℝ) (a : Fin k) (i j : F) :
    0 ≤ (localTerm a i j).val x + ∑ b, (pairTerm a b i j).val x :=
  add_nonneg (local_nn ..) (Finset.sum_nonneg fun _ _ => pair_nn ..)

lemma loss_nn (x : Ind k → ℝ) : 0 ≤ (loss k).val x := by
  simp only [loss,val_sum,val]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => total_nn ..

lemma loss_zero (x : Ind k → ℝ) : (loss k).val x = 0 ↔
    ∀ a i j, (localTerm a i j).val x = 0 ∧ ∀ b, (pairTerm a b i j).val x = 0 := by
  simp only [loss,val_sum,val]
  rw [sumZero _ (fun _ => Finset.sum_nonneg fun _ _ =>
     Finset.sum_nonneg fun _ _ => total_nn ..)]
  refine forall_congr' fun a => ?_
  rw [sumZero _ (fun _ => Finset.sum_nonneg fun _ _ => total_nn ..)]
  refine forall_congr' fun i => ?_
  rw [sumZero _ (total_nn x a i)]
  refine forall_congr' fun j => ?_
  rw [add_eq_zero_iff_of_nonneg (local_nn ..) (Finset.sum_nonneg fun _ _ => pair_nn ..),
    sumZero _ (fun _ => pair_nn ..)]

lemma eqTarget (z : ℂ) : (15 * ‖z‖^2 - 1)^2 = 0 ↔ ‖z‖^2 = (15:ℝ)⁻¹ := by
  rw [sq_eq_zero_iff]; constructor <;> intro h <;> linarith

lemma decode {x : Ind k → ℝ} (h : (loss k).val x = 0) : feasible (k+1) := by
  rw [loss_zero] at h
  have hu (a : Fin k) : mat x a ∈ Matrix.unitaryGroup F ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j : 1
    have hh := (h a i j).2 a
    rwa [pair_val,if_pos rfl,sq_eq_zero_iff,norm_eq_zero,sub_eq_zero] at hh
  refine normalize.mpr ⟨fun a => ⟨mat x a,hu a⟩,?_,?_⟩
  · intro a b hab i j
    have hh := (h a i j).2 b
    rw [pair_val,if_neg hab,eqTarget] at hh
    rw [Nat.cast_ofNat]
    exact hh
  intro a i j
  have hh := (h a i j).1
  rw [local_val,eqTarget] at hh
  exact hh

def encode (B : Fin k → U) : Ind k → ℝ
  | (a,i,j,false) => ((B a : M) i j).re
  | (a,i,j,true) => ((B a : M) i j).im

lemma recover (B : Fin k → U) (a : Fin k) : mat (encode B) a = (B a : M) := by
  ext i j; rfl

theorem bridge : feasible (k+1) ↔ ∃ x ∈ cube (Ind k), (loss k).val x = 0 := by
  refine ⟨?_,fun ⟨_,_,he⟩ => decode he⟩
  intro h
  obtain ⟨B,hB,hf⟩ := normalize.mp h
  refine ⟨encode B,?_,?_⟩
  · rw [in_cube]
    rintro ⟨a,i,j,b⟩
    have h1 : ‖(B a:M) i j‖ ≤ 1 := by nlinarith [hf a i j]
    cases b
    · exact (Complex.abs_re_le_norm _).trans h1
    · exact (Complex.abs_im_le_norm _).trans h1
  rw [loss_zero]
  intro a i j
  constructor
  · rw [local_val,eqTarget,recover];exact hf a i j
  intro b
  rw [pair_val,recover,recover]
  split
  · next e =>
    subst b
    rw [Matrix.mem_unitaryGroup_iff'.mp (B a).property,sub_self,norm_zero]
    norm_num
  · next e =>
    rw [eqTarget]
    have hab := hB e i j
    rw [Nat.cast_ofNat] at hab
    exact hab

end Data15

/- Each basis contributes fourteen independent projector differences. -/
section Projectors
def proj (A : U) (i : F) : M :=
  Matrix.of fun r s => (A : M) r i * star ((A : M) s i)

def measure (A : U) (i : F) (P : M) : ℂ := (star (A:M) * P * (A:M)) i i

lemma read_proj (A B : U) (i j : F) :
    measure A i (proj B j) = ((‖overlapMatrix A B i j‖^2 : ℝ) : ℂ) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  have h : (starRingEnd ℂ) (overlapMatrix A B i j) = (star (B:M) * (A:M)) j i := by
    rw [← Complex.star_def,← Matrix.star_apply,overlapMatrix,star_mul,star_star]
  rw [h]
  unfold measure overlapMatrix
  rw [Matrix.mul_apply,Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_apply, Matrix.star_apply (B:M),Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [proj,Matrix.of_apply,mul_assoc]

def diffProj {k : ℕ} (B : Fin k → U) (a : Fin k × Fin 14) :=
  proj (B a.1) a.2.succ - proj (B a.1) 0

lemma read_diff {k : ℕ} (B : Fin k → U) (h : compatible B)
    (a b : Fin k × Fin 14) :
    measure (B a.1) a.2.succ (diffProj B b) = if a=b then 1 else 0 := by
  obtain ⟨i,r⟩ := a
  obtain ⟨j,s⟩ := b
  change measure (B i) r.succ (proj (B j) s.succ - proj (B j) 0) = _
  rw [show ∀ P Q, measure (B i) r.succ (P-Q) =
      measure (B i) r.succ P - measure (B i) r.succ Q by
        intros; simp only [measure,Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_apply]]
  rw [read_proj,read_proj]
  by_cases e : i=j
  · subst j
    have he : overlapMatrix (B i) (B i) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (B i).property
    rw [he]
    by_cases u : r=s <;> simp [Matrix.one_apply,u]
  rw [h e,h e,sub_self,if_neg (by simp [e])]

lemma upper {k : ℕ} (h : feasible k) : k ≤ 16 := by
  obtain ⟨B,hB⟩ := h
  have hi : LinearIndependent ℂ (diffProj B) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg a
    have he := congrArg (measure (B a.1) a.2.succ) hg
    have hs : ∑ b, g b * measure (B a.1) a.2.succ (diffProj B b) = 0 := by
      simpa only [measure,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
        Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,mul_zero,zero_mul,Matrix.zero_apply] using he
    simpa only [read_diff B hB,mul_ite,mul_one,mul_zero,Fintype.sum_ite_eq] using hs
  have hcard := hi.fintype_card_le_finrank
  rw [Module.finrank_matrix,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
    Module.finrank_self] at hcard
  change k * 14 ≤ 15 * 15 * 1 at hcard
  omega

end Projectors

/- Slopes 0, 1 and 2 have unit pairwise differences modulo 15. -/
namespace Chirps
abbrev Z := ZMod 15
def idx : F ≃ Z := Equiv.refl _
def psi : AddChar Z ℂ := ZMod.stdAddChar

lemma starPsi (a : Z) : star (psi a) = psi (-a) := by
  rw [Complex.star_def]
  change (starRingEnd ℂ) (ZMod.toCircle a : ℂ) = (ZMod.toCircle (-a) : ℂ)
  rw [AddChar.map_neg_eq_inv,Circle.coe_inv_eq_conj]

lemma orth (b : Z) : ∑ x : Z, psi (x*b) = if b = 0 then 15 else 0 := by
  unfold psi
  rw [AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar 15)]
  split <;> simp [ZMod.card,Z]

def Q (a b x : Z) := psi (a*x^2 + b*x)
def G (a b : Z) := ∑ x, Q a b x

lemma diff (a b c d x : Z) :
    star (Q a b x) * Q c d x = Q (c-a) (d-b) x := by
  unfold Q;rw [starPsi,← AddChar.map_add_eq_mul];congr 1;ring

lemma linearSum (b : Z) : G 0 b = if b=0 then 15 else 0 := by
  simpa only [G,Q,zero_mul,zero_add,mul_comm b] using orth b

lemma shift (a b h x : Z) :
    star (Q a b x) * Q a b (h+x) = Q a b h * psi (x*(2*a*h)) := by
  unfold Q
  rw [starPsi,← AddChar.map_add_eq_mul,← AddChar.map_add_eq_mul];congr 1;ring

lemma exactGauss (a b : Z) (ha : ∀ h : Z, h ≠ 0 → 2*a*h ≠ 0) :
    ‖G a b‖^2 = 15 := by
  have he : star (G a b) * G a b = 15 := by
    unfold G
    rw [star_sum, Finset.sum_mul]
    calc
      _ = ∑ x : Z, ∑ h : Z, star (Q a b x) * Q a b (h+x) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        exact (Equiv.sum_comp (Equiv.addRight x) (fun y => star (Q a b x) * Q a b y)).symm
      _ = ∑ h : Z, Q a b h * (if 2*a*h = 0 then (15:ℂ) else 0) := by
        rw [Finset.sum_comm]
        simp only [shift, ← Finset.mul_sum, orth]
      _ = 15 := by
        rw [Fintype.sum_eq_single (0:Z)]
        · simp [Q,AddChar.map_zero_eq_one]
        intro x hx; simp [ha x hx]
  rw [Complex.star_def,Complex.conj_mul',← Complex.ofReal_pow] at he
  exact_mod_cast he

def s : ℂ := ((Real.sqrt ((15:ℝ)⁻¹) : ℝ) : ℂ)

lemma ss : star s * s = (15:ℂ)⁻¹ := by
  unfold s
  rw [Complex.star_def,Complex.conj_ofReal,← pow_two,← Complex.ofReal_pow,
    Real.sq_sqrt (by norm_num)]
  norm_num

def A (a : Z) : M := Matrix.of fun i j => s * Q a (idx j) (idx i)

lemma cross (a b : Z) (i j : F) :
    (star (A a)* A b) i j = (15:ℂ)⁻¹ * G (b-a) (idx j-idx i) := by
  rw [Matrix.mul_apply,G,← idx.sum_comp,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.star_apply]
  simp only [A,Matrix.of_apply,star_mul]
  rw [← ss,← diff]
  ring

lemma columns (a : Z) : A a ∈ Matrix.unitaryGroup F ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j : 1
  simp only [cross,sub_self,linearSum,sub_eq_zero,idx.injective.eq_iff,Matrix.one_apply]
  by_cases e : i=j
  · subst j;norm_num
  simp [e,Ne.symm e]

lemma equal_norm (a : Z) : flat (A a) := by
  intro i j
  change ‖s * Q a (idx j) (idx i)‖^2 = _
  have h (x : Z) : ‖psi x‖ = 1 := Circle.norm_coe (ZMod.toCircle x)
  rw [norm_mul,Q,h,mul_one]
  unfold s
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (by norm_num)]

def phase (a : Fin 3) : Z := a.val

lemma unitDiff : ∀ a b : Fin 3, a ≠ b → ∀ h : Z, h ≠ 0 → 2*(phase b - phase a)*h ≠ 0 := by
  decide

lemma four : feasible 4 := by
  let B : Fin 3 → U := fun a => ⟨A (phase a),columns _⟩
  refine (normalize (k:=3)).mpr ⟨B,?_,fun a => equal_norm _⟩
  intro a b hab i j
  change ‖(star (A (phase a)) * A (phase b)) i j‖^2 = _
  rw [cross,norm_mul,mul_pow,exactGauss _ _ (unitDiff a b hab)]
  norm_num

end Chirps

lemma restrict {m n : ℕ} (h : m ≤ n) (hn : feasible n) : feasible m := by
  obtain ⟨B,hB⟩ := hn
  exact ⟨fun i => B (Fin.castLE h i),fun _ _ e => hB ((Fin.castLE_injective h).ne e)⟩

lemma count_step (n : ℕ) [Decidable (feasible (4+n+1))] :
    count (n+1) = count n + (if feasible (4+n+1) then 1 else 0) := by
  unfold count
  rw [Finset.sum_range_succ,← add_assoc]
  exact congrArg _ (Form.bit_eq _ Data15.loss_nn _ Data15.bridge)

lemma count_spec (n : ℕ) : feasible (count n) ∧ count n ≤ 4+n ∧
    ∀ m, m ≤ 4+n → feasible m → m ≤ count n := by
  classical
  induction n with
  | zero =>
    have he : count 0 = 4 := by simp only [count,Finset.range_zero,Finset.sum_empty,add_zero]
    rw [he]
    exact ⟨Chirps.four,le_rfl,fun _ h _ => h⟩
  | succ n ih =>
    obtain ⟨ha,hb,hc⟩ := ih
    rw [count_step]
    split
    · next h =>
      have h1 := hc (4+n) le_rfl (restrict (Nat.le_succ _) h)
      have h2 := Nat.le_antisymm hb h1
      rw [h2]
      exact ⟨h,le_rfl,fun _ hm _ => hm⟩
    · next h =>
      rw [add_zero]
      refine ⟨ha,by omega,fun m _ hm => hc m ?_ hm⟩
      by_contra! h'
      exact h (restrict (by omega) hm)

theorem exactCount : feasible (count 12) ∧ ∀ m, feasible m → m ≤ count 12 :=
  ⟨(count_spec 12).1,fun m h => (count_spec 12).2.2 m (upper h) h⟩

end Fifteen
end

theorem OMA.solution : OpenQuantumProblem13.mutuallyUnbiasedBases_dim15.answer = OMA.answer → type_of% @OpenQuantumProblem13.mutuallyUnbiasedBases_dim15 := by
  intro h
  rw [h]
  exact Fifteen.exactCount
