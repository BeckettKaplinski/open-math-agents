import OMAReductions.R_mo_132973_R1

/-!
Uniform upper bound for the third moment of prime pair counts
============================================================

MathOverflow 132973 by Sylvain Julien. H2 of mo-132973.R1.
Mathematics and Lean by Astra (OpenAI Codex). Computing by @JohnnyHBomb.

The bound is unconditional, including for arbitrarily distant translates
of the interval. Here F denotes the sum of the cubes of the numbers of
ordered representations as a pair of prime offsets. The constant
480^6 * 62 * exp(42) * 3^4 works from H = 2^240 onwards.

Choose y = 2^floor(log_2(H)/240), Z = y^24, N = 2H+1. A sextuple is
encoded injectively by four offsets (z,a,b,c) in the side-N cube. The
six forms are X+u and X+z-u, for u = a,b,c. For a prime p <= y let
v_p = 6/p minus the number of forms divisible by p. All six forms are
pairwise independent over the residue field, meaning each pair is
uniform on the square. The mean of v_p is zero, its second moment at
most 6/p and its absolute value at most 6. On a sextuple it equals 6/p.

For squarefree d <= Z supported on these primes sum the products v_d
and write G for the sum of the corresponding g_d = product of 6/p.
By CRT, the mean of v_d v_e over a complete cube mod lcm(d,e) vanishes
off the diagonal and is at most g_d on it. Put q = lcm(d,e). Extend
the box to the next multiple of q after adding Z^6 to each product for
positivity. The excess volume is at most 15qN^3, so each sum has upper
error at most 30 Z^8 N^3. Summing gives F G^2 <= N^4 G + 30 Z^10 N^3
<= 31 N^4 G. The factor at 1 is included.

Before imposing d <= Z the mass is P = product of (1+6/p). Its weighted
mean of log d is at most sum 6 log p/p <= 12 log y by log(y!) and
floor(y/p) >= y/(2p). Hence G >= P/2. The finite geometric prime product
dominates the harmonic sum, and 6 log((1-1/p)^(-1)) <= log(1+6/p) +
42/(p(p-1)). Thus log(y)^6 <= exp(42) P. Use log H <= 480 log y.
-/

open Finset Filter
open Real
open ArithmeticFunction hiding log
open Chebyshev
open Asymptotics
open scoped ENNReal

namespace BoxSieve

theorem euler_lower {y : ℕ} (hy : 0 < y) :
    log (y:ℝ) ≤ ∏ p ∈ y.primesLE, (1-(p:ℝ)⁻¹)⁻¹ := by
  let f : ℕ →* ℝ := (invMonoidHom : ℝ →* ℝ).comp (Nat.castRingHom ℝ).toMonoidHom
  have h {p : ℕ} (hp : p.Prime) : ‖f p‖ < 1 := by
    change ‖(p:ℝ)⁻¹‖ < 1
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have he := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := f) h (y+1)).2
  have has (a : ↥(Icc 1 y)) : a.val ∈ (y+1).smoothNumbers := by
    obtain ⟨ha,hb⟩ := mem_Icc.mp a.prop
    rw [Nat.mem_smoothNumbers']
    exact fun p _ hd => (Nat.le_of_dvd ha hd).trans_lt (by omega)
  let phi : ↥(Icc 1 y) ↪ ↥((y+1).smoothNumbers) :=
    ⟨fun a => ⟨a.val,has a⟩,fun a b he => Subtype.ext (congrArg (fun x : ↥((y+1).smoothNumbers) => x.val) he)⟩
  have hu := he.summable.sum_le_tsum ((Icc 1 y).attach.map phi)
    (fun i _ => show 0 ≤ (i.val:ℝ)⁻¹ by positivity)
  rw [sum_map] at hu
  have hu' := hu.trans_eq he.tsum_eq
  have heq : (y+1).primesBelow = y.primesLE := by
    ext i
    rw [Nat.mem_primesBelow,Nat.mem_primesLE,Nat.lt_succ_iff]
  rw [heq] at hu'
  refine (OMA.R_mo_132973_R1.Centres.harmonic_lower hy).trans ?_
  rw [← sum_attach]
  exact hu'

theorem error_sum (y : ℕ) :
    ∑ p ∈ y.primesLE, (((p:ℝ)-1)⁻¹-(p:ℝ)⁻¹) ≤ 1 := by
  have sub : y.primesLE ⊆ Icc 2 y := fun p hp =>
    mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.two_le,(Nat.mem_primesLE.mp hp).1⟩
  refine le_trans (sum_le_sum_of_subset_of_nonneg sub ?_) ?_
  · intro p hp _
    have h : (2:ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp hp).1
    rw [← one_div, ← one_div (p:ℝ)]
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) (by linarith))
  rw [← Ico_add_one_right_eq_Icc]
  rcases lt_or_ge (y+1) 2 with hy|hy
  · simp [Ico_eq_empty_of_le hy.le]
  have e := sum_Ico_sub (fun i : ℕ => -((i:ℝ)-1)⁻¹) hy
  simp only [Nat.cast_add, Nat.cast_one,Nat.cast_ofNat,add_sub_cancel_right,neg_sub_neg] at e
  rw [e]
  norm_num

theorem euler_term (x : ℝ) (hx : 2 ≤ x) :
    6 * log (1-x⁻¹)⁻¹ ≤ log (1+6/x) + 42*((x-1)⁻¹-x⁻¹) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x-1 := by linarith
  have hx6 : 0 < x+6 := by linarith
  have h := log_le_sub_one_of_pos
    (show 0 < (1-x⁻¹)⁻¹ by exact inv_pos.mpr (sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))))
  have h' := one_sub_inv_le_log_of_pos (show 0 < 1+6/x by positivity)
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 6)).trans
    (le_trans ?_ (add_le_add_left h' _))
  rw [show (1-x⁻¹)⁻¹-1 = 1/(x-1) by field_simp; ring,
    show 1-(1+6/x)⁻¹ = 6/(x+6) by field_simp; ring]
  field_simp
  linarith

end BoxSieve

namespace BoxSieve

theorem factorial_column {y p : ℕ} (hp : p ∈ y.primesLE) :
    (y:ℝ)*log p/p ≤ 2 * ∑ d ∈ Icc 1 y, if p*d ≤ y then log p else 0 := by
  obtain ⟨hpy,hp⟩ := Nat.mem_primesLE.mp hp
  have hp0 := hp.pos
  have hf : (Icc 1 y).filter (fun d => p*d ≤ y) = Icc 1 (y/p) := by
    ext d
    simp only [mem_filter,mem_Icc,Nat.le_div_iff_mul_le hp0]
    rw [mul_comm]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h =>
      ⟨⟨h.1,(Nat.le_mul_of_pos_right _ hp0).trans h.2⟩,h.2⟩⟩
  rw [← sum_filter,hf,sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
  have hlow : 1 ≤ y/p := (Nat.le_div_iff_mul_le hp0).mpr (by simpa)
  have he : (y:ℝ) ≤ 2 * (↑(y/p):ℝ) * p := by
    have hva := Nat.mod_add_div y p
    have hvb := Nat.mod_lt y hp0
    have hv := Nat.mul_le_mul_right p hlow
    rw [one_mul] at hv
    exact_mod_cast (show y ≤ 2 * (y/p) * p by nlinarith)
  apply (div_le_iff₀ (by positivity : 0 < (p:ℝ))).mpr
  linarith only [mul_le_mul_of_nonneg_right he (log_nonneg (x := (p:ℝ)) (by exact_mod_cast hp.one_le))]

theorem factorial_row {y d : ℕ} (hd : d ∈ Icc 1 y) :
    ∑ p ∈ y.primesLE, (if p*d ≤ y then log p else 0) ≤ psi ((y:ℝ)/d) := by
  have hd0 : 0 < d := (mem_Icc.mp hd).1
  rw [← sum_filter, OMA.R_mo_132973_R1.Centres.psi_layer]
  have sub : y.primesLE.filter (fun p => p*d ≤ y) ⊆ Icc 1 (y/d) := by
    intro p hp
    obtain ⟨hh,h⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hh).2.one_le,(Nat.le_div_iff_mul_le hd0).mpr h⟩
  exact le_trans (le_of_eq (sum_congr rfl (fun p hp =>
    (vonMangoldt_apply_prime (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2).symm)))
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => vonMangoldt_nonneg))

theorem log_mass {y : ℕ} (hy : 0 < y) :
    ∑ p ∈ y.primesLE, 6/(p:ℝ)*log p ≤ 12*log y := by
  apply le_of_mul_le_mul_left _ (show 0 < (y:ℝ) by positivity)
  rw [mul_sum]
  calc
    _ = 6*(∑ p ∈ y.primesLE, (y:ℝ)*log p/p) := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ 6*∑ p ∈ y.primesLE, 2 * ∑ d ∈ Icc 1 y, if p*d ≤ y then log p else 0 :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun _ hp => factorial_column hp)) (by norm_num)
    _ = 12 * ∑ d ∈ Icc 1 y, ∑ p ∈ y.primesLE, if p*d ≤ y then log p else 0 := by
      rw [← mul_sum,sum_comm]; ring
    _ ≤ 12 * ((y:ℝ)*log y) :=
      mul_le_mul_of_nonneg_left
        ((sum_le_sum fun _ hd => factorial_row hd).trans (OMA.R_mo_132973_R1.Centres.factorial_upper y)) (by norm_num)
    _ = _ := by ring

end BoxSieve

namespace BoxSieve

theorem euler_final {y : ℕ} (hy : 1 < y) :
    (log (y:ℝ))^6 ≤ exp 42 * ∏ p ∈ y.primesLE, (1+6/(p:ℝ)) := by
  have hp (p) (h : p ∈ y.primesLE) : 2 ≤ (p:ℝ) :=
    by exact_mod_cast (Nat.mem_primesLE.mp h).2.two_le
  have he (p) (h : p ∈ y.primesLE) : 0 < (1-(p:ℝ)⁻¹)⁻¹ :=
    inv_pos.mpr (sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith [hp p h])))
  have hw (p) (h : p ∈ y.primesLE) : 0 < 1+6/(p:ℝ) := by positivity
  have hl := log_pos (show 1 < (y:ℝ) by exact_mod_cast hy)
  apply le_trans (pow_le_pow_left₀ hl.le (euler_lower (by omega)) 6)
  apply (log_le_log_iff (pow_pos (prod_pos he) 6) (mul_pos (exp_pos _) (prod_pos hw))).mp
  rw [log_pow,log_mul (exp_pos _).ne' (prod_pos hw).ne', log_exp,
    Real.log_prod (fun p h => (he p h).ne'), Real.log_prod (fun p h => (hw p h).ne')]
  push_cast
  have h := sum_le_sum (s := y.primesLE) (fun p h => euler_term (p:ℝ) (hp p h))
  rw [← mul_sum, sum_add_distrib, ← mul_sum] at h
  linarith [error_sum y]

theorem weighted_subsets (S : Finset ℕ) (g a : ℕ → ℝ)
    (hg : ∀ p ∈ S, 0 ≤ g p) (ha : ∀ p ∈ S, 0 ≤ a p) :
    (∑ t ∈ S.powerset, (∏ p ∈ t, g p) * ∑ p ∈ t, a p) ≤
      (∏ p ∈ S, (1+g p)) * ∑ p ∈ S, g p * a p := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    have hx' := hg x (mem_insert_self x S)
    have hxa := ha x (mem_insert_self x S)
    have hs := ih (fun p h => hg p (mem_insert_of_mem h)) (fun p h => ha p (mem_insert_of_mem h))
    rw [sum_powerset_insert hx, prod_insert hx, sum_insert hx]
    have h2 : (∑ t ∈ S.powerset, (∏ p ∈ insert x t, g p) * ∑ p ∈ insert x t, a p) =
        g x*a x*(∏ p ∈ S, (1+g p)) + g x*(∑ t ∈ S.powerset, (∏ p ∈ t, g p)*∑ p ∈ t, a p) := by
      rw [prod_one_add,mul_sum,mul_sum,← sum_add_distrib]
      refine sum_congr rfl ?_
      intro t ht
      have hm := notMem_mono (mem_powerset.mp ht) hx
      rw [prod_insert hm,sum_insert hm]
      ring
    rw [h2]
    have hn : 0 ≤ ∏ p ∈ S, (1+g p) :=
      prod_nonneg fun p h => by have := hg p (mem_insert_of_mem h); positivity
    linarith only [hs, mul_le_mul_of_nonneg_left hs hx', mul_nonneg
      (mul_nonneg (sq_nonneg (g x)) hxa) hn]

end BoxSieve

namespace BoxSieve

theorem primes_of_mem {y Z : ℕ} {s : Finset ℕ} (hs : s ∈ (y.primesLE.powerset.filter fun s => (∏ p ∈ s, p) ≤ Z)) :
    ∀ p ∈ s, p.Prime :=
  fun _ hp => (Nat.mem_primesLE.mp (mem_powerset.mp (mem_filter.mp hs).1 hp)).2

theorem disc_card (y Z : ℕ) :
    (y.primesLE.powerset.filter fun s => (∏ p ∈ s, p) ≤ Z).card ≤ Z := by
  apply le_trans _ (show (Icc 1 Z).card ≤ Z by simp)
  apply card_le_card_of_injOn (fun s => ∏ p ∈ s, p)
  · intro s hs
    exact mem_Icc.mpr ⟨prod_pos (fun p hp => (primes_of_mem hs p hp).pos),
      (mem_filter.mp hs).2⟩
  · intro s hs t ht h
    exact (Nat.primeFactors_prod (primes_of_mem hs)).symm.trans
      ((congrArg Nat.primeFactors h).trans (Nat.primeFactors_prod (primes_of_mem ht)))

theorem disc_one {y Z : ℕ} (hz : 0 < Z) :
    let g := fun s : Finset ℕ => ∏ p ∈ s, (6/(p:ℝ))
    1 ≤ ∑ s ∈ (y.primesLE.powerset.filter fun s => (∏ p ∈ s, p) ≤ Z), g s := by
  intro g
  have hem : ∅ ∈ (y.primesLE.powerset.filter fun s => (∏ p ∈ s, p) ≤ Z) :=
    mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simpa using (show 1 ≤ Z from hz)⟩
  rw [show (1:ℝ)=g ∅ by simp [g]]
  exact single_le_sum (f := g) (fun _ _ => prod_nonneg fun _ _ => by positivity) hem

theorem disc_mass {y Z : ℕ} (hy : 1 < y) (hz : y^24 ≤ Z) :
    let g := fun s : Finset ℕ => ∏ p ∈ s, (6/(p:ℝ))
    (log (y:ℝ))^6 ≤ (2*exp 42) * ∑ s ∈ (y.primesLE.powerset.filter fun s => (∏ p ∈ s, p) ≤ Z), g s := by
  intro g
  let P := ∏ p ∈ y.primesLE, (1+6/(p:ℝ))
  let S := y.primesLE.powerset
  let d := fun s : Finset ℕ => ∏ p ∈ s, p
  let T := S.filter fun s => d s ≤ Z
  let U := S.filter fun s => ¬ d s ≤ Z
  have he : P = ∑ s ∈ S, g s := prod_one_add _
  have hs : (∑ s ∈ T, g s) + (∑ s ∈ U, g s) = P :=
    (sum_filter_add_sum_filter_not S _ g).trans he.symm
  have hnn (s : Finset ℕ) : 0 ≤ g s := prod_nonneg fun _ _ => by positivity
  have hp : 0 ≤ P := he.symm ▸ sum_nonneg fun _ _ => hnn _
  have hl := log_pos (show 1 < (y:ℝ) by exact_mod_cast hy)
  have hlog (p) (hh : p ∈ y.primesLE) : 0 ≤ log (p:ℝ) :=
    log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hh).2.one_le)
  have hbig (s : Finset ℕ) (hh : s ∈ U) :
      24 * log (y:ℝ) ≤ ∑ p ∈ s, log (p:ℝ) := by
    obtain ⟨hh,hlt⟩ := mem_filter.mp hh
    have h1 : y^24 ≤ d s := hz.trans (le_of_not_ge hlt)
    have h2 := log_le_log (x := ((y:ℝ)^24)) (y := (d s:ℝ)) (by positivity)
      (by exact_mod_cast h1)
    unfold d at h2
    rw [log_pow, Nat.cast_prod, Real.log_prod (fun p hp => Nat.cast_ne_zero.mpr
      (Nat.mem_primesLE.mp (mem_powerset.mp hh hp)).2.ne_zero)] at h2
    exact_mod_cast h2
  have htail : (∑ s ∈ U, g s) * (24 * log (y:ℝ)) ≤ P * (12 * log y) := calc
    _ = ∑ s ∈ U, g s * (24 * log (y:ℝ)) := sum_mul _ _ _
    _ ≤ ∑ s ∈ U, g s * ∑ p ∈ s, log (p:ℝ) :=
      sum_le_sum fun s hh => mul_le_mul_of_nonneg_left (hbig s hh) (hnn _)
    _ ≤ ∑ s ∈ S, g s * ∑ p ∈ s, log (p:ℝ) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun s h _ =>
        mul_nonneg (hnn s) (sum_nonneg fun p h' => hlog p (mem_powerset.mp h h')))
    _ ≤ P * ∑ p ∈ y.primesLE, 6/(p:ℝ)*log p :=
      weighted_subsets y.primesLE (fun p => 6/(p:ℝ)) (fun p => log (p:ℝ))
        (fun _ _ => by positivity) hlog
    _ ≤ _ := mul_le_mul_of_nonneg_left (log_mass (by omega)) hp
  have hu : P ≤ 2 * ∑ s ∈ T, g s := by
    apply le_of_mul_le_mul_right _ hl
    linarith only [htail,congrArg (fun z => z * log (y:ℝ)) hs]
  refine (euler_final hy).trans ?_
  change exp 42 * P ≤ 2 * exp 42 * ∑ s ∈ T, g s
  linarith only [mul_le_mul_of_nonneg_left hu (exp_pos 42).le]

end BoxSieve

namespace BoxSieve

/-- Lattice points of a four-dimensional half-open cube. -/
def box (q : ℕ) : Finset (Fin 4 → ℕ) :=
  Fintype.piFinset fun _ => range q

theorem mem_box {x : Fin 4 → ℕ} {q : ℕ} : x ∈ box q ↔ ∀ i, x i < q := by
  simp [box,Fintype.mem_piFinset]

theorem card_box (q : ℕ) : (box q).card = q^4 := by
  simp [box,Fintype.card_piFinset]

theorem box_sum (q : ℕ) (f : (Fin 4 → ℕ) → ℝ) :
    ∑ x ∈ box q, f x =
    ∑ z ∈ range q, ∑ a ∈ range q, ∑ b ∈ range q, ∑ c ∈ range q, f ![z,a,b,c] := by
  let S : Finset (ℕ × ℕ × ℕ × ℕ) := range q ×ˢ range q ×ˢ range q ×ˢ range q
  have h : ∑ x ∈ box q, f x =
      ∑ t ∈ S, f ![t.1,t.2.1,t.2.2.1,t.2.2.2] := by
    refine sum_bij' (fun x _ => (x 0,x 1,x 2,x 3)) (fun t _ => ![t.1,t.2.1,t.2.2.1,t.2.2.2])
      ?_ ?_ ?_ ?_ ?_
    · intro x hx
      have g := mem_box.mp hx
      exact mem_product.mpr ⟨mem_range.mpr (g _),mem_product.mpr ⟨mem_range.mpr (g _),
        mem_product.mpr ⟨mem_range.mpr (g _),mem_range.mpr (g _)⟩⟩⟩
    · rintro ⟨z,a,b,c⟩ ht
      simp only [S,mem_product,mem_range] at ht
      apply mem_box.mpr
      intro i
      fin_cases i <;> simp <;> tauto
    · intro x _
      funext i
      fin_cases i <;> rfl
    · rintro ⟨_,_,_,_⟩ _; rfl
    · intro x _
      congr 1
      funext i
      fin_cases i <;> rfl
  simpa only [S,sum_product] using h

def periodicBox (q : ℕ) (f : (Fin 4 → ℕ) → ℝ) : Prop :=
  ∀ x y, (∀ i, x i ≡ y i [MOD q]) → f x = f y

theorem crt_product {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (co : m.Coprime n)
    {f g : (Fin 4 → ℕ) → ℝ} (hf : periodicBox m f) (hg : periodicBox n g) :
    ∑ x ∈ box (m*n), f x * g x = (∑ a ∈ box m, f a) * ∑ b ∈ box n, g b := by
  rw [sum_mul_sum, ← sum_product (box m) (box n) (fun t => f t.1 * g t.2)]
  refine sum_bij' (fun x _ => (fun i => x i % m,fun i => x i % n))
    (fun t _ i => (Nat.chineseRemainder co (t.1 i) (t.2 i)).val) ?_ ?_ ?_ ?_ ?_
  · intro x _
    exact mem_product.mpr ⟨mem_box.mpr (fun _ => Nat.mod_lt _ hm),
      mem_box.mpr (fun _ => Nat.mod_lt _ hn)⟩
  · intro t _
    exact mem_box.mpr fun _ => Nat.chineseRemainder_lt_mul co _ _ hm.ne' hn.ne'
  · intro x hx
    funext i
    exact ((Nat.chineseRemainder_modEq_unique co (Nat.mod_modEq (x i) m).symm
      (Nat.mod_modEq (x i) n).symm).eq_of_lt_of_lt (mem_box.mp hx i)
        (Nat.chineseRemainder_lt_mul co _ _ hm.ne' hn.ne')).symm
  · intro t ht
    obtain ⟨ha,hb⟩ := mem_product.mp ht
    apply Prod.ext
    · funext i
      exact Eq.trans ((Nat.chineseRemainder co (t.1 i) (t.2 i)).prop.1 :
        _ % m = _ % m) (Nat.mod_eq_of_lt (mem_box.mp ha i))
    · funext i
      exact Eq.trans ((Nat.chineseRemainder co (t.1 i) (t.2 i)).prop.2 :
        _ % n = _ % n) (Nat.mod_eq_of_lt (mem_box.mp hb i))
  · intro x _
    exact congrArg₂ (· * ·) (hf _ _ (fun _ => (Nat.mod_modEq _ _).symm))
      (hg _ _ (fun _ => (Nat.mod_modEq _ _).symm))

theorem tile {q m : ℕ} (hq : 0 < q) {f : (Fin 4 → ℕ) → ℝ} (hf : periodicBox q f) :
    ∑ x ∈ box (q*m), f x = (m:ℝ)^4 * ∑ a ∈ box q, f a := by
  rw [show (m:ℝ)^4 = ((box m).card:ℝ) by rw [card_box,Nat.cast_pow],
    ← nsmul_eq_mul,← sum_const,← sum_product_right (box q) (box m) (fun t => f t.1)]
  refine sum_bij' (fun x _ => (fun i => x i % q,fun i => x i / q))
    (fun t _ i => t.1 i + q * t.2 i) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    exact mem_product.mpr ⟨mem_box.mpr (fun _ => Nat.mod_lt _ hq),
      mem_box.mpr (fun i => (Nat.div_lt_iff_lt_mul hq).mpr
        (by rw [mul_comm]; exact mem_box.mp hx i))⟩
  · intro t ht
    obtain ⟨ha,hb⟩ := mem_product.mp ht
    apply mem_box.mpr
    intro i
    have h := Nat.mul_le_mul_left q (show t.2 i + 1 ≤ m from mem_box.mp hb i)
    rw [mul_add,mul_one] at h
    have := mem_box.mp ha i
    omega
  · intro x _
    funext i
    exact Nat.mod_add_div _ _
  · intro t ht
    obtain ⟨ha,hb⟩ := mem_product.mp ht
    apply Prod.ext
    · funext i; simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (mem_box.mp ha i)]
    · funext i; simp only [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt (mem_box.mp ha i),zero_add]
  · exact fun x _ => hf _ _ fun _ => (Nat.mod_modEq _ _).symm

end BoxSieve

namespace BoxSieve

theorem power_edge {x y : ℝ} (hy : 0 ≤ y) (h : y ≤ x) :
    (x+y)^4 ≤ x^4+15*y*x^3 := by
  have hx := hy.trans h
  have e1 : x^2*y^2 ≤ x^3*y := by
    linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ x^2*y by positivity)]
  have e2 : x*y^3 ≤ x^2*y^2 := by
    linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ x*y^2 by positivity)]
  have e3 : y^4 ≤ x*y^3 := by
    linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ y^3 by positivity)]
  linarith

theorem edge {q N : ℕ} (hq : 0 < q) (hle : q ≤ N)
    {f : (Fin 4 → ℕ) → ℝ} (hf : periodicBox q f)
    {a L : ℝ} (ha : 0 ≤ a) (hb : a ≤ L) (hl : ∀ x, -L ≤ f x)
    (hm : ∑ x ∈ box q, f x ≤ (q:ℝ)^4 * a) :
    ∑ x ∈ box N, f x ≤ (N:ℝ)^4*a + 30*L*q*(N:ℝ)^3 := by
  let m := N/q+1
  have hm1 : N ≤ q*m := by
    have := Nat.mod_add_div N q
    have := Nat.mod_lt N hq
    unfold m
    rw [mul_add,mul_one]
    omega
  have hm2 : q*m ≤ N+q := by
    unfold m
    rw [mul_add,mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  have hsub : box N ⊆ box (q*m) := fun _ hx =>
    mem_box.mpr fun i => (mem_box.mp hx i).trans_le hm1
  have h : (∑ x ∈ box N, (f x+L)) ≤ ∑ x ∈ box (q*m), (f x+L) :=
    sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => by linarith [hl x]
  simp only [sum_add_distrib,sum_const,card_box,nsmul_eq_mul,Nat.cast_pow,
    Nat.cast_mul] at h
  rw [tile hq hf] at h
  have hv : ((q:ℝ)*m)^4 ≤ (N:ℝ)^4+15*q*(N:ℝ)^3 :=
    (pow_le_pow_left₀ (by positivity) (show (q:ℝ)*m ≤ (N:ℝ)+q by exact_mod_cast hm2) 4).trans (power_edge (by positivity) (by exact_mod_cast hle))
  have hw : 0 ≤ L := ha.trans hb
  linarith only [h, mul_le_mul_of_nonneg_left hm (show 0 ≤ (m:ℝ)^4 by positivity),
    mul_le_mul_of_nonneg_right hv (add_nonneg ha hw),
    mul_le_mul_of_nonneg_left hb (show 0 ≤ (q:ℝ)*N^3 by positivity)]

end BoxSieve

namespace BoxSieve

variable {v : ℕ → (Fin 4 → ℕ) → ℝ}

theorem tensor_period {s : Finset ℕ} (h : ∀ p ∈ s, periodicBox p (v p)) :
    periodicBox (∏ p ∈ s, p) (fun x => ∏ p ∈ s, v p x) := by
  intro x x' he
  exact prod_congr rfl fun p hp => h p hp x x'
    fun i => Nat.ModEq.of_dvd (dvd_prod_of_mem (fun p => p) hp) (he i)

theorem tensor_box {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime)
    (h : ∀ p ∈ s, periodicBox p (v p)) :
    ∑ x ∈ box (∏ p ∈ s, p), ∏ p ∈ s, v p x =
      ∏ p ∈ s, ∑ u ∈ box p, v p u := by
  induction s using Finset.induction_on with
  | empty => simp [card_box]
  | @insert p s hp ih =>
    have hs' : ∀ a ∈ s, a.Prime := fun a ha => hs a (mem_insert_of_mem ha)
    have h' : ∀ a ∈ s, periodicBox a (v a) := fun a ha => h a (mem_insert_of_mem ha)
    have pp := hs p (mem_insert_self _ _)
    have co : Nat.Coprime p (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq => (Nat.coprime_primes pp (hs' q hq)).mpr
        (by rintro rfl; contradiction)
    simp only [prod_insert hp]
    rw [← ih hs' h']
    exact crt_product pp.pos (prod_pos fun q hq => (hs' q hq).pos) co
      (h p (mem_insert_self _ _)) (tensor_period h')

theorem on_union {s t : Finset ℕ} (ht : s ⊆ t) (f : ℕ → ℝ) :
    (∏ p ∈ t, if p ∈ s then f p else 1) = ∏ p ∈ s, f p := by
  rw [← prod_filter]
  congr 1
  ext p
  simp only [mem_filter]
  exact and_iff_right_of_imp fun h => ht h

theorem off_diagonal {s t : Finset ℕ} (hu : ∀ p ∈ s ∪ t, p.Prime)
    (h : ∀ p ∈ s ∪ t, periodicBox p (v p))
    (hm : ∀ p ∈ s ∪ t, ∑ x ∈ box p, v p x = 0) (hne : s ≠ t) :
    ∑ x ∈ box (∏ p ∈ s ∪ t, p), (∏ p ∈ s, v p x) * (∏ p ∈ t, v p x) = 0 := by
  let w := fun p x => (if p ∈ s then v p x else 1)*(if p ∈ t then v p x else 1)
  have hw (p) (hp : p ∈ s ∪ t) : periodicBox p (w p) := by
    intro x y hxy
    simp only [w,h p hp x y hxy]
  have he (x) : (∏ p ∈ s, v p x)*(∏ p ∈ t, v p x) = ∏ p ∈ s ∪ t, w p x := by
    simp only [w,prod_mul_distrib,
      on_union (subset_union_left (s₁ := s) (s₂ := t)),
      on_union (subset_union_right (s₁ := s) (s₂ := t))]
  simp_rw [he]
  rw [tensor_box hu hw]
  by_cases hs : s ⊆ t
  · obtain ⟨p,hp,hp'⟩ := not_subset.mp (show ¬ t ⊆ s from fun h => hne (Subset.antisymm hs h))
    have hu := mem_union_right s hp
    exact prod_eq_zero hu (by simp only [w,if_pos hp,if_neg hp',one_mul]; exact hm _ hu)
  · obtain ⟨p,hp,hp'⟩ := not_subset.mp hs
    have hu := mem_union_left t hp
    exact prod_eq_zero hu (by simp only [w,if_pos hp,if_neg hp',mul_one]; exact hm _ hu)

theorem diagonal {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime)
    (h : ∀ p ∈ s, periodicBox p (v p))
    (hm : ∀ p ∈ s, ∑ x ∈ box p, v p x * v p x ≤ (p:ℝ)^4 * (6/(p:ℝ))) :
    ∑ x ∈ box (∏ p ∈ s, p), (∏ p ∈ s, v p x) * (∏ p ∈ s, v p x) ≤
      (↑(∏ p ∈ s, p):ℝ)^4 * ∏ p ∈ s, (6/(p:ℝ)) := by
  have he (p) (hp : p ∈ s) : periodicBox p (fun x => v p x*v p x) :=
    fun x y hxy => by simp only [h p hp x y hxy]
  simp_rw [← prod_mul_distrib]
  rw [tensor_box (v := fun p x => v p x * v p x) hs he, Nat.cast_prod,
    ← prod_pow,← prod_mul_distrib]
  exact prod_le_prod (fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _) hm

end BoxSieve

namespace BoxSieve

variable {y Z N : ℕ} {s t : Finset ℕ} {v : ℕ → (Fin 4 → ℕ) → ℝ}

theorem union_small (hs : s ∈ (y.primesLE.powerset.filter fun s => (∏ p ∈ s, p) ≤ Z)) (ht : t ∈ (y.primesLE.powerset.filter fun s => (∏ p ∈ s, p) ≤ Z)) :
    (∏ p ∈ s ∪ t, p) ≤ Z^2 := by
  have hi : 0 < ∏ p ∈ s ∩ t, p :=
    prod_pos fun p h => (primes_of_mem hs _ (mem_inter.mp h).1).pos
  calc
    _ ≤ (∏ p ∈ s ∪ t, p) * ∏ p ∈ s ∩ t, p := Nat.le_mul_of_pos_right _ hi
    _ = (∏ p ∈ s, p)*(∏ p ∈ t, p) := prod_union_inter
    _ ≤ _ := by rw [sq]; exact Nat.mul_le_mul (mem_filter.mp hs).2 (mem_filter.mp ht).2

theorem prod_bound (hs : s ∈ (y.primesLE.powerset.filter fun s => (∏ p ∈ s, p) ≤ Z)) (f : ℕ → ℝ)
    (hh : ∀ p ∈ s, |f p| ≤ 6) : |∏ p ∈ s, f p| ≤ (Z:ℝ)^3 := by
  rw [abs_prod]
  calc
    _ ≤ ∏ p ∈ s, (p:ℝ)^3 := by
      refine prod_le_prod (fun _ _ => abs_nonneg _) (fun p hp => (hh p hp).trans ?_)
      exact le_trans (by norm_num : (6:ℝ) ≤ 2^3)
        (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast (primes_of_mem hs p hp).two_le) _)
    _ ≤ _ := by
      rw [prod_pow,← Nat.cast_prod]
      gcongr
      exact (mem_filter.mp hs).2

theorem pair_sum (hz : 0 < Z) (hn : Z^2 ≤ N)
    (hp : ∀ p ∈ y.primesLE, periodicBox p (v p))
    (hb : ∀ p ∈ y.primesLE, ∀ x, |v p x| ≤ 6)
    (hm : ∀ p ∈ y.primesLE, ∑ x ∈ box p, v p x = 0)
    (hsq : ∀ p ∈ y.primesLE, ∑ x ∈ box p, v p x * v p x ≤ (p:ℝ)^4 * (6/(p:ℝ)))
    (hs : s ∈ (y.primesLE.powerset.filter fun s => (∏ p ∈ s, p) ≤ Z)) (ht : t ∈ (y.primesLE.powerset.filter fun s => (∏ p ∈ s, p) ≤ Z)) :
    let g := fun s : Finset ℕ => ∏ p ∈ s, (6/(p:ℝ))
    ∑ x ∈ box N, (∏ p ∈ s, v p x)*(∏ p ∈ t, v p x) ≤
      (N:ℝ)^4 * (if s=t then g s else 0) + 30*(Z:ℝ)^8*(N:ℝ)^3 := by
  intro g
  let q := ∏ p ∈ s ∪ t, p
  let f := fun x => (∏ p ∈ s, v p x)*(∏ p ∈ t, v p x)
  have hsub : s ∪ t ⊆ y.primesLE :=
    union_subset (mem_powerset.mp (mem_filter.mp hs).1) (mem_powerset.mp (mem_filter.mp ht).1)
  have hu (p) (h : p ∈ s ∪ t) := (Nat.mem_primesLE.mp (hsub h)).2
  have hq : 0 < q := prod_pos fun p hh => (hu p hh).pos
  have hq' : q ≤ Z^2 := union_small hs ht
  have he : periodicBox q f := by
    intro x y' he
    exact congrArg₂ (· * ·)
      (prod_congr rfl (fun p hh => hp _ (hsub (mem_union_left t hh)) x y'
        (fun i => Nat.ModEq.of_dvd (dvd_prod_of_mem (fun p => p) (mem_union_left t hh)) (he i))))
      (prod_congr rfl (fun p hh => hp _ (hsub (mem_union_right s hh)) x y'
        (fun i => Nat.ModEq.of_dvd (dvd_prod_of_mem (fun p => p) (mem_union_right s hh)) (he i))))
  have hlo (x) : -((Z:ℝ)^6) ≤ f x := by
    have h1 := prod_bound hs (fun p => v p x)
      (fun p h => hb _ (hsub (mem_union_left t h)) x)
    have h2 := prod_bound ht (fun p => v p x)
      (fun p h => hb _ (hsub (mem_union_right s h)) x)
    apply (abs_le.mp (show |f x| ≤ (Z:ℝ)^6 from ?_)).1
    unfold f
    rw [abs_mul,show (Z:ℝ)^6 = (Z:ℝ)^3*(Z:ℝ)^3 by ring]
    exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
  have ha : 0 ≤ if s=t then g s else 0 := by
    split
    · exact prod_nonneg fun _ _ => by positivity
    · exact le_rfl
  have hg : (if s=t then g s else 0) ≤ (Z:ℝ)^6 := by
    split
    · have h1 := prod_bound hs (fun p => 6/(p:ℝ)) (fun p h => by
        have h' : 1 ≤ (p:ℝ) := by exact_mod_cast (primes_of_mem hs p h).one_le
        rw [abs_of_nonneg (by positivity)]
        exact div_le_self (by norm_num) h')
      exact ((le_abs_self (g s)).trans h1).trans
        (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ Z from hz)) (by decide))
    · positivity
  have hh : ∑ x ∈ box q, f x ≤ (q:ℝ)^4 * (if s=t then g s else 0) := by
    unfold q f
    by_cases h : s=t
    · subst t
      rw [union_idempotent,if_pos rfl]
      exact diagonal (primes_of_mem hs) (fun p h => hp p (mem_powerset.mp (mem_filter.mp hs).1 h))
        (fun p h => hsq p (mem_powerset.mp (mem_filter.mp hs).1 h))
    · rw [if_neg h,mul_zero,off_diagonal hu (fun p h => hp p (hsub h))
        (fun p h => hm p (hsub h)) h]
  refine (edge hq (hq'.trans hn) he ha hg hlo hh).trans (add_le_add le_rfl ?_)
  calc
    _ ≤ 30*(Z:ℝ)^6*((Z:ℝ)^2)*(N:ℝ)^3 := by gcongr; exact_mod_cast hq'
    _ = _ := by ring

end BoxSieve

namespace BoxSieve

theorem squares {ι κ : Type*} (S : Finset ι) (T : Finset κ) (f : ι → κ → ℝ) :
    (∑ x ∈ S, (∑ s ∈ T, f x s)^2) =
      ∑ s ∈ T, ∑ t ∈ T, ∑ x ∈ S, f x s * f x t := by
  simp_rw [sq,sum_mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem collapse {ι : Type*} [DecidableEq ι] (T : Finset ι) (g : ι → ℝ) (A B : ℝ) :
    (∑ s ∈ T, ∑ t ∈ T, (A * (if s=t then g s else 0)+B)) =
      A*(∑ s ∈ T, g s) + (T.card:ℝ)^2*B := by
  simp_rw [sum_add_distrib,← mul_sum]
  simp only [sum_ite_eq,sum_const,nsmul_eq_mul]
  have he : ∑ i ∈ T, (if i ∈ T then g i else 0) = ∑ i ∈ T, g i :=
    sum_congr rfl fun _ hi => if_pos hi
  rw [he]; ring

theorem compress {W G N Z : ℝ} (hg : 1 ≤ G) (hn : Z^10 ≤ N)
    (h : W*G^2 ≤ N^4 * G + Z^2 * (30*Z^8*N^3)) :
    W*G ≤ 31 * N^4 := by
  have hp : 0 ≤ N := (by positivity : 0 ≤ Z^10).trans hn
  apply le_of_mul_le_mul_right _ (lt_of_lt_of_le zero_lt_one hg)
  rw [mul_assoc W,← sq]
  refine h.trans ?_
  linarith only [mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ N^3),
    mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ N^4)]

theorem box_bound {y Z N : ℕ} {v : ℕ → (Fin 4 → ℕ) → ℝ}
    (hy : 1 < y) (hz : y^24 ≤ Z) (hn : Z^10 ≤ N)
    (hp : ∀ p ∈ y.primesLE, periodicBox p (v p))
    (hb : ∀ p ∈ y.primesLE, ∀ x, |v p x| ≤ 6)
    (hm : ∀ p ∈ y.primesLE, ∑ x ∈ box p, v p x = 0)
    (hsq : ∀ p ∈ y.primesLE, ∑ x ∈ box p, v p x * v p x ≤ (p:ℝ)^4 * (6/(p:ℝ)))
    {U : Finset (Fin 4 → ℕ)} (hs : U ⊆ box N)
    (hsift : ∀ x ∈ U, ∀ p ∈ y.primesLE, v p x = 6/(p:ℝ)) :
    (U.card:ℝ) * (log (y:ℝ))^6 ≤ 62 * exp 42 * (N:ℝ)^4 := by
  let g := fun s : Finset ℕ => ∏ p ∈ s, (6/(p:ℝ))
  let T := (y.primesLE.powerset.filter fun s => (∏ p ∈ s, p) ≤ Z)
  let F := fun x (s : Finset ℕ) => ∏ p ∈ s, v p x
  let G := ∑ s ∈ T, g s
  have hz0 : 0 < Z := lt_of_lt_of_le (by positivity) hz
  have hn' : Z^2 ≤ N := (Nat.pow_le_pow_right hz0 (by decide : 2 ≤ 10)).trans hn
  have he (x) (h : x ∈ U) : ∑ s ∈ T, F x s = G :=
    sum_congr rfl fun _ hh => prod_congr rfl fun p h' =>
      hsift x h p (mem_powerset.mp (mem_filter.mp hh).1 h')
  have hw : (U.card:ℝ)*G^2 ≤ (N:ℝ)^4*G + (Z:ℝ)^2 * (30*Z^8*(N:ℝ)^3) := calc
    _ = ∑ _x ∈ U, G^2 := by rw [sum_const,nsmul_eq_mul]
    _ = ∑ x ∈ U, (∑ s ∈ T, F x s)^2 :=
      sum_congr rfl fun x h => congrArg (fun a => a^2) (he x h).symm
    _ ≤ ∑ x ∈ box N, (∑ s ∈ T, F x s)^2 :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)
    _ = _ := squares _ _ F
    _ ≤ ∑ s ∈ T, ∑ t ∈ T,
        ((N:ℝ)^4 * (if s=t then g s else 0) + 30*(Z:ℝ)^8*(N:ℝ)^3) :=
      sum_le_sum fun _ hh => sum_le_sum fun _ hi => pair_sum hz0 hn' hp hb hm hsq hh hi
    _ ≤ _ := by
      rw [collapse]
      have he' : T.card ≤ Z := disc_card _ _
      dsimp only [G]
      gcongr
  have hg : 1 ≤ G := disc_one hz0
  have hbound := compress hg (by exact_mod_cast hn) hw
  calc
    _ ≤ (U.card:ℝ) * ((2*exp 42)*G) :=
      mul_le_mul_of_nonneg_left (disc_mass hy hz) (Nat.cast_nonneg _)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hbound (exp_pos 42).le]

end BoxSieve

namespace BoxSieve

variable {p : ℕ}

/-- Centred test for one excluded residue. -/
noncomputable def test (p a b : ℕ) : ℝ :=
  1/(p:ℝ) - if a ≡ b [MOD p] then 1 else 0

theorem test_symm (a b p : ℕ) : test p a b = test p b a := by
  rw [test,test,if_congr (show (a ≡ b [MOD p]) ↔ (b ≡ a [MOD p]) from
    ⟨Nat.ModEq.symm,Nat.ModEq.symm⟩) rfl rfl]

theorem test_mod {a b c d : ℕ} (h : a ≡ b [MOD p]) (k : c ≡ d [MOD p]) :
    test p a c = test p b d := by
  rw [test, test, if_congr (show (a ≡ c [MOD p]) ↔ (b ≡ d [MOD p]) from
    ⟨fun e => h.symm.trans (e.trans k),fun e => h.trans (e.trans k.symm)⟩) rfl rfl]

theorem test_size (hp : 0 < p) (a b : ℕ) : |test p a b| ≤ 1 := by
  have h : 1/(p:ℝ) ≤ 1 := div_le_self (by norm_num) (by exact_mod_cast (show 1 ≤ p from hp))
  have h' : 0 ≤ 1/(p:ℝ) := by positivity
  rw [abs_le,test]; split <;> constructor <;> linarith

theorem one_residue (hp : 0 < p) (a b : ℕ) :
    ∑ i ∈ range p, (if a+i ≡ b [MOD p] then (1:ℝ) else 0) = 1 := by
  let k := (b+p-a%p)%p
  have hm : k ∈ range p := mem_range.mpr (Nat.mod_lt _ hp)
  have hk : a+k ≡ b [MOD p] := calc
    a+k ≡ a%p+(b+p-a%p) [MOD p] := (Nat.mod_modEq _ _).symm.add (Nat.mod_modEq _ _)
    _ = b+p := Nat.add_sub_of_le (by have := Nat.mod_lt a hp; omega)
    _ ≡ b [MOD p] := by simp [Nat.ModEq]
  rw [sum_eq_single_of_mem k hm,if_pos hk]
  intro i hi hne
  exact if_neg fun h => hne ((Nat.ModEq.add_left_cancel' a (h.trans hk.symm)).eq_of_lt_of_lt
    (mem_range.mp hi) (mem_range.mp hm))

theorem test_mean (hp : 0 < p) (a b : ℕ) :
    ∑ i ∈ range p, test p (a+i) b = 0 := by
  have h : (p:ℝ) ≠ 0 := by positivity
  simp only [test,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,one_residue hp]
  field_simp
  ring

theorem test_square (hp : 0 < p) (a b : ℕ) :
    ∑ i ∈ range p, test p (a+i) b ^ 2 = 1 - 1/(p:ℝ) := by
  have h : (p:ℝ) ≠ 0 := by positivity
  have e (i : ℕ) : test p (a+i) b ^ 2 =
      (1/(p:ℝ))^2 + (1-2/(p:ℝ))*(if a+i ≡ b [MOD p] then (1:ℝ) else 0) := by
    rw [test]; split <;> ring
  simp_rw [e]
  rw [sum_add_distrib,← mul_sum,one_residue hp,sum_const,card_range,nsmul_eq_mul]
  field_simp
  ring

noncomputable def row (X p z a : ℕ) := test p (X+a) 0 + test p a (X+z)

theorem row_zero (X : ℕ) (hp : 0 < p) (z : ℕ) :
    ∑ a ∈ range p, row X p z a = 0 := by
  simp only [row,sum_add_distrib,test_mean hp]
  simpa using test_mean hp 0 (X+z)

theorem row_variance (X : ℕ) (hp : 0 < p) :
    ∑ z ∈ range p, ∑ a ∈ range p, (row X p z a)^2 = 2*((p:ℝ)-1) := by
  have h0 (a : ℕ) : ∑ z ∈ range p, test p a (X+z) = 0 := by
    simp_rw [test_symm a]
    exact test_mean hp X a
  have h1 (a : ℕ) : ∑ z ∈ range p, test p a (X+z)^2 = 1-1/(p:ℝ) := by
    simp_rw [test_symm a]
    exact test_square hp X a
  rw [sum_comm]
  have hrow (a : ℕ) : ∑ z ∈ range p, (row X p z a)^2 =
      p * test p (X+a) 0 ^ 2 + (1-1/(p:ℝ)) := by
    simp only [row,add_sq,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum,h0,h1,
      mul_zero,add_zero]
  simp_rw [hrow]
  rw [sum_add_distrib,← mul_sum,test_square hp,sum_const,card_range,nsmul_eq_mul]
  have h : (p:ℝ) ≠ 0 := by positivity
  field_simp
  ring

end BoxSieve

namespace BoxSieve

noncomputable def score (X p : ℕ) (x : Fin 4 → ℕ) :=
  row X p (x 0) (x 1) + row X p (x 0) (x 2) + row X p (x 0) (x 3)

theorem score_period (X p : ℕ) : periodicBox p (score X p) := by
  intro x y hxy
  have h (i : Fin 4) : row X p (x 0) (x i) = row X p (y 0) (y i) := by
    exact congrArg₂ (· + ·) (test_mod ((hxy i).add_left X) (Nat.ModEq.refl 0))
      (test_mod (hxy i) ((hxy 0).add_left X))
  simp only [score,h]

theorem score_norm (X : ℕ) {p : ℕ} (hp : 0 < p) (x) :
    |score X p x| ≤ 6 := by
  have h (i : Fin 4) : |row X p (x 0) (x i)| ≤ 2 :=
    (abs_add_le _ _).trans ((add_le_add (test_size hp _ _) (test_size hp _ _)).trans
      (by norm_num))
  unfold score
  exact (abs_add_le _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add (h 1) (h 2))) (h 3)).trans (by norm_num))

theorem score_mean (X : ℕ) {p : ℕ} (hp : 0 < p) :
    ∑ x ∈ box p, score X p x = 0 := by
  rw [box_sum]
  change ∑ z ∈ range p, ∑ a ∈ range p, ∑ b ∈ range p, ∑ c ∈ range p,
    (row X p z a + row X p z b + row X p z c) = 0
  simp only [sum_add_distrib,row_zero X hp,sum_const,card_range,nsmul_eq_mul,
    ← mul_sum, mul_zero, add_zero]

theorem three_rows {p : ℕ} {f : ℕ → ℝ} (h : ∑ a ∈ range p, f a = 0) :
    ∑ a ∈ range p, ∑ b ∈ range p, ∑ c ∈ range p,
      (f a + f b + f c)^2 = (3*(p:ℝ)^2) * ∑ a ∈ range p, f a ^ 2 := by
  have he (x : ℝ) : ∑ c ∈ range p, (x+f c)^2 =
      (p:ℝ)*x^2 + ∑ c ∈ range p, f c ^ 2 := by
    simp only [add_sq,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum,
      h,mul_zero, add_zero]
  simp_rw [he]
  simp only [sum_add_distrib,← mul_sum,he,sum_const,card_range,nsmul_eq_mul]
  ring

theorem score_second (X : ℕ) {p : ℕ} (hp : 0 < p) :
    ∑ x ∈ box p, score X p x * score X p x ≤ (p:ℝ)^4 * (6/(p:ℝ)) := by
  rw [box_sum]
  simp_rw [← sq]
  change ∑ z ∈ range p, ∑ a ∈ range p, ∑ b ∈ range p, ∑ c ∈ range p,
    (row X p z a + row X p z b + row X p z c)^2 ≤ _
  simp_rw [three_rows (row_zero X hp _)]
  rw [← mul_sum,row_variance X hp]
  field_simp
  nlinarith [sq_nonneg (p:ℝ)]

theorem survives {X p z a b : ℕ} (hX : p < X) (hp : p.Prime)
    (ha : (X+a).Prime) (hb : (X+b).Prime) (e : a+b = z) :
    row X p z a = 2/(p:ℝ) := by
  have h (n : ℕ) (hn : (X+n).Prime) : ¬ p ∣ X+n :=
    fun hd => hp.ne_one ((Nat.dvd_prime hn).mp hd |>.resolve_right (by omega))
  have h1 : ¬ X+a ≡ 0 [MOD p] := mt Nat.modEq_zero_iff_dvd.mp (h a ha)
  have h2 : ¬ a ≡ X+z [MOD p] := by
    intro he
    rw [show X+z=a+(X+b) by omega] at he
    have h' : a+0 ≡ a+(X+b) [MOD p] := he
    exact h b hb (Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' a h').symm)
  rw [row,test,test,if_neg h1,if_neg h2]
  ring

end BoxSieve

namespace BoxSieve

variable {H X y : ℕ}

theorem scaled_pair {a : ℕ × ℕ} {A : Finset ℕ} {z : ℕ}
    (ha : A = (range (H+1)).filter fun i => (X+i).Prime)
    (hh : a ∈ ((A ×ˢ A).filter fun t => t.1+t.2=z)) :
    a.1 ≤ H ∧ a.1+a.2 = z ∧
    (∀ p ∈ y.primesLE, y < X → row X p z a.1 = 2/(p:ℝ)) := by
  subst A
  obtain ⟨hm,he⟩ := mem_filter.mp hh
  obtain ⟨h1,h2⟩ := mem_product.mp hm
  refine ⟨Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp h1).1),he,?_⟩
  intro p hp hx
  obtain ⟨hp,pp⟩ := Nat.mem_primesLE.mp hp
  exact survives (hp.trans_lt hx) pp (mem_filter.mp h1).2 (mem_filter.mp h2).2 he

theorem cube_bound (hy : 1 < y) (hh : y^240 ≤ H) (hX : y < X) :
    let A := (range (H+1)).filter fun i => (X+i).Prime
    let r := fun z : ℕ => (((A ×ˢ A).filter fun t => t.1 + t.2 = z).card : ℝ)
    (∑ z ∈ range (2*H+1), r z ^ 3) * log (y:ℝ)^6 ≤ 62 * exp 42 * ((2:ℝ)*H+1)^4 := by
  classical
  intro A r
  let N := 2*H+1
  let P := fun z : ℕ => (A ×ˢ A).filter fun t => t.1+t.2=z
  let V := (range N).sigma fun z => (P z) ×ˢ (P z) ×ˢ (P z)
  let U := (box N).filter fun x => ∀ p ∈ y.primesLE, score X p x = 6/(p:ℝ)
  have he : (∑ z ∈ range (2*H+1), r z ^ 3) = (V.card:ℝ) := by
    unfold V
    rw [card_sigma,Nat.cast_sum]
    refine sum_congr rfl fun z _ => ?_
    change ((P z).card:ℝ)^3 = _
    rw [card_product,card_product]
    push_cast
    ring
  have hcard : V.card ≤ U.card := by
    refine card_le_card_of_injOn (fun t => ![t.1,t.2.1.1,t.2.2.1.1,t.2.2.2.1]) ?_ ?_
    · rintro ⟨z,a,b,c⟩ ht
      simp only [V,mem_coe,mem_sigma,mem_range,mem_product] at ht
      obtain ⟨hz,ha,hb,hc⟩ := ht
      have h₁ := scaled_pair (H := H) (X := X) (y := y) (A := A) rfl ha
      have h₂ := scaled_pair (H := H) (X := X) (y := y) (A := A) rfl hb
      have h₃ := scaled_pair (H := H) (X := X) (y := y) (A := A) rfl hc
      apply mem_filter.mpr
      constructor
      · apply mem_box.mpr
        intro i
        have hH : H < N := by unfold N; omega
        fin_cases i
        · exact hz
        · exact h₁.1.trans_lt hH
        · exact h₂.1.trans_lt hH
        · exact h₃.1.trans_lt hH
      · intro p hp
        change row X p z a.1+row X p z b.1+row X p z c.1 = _
        rw [h₁.2.2 p hp hX,h₂.2.2 p hp hX,h₃.2.2 p hp hX]
        ring
    · rintro ⟨z,⟨a,d⟩,⟨b,e⟩,⟨c,f⟩⟩ hu ⟨z',⟨a',d'⟩,⟨b',e'⟩,⟨c',f'⟩⟩ hv he'
      change (![z,a,b,c] : Fin 4 → ℕ) = ![z',a',b',c'] at he'
      have hz : z = z' := congrFun he' 0
      have ha : a = a' := congrFun he' 1
      have hb : b = b' := congrFun he' 2
      have hc : c = c' := congrFun he' 3
      simp only [V,P,mem_coe,mem_sigma,mem_product,mem_filter] at hu hv
      have hd : d = d' := by omega
      have he : e = e' := by omega
      have hf : f = f' := by omega
      rw [hz,ha,hb,hc,hd,he,hf]
  have hn : (y^24)^10 ≤ N := by rw [← pow_mul]; unfold N; norm_num; omega
  have h := box_bound (v := score X) hy le_rfl hn
    (fun _ _ => score_period X _) (fun p hp => score_norm X (Nat.mem_primesLE.mp hp).2.pos)
    (fun p hp => score_mean X (Nat.mem_primesLE.mp hp).2.pos)
    (fun p hp => score_second X (Nat.mem_primesLE.mp hp).2.pos)
    (U := U) (filter_subset _ _) (fun _ h => (mem_filter.mp h).2)
  unfold N at h
  push_cast at h
  rw [he]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)).trans h

end BoxSieve

namespace BoxSieve

theorem root_scale (H : ℕ) (hH : 2^240 ≤ H) :
    ∃ y : ℕ, 1 < y ∧ y^240 ≤ H ∧ y < H ∧ log H ≤ 480 * log y := by
  have h0 : 0 < H := (by norm_num : 0 < (2:ℕ)^240).trans_le hH
  let l := Nat.log 2 H
  have hl : 240 ≤ l := (Nat.le_log_iff_pow_le (by decide : 1 < 2) h0.ne').mpr hH
  let u := l/240
  have hu : 0 < u := by unfold u; omega
  let y := 2^u
  have hy : 1 < y := one_lt_pow₀ (by norm_num : 1 < (2:ℕ)) hu.ne'
  have h1 : y^240 ≤ H := by
    unfold y
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_mul_le_self l 240)).trans
      (Nat.pow_log_le_self _ h0.ne')
  have h2 : H < y^480 := by
    unfold y
    rw [← pow_mul]
    apply lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide : 1 < 2) H)
    apply Nat.pow_le_pow_right (by decide)
    change l.succ ≤ u * 480
    unfold u
    omega
  refine ⟨y,hy,h1,(show y < y^240 by
    simpa only [pow_one] using pow_lt_pow_right₀ hy (by decide : 1 < 240)).trans_le h1,?_⟩
  have h := log_le_log (x := (H:ℝ)) (y := ((y^480:ℕ):ℝ)) (by positivity)
    (by exact_mod_cast h2.le)
  rw [Nat.cast_pow,log_pow] at h
  exact_mod_cast h

theorem absolute_bound {H X : ℕ} (h : 2^240 ≤ H) (hx : H ≤ X) :
    let A := (range (H+1)).filter fun i => (X+i).Prime
    let r := fun z : ℕ => (((A ×ˢ A).filter fun t => t.1 + t.2 = z).card : ℝ)
    (Real.log H)^6 * (∑ z ∈ range (2*H+1), r z ^ 3) ≤
      (480^6 * 62 * exp 42 * 3^4) * (H:ℝ)^4 := by
  intro A r
  obtain ⟨y,hy,hz,hy',hl⟩ := root_scale H h
  have h0 : (1:ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H by omega)
  have hl' := log_nonneg h0
  let M := ∑ z ∈ range (2*H+1), r z ^ 3
  have hm : 0 ≤ M := sum_nonneg fun _ _ => pow_nonneg (Nat.cast_nonneg _) _
  calc
    (Real.log H)^6 * M ≤ (480 * log (y:ℝ))^6*M :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl' hl _) hm
    _ = 480^6 * (M * log (y:ℝ)^6) := by ring
    _ ≤ 480^6 * (62 * exp 42 * ((2:ℝ)*H+1)^4) :=
      mul_le_mul_of_nonneg_left (cube_bound hy hz (hy'.trans_le hx)) (by norm_num)
    _ ≤ 480^6 * (62 * exp 42 * (3*(H:ℝ))^4) := by gcongr; linarith
    _ = _ := by ring

theorem upper_moment : OMA.R_mo_132973_R1.H2 :=
  ⟨480^6 * 62 * exp 42 * 3^4, by positivity, 2^240, fun _ _ => absolute_bound⟩

end BoxSieve

theorem OMA.solution : OMA.R_mo_132973_R1.H2 := by
  exact BoxSieve.upper_moment
