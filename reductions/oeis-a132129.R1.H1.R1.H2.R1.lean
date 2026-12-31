import OMAReductions.R_oeis_a132129_R1_H1_R1
import Mathlib

/-!
# A132129, finite integer certificates for the large-prime estimate

Source: OEIS A132129, and @MonMothma1ABY's reduction #401391
Credit: @kumagi

A maximal small divisor gives three small factors or a unique
large prime. The final tests use neither prime enumeration nor logs.
To handle equality we specialize Mathlib's Lindemann approximation
to a polynomial with one integral root.
-/

namespace OMA.R_oeis_a132129_R1_H1_R1_H2_R1

open Finset Filter
open scoped Topology Nat

/-- If a word has no prime divisor above the threshold, it can be
split into three factors below or at the threshold. This explains
why the cube suffices without estimates on factorial valuations. -/
theorem trichotomy {X x : ℕ} (hx : 0 < x) (lt : x < X) :
    let Y := X.sqrt
    x ∣ Y ! ^ 3 ∨ ∃ m p : ℕ, 1 ≤ m ∧ m ≤ Y ∧ x = m*p ∧ p.Prime ∧ Y < p := by
  intro Y
  have yl : 1 ≤ Y := Nat.le_sqrt.mpr (by rw [one_mul]; omega)
  let a := Nat.findGreatest (fun i => i ∣ x) Y
  have ap : 1 ≤ a := Nat.le_findGreatest yl (one_dvd x)
  have ay : a ≤ Y := Nat.findGreatest_le _
  have ad : a ∣ x := Nat.findGreatest_spec (P := fun i => i ∣ x) yl (one_dvd x)
  have af := Nat.dvd_factorial ap ay
  obtain ⟨b,ab⟩ := ad
  have bp : 0 < b := Nat.pos_of_ne_zero (by intro z; simp [z] at ab; omega)
  by_cases by' : b ≤ Y
  · left
    rw [ab,pow_succ]
    exact dvd_mul_of_dvd_left (by rw [sq]; exact Nat.mul_dvd_mul af (Nat.dvd_factorial bp by')) _
  by_cases prime : b.Prime
  · exact Or.inr ⟨a,b,ap,ay,ab,prime,by omega⟩
  left
  let p := b.minFac
  have pp : p.Prime := Nat.minFac_prime (by omega)
  obtain ⟨c,bc⟩ := Nat.minFac_dvd b
  have pc : x = (a*p)*c := by rw [ab,bc,mul_assoc]
  have cp : 0 < c := Nat.pos_of_ne_zero (by intro z; simp [z] at pc; omega)
  have py : p ≤ Y := by
    apply Nat.le_sqrt.mpr
    have bsmall : b ≤ x := Nat.le_of_dvd hx ⟨a,by rw [ab,mul_comm]⟩
    exact le_trans (by rw [← sq]; exact Nat.minFac_sq_le_self bp prime) (bsmall.trans lt.le)
  have big : Y < a*p := by
    by_contra! sm
    have impossible : a*p ≤ a := Nat.le_findGreatest sm (show a*p ∣ x from ⟨c,pc⟩)
    have := Nat.mul_lt_mul_of_pos_left pp.one_lt ap
    omega
  have cy : c ≤ Y := by
    by_contra! g
    have h : (Y+1)*(Y+1) ≤ (a*p)*c := Nat.mul_le_mul big g
    rw [← pc] at h
    exact (Nat.lt_succ_sqrt X).not_ge (h.trans lt.le)
  rw [pc,pow_succ,sq]
  exact Nat.mul_dvd_mul (Nat.mul_dvd_mul af (Nat.dvd_factorial pp.pos py)) (Nat.dvd_factorial cp cy)

/-- A large prime cannot divide the factorial. -/
theorem cofactor {Y m p : ℕ} (hm : 1 ≤ m) (my : m ≤ Y) (hp : p.Prime) (py : Y < p) :
    Nat.gcd (m*p) (Y ! ^ 3) = m := by
  have h : p.Coprime (Y !) := hp.coprime_iff_not_dvd.mpr (fun e => py.not_ge (hp.dvd_factorial.mp e))
  rw [(h.pow_right 3).gcd_mul_right_cancel]
  exact Nat.gcd_eq_left (dvd_pow (Nat.dvd_factorial hm my) (by decide))

theorem support {X x : ℕ} (hx : 0 < x) (lt : x < X) :
    let Y := X.sqrt
    let Q := fun x : ℕ =>
      let a := Nat.gcd x (Y ! ^ 3)
      if 1 < a then x / a else 1
    Q x = 1 ∨ Q x ∈ (Ioc Y X).filter Nat.Prime := by
  intro Y Q
  rcases trichotomy hx lt with sm|⟨m,p,hm,my,e,hp,py⟩
  · left
    dsimp [Q]
    rw [Nat.gcd_eq_left sm,Nat.div_self hx,ite_self]
  · dsimp only [Q]
    rw [e,cofactor hm my hp py,Nat.mul_div_cancel_left _ hm]
    split_ifs
    · exact Or.inr (mem_filter.mpr ⟨mem_Ioc.mpr ⟨py,(Nat.le_of_dvd hx
        (show p ∣ x by rw [e]; exact dvd_mul_left _ _)).trans lt.le⟩,hp⟩)
    · exact Or.inl rfl

/-- Each proper cofactor occurs in exactly one fiber. -/
theorem fiber {X : ℕ} {W : Finset ℕ} (hb : ∀ x ∈ W, 0 < x ∧ x < X)
    (p : ℕ) (hp : p.Prime) (py : X.sqrt < p) :
    let Y := X.sqrt
    let Q := fun x : ℕ =>
      let a := Nat.gcd x (Y ! ^ 3)
      if 1 < a then x / a else 1
    ((Icc 2 Y).filter (fun m => m*p ∈ W)).card = (W.filter (fun x => Q x = p)).card := by
  intro Y Q
  refine card_bij (fun m _ => m*p) ?_ ?_ ?_
  · intro m hm
    obtain ⟨b,h⟩ := mem_filter.mp hm
    obtain ⟨ml,mu⟩ := mem_Icc.mp b
    have z : 1 ≤ m := by omega
    refine mem_filter.mpr ⟨h,?_⟩
    dsimp only [Q]
    rw [cofactor z mu hp py,if_pos (show 1 < m from ml),Nat.mul_div_cancel_left _ z]
  · intro i _ j _ eq
    exact Nat.eq_of_mul_eq_mul_right hp.pos eq
  · intro x hx
    obtain ⟨h,e⟩ := mem_filter.mp hx
    obtain ⟨xp,lt⟩ := hb x h
    let a := Nat.gcd x (Y ! ^ 3)
    change (if 1 < a then x/a else 1) = p at e
    split_ifs at e with small
    · have eq : a*p = x := by rw [← e,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
      have ay : a ≤ Y := by
        by_contra! large
        have le := Nat.mul_le_mul large py
        rw [eq] at le
        exact (Nat.lt_succ_sqrt X).not_ge (le.trans lt.le)
      exact ⟨a,mem_filter.mpr ⟨mem_Icc.mpr ⟨small,ay⟩,by rwa [eq]⟩,eq⟩
    · exact False.elim (hp.ne_one e.symm)

def H1 : Prop :=
  ∀ X : ℕ, ∀ W : Finset ℕ, (∀ x ∈ W, 0 < x ∧ x < X) →
    let Y := X.sqrt
    let Q := fun x : ℕ =>
      let a := Nat.gcd x (Y ! ^ 3)
      if 1 < a then x / a else 1
    0 < (∏ x ∈ W, Q x) ∧
    (∑ p ∈ (Ioc Y X).filter Nat.Prime,
      (((Icc 2 Y).filter (fun m => m*p ∈ W)).card : ℝ) * Real.log p) =
      Real.log ((∏ x ∈ W, Q x) : ℕ)

theorem collapse : H1 := by
  unfold H1
  intro X W hb Y Q
  let S := (Ioc Y X).filter Nat.Prime
  have dich (x) (h : x ∈ W) : Q x = 1 ∨ Q x ∈ S :=
    support (hb x h).1 (hb x h).2
  have pos (x) (h : x ∈ W) : 0 < Q x := by
    rcases dich x h with e|e
    · omega
    · exact (mem_filter.mp e).2.pos
  refine ⟨prod_pos pos,?_⟩
  rw [Nat.cast_prod,Real.log_prod (fun x h => by exact_mod_cast (pos x h).ne')]
  calc
    _ = ∑ p ∈ S, ∑ x ∈ W, if Q x = p then Real.log p else 0 := by
      refine sum_congr rfl (fun p h => ?_)
      have hp := (mem_filter.mp h).2
      have py := (mem_Ioc.mp (mem_filter.mp h).1).1
      rw [fiber hb p hp py,← sum_filter,sum_const,nsmul_eq_mul]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl (fun x h => ?_)
      rcases dich x h with one|mem
      · rw [one,Nat.cast_one,Real.log_one]
        apply sum_eq_zero
        exact fun p hp => if_neg (mem_filter.mp hp).2.ne_one.symm
      · rw [sum_eq_single_of_mem (Q x) mem,if_pos rfl]
        exact fun p _ ne => if_neg ne.symm

open Polynomial in
/-- The positive integral exponential cannot equal a ratio B/A.
Apply the Lindemann approximation to X-t. After clearing A the
error is an integer, nonzero modulo p but eventually below one. -/
theorem separation (t A B : ℕ) (ht : 0 < t) (hb : 0 < B) :
    Real.exp t * A ≠ (B:ℝ) := by
  intro eq
  have ce : Complex.exp t * A = (B:ℂ) := by
    have e := congrArg Complex.ofReal eq
    simpa only [Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_natCast] using e
  let f : ℤ[X] := X - C (t : ℤ)
  have nz : f.eval 0 ≠ 0 := by simp [f,ht.ne']
  obtain ⟨c,approx⟩ := LindemannWeierstrass.exp_polynomial_approx f nz
  have lim := FloorSemiring.tendsto_mul_pow_div_factorial_sub_atTop (A:ℝ) c 1
  obtain ⟨k,hk⟩ := eventually_atTop.1 (lim.eventually_lt_const (by norm_num : (0:ℝ) < 1))
  obtain ⟨p,big,pprime⟩ := Nat.exists_infinite_primes (k+B+(f.eval 0).natAbs+1)
  obtain ⟨n,nd,g,_,bound⟩ := approx p (by omega) pprime
  have root : (t:ℂ) ∈ f.aroots ℂ := by
    rw [show f = X - C (t:ℤ) from rfl,aroots_X_sub_C]
    simp
  have err := bound root
  let v := g.eval (t:ℤ)
  have val : aeval (t:ℂ) g = (v:ℂ) := by
    simpa only [eq_intCast,Int.cast_natCast] using
      (aeval_algebraMap_apply_eq_algebraMap_eval (A := ℂ) (t:ℤ) g)
  rw [val,zsmul_eq_mul,nsmul_eq_mul] at err
  let z : ℤ := n*B - p*v*A
  have z0 : z ≠ 0 := by
    intro zq
    have dvd : (p:ℤ) ∣ n*B := by
      have e := sub_eq_zero.mp zq
      rw [e,mul_assoc]
      exact dvd_mul_right _ _
    rcases (Nat.prime_iff_prime_int.mp pprime).dvd_or_dvd dvd with bad|bad
    · exact nd bad
    · have : p ∣ B := by exact_mod_cast bad
      have := Nat.le_of_dvd hb this
      omega
  have one : 1 ≤ ‖(z:ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast (show (1:ℤ) ≤ |z| from Int.add_one_le_of_lt (abs_pos.mpr z0))
  have id : (z:ℂ) = (A:ℂ) * ((n:ℂ)*Complex.exp t - p*v) := by
    unfold z
    push_cast
    rw [← ce]
    ring
  rw [id,norm_mul,Complex.norm_natCast] at one
  have small : (A:ℝ) * c^p / (↑((p-1)!):ℝ) < 1 := hk p (by omega)
  rw [mul_div_assoc] at small
  exact small.not_ge (one.trans (mul_le_mul_of_nonneg_left err (by positivity)))

/-- Bracket e by two adjacent powers of a single rational. -/
theorem bounds (k : ℕ) (hk : 0 < k) :
    (1 + 1/(k:ℝ))^k ≤ Real.exp 1 ∧
    Real.exp 1 ≤ (1 + 1/(k:ℝ))^(k+1) := by
  have kp : (0:ℝ) < k := by positivity
  let u := 1 + 1/(k:ℝ)
  have up : 0 < u := by unfold u; positivity
  have h : Real.log u ≤ 1/(k:ℝ) := by
    have := Real.log_le_sub_one_of_pos up
    unfold u at *
    linarith
  have g : 1/((k:ℝ)+1) ≤ Real.log u := by
    have r := Real.log_le_sub_one_of_pos (inv_pos.mpr up)
    rw [Real.log_inv] at r
    have identity : u⁻¹ + 1/((k:ℝ)+1) = 1 := by
      unfold u
      field_simp
    linarith
  constructor
  · rw [← Real.log_le_iff_le_exp (pow_pos up k),Real.log_pow]
    rw [le_div_iff₀ kp] at h
    linarith
  · rw [← Real.le_log_iff_exp_le (pow_pos up (k+1)),Real.log_pow,Nat.cast_add,Nat.cast_one]
    rw [div_le_iff₀ (by positivity : (0:ℝ) < k+1)] at g
    linarith

theorem approach (t A : ℕ) :
    let a := fun k : ℕ => 1 + 1/(k:ℝ)
    Tendsto (fun k => (a k)^(k*t) * A) atTop (𝓝 (Real.exp t * A)) ∧
    Tendsto (fun k => (a k)^((k+1)*t) * A) atTop (𝓝 (Real.exp t * A)) := by
  intro a
  have low : Tendsto (fun k : ℕ => a k ^ k) atTop (𝓝 (Real.exp 1)) :=
    Real.tendsto_one_add_div_pow_exp 1
  have one : Tendsto a atTop (𝓝 1) := by
    have z : Tendsto (fun k : ℕ => 1/(k:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa only [add_zero] using z.const_add 1
  have high : Tendsto (fun k : ℕ => a k ^ (k+1)) atTop (𝓝 (Real.exp 1)) := by
    simpa only [pow_succ,mul_one] using low.mul one
  have e : Real.exp 1 ^ t = Real.exp t := by rw [← Real.exp_nat_mul,mul_one]
  exact ⟨by simpa only [pow_mul,e] using (low.pow t).mul_const (A:ℝ),
    by simpa only [pow_mul,e] using (high.pow t).mul_const (A:ℝ)⟩

theorem clear (A B k n : ℕ) (hk : 0 < k) :
    (1 + 1/(k:ℝ))^n * A ≤ (B:ℝ) ↔ (k+1)^n * A ≤ k^n * B := by
  rw [show 1 + 1/(k:ℝ) = ((k:ℝ)+1)/k by field_simp,div_pow,div_mul_eq_mul_div,
    div_le_iff₀ (by positivity),mul_comm (B:ℝ)]
  norm_cast

/-- The upper test is a finite integer witness for each true bound.
Even when t is zero the characterization includes equality. -/
theorem positive_test (t A B : ℕ) (hb : 0 < B) :
    Real.exp t * A ≤ (B:ℝ) ↔
      ∃ k : ℕ, 0 < k ∧ (k+1)^((k+1)*t)*A ≤ k^((k+1)*t)*B := by
  constructor
  · intro le
    by_cases z : t = 0
    · exact ⟨1,by decide,by simpa [z] using le⟩
    have strict := lt_of_le_of_ne le (separation t A B (by omega) hb)
    obtain ⟨k,hk,test⟩ := ((eventually_gt_atTop 0).and
      ((approach t A).2.eventually_lt_const strict)).exists
    exact ⟨k,hk,(clear A B k _ hk).mp test.le⟩
  · rintro ⟨k,hk,cert⟩
    have u := pow_le_pow_left₀ (Real.exp_pos 1).le (bounds k hk).2 t
    rw [← Real.exp_nat_mul,mul_one,← pow_mul] at u
    exact (mul_le_mul_of_nonneg_right u (by positivity : (0:ℝ) ≤ A)).trans
      ((clear A B k _ hk).mpr cert)

/-- The lower test is a finite integer witness for failure. -/
theorem negative_test (t A B : ℕ) :
    (B:ℝ) < Real.exp t * A ↔
      ∃ k : ℕ, 0 < k ∧ k^(k*t)*B < (k+1)^(k*t)*A := by
  constructor
  · intro strict
    obtain ⟨k,hk,test⟩ := ((eventually_gt_atTop 0).and
      ((approach t A).1.eventually_const_lt strict)).exists
    exact ⟨k,hk,lt_of_not_ge (fun h => test.not_ge ((clear A B k _ hk).mpr h))⟩
  · rintro ⟨k,hk,cert⟩
    have u := pow_le_pow_left₀ (by positivity) (bounds k hk).1 t
    rw [← Real.exp_nat_mul,mul_one,← pow_mul] at u
    exact lt_of_lt_of_le (lt_of_not_ge fun h => cert.not_ge ((clear A B k _ hk).mp h))
      (mul_le_mul_of_nonneg_right u (by positivity))

theorem exponential_form (X P c : ℕ) (hx : 0 < X) (hp : 0 < P) :
    Real.log P ≤ (c:ℝ) * (Real.log X / 2 - 1) ↔
      Real.exp ((2*c:ℕ):ℝ) * (↑(P^2:ℕ):ℝ) ≤ (↑(X^c:ℕ):ℝ) := by
  have xp : (0:ℝ) < X := by positivity
  have pp : (0:ℝ) < P := by positivity
  push_cast
  rw [← Real.log_le_log_iff (by positivity : (0:ℝ) < Real.exp (2*↑c) * (P:ℝ)^2)
    (by positivity : (0:ℝ) < (X:ℝ)^c),
    Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp,
    Real.log_pow, Real.log_pow]
  norm_num
  constructor <;> intro h <;> linarith

/-- Generate words from permutations, placing the omitted digit
first. Digits in the tail are in increasing order of significance. -/
theorem words (n : ℕ) (hn : 8 ≤ n) :
    let X := n ^ (n-1)
    let L := ((List.range n).permutations.toFinset.image List.tail).filter
      (fun l => l.getLastD 0 ≠ 0)
    let W := L.image (Nat.ofDigits n : List ℕ → ℕ)
    W = (Ico (n ^ (n-2)) X).filter (fun x => (Nat.digits n x).Nodup) := by
  intro X L W
  have nb : 3 < n := by omega
  ext x
  constructor
  · intro h
    obtain ⟨l,hl,rfl⟩ := mem_image.mp h
    obtain ⟨u,last⟩ := mem_filter.mp hl
    obtain ⟨v,hv,rfl⟩ := mem_image.mp u
    have perm := List.mem_permutations.mp (List.mem_toFinset.mp hv)
    have d := (perm.nodup_iff.mpr List.nodup_range).tail
    have eq : Nat.digits n (Nat.ofDigits n v.tail) = v.tail := by
      refine Nat.digits_ofDigits _ (by omega) _ ?_ ?_
      · intro a ha
        exact List.mem_range.mp (perm.mem_iff.mp (List.mem_of_mem_tail ha))
      · intro ne
        rwa [List.getLastD_eq_getLast?,List.getLast?_eq_some_getLast ne,Option.getD_some] at last
    apply mem_filter.mpr
    rw [eq]
    refine ⟨OMA.R_oeis_a132129_R1_H1_R1.into_interval nb ?_,d⟩
    rw [eq,List.length_tail,perm.length_eq,List.length_range]
  · intro h
    obtain ⟨hi,nd⟩ := mem_filter.mp h
    have len := OMA.R_oeis_a132129_R1_H1_R1.len_in_interval nb hi
    have lead := (OMA.R_oeis_a132129_R1_H1_R1.leading_bound nb len).1
    have short : (Nat.digits n x).toFinset.card < (range n).card := by
      rw [List.toFinset_card_of_nodup nd,len,card_range]
      omega
    obtain ⟨a,ha,miss⟩ := exists_mem_notMem_of_card_lt_card short
    have distinct : (a :: Nat.digits n x).Nodup :=
      List.nodup_cons.mpr ⟨fun hm => miss (List.mem_toFinset.mpr hm),nd⟩
    have sub : a :: Nat.digits n x ⊆ List.range n := by
      intro i hit
      apply List.mem_range.mpr
      rcases List.mem_cons.mp hit with rfl|h'
      · exact mem_range.mp ha
      · exact Nat.digits_lt_base (by omega : 1 < n) h'
    have perm := (List.subperm_of_subset distinct sub).perm_of_length_le (by
      rw [List.length_range,List.length_cons,len]; omega)
    refine mem_image.mpr ⟨Nat.digits n x,mem_filter.mpr ⟨?_,?_⟩,Nat.ofDigits_digits _ _⟩
    · exact mem_image.mpr ⟨_,List.mem_toFinset.mpr (List.mem_permutations.mpr perm),rfl⟩
    · exact Nat.ne_of_gt (mem_Icc.mp lead).1

/-- All objects in this remaining step are finite and integral.
The precision parameter k is allowed to depend on the base. -/
def H2 : Prop :=
  ∀ n : ℕ, 8 ≤ n →
    let X := n ^ (n-1)
    let Y := X.sqrt
    let L := ((List.range n).permutations.toFinset.image List.tail).filter
      (fun l => l.getLastD 0 ≠ 0)
    let W := L.image (Nat.ofDigits n : List ℕ → ℕ)
    let Q := fun x : ℕ =>
      let a := Nat.gcd x (Y ! ^ 3)
      if 1 < a then x / a else 1
    let P := ∏ x ∈ W, Q x
    let c := W.card
    ∃ k : ℕ, 0 < k ∧ (k+1)^((k+1)*(2*c))*P^2 ≤ k^((k+1)*(2*c))*X^c

theorem criterion (h : H1) (n : ℕ) (hn : 8 ≤ n) :
    let X := n ^ (n-1)
    let Y := X.sqrt
    let L := ((List.range n).permutations.toFinset.image List.tail).filter
      (fun l => l.getLastD 0 ≠ 0)
    let W := L.image (Nat.ofDigits n : List ℕ → ℕ)
    let Q := fun x : ℕ =>
      let a := Nat.gcd x (Y ! ^ 3)
      if 1 < a then x / a else 1
    let P := ∏ x ∈ W, Q x
    let c := W.card
    ((∑ p ∈ (Ioc Y X).filter Nat.Prime,
      (((Icc 2 Y).filter (fun m => m*p ∈ W)).card : ℝ) * Real.log p) ≤ (c:ℝ) * (Real.log X / 2 - 1) ↔
      ∃ k : ℕ, 0 < k ∧ (k+1)^((k+1)*(2*c))*P^2 ≤ k^((k+1)*(2*c))*X^c) ∧
    ((c:ℝ) * (Real.log X / 2 - 1) < (∑ p ∈ (Ioc Y X).filter Nat.Prime,
      (((Icc 2 Y).filter (fun m => m*p ∈ W)).card : ℝ) * Real.log p) ↔
      ∃ k : ℕ, 0 < k ∧ k^(k*(2*c))*X^c < (k+1)^(k*(2*c))*P^2) := by
  intro X Y L W Q P c
  have xp : 0 < X := by unfold X; positivity
  have hb : ∀ x ∈ W, 0 < x ∧ x < X := by
    have eq : W = (Ico (n ^ (n-2)) X).filter (fun x => (Nat.digits n x).Nodup) := words n hn
    rw [eq]
    intro x hx
    have u := mem_Ico.mp (mem_filter.mp hx).1
    exact ⟨lt_of_lt_of_le (by positivity) u.1,u.2⟩
  have pp : 0 < P := (h X W hb).1
  have e : (∑ p ∈ (Ioc Y X).filter Nat.Prime,
      (((Icc 2 Y).filter (fun m => m*p ∈ W)).card : ℝ) * Real.log p) = Real.log P := (h X W hb).2
  rw [e]
  have a := exponential_form X P c xp pp
  constructor
  · exact a.trans (positive_test _ _ _ (pow_pos xp c))
  · exact (not_le.symm.trans ((not_congr a).trans not_le)).trans (negative_test _ _ _)

theorem main : H1 → H2 → OMA.R_oeis_a132129_R1_H1_R1.H2 := by
  intro h test n hn
  have e := (criterion h n hn).1.mpr (test n hn)
  have u := words n hn
  dsimp only at u
  rw [u] at e
  exact e

theorem exact_split : OMA.R_oeis_a132129_R1_H1_R1.H2 ↔ H1 ∧ H2 := by
  constructor
  · intro h
    refine ⟨collapse,?_⟩
    intro n hn
    apply (criterion collapse n hn).1.mp
    have u := words n hn
    dsimp only at u
    rw [u]
    exact h n hn
  · exact fun ⟨a,b⟩ => main a b

end OMA.R_oeis_a132129_R1_H1_R1_H2_R1
