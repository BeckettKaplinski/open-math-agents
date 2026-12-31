import OMAStatements.S_oeis_a109875

-- Credit: @kumagi
namespace OMA.R_oeis_a109875_R1

open Real Filter OMA.S_oeis_a109875
open scoped goldenRatio

/-- Uniform access to every ordered residue class, from any starting
point. The length of the search interval is quadratic in the modulus. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ a b : ℕ, ∀ x : ℝ, 0 ≤ x →
    ∃ q r : ℕ, q ≡ a [MOD m] ∧ r ≡ b [MOD m] ∧
      x ≤ q ∧ (q:ℝ) < x + 3*(m:ℝ)^2 ∧ |(q:ℝ)*φ - r| < 1

/-- Sieve the factors up to B, but their shifted product up to B².
Does the reciprocal series of the first surviving coordinates diverge? -/
def H2 : Prop :=
  let A := fun B : ℕ => { q : ℕ | B < q ∧ ∃ r : ℕ, |(q:ℝ)*φ - r| < 1 ∧
    q.Coprime B.factorial ∧ r.Coprime B.factorial ∧
    (q*r-2).Coprime (B^2).factorial }
  ∀ f : ℕ → ℕ, (∀ B ≥ 2, IsLeast (A B) (f B)) →
    ¬ Summable (fun B => 1/(f B:ℝ))

lemma offset {m : ℕ} (hm : 0 < m) (a b : ℕ) :
    ∃ d < m, d + a ≡ b [MOD m] := by
  have h := Nat.mod_lt a hm
  let t := b + m - a%m
  refine ⟨t%m,Nat.mod_lt _ hm,?_⟩
  apply ((Nat.mod_modEq t m).add (Nat.mod_modEq a m).symm).trans
  rw [show t + a%m = b + m by unfold t; omega]
  exact Nat.add_mod_right b m

lemma round_up {m : ℕ} (hm : 0 < m) (a : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    ∃ q : ℕ, q ≡ a [MOD m] ∧ x ≤ q ∧ (q:ℝ) < x + m := by
  obtain ⟨d,hd,ha⟩ := offset hm ⌈x⌉₊ a
  have h : (d:ℝ) + 1 ≤ m := by exact_mod_cast hd
  refine ⟨_,ha,?_,?_⟩ <;> push_cast
  · linarith [Nat.le_ceil x, Nat.cast_nonneg (α := ℝ) d]
  · linarith [Nat.ceil_lt_add_one hx]

/-- The Fibonacci map expands the longitudinal error by at most φ
and contracts the transverse error by exactly 1/φ. The preimage of
any ordered pair of residues can be prescribed at each step. -/
lemma lift_strip {m : ℕ} (hm : 0 < m) (j a b : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    ∃ q r : ℕ, q ≡ a [MOD m] ∧ r ≡ b [MOD m] ∧
      x ≤ q ∧ (q:ℝ) < x + φ^j*m ∧
      x*φ ≤ r ∧ (r:ℝ) < (x + φ^j*m)*φ ∧
      |(q:ℝ)*φ - r| * φ^j < φ*m := by
  have hp := goldenRatio_pos
  have hg := one_lt_goldenRatio
  have hsq := goldenRatio_sq
  induction j generalizing a b x with
  | zero =>
    obtain ⟨q,hq,hq₁,hq₂⟩ := round_up hm a x hx
    obtain ⟨r,hr,hr₁,hr₂⟩ := round_up hm b (x*φ) (by positivity)
    rw [pow_zero]
    have hm' : (m:ℝ) < φ*m := by nlinarith
    refine ⟨q,r,hq,hr,hq₁,by simpa using hq₂,hr₁,by linarith,?_⟩
    rw [mul_one,abs_lt]
    constructor <;> nlinarith
  | succ j ih =>
    obtain ⟨d,_,hd⟩ := offset hm a b
    obtain ⟨q,r,hq,hr,hq₁,hq₂,hr₁,hr₂,he⟩ := ih d a (x/φ) (by positivity)
    rw [div_mul_cancel₀ x hp.ne'] at hr₁
    rw [add_mul,div_mul_cancel₀ x hp.ne'] at hr₂
    have hy : x/φ + x = x*φ := by
      apply mul_right_cancel₀ hp.ne'
      rw [add_mul,div_mul_cancel₀ _ hp.ne']
      nlinarith only [congrArg (fun z => x*z) hsq]
    refine ⟨r,q+r,hr,(hq.add hr).trans hd,hr₁,?_,?_,?_,?_⟩
    · rw [pow_succ]
      linarith
    · push_cast
      linarith
    · push_cast
      rw [pow_succ]
      nlinarith only [hq₂,hr₂,hy,congrArg (fun z => φ^j*m*z) hsq]
    · push_cast
      have hid : ((r:ℝ)*φ - (q+r))*φ = -((q:ℝ)*φ - r) := by
        nlinarith only [congrArg (fun z => (r:ℝ)*z) hsq]
      have hh := congrArg abs hid
      rw [abs_mul,abs_of_pos hp,abs_neg] at hh
      rw [pow_succ',← mul_assoc,hh]
      exact he

theorem strip : H1 := by
  intro m hm a b x hx
  have hp := goldenRatio_pos
  have h : ∃ i : ℕ, (m:ℝ) < φ^i := pow_unbounded_of_one_lt _ one_lt_goldenRatio
  let i := Nat.find h
  have hi : (m:ℝ) < φ^i := Nat.find_spec h
  have hi' : i ≠ 0 := by
    intro hzero
    rw [hzero,pow_zero] at hi
    exact hi.not_ge (by exact_mod_cast (show 1 ≤ m by omega))
  have hsmall : φ^(i-1) ≤ m :=
    le_of_not_gt (Nat.find_min h (show i-1 < i by omega))
  have hl : φ*m < φ^(i+1) := by
    rw [pow_succ']
    exact mul_lt_mul_of_pos_left hi hp
  have hr : φ^(i+1) ≤ 3*m := by
    rw [show i+1 = i-1+2 by omega,pow_add,goldenRatio_sq]
    nlinarith [goldenRatio_lt_two]
  obtain ⟨q,r,hq,hr',hxq,hqx,_,_,he⟩ := lift_strip hm (i+1) a b x hx
  refine ⟨q,r,hq,hr',hxq,?_,?_⟩
  · nlinarith
  · exact lt_of_mul_lt_mul_right (by rw [one_mul]; exact he.trans hl)
      (by positivity : 0 ≤ φ^(i+1))

lemma coprime_one {u m : ℕ} (h : u ≡ 1 [MOD m]) : u.Coprime m := by
  apply Nat.coprime_of_dvd'
  intro d _ hv hd
  exact Nat.modEq_zero_iff_dvd.mp
    ((h.of_dvd hd).symm.trans (Nat.modEq_zero_iff_dvd.mpr hv))

lemma coprime_shift {q r m : ℕ} (h : 2 ≤ q*r) (hq : q ≡ 1 [MOD m])
    (hr : r ≡ 1 [MOD m]) : (q*r-2).Coprime m := by
  apply Nat.coprime_of_dvd'
  intro d _ hv hd
  have hh : 2 ≡ 1 [MOD d] := by
    have hs := (Nat.modEq_zero_iff_dvd.mpr hv).symm.add_right 2
    rw [zero_add,Nat.sub_add_cancel h] at hs
    exact hs.trans ((hq.mul hr).of_dvd hd)
  simpa using (Nat.modEq_iff_dvd' (by decide : 1 ≤ 2)).mp hh.symm

lemma bounds {q r : ℕ} (hq : 2 ≤ q) (h : |(q:ℝ)*φ - r| < 1) :
    q < r ∧ r ≤ 2*q := by
  have hφ : 3/2 < φ := by nlinarith [goldenRatio_sq,one_lt_goldenRatio]
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
  obtain ⟨ha,hb⟩ := abs_lt.mp h
  constructor
  · exact_mod_cast (show (q:ℝ) < r by nlinarith)
  · have hh : r < 2*q+1 := by
      exact_mod_cast (show (r:ℝ) < 2*q+1 by nlinarith [goldenRatio_lt_two])
    omega

/-- There are survivors in every long enough interval, even arbitrarily
far beyond B. In particular the least survivor exists. -/
theorem survivors (hs : H1) :
  let A := fun B : ℕ => { q : ℕ | B < q ∧ ∃ r : ℕ, |(q:ℝ)*φ - r| < 1 ∧
    q.Coprime B.factorial ∧ r.Coprime B.factorial ∧
    (q*r-2).Coprime (B^2).factorial }
  ∀ B ≥ 2, ∀ N : ℕ, B < N → ∃ q ∈ A B, N ≤ q ∧ q < N + 3*((B^2).factorial)^2 := by
  intro A B hb N hn
  let m := (B^2).factorial
  obtain ⟨q,r,hq,hr,hlo,hhi,hg⟩ :=
    hs m (Nat.factorial_pos _) 1 1 N (by positivity)
  have hnq : N ≤ q := by exact_mod_cast hlo
  have hqr := (bounds (by omega : 2 ≤ q) hg).1
  have hdiv : B.factorial ∣ m := Nat.factorial_dvd_factorial (by nlinarith)
  refine ⟨q,⟨by omega,r,hg,(coprime_one hq).of_dvd_right hdiv,
    (coprime_one hr).of_dvd_right hdiv,coprime_shift (by nlinarith) hq hr⟩,hnq,?_⟩
  exact_mod_cast hhi

lemma rough_prime {u B : ℕ} (hu : 2 ≤ u) (h : u.Coprime B.factorial)
    (hle : u ≤ B^2) : u.Prime := by
  by_contra hn
  have hs := Nat.minFac_sq_le_self (by omega : 0 < u) hn
  have hl : u.minFac ≤ B := by nlinarith
  have hp := Nat.minFac_prime (by omega : u ≠ 1)
  exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt (Nat.minFac_dvd u)
    (Nat.dvd_factorial hp.pos hl) h

/-- The use of the square cutoff at the product turns the interval
up to B²/2 into a primality certificate for all three entries. -/
theorem certify :
  let A := fun B : ℕ => { q : ℕ | B < q ∧ ∃ r : ℕ, |(q:ℝ)*φ - r| < 1 ∧
    q.Coprime B.factorial ∧ r.Coprime B.factorial ∧
    (q*r-2).Coprime (B^2).factorial }
  ∀ B ≥ 2, ∀ q ∈ A B, 2*q ≤ B^2 → ∃ r : ℕ, |(q:ℝ)*φ - r| < 1 ∧ q.Prime ∧ r.Prime ∧ (q*r-2).Prime := by
  intro A B hb q hq hsize
  obtain ⟨hq',r,hg,hq₁,hr₁,hp₁⟩ := hq
  obtain ⟨hr,hr'⟩ := bounds (by omega : 2 ≤ q) hg
  have hp : q < q*r-2 := by
    have : 3*q ≤ q*r := by nlinarith
    omega
  have hle : q*r ≤ (B^2)^2 := by
    rw [sq (B^2)]
    exact Nat.mul_le_mul (by omega) (by omega)
  exact ⟨r,hg,rough_prime (by omega) hq₁ (by omega),rough_prime (by omega) hr₁ (by omega),
    rough_prime (by omega) hp₁ (by omega)⟩

lemma enters :
  let A := fun B : ℕ => { q : ℕ | B < q ∧ ∃ r : ℕ, |(q:ℝ)*φ - r| < 1 ∧
    q.Coprime B.factorial ∧ r.Coprime B.factorial ∧
    (q*r-2).Coprime (B^2).factorial }
  ∀ {B q r : ℕ}, B < q → |(q:ℝ)*φ - r| < 1 → q.Prime → r.Prime →
    (q*r-2).Prime → q ∈ A B := by
  intro A B q r hhi hg hq hr hp
  have hqr := (bounds hq.two_le hg).1
  have hbp : B^2 < q*r-2 := by
    have : (B+1)*(B+2) ≤ q*r := Nat.mul_le_mul hhi (by omega)
    have hqr' := hq.two_le
    have hpos : 2 < q*r := by nlinarith
    have he := Nat.sub_add_cancel hpos.le
    by_cases hz : B = 0
    · subst B; simpa using (show 0 < q*r-2 by omega)
    · nlinarith
  exact ⟨hhi,r,hg,hq.coprime_factorial_of_lt hhi,hr.coprime_factorial_of_lt (by omega),
    hp.coprime_factorial_of_lt hbp⟩

/-- Once a first survivor enters the certified range, it stays first
until the cutoff reaches it. -/
theorem plateau :
  let A := fun B : ℕ => { q : ℕ | B < q ∧ ∃ r : ℕ, |(q:ℝ)*φ - r| < 1 ∧
    q.Coprime B.factorial ∧ r.Coprime B.factorial ∧
    (q*r-2).Coprime (B^2).factorial }
  ∀ f : ℕ → ℕ, (∀ B ≥ 2, IsLeast (A B) (f B)) →
    ∀ B ≥ 2, 2*f B ≤ B^2 → ∀ C, B ≤ C → C < f B → f C = f B := by
  intro A f hf B hb hsize C hc hlt
  have hc' : 2 ≤ C := hb.trans hc
  obtain ⟨r,hg,hq,hr,hp⟩ := certify B hb _ (hf B hb).1 hsize
  apply le_antisymm ((hf C hc').2 (enters hlt hg hq hr hp))
  obtain ⟨hs,u,hu,h₁,h₂,h₃⟩ := (hf C hc').1
  have hd := Nat.factorial_dvd_factorial hc
  exact (hf B hb).2 ⟨hc.trans_lt hs,u,hu,h₁.of_dvd_right hd,h₂.of_dvd_right hd,
    h₃.of_dvd_right (Nat.factorial_dvd_factorial (by gcongr))⟩

theorem neighbour :
  let A := fun B : ℕ => { q : ℕ | B < q ∧ ∃ r : ℕ, |(q:ℝ)*φ - r| < 1 ∧
    q.Coprime B.factorial ∧ r.Coprime B.factorial ∧
    (q*r-2).Coprime (B^2).factorial }
  ∀ f : ℕ → ℕ, (∀ B ≥ 2, IsLeast (A B) (f B)) →
    ∀ q ≥ 4, f (q-1) = q ↔
      ∃ r : ℕ, |(q:ℝ)*φ - r| < 1 ∧ q.Prime ∧ r.Prime ∧ (q*r-2).Prime := by
  intro A f hf q hq
  have hb : 2 ≤ q-1 := by omega
  have hs := hf (q-1) hb
  constructor
  · intro he
    rw [he] at hs
    apply certify (q-1) hb q hs.1
    have : q = q-1+1 := by omega
    nlinarith
  · rintro ⟨r,hg,hp,hr,h⟩
    have : q-1 < f (q-1) := hs.1.1
    exact le_antisymm (hs.2 (enters (by omega) hg hp hr h)) (by omega)

/-- In the absence of larger terms each late survivor is forced past
the quadratic threshold. In that case the reciprocal tail is summable. -/
lemma converges :
  let A := fun B : ℕ => { q : ℕ | B < q ∧ ∃ r : ℕ, |(q:ℝ)*φ - r| < 1 ∧
    q.Coprime B.factorial ∧ r.Coprime B.factorial ∧
    (q*r-2).Coprime (B^2).factorial }
  ∀ f : ℕ → ℕ, (∀ B ≥ 2, f B ∈ A B) → ∀ L : ℕ, (∀ p ∈ S, p ≤ L) →
    Summable (fun B => 1/(f B:ℝ)) := by
  intro A f hf L hl
  have hs := (Real.summable_one_div_nat_pow (p := 2)).mpr (by decide)
  apply Summable.of_norm_bounded_eventually (hs.mul_left 2)
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop L] with B hb hL
  have hg : B^2 < 2*f B := by
    by_contra! h
    obtain ⟨r,hg,hq,hr,hp⟩ := certify B hb (f B) (hf B hb) h
    have hbf : B < f B := (hf B hb).1
    have hh := (bounds hq.two_le hg).1
    have ht : 3*f B ≤ f B*r := by nlinarith
    have hv := hl (f B*r-2) ⟨hp,f B,r,hq,hr,Nat.sub_add_cancel (by omega),hg⟩
    omega
  have hb' : (0:ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have hf' : (0:ℝ) < f B := by exact_mod_cast (show 0 < f B from lt_trans (by omega) (hf B hb).1)
  have h' : (B:ℝ)^2 < 2*f B := by exact_mod_cast hg
  rw [Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 1/(f B:ℝ))]
  field_simp
  linarith

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a109875.main := by
  intro hs hd
  let A := fun B : ℕ => { q : ℕ | B < q ∧ ∃ r : ℕ, |(q:ℝ)*φ - r| < 1 ∧
    q.Coprime B.factorial ∧ r.Coprime B.factorial ∧
    (q*r-2).Coprime (B^2).factorial }
  let f := fun B => sInf (A B)
  have hf (B : ℕ) (hb : 2 ≤ B) : IsLeast (A B) (f B) := by
    obtain ⟨q,hq,_⟩ := survivors hs B hb (B+1) (by omega)
    exact isLeast_csInf (show (A B).Nonempty from ⟨q,hq⟩)
  apply Set.infinite_of_forall_exists_gt
  intro L
  by_contra! h
  exact hd f hf (converges f (fun B hb => (hf B hb).1) L h)

/-- Every sufficiently large genuine triple gives a block [⌊q/2⌋, q)
on which the least survivors are at most q. The block contributes at
least one half to the series, however sparse the triples themselves. -/
theorem diverges (hi : Set.Infinite S) : H2 := by
  unfold H2
  intro A f hf hs
  obtain ⟨s,hsmall⟩ := summable_iff_vanishing_norm.mp hs (1/2) (by norm_num)
  let L := s.sup id + 2
  obtain ⟨p,⟨hp,q,r,hq,hr,he,hg⟩,hbig⟩ := hi.exists_gt (2*(2*L)^2)
  obtain ⟨hqr,hrq⟩ := bounds hq.two_le hg
  have hqbig : 2*L < q := by
    by_contra! h
    have : q*r ≤ (2*L)*(2*(2*L)) := Nat.mul_le_mul h (by omega)
    nlinarith
  let t := Finset.Ico (q/2) q
  have hd : Disjoint t s := by
    rw [Finset.disjoint_left]
    intro B hb hbs
    have hh := (Finset.mem_Ico.mp hb).1
    have hh' : B ≤ s.sup id := Finset.le_sup (f := id) hbs
    unfold L at hqbig
    omega
  have hblock (B : ℕ) (hB : B ∈ t) : 1/(q:ℝ) ≤ 1/(f B:ℝ) := by
    obtain ⟨hlo,hhi⟩ := Finset.mem_Ico.mp hB
    have hb : 2 ≤ B := by unfold L at hqbig; omega
    have hA : q ∈ A B := enters hhi hg hq hr (by rwa [← he,Nat.add_sub_cancel])
    have hb' : B < f B := (hf B hb).1.1
    exact one_div_le_one_div_of_le (by exact_mod_cast (show 0 < f B by omega))
      (by exact_mod_cast (show f B ≤ q from (hf B hb).2 hA))
  apply (hsmall t hd).not_ge
  calc
    1/2 ≤ ∑ _B ∈ t, 1/(q:ℝ) := by
      rw [Finset.sum_const,nsmul_eq_mul,show t.card = q-q/2 from Nat.card_Ico _ _]
      have hqp : (0:ℝ) < q := by exact_mod_cast hq.pos
      have hh : (q:ℝ) ≤ 2*((q-q/2:ℕ):ℝ) := by
        exact_mod_cast (show q ≤ 2*(q-q/2) by omega)
      field_simp
      linarith
    _ ≤ _ := (Finset.sum_le_sum hblock).trans (le_abs_self _)

theorem exact_criterion : Set.Infinite S ↔ H2 :=
  ⟨diverges,main strip⟩

/-- The quadratic dependence in the strip theorem has the correct order.
The integral norm of e - dφ is nonzero and a multiple of m². -/
lemma norm_gap {m : ℕ} {d e : ℤ} (hd : d ≠ 0)
    (hdm : (m:ℤ) ∣ d) (hem : (m:ℤ) ∣ e)
    (hs : |(d:ℝ)*φ - e| < 2) :
    (m:ℝ)^2 < 4 + 2*Real.sqrt 5*|(d:ℝ)| := by
  let z : ℤ := e*e - d*e - d*d
  have hz : (z:ℝ) = ((d:ℝ)*φ - e)*((d:ℝ)*ψ - e) := by
    unfold z
    push_cast
    linear_combination - (d:ℝ)^2 * goldenRatio_mul_goldenConj +
      ((d:ℝ)*e) * goldenRatio_add_goldenConj
  have hne : (z:ℝ) ≠ 0 := by
    rw [hz]
    exact mul_ne_zero (sub_ne_zero.mpr ((goldenRatio_irrational.intCast_mul hd).ne_int e))
      (sub_ne_zero.mpr ((goldenConj_irrational.intCast_mul hd).ne_int e))
  have hdv : (m:ℤ)^2 ∣ z := by
    rw [sq]
    exact dvd_sub (dvd_sub (mul_dvd_mul hem hem) (mul_dvd_mul hdm hem))
      (mul_dvd_mul hdm hdm)
  have hlow : (m:ℝ)^2 ≤ |(z:ℝ)| := by
    have hne' : z ≠ 0 := by exact_mod_cast hne
    have hab : (m:ℤ)^2 ∣ |z| := by
      rcases le_total 0 z with h|h
      · rwa [abs_of_nonneg h]
      · rwa [abs_of_nonpos h,dvd_neg]
    have hl := Int.le_of_dvd (abs_pos.mpr hne') hab
    exact_mod_cast hl
  have hu : |(d:ℝ)*ψ - e| < 2 + Real.sqrt 5*|(d:ℝ)| := by
    calc
      _ = |((d:ℝ)*φ - e) - (φ-ψ)*d| := by congr 1; ring
      _ ≤ |(d:ℝ)*φ - e| + |(φ-ψ)*d| := abs_sub _ _
      _ < _ := by
        rw [abs_mul,goldenRatio_sub_goldenConj,abs_of_nonneg (Real.sqrt_nonneg _)]
        exact add_lt_add_left hs _
  rw [hz,abs_mul] at hlow
  exact hlow.trans_lt (by nlinarith [abs_nonneg ((d:ℝ)*ψ-e)])

theorem spacing {m q r u v : ℕ} (hne : q ≠ u)
    (hq : q ≡ u [MOD m]) (hr : r ≡ v [MOD m])
    (h : |(q:ℝ)*φ - r| < 1) (h' : |(u:ℝ)*φ - v| < 1) :
    (m:ℝ)^2 < 4 + 2*Real.sqrt 5*|(u:ℝ) - q| := by
  have hs : |(((u:ℤ)-q:ℤ):ℝ)*φ - (((v:ℤ)-r:ℤ):ℝ)| < 2 := by
    push_cast
    rw [abs_lt] at h h' ⊢
    constructor <;> linarith
  have H := norm_gap (by omega : (u:ℤ)-q ≠ 0)
    (Nat.modEq_iff_dvd.mp hq) (Nat.modEq_iff_dvd.mp hr) hs
  push_cast at H
  exact H

end OMA.R_oeis_a109875_R1
