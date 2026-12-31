import OMAStatements.S_oeis_a207969


namespace OMA.P_oeis_a207969

open PowerSeries Finset

private def G (c : ℕ → ℤ) :=
  ∀ p k n : ℕ, p.Prime → 0 < n →
    c (p ^ (k+1) * n) ≡ c (p ^ k * n) [ZMOD (p : ℤ) ^ (k+1)]

private noncomputable def L (b : ℕ → ℤ) : ℚ⟦X⟧ := mk fun i => (b (i+1) : ℚ)

-- Removing one Euler factor preserves every Gauss congruence.
private lemma factor (d : ℕ) :
    G (fun i => if d+1 ∣ i then ((d+1 : ℕ) : ℤ) else 0) ∧
    d⁄dX ℚ (1-X^(d+1)) =
      - L (fun i => if d+1 ∣ i then ((d+1 : ℕ) : ℤ) else 0) * (1-X^(d+1)) := by
  constructor
  · intro p k n hp hn
    rw [pow_succ' p,mul_assoc]
    dsimp only
    split_ifs with ha hb hb
    · rfl
    · obtain ⟨t,ht⟩ := ha
      have h : ¬p ∣ t := by
        rintro ⟨u,rfl⟩
        apply hb
        refine ⟨u,mul_left_cancel₀ hp.ne_zero ?_⟩
        rw [ht,mul_left_comm]
      rw [Int.modEq_iff_dvd,zero_sub,dvd_neg,← Nat.cast_pow,Int.natCast_dvd_natCast]
      apply ((hp.coprime_iff_not_dvd.mpr h).pow_left (k+1)).dvd_of_dvd_mul_right
      rw [← ht,← mul_assoc,← pow_succ']
      exact dvd_mul_right _ _
    · exact (ha (dvd_mul_of_dvd_right hb p)).elim
    · rfl
  · rw [map_sub, Derivation.map_one_eq_zero, derivative_pow, derivative_X, mul_one]
    rw [zero_sub,neg_mul,neg_inj,mul_sub,mul_one]
    ext i
    rw [← map_natCast (C (R := ℚ)),coeff_C_mul,coeff_X_pow,map_sub,coeff_mul_X_pow']
    simp only [L,coeff_mk]
    rcases lt_trichotomy i d with h|rfl|h
    · simp [h.ne,Nat.not_dvd_of_pos_of_lt (Nat.succ_pos i) (Nat.succ_lt_succ h),
        show ¬d+1 ≤ i by omega]
    · simp
    · have e : d+1 ∣ i-(d+1)+1 ↔ d+1 ∣ i+1 := by
        rw [← Nat.dvd_add_self_left (m := d+1) (n := i-(d+1)+1),show d+1+(i-(d+1)+1) = i+1 by omega]
      simp [h.ne',show d+1 ≤ i by omega,e]

private noncomputable def F (a : ℕ → ℚ) (u : ℤ⟦X⟧ˣ) : ℚ⟦X⟧ :=
  mk a * PowerSeries.map (Int.castRingHom ℚ) (u : ℤ⟦X⟧)

private def Sol (f : ℚ⟦X⟧) (b : ℕ → ℤ) :=
  constantCoeff f = 1 ∧ d⁄dX ℚ f = L b * f

-- Multiply by (1 - X^(d+1))^z. The equivalence at one step treats both signs.
private lemma adjust (a : ℕ → ℚ) (u : ℤ⟦X⟧ˣ) (b : ℕ → ℤ)
    (hs : Sol (F a u) b) (d : ℕ) (z : ℤ) :
    ∃ v : ℤ⟦X⟧ˣ, Sol (F a v) (fun i => b i - z * (if d+1 ∣ i then ((d+1 : ℕ) : ℤ) else 0)) := by
  let w (i : ℕ) : ℤ := if d+1 ∣ i then ((d+1 : ℕ) : ℤ) else 0
  let P : ℚ⟦X⟧ := 1-X^(d+1)
  have cp : constantCoeff P = 1 := by simp [P]
  have np : P ≠ 0 := fun h => by simp [h] at cp
  have hu : IsUnit (1-X^(d+1) : ℤ⟦X⟧) := isUnit_iff_constantCoeff.mpr (by simp)
  let v (i : ℤ) := u * hu.unit ^ i
  let c (i : ℤ) (j : ℕ) := b j - i * w j
  let T (i : ℤ) := Sol (F a (v i)) (c i)
  have step (i : ℤ) : T (i+1) ↔ T i := by
    have e : F a (v (i+1)) = F a (v i) * P := by
      simp [F,v,zpow_add,P,mul_assoc]
    have l : L (c (i+1)) = L (c i) - L w := by
      ext j
      simp [L,c,add_mul,sub_sub]
    have h : d⁄dX ℚ P = -L w * P := (factor d).2
    simp only [T, Sol, e, map_mul, cp, mul_one, l]
    rw [← sub_eq_zero (a := d⁄dX ℚ _), show
        d⁄dX ℚ (F a (v i)*P) - (L (c i)-L w)*(F a (v i)*P) =
        (d⁄dX ℚ (F a (v i)) - L (c i) * F a (v i))*P by
          rw [Derivation.leibniz,h]; simp only [smul_eq_mul]; ring,
        mul_eq_zero,or_iff_left np,sub_eq_zero]
  refine ⟨v z, show T z from ?_⟩
  induction z using Int.induction_on with
  | zero => simpa [T,c,v] using hs
  | succ i ih => exact (step i).mpr ih
  | pred i ih => exact (step _).mp (by simpa using ih)

private lemma lead {f b} (hs : Sol f b) (n : ℕ) (h : ∀ i < n, b (i+1) = 0) :
    coeff (n+1) f * (n+1) = (b (n+1) : ℚ) := by
  rw [← coeff_derivative,hs.2,coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (L b)*coeff j f),
    sum_range_succ,sum_eq_zero,zero_add,Nat.sub_self,coeff_zero_eq_constantCoeff,hs.1,mul_one,L,coeff_mk]
  exact fun i hi => by simp [L,h i (mem_range.mp hi)]

private lemma baseSol (a : ℕ → ℚ) (c : ℕ → ℤ) (ha : a 0 = 1)
    (hr : ∀ n, a (n+1) = (∑ i ∈ range (n+1), (c (i+1) : ℚ)*a (n-i)) / (n+1)) :
    Sol (F a 1) c := by
  simp only [F,Units.val_one,map_one,mul_one]
  refine ⟨by rw [← coeff_zero_eq_constantCoeff,coeff_mk,ha],?_⟩
  ext n
  rw [coeff_derivative,coeff_mk,hr,div_mul_cancel₀ _ (by positivity),coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (L c)*coeff j (mk a))]
  simp only [L, coeff_mk]

private lemma recover {a : ℕ → ℚ} {u : ℤ⟦X⟧ˣ} {b} (hs : Sol (F a u) b)
    (n : ℕ) (h : ∀ i < n, b (i+1) = 0) : ∃ z : ℤ, a n = z := by
  let v := (↑(u⁻¹) : ℤ⟦X⟧)
  let φ := PowerSeries.map (Int.castRingHom ℚ)
  have e : F a u * φ v = mk a := by
    simp only [F,φ,v,mul_assoc,← map_mul,Units.mul_inv,map_one,mul_one]
  refine ⟨coeff n v,?_⟩
  rw [← coeff_mk n a,← e,coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (F a u)*coeff j (φ v)),
    sum_range_succ',Nat.sub_zero,coeff_zero_eq_constantCoeff,hs.1,one_mul,sum_eq_zero,zero_add]
  · simp [φ,coeff_map]
  intro i hi
  have t := mem_range.mp hi
  have hh := lead hs i (fun j hj => h j (hj.trans t))
  rw [h i t,Int.cast_zero,mul_eq_zero,or_iff_left (by positivity)] at hh
  rw [hh,zero_mul]

private lemma divG {b} (hg : G b) (d : ℕ) (h : ∀ i < d, b (i+1) = 0) :
    ((d+1 : ℕ) : ℤ) ∣ b (d+1) := by
  rw [Int.natCast_dvd,Nat.dvd_iff_prime_pow_dvd_dvd]
  rintro p (_|k) hp ⟨n,hn⟩
  · simp
  have hn' : 0 < n := Nat.pos_of_ne_zero (fun e => by simp [e] at hn)
  have ht : 0 < p^k*n := mul_pos (pow_pos hp.pos _) hn'
  have hl : p^k*n < d+1 := by
    rw [hn,pow_succ',mul_assoc]
    exact lt_mul_of_one_lt_left ht hp.one_lt
  have e := hg p k n hp hn'
  have hz : b (p^k*n) = 0 := by
    simpa [Nat.sub_add_cancel ht] using h (p^k*n-1) (by omega)
  rw [← hn,hz] at e
  rwa [← Int.natCast_dvd,Nat.cast_pow,← Int.modEq_zero_iff_dvd]

private lemma divF {a u b} (hi : ∀ i, ∃ z : ℤ, a i = (z : ℚ)) (hs : Sol (F a u) b)
    (d : ℕ) (h : ∀ i < d, b (i+1) = 0) : ((d+1 : ℕ) : ℤ) ∣ b (d+1) := by
  choose t ht using hi
  let φ := PowerSeries.map (Int.castRingHom ℚ)
  have e : mk a = φ (mk t) := by ext i; simp [φ,coeff_map,ht]
  have he := lead hs d h
  rw [F,e,← map_mul,coeff_map] at he
  refine ⟨coeff (d+1) (mk t * (u : ℤ⟦X⟧)),?_⟩
  apply Int.cast_injective (α := ℚ)
  simpa [mul_comm] using he.symm

-- At each stage the residual logarithmic derivative starts one degree later.
private lemma criterion (a : ℕ → ℚ) (c : ℕ → ℤ) (hs : Sol (F a 1) c) :
    (∀ i, ∃ z : ℤ, a i = (z : ℚ)) ↔ G c := by
  by_cases he : (∀ i, ∃ z : ℤ, a i = (z : ℚ)) ∨ G c
  · have step (d : ℕ) : ∃ u b, Sol (F a u) b ∧ G (fun i => c i - b i) ∧
        ∀ i < d, b (i+1) = 0 := by
      induction d with
      | zero => exact ⟨1,c,hs,by simp [G],by simp⟩
      | succ d ih =>
        obtain ⟨u,b,hf,hg,h⟩ := ih
        have dv : ((d+1 : ℕ) : ℤ) ∣ b (d+1) := by
          rcases he with hi|hc
          · exact divF hi hf d h
          apply divG _ d h
          intro p k n hp hn
          simpa using (hc p k n hp hn).sub (hg p k n hp hn)
        obtain ⟨z,hz⟩ := dv
        obtain ⟨v,hv⟩ := adjust a u b hf d z
        refine ⟨v,_,hv,?_,?_⟩
        · intro p k n hp hn
          simpa only [← sub_add] using
            (hg p k n hp hn).add (((factor d).1 p k n hp hn).mul_left z)
        intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h'|rfl
        · simp [h i h', Nat.not_dvd_of_pos_of_lt (Nat.succ_pos i) (Nat.succ_lt_succ h')]
        · simp [hz,mul_comm]
    constructor
    · intro _ p k n hp hn
      have hp0 := hp.pos
      obtain ⟨u,b,_,hg,h⟩ := step (p^(k+1)*n+p^k*n)
      have hb (j : ℕ) (hj : 0 < j) (hl : j ≤ p^(k+1)*n+p^k*n) : b j = 0 := by
        simpa [Nat.sub_add_cancel hj] using h (j-1) (by omega)
      simpa [hb _ (show 0 < p^(k+1)*n by positivity) (by omega),
        hb _ (show 0 < p^k*n by positivity) (by omega)] using hg p k n hp hn
    · intro _ n
      obtain ⟨u,b,hf,_,h⟩ := step n
      exact recover hf n h
  · exact iff_of_false (fun h => he (.inl h)) (fun h => he (.inr h))

-- The trace sequence is minus the logarithmic derivative of its quadratic.
private lemma traceG (b : ℕ → ℤ) (q t : ℤ) (h₀ : b 0 = 2) (h₁ : b 1 = q)
    (h : ∀ j, b (j+2) = q*b (j+1) + t*b j) : G b := by
  let f : ℤ⟦X⟧ := 1-C q*X-C t*X^2
  let a (j : ℕ) : ℚ := (coeff j f : ℤ)
  have e : mk a = PowerSeries.map (Int.castRingHom ℚ) f := by
    ext i
    simp [a,coeff_map]
  have s : Sol (F a 1) (fun j => -b j) := by
    simp only [F, Units.val_one, map_one, mul_one,e,f,map_sub,map_mul,map_pow,map_C,map_X]
    refine ⟨by simp,?_⟩
    simp [Derivation.leibniz,Derivation.leibniz_pow,-map_intCast]
    rw [mul_comm (L _)]
    ext (_|_|j)
    · simp [L,h₁]
    · have u := h 0
      rw [h₀,h₁] at u
      simp [L,h₁,u,sub_mul,mul_assoc,sq,← map_ofNat C,-map_intCast,coeff_C]
    · simp [L,sub_mul,mul_assoc,sq,← map_ofNat C,-map_intCast]
      have u := congrArg (Int.cast (R:=ℚ)) (h (j+1))
      push_cast at u
      linear_combination u
  have hg := (criterion a _ s).mp (fun i => ⟨coeff i f,rfl⟩)
  intro p k n hp hn
  simpa using (hg p k n hp hn).neg

private lemma powers (m : ℤ) (f : ℕ → ℤ) (hg : G (fun j => m*f j^2)) (k : ℕ) :
    G (fun j => m*f j^(2*k)) := by
  intro p i n hp hn
  have e := hg p i n hp hn
  rw [Int.modEq_iff_dvd,← mul_sub] at e
  dsimp only
  rw [Int.modEq_iff_dvd,pow_mul,pow_mul,← mul_sub]
  exact e.trans (mul_dvd_mul_left m (sub_dvd_pow_sub_pow _ _ k))

private lemma squares (t : ℤ) (f : ℕ → ℤ) (z : f 0 = 0) (o : f 1 = 1)
    (h : ∀ i, f (i+2) = t*f (i+1)+f i) :
    G (fun i => (t^2+4)*f i^2) := by
  let b (i : ℕ) := (t^2+4)*f i^2+2*(-1)^i
  have c (i) : f (i+1)^2 - t*f (i+1)*f i - f i^2 = (-1)^i := by
    induction i with
    | zero => simp [z,o]
    | succ i ih => rw [h,pow_succ (-1)]; linear_combination -ih
  have u : G b := by
    apply traceG b (t^2+2) (-1)
    · simp [b,z]
    · simp [b,o];ring
    intro i
    dsimp [b]
    rw [h,pow_succ (-1) (i+1),pow_succ (-1)]
    linear_combination -2*(t^2+4)*c i
  have v : G (fun j => 2*(-1)^j) :=
    traceG _ (-2) (-1) (by norm_num) (by norm_num) (fun j => by simp only [pow_succ]; ring)
  intro p k n hp hn
  simpa only [b,add_sub_cancel_right] using (u p k n hp hn).sub (v p k n hp hn)

end OMA.P_oeis_a207969

open OMA.P_oeis_a207969 OMA.S_oeis_a207969 PowerSeries Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a207969.main := by
  intro k
  have h : G (fun i => 5*(Nat.fib i : ℤ)^2) := by
    have r := squares 1 (fun i => Nat.fib i) rfl rfl (fun i => by
      simp [Nat.fib_add_two,add_comm])
    norm_num at r
    exact r
  refine (criterion _ _ (baseSol _ _ (by rw [fibPowExpCoeffs]) ?_)).mpr (powers 5 _ h k)
  intro n
  rw [fibPowExpCoeffs,sum_range]
  push_cast
  rfl
