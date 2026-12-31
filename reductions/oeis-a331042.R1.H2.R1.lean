import OMAReductions.R_oeis_a331042_R1
import Mathlib

-- Credit: @kumagi
namespace OMA.R_oeis_a331042_R1_H2_R1

/-- At any large product, dominate the entire corresponding layer
by a smaller integer with a factor of 3/2 to spare. -/
def H1 : Prop :=
  let U := fun a b : ℕ => { t : ℕ × ℕ × ℕ |
    let x := t.1
    let y := t.2.1
    let z := t.2.2
    0 < x ∧ x ≤ y ∧ y ≤ z ∧ x%2=y%2 ∧ x%2=z%2 ∧ b*(x*y)*z = a*(x+y+z) }
  ∀ a b K : ℕ, 0 < a → 36 < K →
    ∃ m : ℕ, 0 < m ∧ m < K ∧
      3*{t ∈ U a b | t.1*t.2.1 = K}.ncard ≤ 2*(U m 1).ncard

/-- The residual finite searches for each integer part. For K > 36
we need only multiplicities above 13 with more than a third of the
points beyond the first layer, and a subquadratic denominator. -/
def H2 : Prop :=
  let D := fun a b : ℕ => ((Finset.Icc 1 (Nat.sqrt (3 * a / b))).sigma fun x =>
    (a * (a + b * x * x)).divisors.filter fun d =>
      let e := a * (a + b * x * x) / d
      let y := (a + d) / (b * x)
      let z := (a + e) / (b * x)
      b * x * y = a + d ∧ b * x * z = a + e ∧ x ≤ y ∧ y ≤ z ∧
        x % 2 = y % 2 ∧ x % 2 = z % 2).card
  let U := fun a b : ℕ => { t : ℕ × ℕ × ℕ |
    let x := t.1
    let y := t.2.1
    let z := t.2.2
    0 < x ∧ x ≤ y ∧ y ≤ z ∧ x%2=y%2 ∧ x%2=z%2 ∧ b*(x*y)*z = a*(x+y+z) }
  ∀ a b : ℕ, 0 < a → 1 < b → a.Coprime b → a % 2 = 1 → b % 2 = 1 →
    2 * b ≤ (a / b + 2) * (a / b + 6) →
    (let K := a/b+1
     let R := 18*K^2/b
     let L := min R (2*(K+R)^2/b)
     K ≤ 36 ∨ (K ≤ 2*L^4 ∧ 13 < D a b ∧
       D a b < 3*{t ∈ U a b | K < t.1*t.2.1}.ncard)) →
    3 ≤ D a b → ∃ m : ℕ, 1 ≤ m ∧ m ≤ a / b ∧ D a b ≤ D m 1

variable {a b K L P Q R u v w x y z : ℕ}

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/422976 (our determinant estimate)
lemma small_product {d : ℕ} (hd : 0 < d) (hx : 0 < x) (hu : x ≤ u)
    (h : u*d ≤ L) : d*(d+x*x) ≤ 2*L^2 := by
  have hu' := (Nat.le_mul_of_pos_right u hd).trans h
  have hd' := (Nat.le_mul_of_pos_left d (show 0 < u by omega)).trans h
  have hdx : d*x ≤ L := by rw [mul_comm]; exact (Nat.mul_le_mul_right _ hu).trans h
  nlinarith only [Nat.mul_le_mul hd' hd', Nat.mul_le_mul hdx (hu.trans hu')]

lemma annihilate (he : u*(b*P) = u*a + P*(P+x*x)) : u*a ≡ 0 [MOD P] := by
  refine Nat.modEq_zero_iff_dvd.mpr ?_
  have h : P ∣ u*(b*P) := dvd_mul_of_dvd_right (dvd_mul_left P b) u
  rw [he] at h
  exact (Nat.dvd_add_iff_left (dvd_mul_right P (P+x*x))).mpr h

lemma projected {d : ℕ} (hu : u*a ≡ 0 [MOD P]) (hq : Q = P+d)
    (he : v*(b*Q) = v*a + Q*(Q+y*y)) :
    u*(v*d)*b ≡ u*(d*(d+y*y)) [MOD P] := by
  have hd : Q ≡ d [MOD P] := by subst Q; exact Nat.add_mod_left _ _
  calc
    u*(v*d)*b = u*(v*(b*d)) := by ring
    _ ≡ u*(v*(b*Q)) [MOD P] := ((hd.symm.mul_left b).mul_left v).mul_left u
    _ = v*(u*a) + u*(Q*(Q+y*y)) := by rw [he]; ring
    _ ≡ v*0 + u*(d*(d+y*y)) [MOD P] :=
      (hu.mul_left v).add ((hd.mul (hd.add_right _)).mul_left u)
    _ = _ := by simp

/-- Evaluate both larger products modulo the smaller one. The
positive offsets cancel after replacing congruence by equality. -/
lemma pivot (hK : 2*L^4 < K) (hp : K < P) (hq : P < Q) (hr : P < R)
    (hu : u ≤ L) (hu' : 0 < u) (hu₀ : u*a ≡ 0 [MOD P])
    (hy : 0 < y) (hv : y ≤ v) (hv' : v*(Q-K) ≤ L)
    (hz : 0 < z) (hw : z ≤ w) (hw' : w*(R-K) ≤ L)
    (eq : v*(b*Q) = v*a + Q*(Q+y*y)) (er : w*(b*R) = w*a + R*(R+z*z)) :
    w*(Q-P+y*y) = v*(R-P+z*z) := by
  let d := Q-P
  let e := R-P
  have hd : 0 < d := Nat.sub_pos_of_lt hq
  have he : 0 < e := Nat.sub_pos_of_lt hr
  have vd := (Nat.mul_le_mul_left v (show d ≤ Q-K by unfold d; omega)).trans hv'
  have we := (Nat.mul_le_mul_left w (show e ≤ R-K by unfold e; omega)).trans hw'
  have hq' := projected hu₀ (show Q = P+d by unfold d; omega) eq
  have hr' := projected hu₀ (show R = P+e by unfold e; omega) er
  have hc : u*(w*e)*(d*(d+y*y)) ≡ u*(v*d)*(e*(e+z*z)) [MOD P] := by
    calc
      _ = w*e*(u*(d*(d+y*y))) := by ring
      _ ≡ w*e*(u*(v*d)*b) [MOD P] := hq'.symm.mul_left _
      _ = v*d*(u*(w*e)*b) := by ring
      _ ≡ v*d*(u*(e*(e+z*z))) [MOD P] := hr'.mul_left _
      _ = _ := by ring
  have hbound : L*L*(2*L^2) < P := by
    rw [show L*L*(2*L^2) = 2*L^4 by ring]
    omega
  have h := hc.eq_of_lt_of_lt
    (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul hu we) (small_product hd hy hv vd)) hbound)
    (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul hu vd) (small_product he hz hw we)) hbound)
  apply Nat.eq_of_mul_eq_mul_left (show 0 < u*d*e by positivity)
  change u*d*e*(w*(d+y*y)) = u*d*e*(v*(e+z*z))
  linear_combination h

theorem sparse :
  ∀ a b K L : ℕ, 0 < a → 2*L^4 < K →
    ∀ E : Set ℕ, E.Finite →
    (∀ P ∈ E, K < P ∧ ∃ u x : ℕ, 0 < x ∧ x ≤ u ∧ u*(P-K) ≤ L ∧
      u*(b*P) = u*a + P*(P+x*x)) →
    E.ncard ≤ 3 := by
  intro a b K L ha hK E hfin gate
  by_contra! many
  let F := hfin.toFinset
  have hc : 3 < F.card := by rw [Set.ncard_eq_toFinset_card E hfin] at many; exact many
  let f : Fin F.card ↪o ℕ := F.orderEmbOfFin rfl
  let i : Fin F.card := ⟨0,by omega⟩
  let j : Fin F.card := ⟨1,by omega⟩
  let k : Fin F.card := ⟨2,by omega⟩
  let l : Fin F.card := ⟨3,hc⟩
  have mem (s : Fin F.card) : f s ∈ E := hfin.mem_toFinset.mp (F.orderEmbOfFin_mem rfl s)
  have hij := f.strictMono (show i < j from Nat.zero_lt_succ _)
  have hjk := f.strictMono (show j < k from Nat.lt_succ_self _)
  have hkl := f.strictMono (show k < l from Nat.lt_succ_self _)
  obtain ⟨hi,u,x,hx,hxu,hu,ei⟩ := gate _ (mem i)
  obtain ⟨hj,t,s,hs,hst,ht,ej⟩ := gate _ (mem j)
  obtain ⟨_,v,y,hy,hyv,hv,ek⟩ := gate _ (mem k)
  obtain ⟨_,w,z,hz,hzw,hw,el⟩ := gate _ (mem l)
  have hu' := (Nat.le_mul_of_pos_right u (Nat.sub_pos_of_lt hi)).trans hu
  have ht' := (Nat.le_mul_of_pos_right t (Nat.sub_pos_of_lt hj)).trans ht
  have h₁ := pivot hK hi (hij.trans hjk) (hij.trans (hjk.trans hkl)) hu'
    (hx.trans_le hxu) (annihilate ei) hy hyv hv hz hzw hw ek el
  have h₂ := pivot hK hj hjk (hjk.trans hkl) ht'
    (hs.trans_le hst) (annihilate ej) hy hyv hv hz hzw hw ek el
  have hvw : w = v := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hij)
    rw [show f k-f i = (f k-f j)+(f j-f i) by omega,
      show f l-f i = (f l-f j)+(f j-f i) by omega] at h₁
    linarith only [h₁,h₂]
  subst w
  have he := Nat.eq_of_mul_eq_mul_left (hy.trans_le hyv) h₁
  have he' : f k+y*y = f l+z*z := by omega
  rw [he'] at ek
  have h₃ : f l*(v*a) = f k*(v*a) := by
    linarith only [congrArg (fun n => f l*n) ek,congrArg (fun n => f k*n) el]
  exact hkl.ne (Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (hy.trans_le hyv) ha) h₃.symm)

lemma same_product (hK : 2*L^4 < K) (hp : K < P)
    (hx : 0 < x) (hu : x ≤ u) (hu' : u*(P-K) ≤ L)
    (hy : 0 < y) (hv : y ≤ v) (hv' : v*(P-K) ≤ L)
    (h : u*(b*P) = u*a + P*(P+x*x)) (h' : v*(b*P) = v*a + P*(P+y*y)) :
    x = y := by
  have eup := (Nat.le_mul_of_pos_right u (Nat.sub_pos_of_lt hp)).trans hu'
  have evp := (Nat.le_mul_of_pos_right v (Nat.sub_pos_of_lt hp)).trans hv'
  have he : v*(P+x*x) = u*(P+y*y) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < P by omega)
    linarith only [congrArg (fun n => v*n) h,congrArg (fun n => u*n) h']
  have hl : L*L*L < P := by
    have hL : 0 < L := by omega
    have hm := Nat.pow_le_pow_right hL (by decide : 3 ≤ 4)
    nlinarith only [hm,hK,hp]
  have e₁ : v*(x*x) < P := lt_of_le_of_lt
    (by rw [← mul_assoc]; exact Nat.mul_le_mul (Nat.mul_le_mul evp (hu.trans eup)) (hu.trans eup)) hl
  have e₂ : u*(y*y) < P := lt_of_le_of_lt
    (by rw [← mul_assoc]; exact Nat.mul_le_mul (Nat.mul_le_mul eup (hv.trans evp)) (hv.trans evp)) hl
  have h₀ : P ≡ 0 [MOD P] := Nat.modEq_zero_iff_dvd.mpr dvd_rfl
  have hmod : v*(x*x) ≡ u*(y*y) [MOD P] := by
    have h₁ := (h₀.add_right (x*x)).mul_left v
    have h₂ := (h₀.add_right (y*y)).mul_left u
    rw [he,zero_add] at h₁
    rw [zero_add] at h₂
    exact h₁.symm.trans h₂
  have hh := hmod.eq_of_lt_of_lt e₁ e₂
  have e : v = u := Nat.eq_of_mul_eq_mul_right (show 0 < P by omega)
    (by linarith only [he,hh])
  subst v
  nlinarith [Nat.eq_of_mul_eq_mul_left (hx.trans_le hu) hh]

-- Credit: @para1lel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a331042.R1.lean#L51-L148 (via LTS Wiki)
-- The parent uses the divisor substitution of @nijv and @wzwzwz9394.
private lemma bounds {a b x y z : ℕ} (ha : 0 < a) (hx : 0 < x) (hy : x ≤ y)
    (hz : y ≤ z) (he : b * (x*y) * z = a * (x+y+z)) :
    a < b * (x*y) ∧ b * (x*y) ≤ 3*a := by
  have zpos : 0 < z := by omega
  constructor
  · exact Nat.lt_of_mul_lt_mul_right (by rw [he]; exact Nat.mul_lt_mul_of_pos_left (by omega) ha :
      a * z < b * (x*y) * z)
  · apply Nat.le_of_mul_le_mul_right _ zpos
    rw [he, show 3*a*z = a*(3*z) by ring]
    exact Nat.mul_le_mul_left _ (by omega)

private lemma unique_last {a b x y z w : ℕ} (ha : 0 < a) (hx : 0 < x) (hy : x ≤ y)
    (hz : y ≤ z) (he : b * (x*y) * z = a * (x+y+z))
    (hf : b * (x*y) * w = a * (x+y+w)) : z = w := by
  have hp := (bounds ha hx hy hz he).1
  apply Nat.eq_of_mul_eq_mul_left (show 0 < b * (x*y) - a by omega)
  rw [Nat.sub_mul, Nat.sub_mul, he, hf, mul_add a (x+y), mul_add a (x+y)]
  omega

private lemma factors {a b x y z d e : ℕ} (hb : 0 < b) (hx : 0 < x)
    (h₁ : b*x*y = a+d) (h₂ : b*x*z = a+e) :
    d*e = a*(a+b*x*x) ↔ b * (x*y) * z = a * (x+y+z) := by
  have f : d*e + b*x*(a*(x+y+z)) = a*(a+b*x*x) + b*x*(b*(x*y)*z) := by
    have h₃ := congrArg (fun n : ℕ => n * (b*x*z)) h₁
    have h₄ := congrArg (fun n : ℕ => n * d) h₂
    have h₅ := congrArg (fun n : ℕ => n * a) h₁
    linarith only [h₃, h₄, h₅]
  constructor
  · intro h
    apply Nat.eq_of_mul_eq_mul_left (show 0 < b*x by positivity)
    omega
  · intro h
    rw [h] at f
    omega

private lemma divisor_count {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (T : Set (ℕ × ℕ × ℕ))
    (hT : ∀ x y z, (x,y,z) ∈ T ↔ 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x % 2 = y % 2 ∧
      x % 2 = z % 2 ∧ b * (x*y) * z = a * (x+y+z)) :
    T.Finite ∧ T.ncard = (fun a b : ℕ => ((Finset.Icc 1 (Nat.sqrt (3 * a / b))).sigma fun x =>
    (a * (a + b * x * x)).divisors.filter fun d =>
      let e := a * (a + b * x * x) / d
      let y := (a + d) / (b * x)
      let z := (a + e) / (b * x)
      b * x * y = a + d ∧ b * x * z = a + e ∧ x ≤ y ∧ y ≤ z ∧
        x % 2 = y % 2 ∧ x % 2 = z % 2).card) a b := by
  let F : Finset ((_ : ℕ) × ℕ) := (Finset.Icc 1 (Nat.sqrt (3 * a / b))).sigma fun x =>
    (a * (a + b * x * x)).divisors.filter fun d =>
      let e := a * (a + b * x * x) / d
      let y := (a + d) / (b * x)
      let z := (a + e) / (b * x)
      b * x * y = a + d ∧ b * x * z = a + e ∧ x ≤ y ∧ y ≤ z ∧
        x % 2 = y % 2 ∧ x % 2 = z % 2
  let f : ℕ × ℕ × ℕ → (_ : ℕ) × ℕ := fun ⟨x,y,_⟩ => ⟨x, b*x*y-a⟩
  have maps : Set.MapsTo f T ↑F := by
    rintro ⟨x,y,z⟩ h
    obtain ⟨hx,hy,hz,hxy,hxz,he⟩ := (hT _ _ _).mp h
    obtain ⟨hl,hu⟩ := bounds ha hx hy hz he
    rw [← mul_assoc] at hl hu
    have hl' := hl.trans_le (Nat.mul_le_mul_left (b*x) hz)
    let d := b*x*y-a
    let e := b*x*z-a
    have hd : 0 < d := Nat.sub_pos_of_lt hl
    have h₁ : b*x*y = a+d := by unfold d; omega
    have h₂ : b*x*z = a+e := by unfold e; omega
    have hf := (factors hb hx h₁ h₂).mpr he
    have hj : a*(a+b*x*x)/d = e := Nat.div_eq_of_eq_mul_right hd hf.symm
    have hk : (a+d)/(b*x) = y := Nat.div_eq_of_eq_mul_right (by positivity) h₁.symm
    have hm : (a+e)/(b*x) = z := Nat.div_eq_of_eq_mul_right (by positivity) h₂.symm
    change (⟨x,d⟩ : (_ : ℕ) × ℕ) ∈ F
    simp only [F, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, hj, hk, hm]
    refine ⟨⟨hx, Nat.le_sqrt.mpr ((Nat.le_div_iff_mul_le hb).mpr ?_)⟩,
      Nat.mem_divisors.mpr ⟨⟨e,hf.symm⟩, by positivity⟩, h₁, h₂, hy, hz, hxy, hxz⟩
    rw [show x*x*b = b*x*x by ring]
    exact (Nat.mul_le_mul_left (b*x) hy).trans hu
  have inj : Set.InjOn f T := by
    rintro ⟨x,y,z⟩ h ⟨u,v,w⟩ h' he
    obtain ⟨hx,hy,hz,_,_,hz₁⟩ := (hT _ _ _).mp h
    obtain ⟨hu,hv,hw,_,_,hz₂⟩ := (hT _ _ _).mp h'
    have ex : x = u := congrArg Sigma.fst he
    subst u
    have ey : b*x*y-a = b*x*v-a := congrArg (fun t : (_ : ℕ) × ℕ => t.snd) he
    have l := (bounds ha hx hy hz hz₁).1
    have r := (bounds ha hu hv hw hz₂).1
    rw [← mul_assoc] at l r
    have eq := Nat.eq_of_mul_eq_mul_left (show 0 < b*x by positivity) (show b*x*y = b*x*v by omega)
    subst v
    rw [unique_last ha hx hy hz hz₁ hz₂]
  refine ⟨Set.Finite.of_injOn maps inj F.finite_toSet, ?_⟩
  change T.ncard = F.card
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun t _ => f t) maps (fun _ _ h h' e => inj h h' e) ?_
  rintro ⟨x,d⟩ h
  change (⟨x,d⟩ : (_ : ℕ) × ℕ) ∈ F at h
  simp only [F, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Nat.mem_divisors] at h
  obtain ⟨⟨hx,_⟩,⟨hd,_⟩,h₁,h₂,hy,hz,hu,hv⟩ := h
  refine ⟨(x,_,_), (hT _ _ _).mpr ⟨hx,hy,hz,hu,hv,
    (factors hb hx h₁ h₂).mp (Nat.mul_div_cancel' hd)⟩, ?_⟩
  simp [f, h₁]

lemma encode (ha : 0 < a) (hb : 0 < b) (hK : a < b*K) (hp : K < x*y)
    (hx : 0 < x) (hy : x ≤ y) (hz : y ≤ z) (he : b*(x*y)*z = a*(x+y+z))
    (hd : b ∣ x+y+z) :
    ∃ u : ℕ, x ≤ u ∧ u*(x*y-K) ≤ 18*K^2/b ∧
      u*(b*(x*y)) = u*a + (x*y)*(x*y+x*x) := by
  obtain ⟨k,hk⟩ := hd
  have hk' : 0 < k := Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at hk; omega)
  have ht : x*y*z = a*k := by
    apply Nat.eq_of_mul_eq_mul_left hb
    rw [hk] at he
    linarith only [he]
  have eq : x*k*(b*(x*y)) = x*k*a + (x*y)*(x*y+x*x) := by
    linarith only [congrArg (fun i => x*(x*y)*i) hk,congrArg (fun i => x*i) ht]
  refine ⟨x*k,Nat.le_mul_of_pos_right _ hk',?_,eq⟩
  have h₁ : x*y ≤ 3*K := Nat.le_of_mul_le_mul_left
    (show b*(x*y) ≤ b*(3*K) by linarith only [(bounds ha hx hy hz he).2,hK]) hb
  have h₂ : x*y+x*x ≤ 6*K := by linarith [Nat.mul_le_mul_left x hy]
  rw [Nat.le_div_iff_mul_le hb]
  have h₃ := Nat.sub_add_cancel hp.le
  linarith only [eq,Nat.mul_le_mul h₁ h₂,Nat.mul_le_mul_left (x*k) hK.le,
    congrArg (fun i => x*k*b*i) h₃]
lemma tight {u : ℕ} (hb : 0 < b) (hk : a < b*K) (h : K < P)
    (hx : x*x ≤ P) (hu : 0 < u) (h₁ : u*(P-K) ≤ R)
    (he : u*(b*P) = u*a + P*(P+x*x)) :
    u*(P-K) ≤ min R (2*(K+R)^2/b) := by
  have hp : P ≤ K+R := by
    have := (Nat.le_mul_of_pos_left (P-K) hu).trans h₁
    omega
  refine le_min h₁ ((Nat.le_div_iff_mul_le hb).mpr ?_)
  have hh : P+x*x ≤ 2*(K+R) := by omega
  linarith only [he,Nat.mul_le_mul hp hh,Nat.mul_le_mul_left u hk.le,
    congrArg (fun i => u*b*i) (Nat.sub_add_cancel h.le)]

/-- Apply the determinant bound to a finite family of triples,
without a parity restriction. The preliminary estimate R also bounds
the largest product by K+R, which improves the second estimate. -/
lemma off_layer (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    (hk : a < b*K) (hR : R = 18*K^2/b) (hL : L = min R (2*(K+R)^2/b))
    (hsmall : 2*L^4 < K) (F : Set (ℕ × ℕ × ℕ)) (hfin : F.Finite)
    (ht : ∀ x y z, (x,y,z) ∈ F →
      0 < x ∧ x ≤ y ∧ y ≤ z ∧ K < x*y ∧ b*(x*y)*z = a*(x+y+z)) :
    F.ncard ≤ 3 := by
  let f := fun t : ℕ × ℕ × ℕ => t.1*t.2.1
  have hold (x y z : ℕ) (h : (x,y,z) ∈ F) :
      K < x*y ∧ 0 < x ∧ ∃ u, x ≤ u ∧ u*(x*y-K) ≤ L ∧
        u*(b*(x*y)) = u*a + (x*y)*(x*y+x*x) := by
    obtain ⟨hx,hy,hz,hh,he⟩ := ht x y z h
    have hd : b ∣ x+y+z := hc.symm.dvd_of_dvd_mul_left ⟨x*y*z,by rw [← he]; ring⟩
    obtain ⟨u,hu,h₁,hu'⟩ := encode ha hb hk hh hx hy hz he hd
    refine ⟨hh,hx,u,hu,?_,hu'⟩
    rw [hL,hR]
    exact tight hb hk hh (Nat.mul_le_mul_left x hy) (hx.trans_le hu) h₁ hu'
  have inj : Set.InjOn f F := by
    rintro ⟨x,y,z⟩ h ⟨i,j,k⟩ h' heq
    change x*y = i*j at heq
    obtain ⟨hP,hx,u,hu,hul,eu⟩ := hold x y z h
    obtain ⟨_,hi,v,hv,hvl,ev⟩ := hold i j k h'
    rw [← heq] at hvl ev
    have ex := same_product hsmall hP hx hu hul hi hv hvl eu ev
    subst i
    have ey := Nat.eq_of_mul_eq_mul_left hx heq
    subst j
    obtain ⟨_,hy,hz,_,h₁⟩ := ht _ _ _ h
    obtain ⟨_,_,_,_,h₂⟩ := ht _ _ _ h'
    rw [unique_last ha hx hy hz h₁ h₂]
  change F.ncard ≤ 3
  rw [← inj.ncard_image]
  apply sparse a b K L ha hsmall _ (hfin.image f)
  rintro _ ⟨⟨x,y,z⟩,h,rfl⟩
  obtain ⟨hP,hx,u,hu,hul,eu⟩ := hold x y z h
  exact ⟨hP,u,x,hx,hu,hul,eu⟩


/-- Split a factor q off K such that every two-factor decomposition
has a side divisible by q. The obstruction for q ≥ 4 divides 36. -/
lemma split_factor {K : ℕ} (h : 36 < K) :
    ∃ q N : ℕ, 4 ≤ q ∧ 0 < N ∧ K = q*N ∧
      ∀ i j : ℕ, i*j = K → q ∣ i ∨ q ∣ j := by
  have cube {p : ℕ} (hp : p.Prime) (hd : p*p*p ∣ K) (i j : ℕ) (he : i*j = K) :
      p*p ∣ i ∨ p*p ∣ j := by
    by_cases hi : p ∣ i
    · obtain ⟨u,rfl⟩ := hi
      have h₁ : p*p ∣ u*j := by
        apply Nat.dvd_of_mul_dvd_mul_left hp.pos
        rw [← mul_assoc, ← mul_assoc p u, he]
        exact hd
      rcases hp.dvd_mul.mp (dvd_trans (dvd_mul_right p p) h₁) with hu|hj
      · exact Or.inl (Nat.mul_dvd_mul_left p hu)
      obtain ⟨v,rfl⟩ := hj
      have h₂ : p ∣ u*v := by
        apply Nat.dvd_of_mul_dvd_mul_left hp.pos
        rwa [mul_left_comm]
      exact (hp.dvd_mul.mp h₂).imp (Nat.mul_dvd_mul_left p) (Nat.mul_dvd_mul_left p)
    · have h₁ : p*p ∣ i*j := by rw [he]; exact dvd_trans (dvd_mul_right _ p) hd
      rw [← pow_two]
      exact Or.inr ((hp.coprime_iff_not_dvd.mpr hi).pow_left 2 |>.dvd_of_dvd_mul_left
        (by rw [pow_two]; exact h₁))
  suffices ∃ q : ℕ, 4 ≤ q ∧ q ∣ K ∧ ∀ i j : ℕ, i*j = K → q ∣ i ∨ q ∣ j by
    obtain ⟨q,hq,⟨n,rfl⟩,hc⟩ := this
    exact ⟨q,n,hq,Nat.pos_of_ne_zero (fun hn => by rw [hn,mul_zero] at h; omega),rfl,hc⟩
  let g := K.gcd 36
  have hg : g ∣ K := Nat.gcd_dvd_left _ _
  have hs : g ≤ 36 := Nat.gcd_le_right _ (by decide)
  have he := Nat.mul_div_cancel' hg
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show K/g ≠ 1 by
    intro h₁; rw [h₁,mul_one] at he; omega)
  have ht := (Nat.dvd_div_iff_mul_dvd hg).mp hd
  have hd' : p ∣ K := dvd_trans (dvd_mul_left _ _) ht
  by_cases hl : 4 ≤ p
  · exact ⟨p,hl,hd',fun i j e => hp.dvd_mul.mp (e.symm ▸ hd')⟩
  have h₁ : p*p ∣ 36 := by
    have : p = 2 ∨ p = 3 := by have := hp.two_le; omega
    rcases this with rfl|rfl <;> decide
  have h₂ : p ∣ g := Nat.dvd_gcd hd' (dvd_trans (dvd_mul_right p p) h₁)
  have h₃ : p*p ∣ K := dvd_trans (Nat.mul_dvd_mul_right h₂ p) ht
  have h₄ : p*p*p ∣ K := dvd_trans (Nat.mul_dvd_mul_right (Nat.dvd_gcd h₃ h₁) p) ht
  exact ⟨p*p,Nat.mul_le_mul hp.two_le hp.two_le,h₃,cube hp h₄⟩

section Count

variable (T : ℕ → ℕ → Set (ℕ × ℕ × ℕ))
  (hT : ∀ a b x y z, (x,y,z) ∈ T a b ↔ 0 < x ∧ x ≤ y ∧ y ≤ z ∧
    x%2=y%2 ∧ x%2=z%2 ∧ b*(x*y)*z = a*(x+y+z))

include hT

/-- At the integer 4N−1 every divisor of N yields an odd triple,
and each unordered factor pair yields another, even triple. -/
lemma integer_family {N m : ℕ} (hN : 0 < N) (hm : m+1 = 4*N) :
    3*N.divisors.card ≤ 2*(T m 1).ncard := by
  let D := (↑N.divisors : Set ℕ)
  let S := { d ∈ D | d ≤ N/d }
  let A := { t ∈ T m 1 | t.1 = 1 }
  let B := { t ∈ T m 1 | t.1 ≠ 1 }
  have hd : D.Finite := Finset.finite_toSet _
  have hs : S.Finite := hd.subset fun _ h => h.1
  have hf := (divisor_count (by omega : 0 < m) (by decide : 0 < 1) _ (hT m 1)).1
  have ha : A.Finite := hf.subset fun _ h => h.1
  have hb : B.Finite := hf.subset fun _ h => h.1
  have hD (d : ℕ) (h : d ∈ D) : d ∣ N := (Nat.mem_divisors.mp h).1
  have hS : D ⊆ S ∪ (fun d => N/d) '' S := by
    intro d h
    by_cases h₁ : d ≤ N/d
    · exact Or.inl ⟨h,h₁⟩
    have e := Nat.div_div_self (hD d h) hN.ne'
    exact Or.inr ⟨N/d,⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (hD d h),hN.ne'⟩,
      by rw [e]; omega⟩,e⟩
  have h₂ : D.ncard ≤ S.ncard + S.ncard :=
    (Set.ncard_le_ncard hS (hs.union (hs.image _))).trans
      ((Set.ncard_union_le _ _).trans (Nat.add_le_add_left (Set.ncard_image_le hs) _))
  have h₃ : D.ncard ≤ A.ncard := by
    apply Set.ncard_le_ncard_of_injOn (fun d => (1,m+2*d,m+2*(m*(N/d)))) _ _ ha
    · intro d h
      have he := Nat.mul_div_cancel' (hD d h)
      have hl : d ≤ m*(N/d) := by
        have h₁ : 0 < N/d := Nat.pos_of_ne_zero (fun e => by rw [e,mul_zero] at he; omega)
        exact (Nat.le_of_dvd hN (hD d h)).trans
          ((show N ≤ m by omega).trans (Nat.le_mul_of_pos_right _ h₁))
      refine ⟨(hT _ _ _ _ _).mpr ⟨by decide,by omega,by omega,by omega,by omega,?_⟩,rfl⟩
      linarith only [congrArg (fun i => m*i) hm,congrArg (fun i => 4*m*i) he]
    · intro i _ j _ h
      have h₁ : m+2*i = m+2*j := congrArg (fun t => t.2.1) h
      omega
  have h₄ : S.ncard ≤ B.ncard := by
    apply Set.ncard_le_ncard_of_injOn (fun d => (2*d,2*(N/d),m*(2*d+2*(N/d)))) _ _ hb
    · intro d h
      have he := Nat.mul_div_cancel' (hD d h.1)
      have hl := h.2
      have hi : 0 < d := Nat.pos_of_dvd_of_pos (hD d h.1) hN
      have hz := Nat.le_mul_of_pos_left (2*d+2*(N/d)) (show 0 < m by omega)
      refine ⟨(hT _ _ _ _ _).mpr ⟨by omega,by omega,by omega,by omega,?_,?_⟩,
        show 2*d ≠ 1 by omega⟩
      · rw [Nat.mul_mod m,show (2*d+2*(N/d))%2=0 by omega,mul_zero]; omega
      · rw [show 2*d*(2*(N/d)) = m+1 by linarith only [hm,he]]
        ring
    · intro i _ j _ h
      have h₁ : 2*i = 2*j := congrArg Prod.fst h
      omega
  have hu : A ∪ B ⊆ T m 1 := fun _ h => h.elim And.left And.left
  have hdis : Disjoint A B := Set.disjoint_left.mpr fun _ h h' => h'.2 h.2
  have hh := Set.ncard_le_ncard hu hf
  rw [Set.ncard_union_eq hdis ha hb] at hh
  rw [← Set.ncard_coe_finset]
  change 3*D.ncard ≤ _
  omega

/-- Encode an ordered pair of product K by a divisor of the
smaller N. Ordering recovers both sides from the one retained. -/
lemma first_layer {a b K q N : ℕ} (ha : 0 < a) (hq : 4 ≤ q) (hn : 0 < N)
    (hk : K = q*N) (hc : ∀ i j : ℕ, i*j = K → q ∣ i ∨ q ∣ j) :
    {t ∈ T a b | t.1*t.2.1 = K}.ncard ≤ N.divisors.card := by
  let f := fun t : ℕ × ℕ × ℕ => if q ∣ t.1 then t.2.1 else t.1
  let A := {t ∈ T a b | t.1*t.2.1 = K}
  have hd (x y z : ℕ) (h : (x,y,z) ∈ A) :
      let d := f (x,y,z)
      d ∣ N ∧ min d (K/d) = x ∧ max d (K/d) = y := by
    have he : x*y = K := h.2
    obtain ⟨hx,hy,_⟩ := (hT a b x y z).mp h.1
    have h₁ : 0 < y := by omega
    simp only [f]
    split_ifs with e
    · refine ⟨Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < q) ?_,?_⟩
      · rw [← hk,← he]
        exact Nat.mul_dvd_mul_right e _
      rw [Nat.div_eq_of_eq_mul_left h₁ he.symm,min_eq_right hy,max_eq_left hy]
      trivial
    · refine ⟨Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < q) ?_,?_⟩
      · rw [← hk,← he,mul_comm x y]
        exact Nat.mul_dvd_mul_right ((hc x y he).resolve_left e) _
      rw [Nat.div_eq_of_eq_mul_right hx he.symm,min_eq_left hy,max_eq_right hy]
      trivial
  rw [← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard_of_injOn f _ _ (Finset.finite_toSet _)
  · rintro ⟨x,y,z⟩ ht
    exact Nat.mem_divisors.mpr ⟨(hd x y z ht).1,hn.ne'⟩
  · rintro ⟨x,y,z⟩ ht ⟨i,j,k⟩ ht' e
    obtain ⟨_,h₁,h₂⟩ := hd _ _ _ ht
    obtain ⟨_,h₃,h₄⟩ := hd _ _ _ ht'
    rw [e] at h₁ h₂
    have ex := h₃.symm.trans h₁
    have ey := h₄.symm.trans h₂
    subst i; subst j
    obtain ⟨hx,hy,hz,_,_,he⟩ := (hT _ _ _ _ _).mp ht.1
    obtain ⟨_,_,_,_,_,he'⟩ := (hT _ _ _ _ _).mp ht'.1
    rw [unique_last ha hx hy hz he he']

lemma thirteen : 13 ≤ (T 15 1).ncard := by
  let S : Finset (ℕ × ℕ × ℕ) := {(1,17,135),(1,19,75),(1,21,55),(1,23,45),
    (1,25,39),(1,27,35),(2,8,150),(2,10,36),(3,7,25),(3,9,15),(4,4,120),
    (5,5,15),(5,7,9)}
  have hc : S.card = 13 := by decide
  have ok : ∀ t ∈ S, 0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
      t.1%2=t.2.1%2 ∧ t.1%2=t.2.2%2 ∧ 1*(t.1*t.2.1)*t.2.2 = 15*(t.1+t.2.1+t.2.2) := by
    decide
  rw [← hc,← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard (fun t h => (hT _ _ _ _ _).mpr (ok t h))
    (divisor_count (by decide) (by decide) _ (hT 15 1)).1

end Count

theorem dominate : H1 := by
  unfold H1
  intro U a b K ha hk
  have hU : ∀ a b x y z, (x,y,z) ∈ U a b ↔ 0 < x ∧ x ≤ y ∧ y ≤ z ∧
      x%2=y%2 ∧ x%2=z%2 ∧ b*(x*y)*z = a*(x+y+z) := by intros; rfl
  obtain ⟨q,N,hq,hn,he,hc⟩ := split_factor hk
  have hl : 4*N ≤ K := by rw [he]; exact Nat.mul_le_mul_right N hq
  refine ⟨4*N-1,by omega,by omega,?_⟩
  exact (Nat.mul_le_mul_left 3 (first_layer U hU (b:=b) ha hq hn he hc)).trans
    (integer_family U hU hn (by omega))

theorem main : H1 → H2 → OMA.R_oeis_a331042_R1.H2 := by
  intro hs hl
  unfold OMA.R_oeis_a331042_R1.H2
  intro D a b ha hb hc ho hodd h₁ h₂
  let K := a/b+1
  have hb' : 0 < b := by omega
  by_cases hK : K ≤ 36
  · exact hl a b ha hb hc ho hodd h₁ (Or.inl hK) h₂
  let U := fun a b : ℕ => { t : ℕ × ℕ × ℕ |
    let x := t.1
    let y := t.2.1
    let z := t.2.2
    0 < x ∧ x ≤ y ∧ y ≤ z ∧ x%2=y%2 ∧ x%2=z%2 ∧ b*(x*y)*z = a*(x+y+z) }
  have hU : ∀ a b x y z, (x,y,z) ∈ U a b ↔ 0 < x ∧ x ≤ y ∧ y ≤ z ∧
      x%2=y%2 ∧ x%2=z%2 ∧ b*(x*y)*z = a*(x+y+z) := by intros; rfl
  have hD (a b : ℕ) (h₃ : 0 < a) (h₄ : 0 < b) : (U a b).ncard = D a b :=
    (divisor_count h₃ h₄ _ (hU a b)).2
  by_cases h13 : D a b ≤ 13
  · refine ⟨15,by decide,by unfold K at hK; omega,?_⟩
    rw [← hD _ _ (by decide : 0 < 15) (by decide : 0 < 1)]
    exact h13.trans (thirteen U hU)
  let A := {t ∈ U a b | t.1*t.2.1 = K}
  let F := {t ∈ U a b | K < t.1*t.2.1}
  have hf := (divisor_count ha hb' _ (hU a b)).1
  have hsub : U a b ⊆ A ∪ F := by
    rintro ⟨x,y,z⟩ ht
    obtain ⟨hx,hy,hz,_,_,he⟩ := (hU _ _ _ _ _).mp ht
    have hh : a/b < x*y :=
      (Nat.div_lt_iff_lt_mul hb').mpr (by rw [mul_comm]; exact (bounds ha hx hy hz he).1)
    rcases le_iff_eq_or_lt.mp (show K ≤ x*y from hh) with h|h
    · exact Or.inl ⟨ht,h.symm⟩
    · exact Or.inr ⟨ht,h⟩
  have hsum : D a b ≤ A.ncard + F.ncard := by
    rw [← hD a b ha hb']
    exact (Set.ncard_le_ncard hsub
      (hf.subset (fun _ h => h.elim And.left And.left))).trans (Set.ncard_union_le _ _)
  by_cases hpart : D a b < 3*F.ncard
  case neg =>
    obtain ⟨m,hm,hlt,hmany⟩ := hs a b K ha (by omega)
    change 3*A.ncard ≤ 2*(U m 1).ncard at hmany
    refine ⟨m,hm,by unfold K at hlt; omega,?_⟩
    rw [← hD _ _ hm (by decide : 0 < 1)]
    omega
  let R := 18*K^2/b
  let L := min R (2*(K+R)^2/b)
  have hL : K ≤ 2*L^4 := by
    by_contra! h
    have hk : a < b*K := by
      rw [mul_comm]
      exact (Nat.div_lt_iff_lt_mul hb').mp (Nat.lt_succ_self _)
    have hsmall : F.ncard ≤ 3 := by
      apply off_layer ha hb' hc hk rfl rfl h F (hf.subset (fun _ h => h.1))
      intro x y z ht
      obtain ⟨hx,hy,hz,_,_,he⟩ := (hU _ _ _ _ _).mp ht.1
      exact ⟨hx,hy,hz,ht.2,he⟩
    omega
  exact hl a b ha hb hc ho hodd h₁ (Or.inr ⟨hL,lt_of_not_ge h13,hpart⟩) h₂

/-- For the remaining K > 36 the denominator is O(K^(7/4)). -/
theorem power_saving (hj : 0 < K) (h : let R := 18*K^2/b
    K ≤ 2*(min R (2*(K+R)^2/b))^4) :
    b < 90*K ∨ b^4 ≤ 162*K^7 := by
  let R := 18*K^2/b
  by_cases hs : b < 90*K
  · exact Or.inl hs
  right
  have hr : 5*R ≤ K := by
    have h₁ : R*b ≤ 18*K^2 := Nat.div_mul_le_self _ _
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 18*K by positivity)
    linarith only [h₁,Nat.mul_le_mul_left R (show 90*K ≤ b by omega)]
  have h₂ : 2*(K+R)^2 ≤ 3*K^2 := by
    nlinarith [Nat.pow_le_pow_left (show 5*(K+R) ≤ 6*K by omega) 2]
  let L := min R (2*(K+R)^2/b)
  have ht : L*b ≤ 3*K^2 :=
    (Nat.mul_le_mul (min_le_right _ _) (le_refl b)).trans ((Nat.div_mul_le_self _ _).trans h₂)
  apply Nat.le_of_mul_le_mul_left _ hj
  calc
    K*b^4 ≤ 2*L^4*b^4 := Nat.mul_le_mul_right _ h
    _ = 2*(L*b)^4 := by ring
    _ ≤ 2*(3*K^2)^4 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left ht 4)
    _ = K*(162*K^7) := by ring

end OMA.R_oeis_a331042_R1_H2_R1
