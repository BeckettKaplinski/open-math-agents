import OMAReductions.R_oeis_a331042_R1
import Mathlib

-- Credit: @kumagi
namespace OMA.R_oeis_a331042_R1_H1_R1

/-- A sparse set of products on the far side of a cutoff. Here
u is x times the reduced perimeter multiplier. -/
def H1 : Prop :=
  ∀ a b K L : ℕ, 0 < a → 2*L^4 < K →
    ∀ E : Set ℕ, E.Finite →
    (∀ P ∈ E, K < P ∧ ∃ u x : ℕ, 0 < x ∧ x ≤ u ∧ u*(P-K) ≤ L ∧
      u*(b*P) = u*a + P*(P+x*x)) →
    E.ncard ≤ 3

/-- The remaining finite searches for each integer part. For large J
only consider four or more points outside the first product, and
impose a power saving on the quadratic denominator bound. -/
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
  ∀ a b : ℕ, 0 < a → 1 < b → a.Coprime b → (a % 2 = 0 ∨ b % 2 = 0) →
    (if b % 2 = 0 then 16 else 4) * b ≤ (a / b + 2) * (a / b + 6) →
    (let J := a/b/4+1
     let B := 4*b / a.gcd (4*b)
     let R := 18*J^2/B
     let L := min R (2*(J+R)^2/B)
     J < 7 ∨ (J ≤ 2*L^4 ∧ 4 ≤ {t ∈ U a b | 4*J < t.1*t.2.1}.ncard)) →
    3 ≤ D a b → ∃ m : ℕ, 1 ≤ m ∧ m ≤ a / b ∧ D a b ≤ D m 1

variable {a b K L P Q R u v w x y z : ℕ}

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

theorem sparse : H1 := by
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
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a331042.R1.lean#L51-L153 (via LTS Wiki)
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

private lemma prodParity {x y : ℕ} (h : x % 2 = y % 2) : x*y % 2 = x % 2 := by
  rw [Nat.mul_mod, ← h]
  rcases Nat.mod_two_eq_zero_or_one x with e | e <;> rw [e]

/-- Keep the divisibility in the parent's perimeter argument, so the
factor of two or eight also improves the new cutoff. -/
lemma scaled (hb : 0 < b) (hc : a.Coprime b) (hp : a%2=0 ∨ b%2=0)
    (hxy : x%2 = y%2) (hxz : x%2 = z%2) (he : b*(x*y)*z = a*(x+y+z)) :
    x%2=0 ∧ ((if b%2=0 then 8 else 2)*b) ∣ x+y+z := by
  have hd : b ∣ x+y+z := hc.symm.dvd_of_dvd_mul_left ⟨x*y*z,by rw [← he]; ring⟩
  obtain ⟨k,hk⟩ := hd
  have ht : x*y*z = a*k := by
    apply Nat.eq_of_mul_eq_mul_left hb
    rw [hk] at he
    linarith only [he]
  rw [hk,mul_comm _ b]
  split_ifs with eb
  · have c : Nat.Coprime 2 a := hc.symm.of_dvd_left (Nat.dvd_of_mod_eq_zero eb)
    have ex : x%2=0 := by
      have : (x+y+z)%2=0 := by rw [hk,Nat.mul_mod,eb]; simp
      omega
    have hd8 : 8 ∣ a*k := by
      rw [← ht]
      exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.dvd_of_mod_eq_zero ex)
        (Nat.dvd_of_mod_eq_zero (hxy.symm.trans ex))) (Nat.dvd_of_mod_eq_zero (hxz.symm.trans ex))
    exact ⟨ex,Nat.mul_dvd_mul_left _ ((c.pow_left 3).dvd_of_dvd_mul_left hd8)⟩
  · have ea := hp.resolve_right eb
    have ex : x%2=0 := by
      have : (x*y*z)%2=0 := by rw [ht,Nat.mul_mod,ea]; simp
      rw [prodParity ((prodParity hxy).trans hxz),prodParity hxy] at this
      exact this
    have e : b*k%2=0 := by rw [← hk]; omega
    rw [Nat.mul_mod,show b%2=1 by omega,one_mul,Nat.mod_mod] at e
    exact ⟨ex,Nat.mul_dvd_mul_left _ (Nat.dvd_of_mod_eq_zero e)⟩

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
lemma off_layer (hs : H1) (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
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
  apply hs a b K L ha hsmall _ (hfin.image f)
  rintro _ ⟨⟨x,y,z⟩,h,rfl⟩
  obtain ⟨hP,hx,u,hu,hul,eu⟩ := hold x y z h
  exact ⟨hP,u,x,hx,hu,hul,eu⟩

section Count
variable (T : ℕ → ℕ → Set (ℕ × ℕ × ℕ))
  (hT : ∀ a b x y z, (x,y,z) ∈ T a b ↔ 0 < x ∧ x ≤ y ∧ y ≤ z ∧
    x%2=y%2 ∧ x%2=z%2 ∧ b*(x*y)*z = a*(x+y+z))

include hT

/-- Divide all tangency lengths by two, then reduce the slope a/(4b). -/
lemma normalized (hs : H1) (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    (hp : a%2=0 ∨ b%2=0) {J B : ℕ} (hk : a < b*(4*J))
    (hB : B = 4*b / a.gcd (4*b)) (hR : R = 18*J^2/B)
    (hL : L = min R (2*(J+R)^2/B)) (hsmall : 2*L^4 < J) :
    {t ∈ T a b | 4*J < t.1*t.2.1}.ncard ≤ 3 := by
  let g := a.gcd (4*b)
  let A := a/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ ha
  have ea : g*A = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have eb : g*B = 4*b := by rw [hB]; exact Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hA : 0 < A := Nat.pos_of_ne_zero (fun he => by rw [he,mul_zero] at ea; omega)
  have hB' : 0 < B := Nat.pos_of_ne_zero (fun he => by rw [he,mul_zero] at eb; omega)
  have hAB : A.Coprime B := by rw [hB]; exact Nat.coprime_div_gcd_div_gcd hg
  have hJ : A < B*J := Nat.lt_of_mul_lt_mul_left (a := g)
    (by rw [ea,← mul_assoc,eb]; linarith)
  let F := {t ∈ T a b | 4*J < t.1*t.2.1}
  let f := fun t : ℕ × ℕ × ℕ => (t.1/2,t.2.1/2,t.2.2/2)
  have hf : F.Finite := (divisor_count ha hb _ (hT a b)).1.subset (fun _ h => h.1)
  have ev (x y z : ℕ) (h : (x,y,z) ∈ F) :
      x%2=0 ∧ y%2=0 ∧ z%2=0 := by
    obtain ⟨_,_,_,h₁,h₂,he⟩ := (hT _ _ _ _ _).mp h.1
    have := (scaled hb hc hp h₁ h₂ he).1
    omega
  have inj : Set.InjOn f F := by
    rintro ⟨x,y,z⟩ h ⟨i,j,k⟩ h' he
    have := ev x y z h
    have := ev i j k h'
    simp [f] at he
    simp only [Prod.mk.injEq]; omega
  change F.ncard ≤ 3
  rw [← inj.ncard_image]
  apply off_layer hs hA hB' hAB hJ hR hL hsmall _ (hf.image f)
  intro x y z h
  obtain ⟨⟨i,j,k⟩,ht,he⟩ := h
  have h₀ := ev i j k ht
  simp [f] at he
  obtain ⟨hi,hj,hk',_,_,eq⟩ := (hT _ _ _ _ _).mp ht.1
  have h₁ : 4*J < i*j := ht.2
  rw [show i=2*x by omega,show j=2*y by omega] at eq h₁
  rw [show k=2*z by omega] at eq
  refine ⟨by omega,by omega,by omega,by linarith,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2*g by positivity)
  linarith only [eq,congrArg (fun i => i*(x+y+z)) ea,congrArg (fun i => i*(x*y)*z) eb]

/-- Three spare points at 4h, outside the product 4(h+1).
Use d = 2, floor((h+1)/2), h in the factorization de = h(h+1),
taking h/2 for even h. -/
lemma spare {h : ℕ} (hh : 6 ≤ h) :
    3 ≤ {t ∈ T (4*h) 1 | t.1*t.2.1 ≠ 4*(h+1)}.ncard := by
  let U := {t ∈ T (4*h) 1 | t.1*t.2.1 ≠ 4*(h+1)}
  have hf : U.Finite :=
    (divisor_count (by omega : 0 < 4*h) (by decide : 0 < 1) _ (hT (4*h) 1)).1.subset
      (fun _ h => h.1)
  let g := fun d e => (2,2*(h+d),2*(h+e))
  have mem (d e : ℕ) (hd : 2 ≤ d) (hle : d ≤ e) (he : d*e = h*(h+1)) :
      g d e ∈ U := by
    refine ⟨(hT _ _ _ _ _).mpr ⟨by decide,by omega,by omega,by omega,by omega,?_⟩,?_⟩
    · linarith only [he]
    · change 2*(2*(h+d)) ≠ _
      omega
  obtain ⟨d,e,hd,hle,he⟩ : ∃ d e : ℕ, 3 ≤ d ∧ d < h ∧ 2*d*e = h*(h+1) := by
    rcases Nat.mod_two_eq_zero_or_one h with h₁|h₁
    · exact ⟨h/2,h+1,by omega,by omega,by rw [show 2*(h/2)=h by omega]⟩
    · exact ⟨(h+1)/2,h,by omega,by omega,by rw [show 2*((h+1)/2)=h+1 by omega,mul_comm]⟩
  have hd' : d ≤ 2*e := by
    by_contra! hbad
    nlinarith [Nat.mul_lt_mul_of_pos_left hbad (show 0 < d by omega)]
  have hde : 2 ≤ d*e := by nlinarith
  apply (Set.two_lt_ncard hf).mpr
  refine ⟨g 2 (d*e),mem _ _ le_rfl hde (by linarith),g d (2*e),
    mem _ _ (by omega) hd' (by linarith),g h (h+1),mem _ _ (by omega) (by omega) rfl,?_⟩
  simp only [g,ne_eq,Prod.mk.injEq]
  omega

/-- Transfer the closest layer to the integer immediately below on
the grid 4ℕ. The image misses at least the three points above. -/
lemma compare_layers (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    (hp : a%2=0 ∨ b%2=0) {h : ℕ} (hh : 6 ≤ h) (hk : K = 4*(h+1))
    (hlo : 4*h ≤ a/b)
    (hsmall : {t ∈ T a b | K < t.1*t.2.1}.ncard ≤ 3) :
    (T a b).ncard ≤ (T (4*h) 1).ncard := by
  let P := fun t : ℕ × ℕ × ℕ => t.1*t.2.1
  let A := {t ∈ T a b | P t = K}
  let B := {t ∈ T a b | K < P t}
  let C := {t ∈ T (4*h) 1 | P t = K}
  let E := {t ∈ T (4*h) 1 | P t ≠ K}
  have hf := (divisor_count (by omega : 0 < 4*h) (by decide : 0 < 1) _ (hT (4*h) 1)).1
  have cf : C.Finite := hf.subset (fun _ h => h.1)
  have ef : E.Finite := hf.subset (fun _ h => h.1)
  have hsub : T a b ⊆ A ∪ B := by
    rintro ⟨x,y,z⟩ ht
    obtain ⟨hx,hy,hz,h₁,h₂,he⟩ := (hT _ _ _ _ _).mp ht
    have hh' : a/b < x*y :=
      (Nat.div_lt_iff_lt_mul hb).mpr (by rw [mul_comm]; exact (bounds ha hx hy hz he).1)
    have hxy := (scaled hb hc hp h₁ h₂ he).1
    obtain ⟨i,hi⟩ := Nat.dvd_of_mod_eq_zero hxy
    obtain ⟨j,hj⟩ := Nat.dvd_of_mod_eq_zero (h₁.symm.trans hxy)
    have hm : x*y = 4*(i*j) := by rw [hi,hj]; ring
    rcases le_iff_eq_or_lt.mp (show K ≤ x*y by omega) with h|h
    · exact Or.inl ⟨ht,h.symm⟩
    · exact Or.inr ⟨ht,h⟩
  let f := fun t : ℕ × ℕ × ℕ => (t.1,t.2.1,h*(t.1+t.2.1))
  have hAC : A.ncard ≤ C.ncard := by
    apply Set.ncard_le_ncard_of_injOn f _ _ cf
    · rintro ⟨x,y,z⟩ ht
      obtain ⟨hx,hy,_,h₁,h₂,he⟩ := (hT _ _ _ _ _).mp ht.1
      have hx' := (scaled hb hc hp h₁ h₂ he).1
      have heq : x*y = K := ht.2
      refine ⟨(hT _ _ _ _ _).mpr ⟨hx,hy,?_,h₁,?_,?_⟩,heq⟩
      · exact (show y ≤ x+y by omega).trans (Nat.le_mul_of_pos_left _ (by omega))
      · rw [Nat.mul_mod,show (x+y)%2=0 by omega,mul_zero,Nat.zero_mod,hx']
      · rw [heq,hk]; ring
    · rintro ⟨x,y,z⟩ ht ⟨i,j,k⟩ ht' e
      obtain ⟨ex,ey,_⟩ : x=i ∧ y=j ∧ h*(x+y)=h*(i+j) := by simpa [f] using e
      subst i; subst j
      obtain ⟨hx,hy,hz,_,_,he⟩ := (hT _ _ _ _ _).mp ht.1
      obtain ⟨_,_,_,_,_,he'⟩ := (hT _ _ _ _ _).mp ht'.1
      rw [unique_last ha hx hy hz he he']
  have hB : B.ncard ≤ 3 := hsmall
  have hE : 3 ≤ E.ncard := by unfold E P; rw [hk]; exact spare T hT hh
  have hdis : Disjoint C E := Set.disjoint_left.mpr (fun _ h h' => h'.2 h.2)
  have hmap : C ∪ E ⊆ T (4*h) 1 := fun _ h => h.elim And.left And.left
  calc
    _ ≤ (A ∪ B).ncard := Set.ncard_le_ncard hsub
      (((divisor_count ha hb _ (hT a b)).1).subset (fun _ h => h.elim And.left And.left))
    _ ≤ A.ncard + B.ncard := Set.ncard_union_le _ _
    _ ≤ C.ncard + E.ncard := Nat.add_le_add hAC (hB.trans hE)
    _ = _ := (Set.ncard_union_eq hdis cf ef).symm
    _ ≤ _ := Set.ncard_le_ncard hmap hf

end Count

theorem main : H1 → H2 → OMA.R_oeis_a331042_R1.H1 := by
  intro hs hl
  unfold OMA.R_oeis_a331042_R1.H1
  intro D a b ha hb hc hp h₁ h₂
  let h := a/b/4
  let K := 4*(h+1)
  have hb' : 0 < b := by omega
  let B := 4*b / a.gcd (4*b)
  let R := 18*(h+1)^2/B
  by_cases he : h+1 < 7
  · exact hl a b ha hb hc hp h₁ (Or.inl he) h₂
  have hk : a < b*K := by
    apply (Nat.div_lt_iff_lt_mul hb').mp
      (show a/b < K by unfold K h; omega) |>.trans_eq
    ring
  have h6 : 6 ≤ h := by omega
  have hlo : 4*h ≤ a/b := by unfold h; omega
  let U := fun a b : ℕ => { t : ℕ × ℕ × ℕ |
    let x := t.1
    let y := t.2.1
    let z := t.2.2
    0 < x ∧ x ≤ y ∧ y ≤ z ∧ x%2=y%2 ∧ x%2=z%2 ∧ b*(x*y)*z = a*(x+y+z) }
  have hU : ∀ a b x y z, (x,y,z) ∈ U a b ↔ 0 < x ∧ x ≤ y ∧ y ≤ z ∧
      x%2=y%2 ∧ x%2=z%2 ∧ b*(x*y)*z = a*(x+y+z) := by intros; rfl
  have hD (a b : ℕ) (h₃ : 0 < a) (h₄ : 0 < b) : (U a b).ncard = D a b :=
    (divisor_count h₃ h₄ _ (hU a b)).2
  let L := min R (2*(h+1+R)^2/B)
  have hcount : {t ∈ U a b | K < t.1*t.2.1}.ncard ≤ 3 ∨
      (h+1 ≤ 2*L^4 ∧ 4 ≤ {t ∈ U a b | K < t.1*t.2.1}.ncard) := by
    by_cases hL : 2*L^4 < h+1
    · exact Or.inl (normalized U hU hs ha hb' hc hp hk rfl rfl rfl hL)
    · omega
  rcases hcount with hlo'|hh
  case inr => exact hl a b ha hb hc hp h₁ (Or.inr hh) h₂
  refine ⟨4*h,by omega,hlo,?_⟩
  rw [← hD a b ha hb',← hD _ _ (by omega : 0 < 4*h) (by decide : 0 < 1)]
  exact compare_layers U hU ha hb' hc hp h6 rfl hlo hlo'

/-- A simpler asymptotic consequence of the cutoff in H2. The reduced
denominator B of a/(4b) is at least b. If B is at least 90J then
B⁴ ≤ 162J⁷, so the remaining range is O(J^(7/4)). -/
theorem power_saving {J : ℕ} (hj : 0 < J) (hb : 0 < b) (hc : a.Coprime b)
    (h : let B := 4*b / a.gcd (4*b)
         let R := 18*J^2/B
         J ≤ 2*(min R (2*(J+R)^2/B))^4) :
    b < 90*J ∨ b^4 ≤ 162*J^7 := by
  let g := a.gcd (4*b)
  let B := 4*b/g
  let R := 18*J^2/B
  have he : g*B = 4*b := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hB : 0 < B := Nat.pos_of_ne_zero (fun he' => by rw [he',mul_zero] at he; omega)
  have hd : b ∣ B := (hc.symm.of_dvd_right (Nat.gcd_dvd_left a (4*b))).dvd_of_dvd_mul_left
    (by rw [he]; exact dvd_mul_left _ _)
  have hl := Nat.le_of_dvd hB hd
  by_cases hs : b < 90*J
  · exact Or.inl hs
  right
  have hr : 5*R ≤ J := by
    have h₁ : R*B ≤ 18*J^2 := Nat.div_mul_le_self _ _
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 18*J by positivity)
    linarith only [h₁,Nat.mul_le_mul_left R (show 90*J ≤ B by omega)]
  have h₂ : 2*(J+R)^2 ≤ 3*J^2 := by
    nlinarith [Nat.pow_le_pow_left (show 5*(J+R) ≤ 6*J by omega) 2]
  let L := min R (2*(J+R)^2/B)
  have ht : L*b ≤ 3*J^2 :=
    (Nat.mul_le_mul (min_le_right _ _) hl).trans ((Nat.div_mul_le_self _ _).trans h₂)
  apply Nat.le_of_mul_le_mul_left _ hj
  calc
    J*b^4 ≤ 2*L^4*b^4 := Nat.mul_le_mul_right _ h
    _ = 2*(L*b)^4 := by ring
    _ ≤ 2*(3*J^2)^4 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left ht 4)
    _ = J*(162*J^7) := by ring

end OMA.R_oeis_a331042_R1_H1_R1
