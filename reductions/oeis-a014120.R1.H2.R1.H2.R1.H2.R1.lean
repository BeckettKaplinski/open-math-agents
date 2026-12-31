import OMAReductions.R_oeis_a014120_R1_H2_R1_H2_R1

-- Reduction oeis-a014120.R1.H2.R1.H2.R1.H2.R1 of step oeis-a014120.R1.H2.R1.H2.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a014120_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a014120
open OMA.R_oeis_a014120_R1_H2_R1_H2_R1 (eliminate packed normalize_product strip remove_zeros)

/- The weight of a product after cancelling tens is 2a + 3v + 6u + 6z
   for the exponents of 2, 3, 5, 7 respectively. Round one is the
   first application of f to the input product. -/
/-- A one-step digit count estimate. Sweep each row from its odd part,
    with one multiplication by five and one addition per update. -/
def H1 : Prop :=
  ∀ b d i : ℕ, b + 2*d + 2*i ≤ 46904 →
    666000 < 478*b + 846*d + 699*(i+1) →
    let q := (fun r : ℕ => 5*r+2)^[i] (3^b*7^d/2)
    ∀ a v u z k : ℕ, 5*f q = 10^k*(2^a*3^v*5^u*7^z) → (a = 0 ∨ u = 0) →
      let w := 2*a+3*v+6*u+6*z
      4000 < w →
        u = 0 ∧ Nat.dist (2*a) (3*v) ^ 2 ≤ 400*w ∧
        Nat.dist (30*z) w ^ 2 ≤ 2500*w ∧
        w ≤ 3*(Nat.digits 10 (10*q+5)).length + 4000

/-- The first continuation is restricted to two narrow bands above weight 4000. -/
def H2 : Prop :=
  ∀ a v u z : ℕ, (a = 0 ∨ u = 0) →
    let w := 2*a+3*v+6*u+6*z
    201 < w → w ≤ 64536 →
    (w ≤ 4000 ∨ (u = 0 ∧ Nat.dist (2*a) (3*v) ^ 2 ≤ 400*w ∧
      Nat.dist (30*z) w ^ 2 ≤ 2500*w)) →
    ¬ HasPersistence (2^a*3^v*5^u*7^z) 19

/-- A smaller independent continuation at round four. -/
def H3 : Prop :=
  ∀ a v u z : ℕ, (a = 0 ∨ u = 0) → 2*a+3*v+6*u+6*z ≤ 6276 →
    ¬ HasPersistence (2^a*3^v*5^u*7^z) 16

/-- Only the top corner can need this test. Stop at the first low weight.
    At round thirteen the last condition is ordinary finite set avoidance. -/
def H4 : Prop :=
  ∀ b d i : ℕ, b + 2*d + 2*i ≤ 46904 →
    20178000 < 478*b + 846*d + 699*(i+1) →
    let x := 5 * f ((fun r : ℕ => 5*r+2)^[i] (3^b*7^d/2))
    let large := fun m B : ℕ => ∃ a v u z k : ℕ,
      m = 10^k*(2^a*3^v*5^u*7^z) ∧ (a = 0 ∨ u = 0) ∧ B < 2*a+3*v+6*u+6*z
    large x 64536 → large (f^[3] x) 6276 →
    large (f^[8] x) 155 → large (f^[9] x) 84 →
    ∃ a v u z k : ℕ, f^[12] x = 10^k*(2^a*3^v*5^u*7^z) ∧ (a = 0 ∨ u = 0) ∧
      2*a+3*v+6*u+6*z ≤ 84 ∧
      2^a*3^v*5^u*7^z ∉ [338688,826686,2239488,3188646,6613488,14224896,
      19840464,60236288,66060288,77446656,92588832,93767625,
      126023688,176160768,269746176,362797056,481890304,796594176,
      809238528,1372257936,1701319788,2213683584,2373046875,2517630976,
      2916548208,3121348608,3584673792,4682022912,6273179136,6372753408,
      6591796875,11249543088,14269022208,15069796875,26121388032,30474952704,
      40633270272,53971714048,54263671875,57854793024,65229815808,67645734912,
      74733890625,79996750848,96877265625,98322481152,159385218048,162533081088,
      202937204736,205069795875,279988627968,393289924608,409847703552,566702997504,
      620272839375,806887666368,839965883904,866843099136,941368944096,1097098297344,
      1383235999488,1469940296832,1851353376768,3467372396544,4165545097728,4573147590144,
      8639649091584,10030613004288,12301375366728]

/- Transfer the original test before cancelling any tens. -/

lemma stays {m : ℕ} (h : m < 10) (i : ℕ) : f^[i] m < 10 := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    generalize f^[i] m = r at ih ⊢
    interval_cases r <;> decide +kernel

lemma exact_step (m k : ℕ) (h : 10 ≤ f^[k] m) (h' : f^[k+1] m < 10) :
    HasPersistence m (k+1) := by
  refine ⟨h', ?_⟩
  intro j hj
  by_contra! e
  have t := stays e (k-j)
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega : j ≤ k)] at t
  exact t.not_ge h

lemma exceptions : HasPersistence 4478976 8 ∧ HasPersistence 44789760 8 := by
  constructor
  · exact exact_step _ 7 (by decide +kernel) (by decide +kernel)
  · exact exact_step _ 7 (by decide +kernel) (by decide +kernel)

lemma pull (m : ℕ) (hp : HasPersistence (f (f^[11] m)) 8) : HasPersistence m 20 := by
  rw [← Function.iterate_succ_apply' f 11 m] at hp
  apply exact_step _ 19
  · have h := hp.2 7 (by decide)
    rw [← Function.iterate_add_apply] at h
    exact h
  · have h := hp.1
    rw [← Function.iterate_add_apply] at h
    exact h

lemma test_iff (m : ℕ) :
    (let z := f^[11] m
     179830784 ≤ z →
     let y := f z
     y ≠ 4478976 ∧ y ≠ 44789760 ∧ (179830784 ≤ y → ¬ HasPersistence y 8)) ↔
    ¬ HasPersistence m 20 := by
  constructor
  · exact fun good hp => eliminate m hp good
  · intro hp
    dsimp only
    intro _
    refine ⟨fun e => hp (pull m ?_), fun e => hp (pull m ?_), fun _ h => hp (pull m h)⟩
    · rw [e]
      exact exceptions.1
    · rw [e]
      exact exceptions.2

/- Zero padding does not change a decimal block product. -/

lemma block (k q r : ℕ) (hr : r < 10^k) : f (10^k*q+r) = f q * f r := by
  by_cases hq : q = 0
  · subst q
    simp [f]
  have h := (Nat.digits_length_le_iff (by decide : 1 < 10) r).mpr hr
  let t := k - (Nat.digits 10 r).length
  have e : k = (Nat.digits 10 r).length + t := (Nat.add_sub_of_le h).symm
  have he : 10^k*q+r = r + 10^(Nat.digits 10 r).length * (10^t*q) := by
    rw [← mul_assoc, ← pow_add, ← e, add_comm]
  rw [he]
  conv_lhs =>
    unfold f
    rw [← Nat.digits_append_digits (by decide : 0 < 10), List.filter_append, List.prod_append]
  change f r * f (10^t*q) = _
  rw [remove_zeros _ _ (by omega), mul_comm]


lemma oddSeries (b d : ℕ) :
    3^b*7^d = 2*((3^b*7^d)/2)+1 := by
  have h : Odd ((3:ℕ)^b*7^d) := (Odd.pow (⟨1,rfl⟩ : Odd (3:ℕ))).mul
    (Odd.pow (⟨3,rfl⟩ : Odd (7:ℕ)))
  obtain ⟨k,hk⟩ := h
  omega

lemma advance (q i : ℕ) : (2*q+1)*5^i = 2*((fun x : ℕ => 5*x+2)^[i] q)+1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, ← mul_assoc, ih, Function.iterate_succ_apply']
    omega

lemma rowEq (b d i : ℕ) :
    3^b * 5^(i+1) * 7^d =
      10 * (fun x : ℕ => 5*x+2)^[i] (3^b * 7^d / 2) + 5 := by
  conv_lhs => rw [mul_right_comm, oddSeries b d, pow_succ, ← mul_assoc, advance]
  omega

lemma first (q : ℕ) : f (10*q+5) = 5*f q := by
  rw [show 10*q+5 = 10^1*q+5 by omega, block _ _ _ (by decide),
    show f 5 = 5 by decide +kernel, mul_comm]

/- The coefficient of the factor five gives a strict inequality
   even on the two axes where one of the other exponents vanishes. -/

lemma score (b d i : ℕ) :
    (Nat.digits 10 (3^b*5^(i+1)*7^d)).length ≤
      (478*b + 846*d + 699*(i+1) + 999)/1000 := by
  let B := (478*b + 846*d + 699*(i+1) + 999)/1000
  apply (Nat.digits_length_le_iff (by decide : 1 < 10) _).mpr
  have h : (3^b*5^(i+1)*7^d:ℕ)^1000 < (10^B)^1000 := by
    have h₁ : (3:ℕ)^1000 ≤ 10^478 := by decide +kernel
    have h₂ : (5:ℕ)^1000 < 10^699 := by decide +kernel
    have h₃ : (7:ℕ)^1000 ≤ 10^846 := by decide +kernel
    rw [mul_pow, mul_pow, pow_right_comm 3, pow_right_comm 5, pow_right_comm 7]
    have hs : (5^1000:ℕ)^(i+1) < (10^699)^(i+1) :=
      Nat.pow_lt_pow_left h₂ (by omega)
    calc
      _ < (10^478)^b * (10^699)^(i+1) * (10^846)^d := by
        have e₁ := Nat.pow_le_pow_left h₁ b
        have e₃ := Nat.pow_le_pow_left h₃ d
        calc
          _ ≤ (10^478)^b * (5^1000)^(i+1) * (10^846)^d :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ e₁) e₃
          _ < _ := Nat.mul_lt_mul_of_pos_right
            (Nat.mul_lt_mul_of_pos_left hs (by positivity)) (by positivity)
      _ ≤ _ := by
        rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_mul]
        apply Nat.pow_le_pow_right (by decide)
        unfold B
        omega
  by_contra! hn
  exact h.not_ge (Nat.pow_le_pow_left hn 1000)

lemma digitsBound (k m : ℕ) (hm : m < 10^k) : f m ≤ 9^k := by
  induction k generalizing m with
  | zero =>
    have : m = 0 := by simpa using hm
    subst m
    simp [f]
  | succ k ih =>
    have ht : m/10 < 10^k := (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr
      (by rwa [pow_succ] at hm)
    have e := block 1 (m / 10) (m % 10) (by rw [pow_one]; omega)
    rw [pow_one, Nat.div_add_mod] at e
    rw [e, pow_succ]
    apply Nat.mul_le_mul (ih _ ht)
    have h := Nat.mod_lt m (by decide : 0 < 10)
    generalize m % 10 = r at h ⊢
    interval_cases r <;> decide +kernel


lemma short (n j : ℕ) (hn : n < 10^(25+j)) :
    f^[j] n < 10^25 := by
  induction j generalizing n with
  | zero => exact hn
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    apply ih
    apply lt_of_le_of_lt (digitsBound _ _ hn)
    rw [← Nat.add_assoc, show 25+j+1 = 26+j by omega, pow_add, pow_add]
    exact lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_right (by decide : (9:ℕ)^26 < 10^25) (by positivity : 0 < 9^j))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))

lemma after (m p q : ℕ) (hp : HasPersistence m (p+q)) : HasPersistence (f^[q] m) p := by
  constructor
  · rw [← Function.iterate_add_apply]
    exact hp.1
  · intro j hj
    rw [← Function.iterate_add_apply]
    exact hp.2 _ (by omega)

lemma norm (n : ℕ) :
    ∃ a v u z k : ℕ, f n = 10^k*(2^a*3^v*5^u*7^z) ∧ (a = 0 ∨ u = 0) ∧
      2*a+3*v+6*u+6*z ≤ 6*(Nat.digits 10 n).length := by
  obtain ⟨a,b,c,d,h,w,-⟩ := packed (Nat.digits 10 n)
    (fun _ hz => Nat.digits_lt_base (by decide : 1 < 10) hz)
  obtain ⟨k,u,v,ha,hc,hp,he⟩ := normalize_product a b c d
  exact ⟨u,b,v,d,k,h.trans he,hp,by omega⟩

lemma reduceAt (m p : ℕ) (hp : HasPersistence m p) (h : 1 < p)
    (a v u z k : ℕ) (e : m = 10^k*(2^a*3^v*5^u*7^z)) :
    HasPersistence (2^a*3^v*5^u*7^z) p := by
  rw [e] at hp
  exact strip h k _ (by positivity) hp

lemma largeAt (x j p B : ℕ) (hj : 0 < j) (hp : HasPersistence (f^[j] x) p)
    (ht : 1 < p) (test : ∀ a v u z : ℕ, (a = 0 ∨ u = 0) →
      2*a+3*v+6*u+6*z ≤ B → ¬ HasPersistence (2^a*3^v*5^u*7^z) p) :
    ∃ a v u z k : ℕ, f^[j] x = 10^k*(2^a*3^v*5^u*7^z) ∧ (a = 0 ∨ u = 0) ∧
      B < 2*a+3*v+6*u+6*z := by
  obtain _ | j := j
  · omega
  rw [Function.iterate_succ_apply'] at hp ⊢
  obtain ⟨a,v,u,z,k,e,hu,-⟩ := norm (f^[j] x)
  refine ⟨a,v,u,z,k,e,hu,?_⟩
  exact lt_of_not_ge (fun w => test a v u z hu w (reduceAt _ _ hp ht a v u z k e))

/- At weight at most 84 there is no persistence ten. Retain only
   the possible seven-step states for the last lookup. -/

set_option maxRecDepth 4000 in
set_option maxHeartbeats 6500000 in
lemma lowBand (a b c d : ℕ) (hw : 2*a + 3*b + 6*c + 6*d ≤ 84)
    (pure : a = 0 ∨ c = 0) :
    let n := 2^a*3^b*5^c*7^d
    ¬ HasPersistence n 10 ∧ (HasPersistence n 7 → n ∈
      [338688,826686,2239488,3188646,6613488,14224896,
      19840464,60236288,66060288,77446656,92588832,93767625,
      126023688,176160768,269746176,362797056,481890304,796594176,
      809238528,1372257936,1701319788,2213683584,2373046875,2517630976,
      2916548208,3121348608,3584673792,4682022912,6273179136,6372753408,
      6591796875,11249543088,14269022208,15069796875,26121388032,30474952704,
      40633270272,53971714048,54263671875,57854793024,65229815808,67645734912,
      74733890625,79996750848,96877265625,98322481152,159385218048,162533081088,
      202937204736,205069795875,279988627968,393289924608,409847703552,566702997504,
      620272839375,806887666368,839965883904,866843099136,941368944096,1097098297344,
      1383235999488,1469940296832,1851353376768,3467372396544,4165545097728,4573147590144,
      8639649091584,10030613004288,12301375366728]) := by
  let bad : List ℕ :=
      [338688,826686,2239488,3188646,6613488,14224896,
      19840464,60236288,66060288,77446656,92588832,93767625,
      126023688,176160768,269746176,362797056,481890304,796594176,
      809238528,1372257936,1701319788,2213683584,2373046875,2517630976,
      2916548208,3121348608,3584673792,4682022912,6273179136,6372753408,
      6591796875,11249543088,14269022208,15069796875,26121388032,30474952704,
      40633270272,53971714048,54263671875,57854793024,65229815808,67645734912,
      74733890625,79996750848,96877265625,98322481152,159385218048,162533081088,
      202937204736,205069795875,279988627968,393289924608,409847703552,566702997504,
      620272839375,806887666368,839965883904,866843099136,941368944096,1097098297344,
      1383235999488,1469940296832,1851353376768,3467372396544,4165545097728,4573147590144,
      8639649091584,10030613004288,12301375366728]
  let good := fun n : ℕ => f^[9] n < 10 ∧
    (f^[6] n < 10 ∨ 10 ≤ f^[7] n ∨ n ∈ bad)
  letI (n : ℕ) : Decidable (good n) := by unfold good; infer_instance
  have cert :
      (List.range 15).all (fun z =>
        (List.range ((84-6*z)/3+1)).all fun y =>
          (List.range ((84-6*z-3*y)/2+1)).all (fun x =>
            decide (good (2^x*3^y*7^z))) &&
          (List.range ((84-6*z-3*y)/6+1)).all (fun x =>
            decide (good (3^y*5^x*7^z)))) = true := by
    decide +kernel
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at cert
  have r := cert d (by omega) b (by omega)
  have h : good (2^a*3^b*5^c*7^d) := by
    rcases pure with rfl | rfl
    · simpa only [pow_zero, one_mul] using r.2 c (by omega)
    · simpa only [pow_zero, mul_one] using r.1 a (by omega)
  refine ⟨fun p => h.1.not_ge (p.2 9 (by decide)), fun p => ?_⟩
  exact (h.2.resolve_left (not_lt.mpr (p.2 6 (by decide)))).resolve_left p.1.not_ge

/- Check the two normalized forms by rows indexed by the exponent of seven. -/

set_option maxRecDepth 4000 in
set_option maxHeartbeats 24000000 in
lemma smallEleven (a b c d : ℕ) (hw : 2*a + 3*b + 6*c + 6*d ≤ 155)
    (pure : a = 0 ∨ c = 0) : f^[10] (2^a * 3^b * 5^c * 7^d) < 10 := by
  have cert :
      ∀ z : ℕ, z < 26 → (
        (List.range ((155-6*z)/3+1)).all fun y =>
          (List.range ((155-6*z-3*y)/2+1)).all (fun x =>
            decide (f^[10] (2^x*3^y*7^z) < 10)) &&
          (List.range ((155-6*z-3*y)/6+1)).all (fun x =>
            decide (f^[10] (3^y*5^x*7^z) < 10))) = true := by
    intro z hz
    interval_cases z <;> decide +kernel
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at cert
  have r := cert d (by omega) b (by omega)
  rcases pure with rfl | rfl
  · simpa only [pow_zero,one_mul] using r.2 c (by omega)
  · simpa only [pow_zero,mul_one] using r.1 a (by omega)

/-- Seven ordinary contractions followed by the certified band. -/
lemma nineteen (m : ℕ) (hp : HasPersistence m 19) : 10^32 ≤ m := by
  by_contra! hn
  have hs := short m 7 hn
  have hl := (Nat.digits_length_le_iff (by decide : 1 < 10) _).mpr hs
  have h := after m 11 8 hp
  rw [Function.iterate_succ_apply'] at h
  obtain ⟨a,v,u,z,k,e,hu,hw⟩ := norm (f^[7] m)
  have r := reduceAt _ _ h (by decide) a v u z k e
  exact (smallEleven a v u z (by omega) hu).not_ge (r.2 10 (by decide))

lemma needed (a v u z : ℕ) (hp : HasPersistence (2^a*3^v*5^u*7^z) 19) :
    201 < 2*a+3*v+6*u+6*z := by
  by_contra! hw
  have hh : (2^a*3^v*5^u*7^z:ℕ)^6 ≤ 9^(2*a+3*v+6*u+6*z) := by
    rw [mul_pow, mul_pow, mul_pow, pow_add, pow_add, pow_add,
      pow_right_comm 2, pow_right_comm 3, pow_right_comm 5, pow_right_comm 7,
      pow_mul 9 2, pow_mul 9 3, pow_mul 9 6, pow_mul 9 6]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _))
      (Nat.pow_le_pow_left (by decide) _)) (Nat.pow_le_pow_left (by decide) _)
  have he := (Nat.pow_le_pow_left (nineteen _ hp) 6).trans
    (hh.trans (Nat.pow_le_pow_right (by decide) hw))
  exact (by decide +kernel : ¬ ((10^32:ℕ)^6 ≤ 9^201)) he

lemma firstBound (h₁ : H1) (h₂ : H2) (b d i : ℕ) (hb : b+2*d+2*i ≤ 46904)
    (hp : HasPersistence (3^b*5^(i+1)*7^d) 20) :
    let x := 5 * f ((fun r : ℕ => 5*r+2)^[i] (3^b*7^d/2))
    20178000 < 478*b+846*d+699*(i+1) ∧
    ∃ a v u z k : ℕ, x = 10^k*(2^a*3^v*5^u*7^z) ∧ (a = 0 ∨ u = 0) ∧
      64536 < 2*a+3*v+6*u+6*z := by
  let q := (fun r : ℕ => 5*r+2)^[i] (3^b*7^d/2)
  have len := score b d i
  rw [rowEq] at hp len
  have h : HasPersistence (f (10*q+5)) 19 := after _ 19 1 hp
  obtain ⟨a,v,u,z,k,e,hu,hw⟩ := norm (10*q+5)
  have r := reduceAt _ _ h (by decide) a v u z k e
  have hn := needed a v u z r
  rw [first] at e
  change (Nat.digits 10 (10*q+5)).length ≤ _ at len
  have gw : 4000 < 2*a+3*v+6*u+6*z := by
    by_contra! small
    exact h₂ a v u z hu hn (by omega) (Or.inl small) r
  obtain ⟨hz,ha,hd,hc⟩ := h₁ b d i hb (by omega) a v u z k e hu gw
  have g : 64536 < 2*a+3*v+6*u+6*z :=
    lt_of_not_ge (fun hw' => h₂ a v u z hu hn hw' (Or.inr ⟨hz,ha,hd⟩) r)
  change 2*a+3*v+6*u+6*z ≤ 3*(Nat.digits 10 (10*q+5)).length + 4000 at hc
  exact ⟨by omega,a,v,u,z,k,e,hu,g⟩

lemma exclude (h₁ : H1) (h₂ : H2) (h₃ : H3) (h₄ : H4)
    (b d i : ℕ) (hb : b+2*d+2*i ≤ 46904) :
    ¬ HasPersistence (3^b * 5^(i+1) * 7^d) 20 := by
  intro hp
  obtain ⟨top, entry⟩ := firstBound h₁ h₂ b d i hb hp
  let x := 5 * f ((fun r : ℕ => 5*r+2)^[i] (3^b*7^d/2))
  rw [rowEq] at hp
  have h : HasPersistence x 19 := by
    unfold x
    rw [← first]
    exact after _ 19 1 hp
  have l₄ := largeAt x 3 16 6276 (by decide) (after x 16 3 h) (by decide) h₃
  have l₉ := largeAt x 8 11 155 (by decide) (after x 11 8 h) (by decide)
    (fun a v u z hu hw p => (smallEleven a v u z hw hu).not_ge (p.2 10 (by decide)))
  have l₁₀ := largeAt x 9 10 84 (by decide) (after x 10 9 h) (by decide)
    (fun a v u z hu hw => (lowBand a v u z hw hu).1)
  obtain ⟨a,v,u,z,k,e,hu,hw,avoid⟩ := h₄ b d i hb top entry l₄ l₉ l₁₀
  have last := reduceAt _ _ (after x 7 12 h) (by decide) a v u z k e
  exact avoid ((lowBand a v u z hw hu).2 last)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a014120_R1_H2_R1_H2_R1.H2 := by
  intro h₁ h₂ h₃ h₄ b c d hc hw
  apply (test_iff _).mpr
  obtain _ | i := c
  · omega
  exact exclude h₁ h₂ h₃ h₄ b d i (by omega)

end OMA.R_oeis_a014120_R1_H2_R1_H2_R1_H2_R1

