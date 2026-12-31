import OMAReductions.R_mo_284408_R1

-- Reduction mo-284408.R1.H1.R1
-- Credit: @PythonProgrammer77
-- Source: https://mathoverflow.net/questions/284408
-- Source: https://arxiv.org/abs/1110.0080 (Definition 4.3, Conjectures 4.4 and 4.5)

namespace OMA.R_mo_284408_R1_H1_R1
open OMA.S_mo_284408 CircleDeg1Lift Multiplicative

lemma byLetters (P : FreeGroup (Fin 2) → Prop) (start : P 1)
    (pos : ∀ x i, P x → P (x * FreeGroup.of i))
    (neg : ∀ x i, P x → P (x * (FreeGroup.of i)⁻¹)) (w : FreeGroup (Fin 2)) : P w := by
  have all (u : FreeGroup (Fin 2)) : ∀ v, P v → P (v*u) := by
    induction u using FreeGroup.induction_on with
    | C1 => simp
    | of i => exact fun v hv => pos v i hv
    | inv_of i _ => exact fun v hv => neg v i hv
    | mul x y hx hy =>
      intro v hv
      rw [← mul_assoc]
      exact hy _ (hx _ hv)
  simpa using all w 1 start

/- Two central squares give a normal form uniform in the choice of lifts.
The same three parameters describe every realization of a given word. -/
set_option maxHeartbeats 800000 in
lemma normalForm {G : Type} [Group G] (T : ℤ → G) (zero : T 0 = 1)
    (add : ∀ i j, T (i+j) = T i * T j) (central : ∀ i x, Commute (T i) x)
    (p q : ℤ) (w : FreeGroup (Fin 2)) :
    (∃ k m : ℤ, ∀ a b : G, a^2 = T p → b^2 = T q →
      FreeGroup.lift ![a,b] w = T k * (a*b)^m) ∨
    (∃ k m : ℤ, ∀ a b : G, a^2 = T p → b^2 = T q →
      FreeGroup.lift ![a,b] w = T k * (a*b)^m * a) := by
  have sub (k j : ℤ) : T (k-j) = T k * (T j)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, ← add, sub_add_cancel]
  induction w using byLetters with
  | start => exact Or.inl ⟨0,0,fun a b _ _ => by simp [zero]⟩
  | pos x i ih =>
    fin_cases i
    · rcases ih with ⟨k,m,h⟩ | ⟨k,m,h⟩
      · exact Or.inr ⟨k,m,fun a b ha hb => by simp [h a b ha hb]⟩
      · left
        refine ⟨k+p,m,fun a b ha hb => ?_⟩
        simp only [map_mul, FreeGroup.lift_apply_of, h a b ha hb, add]
        change T k * (a*b)^m * a * a = _
        rw [mul_assoc, ← pow_two, ha, (central p _).eq.symm, ← mul_assoc]
        rw [(central p (T k)).eq]
    · rcases ih with ⟨k,m,h⟩ | ⟨k,m,h⟩
      · right
        refine ⟨k+q,m-1,fun a b ha hb => ?_⟩
        simp only [map_mul, FreeGroup.lift_apply_of, h a b ha hb, add]
        change T k * (a*b)^m * b = _
        rw [zpow_sub, zpow_one, ← mul_assoc, mul_assoc (T k) (T q),
          (central q ((a*b)^m)).eq, ← hb]
        group
      · left
        refine ⟨k,m+1,fun a b ha hb => ?_⟩
        simp [h a b ha hb, zpow_add, mul_assoc]
  | neg x i ih =>
    fin_cases i
    · rcases ih with ⟨k,m,h⟩ | ⟨k,m,h⟩
      · right
        refine ⟨k-p,m,fun a b ha hb => ?_⟩
        simp only [map_mul, map_inv, FreeGroup.lift_apply_of, h a b ha hb, sub]
        change T k * (a*b)^m * a⁻¹ = _
        rw [mul_assoc (T k) _ ((a*b)^m), ((central p _).inv_left).eq, ← ha]
        group
      · exact Or.inl ⟨k,m,fun a b ha hb => by simp [h a b ha hb]⟩
    · rcases ih with ⟨k,m,h⟩ | ⟨k,m,h⟩
      · right
        refine ⟨k,m-1,fun a b ha hb => ?_⟩
        simp only [map_mul, map_inv, FreeGroup.lift_apply_of, h a b ha hb]
        change T k * (a*b)^m * b⁻¹ = _
        rw [zpow_sub, zpow_one]
        group
      · left
        refine ⟨k-q,m+1,fun a b ha hb => ?_⟩
        simp only [map_mul, map_inv, FreeGroup.lift_apply_of, h a b ha hb, sub]
        change T k * (a*b)^m * a * b⁻¹ = _
        rw [mul_assoc (T k) ((T q)⁻¹), ((central q _).inv_left).eq, ← hb, zpow_add, zpow_one]
        group

lemma tadd (p q : ℤ) :
    translate (ofAdd ((p+q : ℤ) : ℝ)) =
      translate (ofAdd (p : ℝ)) * translate (ofAdd (q : ℝ)) := by
  rw [Int.cast_add, ofAdd_add, map_mul]

lemma tcentral (p : ℤ) (a : CircleDeg1Liftˣ) :
    Commute (translate (ofAdd (p : ℝ))) a := by
  apply Commute.units_of_val
  rw [commute_iff_commute]
  exact ((a : CircleDeg1Lift).commute_int_add p).symm

lemma tvalue (k : ℤ) (x : CircleDeg1Liftˣ) :
    translationNumber (translate (ofAdd (k : ℝ)) * x : CircleDeg1Liftˣ) =
      k + translationNumber x := by
  have h : Commute (translate (ofAdd (k : ℝ)) : CircleDeg1Lift) (x : CircleDeg1Lift) :=
    congrArg Units.val (tcentral k x).eq
  rw [Units.val_mul, translationNumber_mul_of_commute h, translationNumber_translate]

lemma tsquare {r : ℝ} {p : ℤ} (hr : 2*r = p) {a : CircleDeg1Liftˣ}
    (ha : IsConj (translate (ofAdd r)) a) : a^2 = translate (ofAdd (p : ℝ)) := by
  obtain ⟨x,hx⟩ := isConj_iff.mp (ha.pow 2)
  rw [translate_pow, Nat.cast_ofNat, hr, (tcentral p x).eq.symm, mul_inv_cancel_right] at hx
  exact hx.symm

lemma values {a b : CircleDeg1Liftˣ} {p q : ℤ}
    (ha : a^2 = translate (ofAdd (p : ℝ))) (hb : b^2 = translate (ofAdd (q : ℝ)))
    (m : ℤ) :
    translationNumber ((a*b)^m : CircleDeg1Liftˣ) = m * ((p:ℝ)+q) / 2 ∧
    translationNumber ((a*b)^m * a : CircleDeg1Liftˣ) = (m * ((p:ℝ)+q) + p) / 2 := by
  let c := a*b
  let t := translate (ofAdd ((p+q : ℤ) : ℝ))
  have ht : ∀ x, Commute t x := tcentral (p+q)
  have move : SemiconjBy a c (t*c⁻¹) := by
    change a * (a*b) = (translate (ofAdd ((p+q : ℤ) : ℝ)) * (a*b)⁻¹) * a
    rw [tadd, ← ha, ← hb]
    group
    change a * a * b = a ^ (2:ℤ) * b
    rw [show (2:ℤ) = ((2:ℕ):ℤ) from rfl, zpow_natCast, pow_two]
  have hc : translationNumber c = translationNumber (t*c⁻¹ : CircleDeg1Liftˣ) :=
    translationNumber_eq_of_semiconjBy (f := (a : CircleDeg1Lift)) (congrArg Units.val move.eq)
  change translationNumber c = translationNumber
    (translate (ofAdd ((p+q : ℤ) : ℝ)) * c⁻¹ : CircleDeg1Liftˣ) at hc
  rw [tvalue, translationNumber_units_inv, Int.cast_add] at hc
  constructor
  · rw [translationNumber_zpow]
    change (m : ℝ) * translationNumber c = _
    linear_combination (m:ℝ)/2 * hc
  · have hsq : (c^m*a)^2 = translate (ofAdd (((p+q)*m+p : ℤ) : ℝ)) := by
      change c^m * a * (c^m * a) = _
      rw [← mul_assoc, mul_assoc (c^m), (move.zpow_right m).eq, (ht _).mul_zpow,
        inv_zpow, ← mul_assoc (c^m), ← mul_assoc (c^m), (ht _).symm.zpow_right m |>.eq,
        mul_assoc (t^m) (c^m), mul_inv_cancel, mul_one, mul_assoc, ← pow_two, ha, tadd]
      congr 1
      dsimp only [t]
      rw [translate_zpow, Int.cast_mul, mul_comm]
    have hs := congrArg (fun x : CircleDeg1Liftˣ => translationNumber x) hsq
    rw [Units.val_pow_eq_pow_val, translationNumber_pow, translationNumber_translate] at hs
    push_cast at hs
    change translationNumber (c^m*a : CircleDeg1Liftˣ) = _
    linear_combination hs/2

/-- The two squares are central integer translations, so every word has
the same translation number for every choice of the conjugating maps. -/
theorem halfIntegral (w : FreeGroup (Fin 2)) (r s : ℝ) (p q : ℤ)
    (hr : 2*r = p) (hs : 2*s = q) :
    ∃ z : ℚ, ∀ a b : CircleDeg1Liftˣ,
      IsConj (translate (ofAdd r)) a → IsConj (translate (ofAdd s)) b →
        rot w a b = z := by
  rcases normalForm (fun k => translate (ofAdd (k : ℝ))) (by simp) tadd tcentral p q w with
    ⟨k,m,h⟩ | ⟨k,m,h⟩
  · refine ⟨k + m * ((p:ℚ)+q)/2, ?_⟩
    intro a b ha hb
    have a2 := tsquare hr ha
    have b2 := tsquare hs hb
    unfold rot
    rw [h a b a2 b2, tvalue, (values a2 b2 m).1]
    push_cast
    rfl
  · refine ⟨k + (m * ((p:ℚ)+q)+p)/2, ?_⟩
    intro a b ha hb
    have a2 := tsquare hr ha
    have b2 := tsquare hs hb
    unfold rot
    rw [h a b a2 b2, mul_assoc, tvalue, (values a2 b2 m).2]
    push_cast
    rfl

theorem halfResult (w : FreeGroup (Fin 2)) (r s : ℝ) (p q : ℤ)
    (hr : 2*r = p) (hs : 2*s = q) :
    ∃ z : ℚ, RMinus w r s = z := by
  obtain ⟨z,h⟩ := halfIntegral w r s p q hr hs
  refine ⟨z, ?_⟩
  unfold RMinus
  rw [← csSup_singleton (z : ℝ)]
  congr 1
  ext x
  constructor
  · rintro ⟨a,b,ha,hb,rfl⟩
    exact h a b ha hb
  · intro hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    exact ⟨_, _, IsConj.refl _, IsConj.refl _, (h _ _ (IsConj.refl _) (IsConj.refl _)).symm⟩

/- An integer sequence staying within one of a line cannot be discretely
concave forever unless the slope is an integer. A single short increment
forces all later increments to be short. -/
lemma forceSlope (x : ℝ) (c : ℕ → ℤ)
    (lo : ∀ n : ℕ, ((n:ℝ)+1)*x ≤ (c n : ℝ)+1)
    (hi : ∀ n : ℕ, (c n : ℝ) ≤ ((n:ℝ)+1)*x)
    (mid : ∀ n, c n + c (n+2) ≤ 2*c (n+1)) :
    ∃ p : ℤ, x = p := by
  let p := ⌊x⌋
  have low : (p:ℝ) ≤ x := Int.floor_le x
  have high : x < (p:ℝ)+1 := Int.lt_floor_add_one x
  rcases low.eq_or_lt with e|lt
  · exact ⟨p,e.symm⟩
  have step (n : ℕ) : c n + (p+1) ≤ c (n+1) := by
    by_contra! short
    have down (t : ℕ) : c (n+t+1) ≤ c (n+t) + p := by
      induction t with
      | zero => change c (n+1) ≤ c n + p; omega
      | succ t ih =>
        change c (n+t+2) ≤ c (n+t+1) + p
        have := mid (n+t)
        omega
    have grow (t : ℕ) : (c (n+t) : ℝ) ≤ c n + (t:ℝ)*p := by
      induction t with
      | zero => simp
      | succ t ih =>
        have h : (c (n+t+1) : ℝ) ≤ c (n+t) + (p:ℝ) := by exact_mod_cast down t
        push_cast
        rw [← Nat.add_assoc]
        linarith
    obtain ⟨t,ht⟩ := exists_nat_gt (1 / (x-p))
    have hh := (div_lt_iff₀ (sub_pos.mpr lt)).mp ht
    have h := lo (n+t)
    push_cast at h
    linarith [grow t, hi n]
  have grow (t : ℕ) : (c 0 : ℝ) + (t:ℝ)*(p+1 : ℝ) ≤ c t := by
    induction t with
    | zero => simp
    | succ t ih =>
      have h : (c t : ℝ) + ((p:ℝ)+1) ≤ c (t+1) := by exact_mod_cast step t
      push_cast
      linarith
  obtain ⟨t,ht⟩ := exists_nat_gt (1 / ((p:ℝ)+1-x))
  have hh := (div_lt_iff₀ (sub_pos.mpr high)).mp ht
  have h0 := lo 0
  push_cast at h0
  exfalso
  linarith [grow t, hi t]

/- Reach means that some allowed lift starting at zero can attain at
least the indicated integer displacement. No maximizer of the rotation
number is assumed. -/
lemma reachWindow (S : Set CircleDeg1Lift) (hn : S.Nonempty)
    (hb : BddAbove (translationNumber '' S)) (t : ℕ) (ht : 0 < t) (z : ℤ) :
    ((∃ f ∈ S, (z:ℝ) ≤ (f^t) 0) → (z:ℝ) ≤ (t:ℝ)*sSup (translationNumber '' S)) ∧
    ((z:ℝ) < (t:ℝ)*sSup (translationNumber '' S) → ∃ f ∈ S, (z:ℝ) ≤ (f^t) 0) := by
  have tp : (0:ℝ) < t := by exact_mod_cast ht
  constructor
  · rintro ⟨f,hf,h⟩
    have hv := (f^t).le_translationNumber_of_add_int_le (x := 0) (m := z) (by simpa using h)
    rw [translationNumber_pow] at hv
    exact hv.trans (mul_le_mul_of_nonneg_left (le_csSup hb ⟨f,hf,rfl⟩) tp.le)
  · intro h
    obtain ⟨_,⟨f,hf,rfl⟩,hh⟩ := exists_lt_of_lt_csSup (hn.image translationNumber)
      ((div_lt_iff₀' tp).mpr h)
    have h' : (z:ℝ) < translationNumber (f^t) := by
      rw [translationNumber_pow]
      exact (div_lt_iff₀' tp).mp hh
    exact ⟨f,hf,by simpa using ((f^t).lt_map_of_int_lt_translationNumber h' 0).le⟩

/- Exact criterion in terms of integer displacements of finite iterates.
It suffices to test the positive multiples of a single stride. -/
set_option maxHeartbeats 900000 in
theorem midpointCriterion (S : Set CircleDeg1Lift) (hn : S.Nonempty)
    (hb : BddAbove (translationNumber '' S)) :
    (∃ r : ℚ, sSup (translationNumber '' S) = r) ↔
    (let reach (n : ℕ) (p : ℤ) := ∃ f ∈ S, (p:ℝ) ≤ (f^n) 0
     ∃ d : ℕ, 0 < d ∧ ∀ n : ℕ, 0 < n → ∀ i j : ℤ,
       reach (d*n) i → reach (d*(n+2)) j →
       ∃ k : ℤ, i+j ≤ 2*k ∧ reach (d*(n+1)) k) := by
  let R₀ := sSup (translationNumber '' S)
  let B (t : ℕ) (z : ℤ) := ∃ f ∈ S, (z:ℝ) ≤ (f^t) 0
  have window (d n : ℕ) (hd : 0 < d) (hn' : 0 < n) (z : ℤ) :
      (B (d*n) z → (z:ℝ) ≤ n*((d:ℝ)*R₀)) ∧
      ((z:ℝ) < n*((d:ℝ)*R₀) → B (d*n) z) := by
    have h := reachWindow S hn hb (d*n) (by positivity) z
    rw [Nat.cast_mul, mul_comm (d:ℝ), mul_assoc] at h
    exact h
  constructor
  · rintro ⟨r,hr⟩
    let d := r.den
    let p := r.num
    have hd : 0 < d := r.den_pos
    have eq : (d:ℝ)*R₀ = p := by
      dsimp only [R₀]
      rw [hr,Rat.cast_def,mul_div_cancel₀ _ (by exact_mod_cast r.den_ne_zero : (r.den:ℝ) ≠ 0)]
    have full (n : ℕ) (h : 0 < n) : B (d*n) (n*p) ↔ B d p := by
      unfold B
      apply exists_congr
      intro f
      apply and_congr_right
      intro _
      rw [pow_mul, Int.cast_mul, Int.cast_natCast, coe_pow (f^d)]
      simpa using (f^d).le_iterate_pos_iff (x := 0) (m := p) h
    have upper (n : ℕ) (h : 0 < n) (z : ℤ) (hz : B (d*n) z) : z ≤ n*p := by
      have e := (window d n hd h z).1 hz
      rw [eq] at e
      exact_mod_cast e
    refine ⟨d,hd,?_⟩
    intro n hp i j hi hj
    have i₀ := upper n hp i hi
    have j₀ := upper (n+2) (by omega) j hj
    by_cases exactHit : B d p
    · refine ⟨(n+1:ℕ)*p,?_,(full (n+1) (by omega)).mpr exactHit⟩
      push_cast at *
      nlinarith
    · have miss (l : ℕ) (hl : 0 < l) (z : ℤ) (hz : B (d*l) z) : z < l*p := by
        exact (upper l hl z hz).lt_of_ne fun h => exactHit ((full l hl).mp (h ▸ hz))
      have ix := miss n hp i hi
      have jx := miss (n+2) (by omega) j hj
      refine ⟨(n+1:ℕ)*p-1,?_,(window d (n+1) hd (by omega) _).2 ?_⟩
      · push_cast at *
        nlinarith
      · rw [eq]
        push_cast
        linarith
  · rintro ⟨d,hd,h⟩
    let x := (d:ℝ)*R₀
    have one (n : ℕ) :
        ∃ z : ℤ, B (d*(n+1)) z ∧ ∀ j, B (d*(n+1)) j → j ≤ z := by
      apply Int.exists_greatest_of_bdd
      · exact ⟨⌊((n+1:ℕ):ℝ)*x⌋,fun j hj =>
          Int.le_floor.mpr ((window d (n+1) hd (by omega) j).1 hj)⟩
      · refine ⟨⌊((n+1:ℕ):ℝ)*x⌋-1, (window d (n+1) hd (by omega) _).2 ?_⟩
        change _ < ((n+1:ℕ):ℝ)*x
        rw [Int.cast_sub, Int.cast_one]
        linarith [Int.floor_le (((n+1:ℕ):ℝ)*x)]
    choose c hc hmax using one
    have lo (n : ℕ) : ((n:ℝ)+1)*x ≤ (c n : ℝ)+1 := by
      by_contra! hn'
      have miss := hmax n (c n + 1) ((window d (n+1) hd (by omega) _).2
        (by push_cast; exact hn'))
      omega
    have hi (n : ℕ) : (c n : ℝ) ≤ ((n:ℝ)+1)*x := by
      simpa only [Nat.cast_add, Nat.cast_one] using (window d (n+1) hd (by omega) _).1 (hc n)
    have mid (n : ℕ) : c n + c (n+2) ≤ 2*c (n+1) := by
      obtain ⟨k,hk,hb'⟩ := h (n+1) (by omega) (c n) (c (n+2)) (hc n) (hc (n+2))
      have := hmax (n+1) k hb'
      omega
    obtain ⟨p,hp⟩ := forceSlope x c lo hi mid
    refine ⟨(p:ℚ)/d, ?_⟩
    push_cast
    exact (eq_div_iff (by positivity : (d:ℝ) ≠ 0)).mpr (by rw [mul_comm]; exact hp)

lemma ct (a : CircleDeg1Liftˣ) : Continuous (a : CircleDeg1Lift) :=
  (a : CircleDeg1Lift).continuous_iff_surjective.mpr fun x =>
    ⟨(a⁻¹ : CircleDeg1Liftˣ) x, units_apply_inv_apply a x⟩

lemma periodic (a : CircleDeg1Liftˣ) (r : ℚ) :
    translationNumber a = (r:ℝ) ↔
    ∃ x : ℝ, ((a : CircleDeg1Lift)^r.den) x = x + r.num := by
  rw [Rat.cast_def]
  exact (a : CircleDeg1Lift).translationNumber_eq_rat_iff (ct a) r.den_pos

lemma conjValue {a : CircleDeg1Liftˣ} {r : ℝ} (h : IsConj (translate (ofAdd r)) a) :
    translationNumber a = r := by
  obtain ⟨u,rfl⟩ := isConj_iff.mp h
  rw [Units.val_mul, Units.val_mul, translationNumber_conj_eq, translationNumber_translate]

lemma wordBound (w : FreeGroup (Fin 2)) (r s : ℝ) :
    ∃ C : ℝ, ∀ a b : CircleDeg1Liftˣ, translationNumber a = r → translationNumber b = s →
      ∀ x : ℝ, (FreeGroup.lift ![a,b] w : CircleDeg1Liftˣ) x ≤ x + C := by
  induction w using FreeGroup.induction_on with
  | C1 => exact ⟨0,fun a b _ _ x => by simp⟩
  | of i =>
    refine ⟨![r,s] i + 1,fun a b ha hb x => ?_⟩
    rw [FreeGroup.lift_apply_of]
    have h : translationNumber (![a,b] i) = ![r,s] i := by fin_cases i <;> assumption
    rw [← h, ← add_assoc]
    exact ((![a,b] i : CircleDeg1Lift).map_lt_add_translationNumber_add_one x).le
  | inv_of i _ =>
    refine ⟨-(![r,s] i) + 1,fun a b ha hb x => ?_⟩
    rw [map_inv, FreeGroup.lift_apply_of]
    have h : translationNumber (![a,b] i) = ![r,s] i := by fin_cases i <;> assumption
    rw [← h, ← translationNumber_units_inv, ← add_assoc]
    exact ((↑(![a,b] i)⁻¹ : CircleDeg1Lift).map_lt_add_translationNumber_add_one x).le
  | mul u v hu hv =>
    obtain ⟨c,hc⟩ := hu
    obtain ⟨d,hd⟩ := hv
    refine ⟨d+c, fun a b ha hb x => ?_⟩
    rw [map_mul, Units.val_mul, mul_apply, ← add_assoc]
    exact (hc a b ha hb _).trans (add_le_add_left (hd a b ha hb x) _)

lemma wordConj (w : FreeGroup (Fin 2)) (a b u : CircleDeg1Liftˣ) :
    rot w (u*a*u⁻¹) (u*b*u⁻¹) = rot w a b := by
  have h : FreeGroup.lift ![u*a*u⁻¹,u*b*u⁻¹] =
      (MulAut.conj u).toMonoidHom.comp (FreeGroup.lift ![a,b]) := by
    apply FreeGroup.ext_hom
    intro i
    rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
    fin_cases i <;> rfl
  unfold rot
  rw [h, MonoidHom.comp_apply]
  exact translationNumber_conj_eq _ _

lemma normalized (w : FreeGroup (Fin 2)) (r s : ℝ) :
    RMinus w r s =
    sSup (translationNumber '' {f : CircleDeg1Lift |
      ∃ b : CircleDeg1Liftˣ, IsConj (translate (ofAdd s)) b ∧
        f = (FreeGroup.lift ![translate (ofAdd r),b] w : CircleDeg1Liftˣ)}) := by
  unfold RMinus
  congr 1
  ext z
  constructor
  · rintro ⟨a,b,ha,hb,rfl⟩
    obtain ⟨u,rfl⟩ := isConj_iff.mp ha
    refine ⟨_,⟨u⁻¹*b*u, hb.trans (isConj_iff.mpr ⟨u⁻¹, by rw [inv_inv]⟩),rfl⟩,?_⟩
    change rot w _ _ = rot w _ _
    rw [← wordConj w (translate (ofAdd r)) (u⁻¹*b*u) u]
    simp only [← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel_right]
  · rintro ⟨_,⟨b,hb,rfl⟩,rfl⟩
    exact ⟨_, b, IsConj.refl _, hb, rfl⟩

lemma pureWord (r s : ℚ) (w : FreeGroup (Fin 2)) :
    ∃ z : ℚ, FreeGroup.lift ![translate (ofAdd (r:ℝ)),translate (ofAdd (s:ℝ))] w =
      translate (ofAdd (z:ℝ)) := by
  induction w using FreeGroup.induction_on with
  | C1 => exact ⟨0,by simp⟩
  | of i =>
    refine ⟨![r,s] i, ?_⟩
    rw [FreeGroup.lift_apply_of]
    fin_cases i <;> rfl
  | inv_of i ih =>
    obtain ⟨z,hz⟩ := ih
    exact ⟨-z, by rw [map_inv, hz, Rat.cast_neg, ofAdd_neg, map_inv]⟩
  | mul x y hx hy =>
    obtain ⟨u,hu⟩ := hx
    obtain ⟨v,hv⟩ := hy
    exact ⟨u+v, by rw [map_mul,hu,hv,Rat.cast_add,ofAdd_add,map_mul]⟩

lemma integerResult (w : FreeGroup (Fin 2)) (r s : ℚ)
    (h : (∃ p : ℤ, (r:ℝ) = p) ∨ ∃ q : ℤ, (s:ℝ) = q) :
    ∃ z : ℚ, RMinus w r s = z := by
  obtain ⟨z,hz⟩ := pureWord r s w
  have pure : rot w (translate (ofAdd (r:ℝ))) (translate (ofAdd (s:ℝ))) = z := by
    unfold rot
    rw [hz,translationNumber_translate]
  have c (t : ℝ) (e : ∃ p : ℤ, t = p) (u : CircleDeg1Liftˣ) :
      u*translate (ofAdd t)*u⁻¹ = translate (ofAdd t) := by
    obtain ⟨p,rfl⟩ := e
    rw [(tcentral p u).eq.symm,mul_inv_cancel_right]
  refine ⟨z,?_⟩
  unfold RMinus
  rw [← csSup_singleton (z:ℝ)]
  congr 1
  ext v
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨a,b,ha,hb,rfl⟩
    obtain ⟨u,rfl⟩ := isConj_iff.mp ha
    obtain ⟨v,rfl⟩ := isConj_iff.mp hb
    rcases h with hr | hs
    · rw [c _ hr u, ← c _ hr v, wordConj, pure]
    · rw [c _ hs v, ← c _ hs u, wordConj, pure]
  · rintro rfl
    exact ⟨_, _, IsConj.refl _, IsConj.refl _, pure.symm⟩

lemma singleLetter (w : FreeGroup (Fin 2)) (r s : ℚ)
    (h : ∃ (i : Fin 2) (m : ℤ) (u : FreeGroup (Fin 2)), w = u*(FreeGroup.of i)^m*u⁻¹) :
    ∃ z : ℚ, R w r s = z := by
  obtain ⟨i,m,u,rfl⟩ := h
  let z : ℚ := m * ![r,s] i
  have eq (a b : CircleDeg1Liftˣ) (ha : translationNumber a = r) (hb : translationNumber b = s) :
      rot (u*(FreeGroup.of i)^m*u⁻¹) a b = z := by
    have h : translationNumber (![a,b] i) = (![r,s] i : ℝ) := by fin_cases i <;> assumption
    unfold rot
    rw [map_mul, map_mul, map_inv, map_zpow, FreeGroup.lift_apply_of, Units.val_mul,
      Units.val_mul, translationNumber_conj_eq, translationNumber_zpow, h]
    dsimp only [z]
    rw [Rat.cast_mul, Rat.cast_intCast]
  refine ⟨z,?_⟩
  unfold R
  rw [← csSup_singleton (z:ℝ)]
  congr 1
  ext v
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨a,b,ha,hb,rfl⟩
    exact eq a b ha hb
  · rintro rfl
    exact ⟨_,_,translationNumber_translate _,translationNumber_translate _,
      (eq _ _ (translationNumber_translate _) (translationNumber_translate _)).symm⟩

/- One generator is fixed by simultaneous conjugation. The other
is a conjugate of the second translation. Remove the cyclic and
dihedral cases proved above. -/
def H1 : Prop :=
  ∀ (w : FreeGroup (Fin 2)) (r s : ℚ),
    (¬ ∃ p : ℤ, (r:ℝ) = p) → (¬ ∃ q : ℤ, (s:ℝ) = q) →
    (¬ ∃ p q : ℤ, 2*(r:ℝ) = p ∧ 2*(s:ℝ) = q) →
    let S := {f : CircleDeg1Lift | ∃ b : CircleDeg1Liftˣ,
      IsConj (translate (ofAdd (s:ℝ))) b ∧
      f = (FreeGroup.lift ![translate (ofAdd (r:ℝ)),b] w : CircleDeg1Liftˣ)}
    let reach (n : ℕ) (p : ℤ) := ∃ f ∈ S, (p:ℝ) ≤ (f^n) 0
    ∃ d : ℕ, 0 < d ∧ ∀ n : ℕ, 0 < n → ∀ i j : ℤ,
      reach (d*n) i → reach (d*(n+2)) j →
      ∃ k : ℤ, i+j ≤ 2*k ∧ reach (d*(n+1)) k

/- For the unrestricted variant only two finite periodic orbit
conditions on the generators and a finite word iterate are needed
in a witness for reach. No limiting translation numbers occur. -/
def H2 : Prop :=
  ∀ (w : FreeGroup (Fin 2)) (r s : ℚ),
    (¬ ∃ (i : Fin 2) (m : ℤ) (u : FreeGroup (Fin 2)), w = u*(FreeGroup.of i)^m*u⁻¹) →
    let S := {f : CircleDeg1Lift | ∃ a b : CircleDeg1Liftˣ,
      (∃ x : ℝ, ((a : CircleDeg1Lift)^r.den) x = x + r.num) ∧
      (∃ y : ℝ, ((b : CircleDeg1Lift)^s.den) y = y + s.num) ∧
      f = (FreeGroup.lift ![a,b] w : CircleDeg1Liftˣ)}
    let reach (n : ℕ) (p : ℤ) := ∃ f ∈ S, (p:ℝ) ≤ (f^n) 0
    ∃ d : ℕ, 0 < d ∧ ∀ n : ℕ, 0 < n → ∀ i j : ℤ,
      reach (d*n) i → reach (d*(n+2)) j →
      ∃ k : ℤ, i+j ≤ 2*k ∧ reach (d*(n+1)) k

theorem main : H1 → H2 → OMA.R_mo_284408_R1.H1 := by
  intro h₁ h₂ w r s _
  obtain ⟨C,hC⟩ := wordBound w r s
  constructor
  · by_cases hr : ∃ p : ℤ, (r:ℝ) = p
    · exact integerResult w r s (.inl hr)
    by_cases hs : ∃ q : ℤ, (s:ℝ) = q
    · exact integerResult w r s (.inr hs)
    by_cases half : ∃ p q : ℤ, 2*(r:ℝ) = p ∧ 2*(s:ℝ) = q
    · obtain ⟨p,q,hp,hq⟩ := half
      exact halfResult w r s p q hp hq
    rw [normalized]
    apply (midpointCriterion _ ?_ ?_).mpr (h₁ w r s hr hs half)
    · exact ⟨_,_,IsConj.refl _,rfl⟩
    · refine ⟨C,?_⟩
      rintro _ ⟨_,⟨b,hb,rfl⟩,rfl⟩
      exact translationNumber_le_of_le_add _ (hC _ _ (translationNumber_translate _) (conjValue hb))
  · by_cases one : ∃ (i : Fin 2) (m : ℤ) (u : FreeGroup (Fin 2)), w = u*(FreeGroup.of i)^m*u⁻¹
    · exact singleLetter w r s one
    let S := {f : CircleDeg1Lift | ∃ a b : CircleDeg1Liftˣ,
      (∃ x : ℝ, ((a : CircleDeg1Lift)^r.den) x = x + r.num) ∧
      (∃ y : ℝ, ((b : CircleDeg1Lift)^s.den) y = y + s.num) ∧
      f = (FreeGroup.lift ![a,b] w : CircleDeg1Liftˣ)}
    have h : R w r s = sSup (translationNumber '' S) := by
      unfold R
      congr 1
      ext t
      constructor
      · rintro ⟨a,b,ha,hb,rfl⟩
        exact ⟨_,⟨a,b,(periodic _ _).mp ha,(periodic _ _).mp hb,rfl⟩,rfl⟩
      · rintro ⟨_,⟨a,b,ha,hb,rfl⟩,rfl⟩
        exact ⟨a,b,(periodic _ _).mpr ha,(periodic _ _).mpr hb,rfl⟩
    rw [h]
    apply (midpointCriterion S ?_ ?_).mpr (h₂ w r s one)
    · exact ⟨_,_,_,(periodic _ _).mp (translationNumber_translate _),
        (periodic _ _).mp (translationNumber_translate _),rfl⟩
    · refine ⟨C,?_⟩
      rintro _ ⟨_,⟨a,b,ha,hb,rfl⟩,rfl⟩
      exact translationNumber_le_of_le_add _ (hC _ _ ((periodic _ _).mpr ha) ((periodic _ _).mpr hb))

end OMA.R_mo_284408_R1_H1_R1
