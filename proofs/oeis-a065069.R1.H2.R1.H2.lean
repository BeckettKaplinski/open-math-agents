import OMAReductions.R_oeis_a065069_R1_H2_R1
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
Primality and squarefreeness certificates for the 18 Fibonacci indices
in `OMA.R_oeis_a065069_R1_H2_R1.H2`.
-/

namespace Cert065069

section TrialAndLucas

private def trialPrime (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range' 2 (p.sqrt - 1)).all (fun d => p % d != 0)

private theorem trialPrime_sound {p : ℕ} (hp : trialPrime p = true) : p.Prime := by
  simp only [trialPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hp
  refine Nat.prime_def_le_sqrt.mpr ⟨hp.1, fun d h₂ hroot hd => ?_⟩
  have hm : d ∈ List.range' 2 (p.sqrt - 1) := List.mem_range'_1.mpr (by omega)
  simpa [Nat.mod_eq_zero_of_dvd hd] using hp.2 d hm

private def powMod (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | fuel + 1, b, e =>
    if e = 0 then 1 % m
    else (if e % 2 = 1 then b else 1) * powMod m fuel (b * b % m) (e / 2) % m

private theorem powMod_eq (m : ℕ) : ∀ fuel b e, e < 2 ^ fuel →
    (powMod m fuel b e : ZMod m) = (b : ZMod m) ^ e := by
  intro fuel
  induction fuel with
  | zero =>
    intro b e he
    have : e = 0 := by simpa using he
    subst this
    simp [powMod, ZMod.natCast_mod]
  | succ fuel ih =>
    intro b e he
    have hlt : e / 2 < 2 ^ fuel := Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact he)
    have hsplit : (b : ZMod m) ^ e = (b : ZMod m) ^ (e % 2) * ((b : ZMod m) * b) ^ (e / 2) := by
      conv_lhs => rw [← Nat.mod_add_div e 2]
      rw [pow_add, pow_mul, sq]
    simp only [powMod]
    split_ifs with h0 h1
    · subst h0; simp [ZMod.natCast_mod]
    · rw [ZMod.natCast_mod, Nat.cast_mul, ih _ _ hlt, ZMod.natCast_mod, Nat.cast_mul, hsplit, h1,
        pow_one]
    · have h2 : e % 2 = 0 := by omega
      rw [ZMod.natCast_mod, Nat.cast_mul, ih _ _ hlt, ZMod.natCast_mod, Nat.cast_mul, hsplit, h2,
        pow_zero, Nat.cast_one]

private def pairProd (fs : List (ℕ × ℕ)) : ℕ :=
  (fs.map fun qe => qe.1 ^ qe.2).prod

private theorem dvd_pairProd {q : ℕ} (hq : q.Prime) {fs : List (ℕ × ℕ)}
    (hfs : ∀ qe ∈ fs, qe.1.Prime) (hd : q ∣ pairProd fs) :
    ∃ qe ∈ fs, qe.1 = q := by
  induction fs with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons qe fs ih =>
    change q ∣ qe.1 ^ qe.2 * pairProd fs at hd
    rcases hq.dvd_mul.mp hd with h1 | h2
    · have hq1 : q ∣ qe.1 := hq.dvd_of_dvd_pow h1
      have hpr : qe.1.Prime := hfs qe (List.mem_cons_self ..)
      exact ⟨qe, List.mem_cons_self .., ((Nat.dvd_prime hpr).mp hq1).resolve_left hq.ne_one |>.symm⟩
    · obtain ⟨qe', hm, heq⟩ := ih (fun x hx => hfs x (List.mem_cons_of_mem _ hx)) h2
      exact ⟨qe', List.mem_cons_of_mem _ hm, heq⟩

private theorem certLucas (fuel p a : ℕ) (fs : List (ℕ × ℕ))
    (hprod : 2 ≤ p ∧ p < 2 ^ fuel ∧ pairProd fs = p - 1)
    (hfs : ∀ qe ∈ fs, qe.1.Prime)
    (hc : powMod p fuel a (p - 1) = 1 % p ∧
      fs.all (fun qe => powMod p fuel a ((p - 1) / qe.1) % p != 1 % p) = true) :
    p.Prime := by
  have hp2 := hprod.1
  have hlt : p - 1 < 2 ^ fuel := by omega
  apply lucas_primality p (a : ZMod p)
  · rw [← powMod_eq p fuel a (p - 1) hlt, hc.1, ZMod.natCast_mod, Nat.cast_one]
  · intro q hq hd
    obtain ⟨qe, hmem, heq⟩ := dvd_pairProd hq hfs (hprod.2.2 ▸ hd)
    have hv := List.all_eq_true.mp hc.2 qe hmem
    rw [bne_iff_ne] at hv
    rw [← powMod_eq p fuel a ((p - 1) / q) (lt_of_le_of_lt (Nat.div_le_self _ _) hlt)]
    intro h1
    apply hv
    rw [heq]
    have h1' : ((powMod p fuel a ((p - 1) / q) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [h1, Nat.cast_one]
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp h1'

end TrialAndLucas

section EllipticCertificate

open WeierstrassCurve.Affine

private def shortCurve {F : Type*} [CommRing F] (a b : F) : WeierstrassCurve.Affine F :=
  ⟨0, 0, 0, a, b⟩

private structure Coords (R : Type*) where
  x : R
  y : R
  z : R

private abbrev RawPoint (R : Type*) := Option (Coords R)

private def xDiff {R : Type*} [CommRing R] (L M : Coords R) : R := L.x * M.z - M.x * L.z
private def yDiff {R : Type*} [CommRing R] (L M : Coords R) : R := L.y * M.z - M.y * L.z
private def ySum {R : Type*} [CommRing R] (L M : Coords R) : R := L.y * M.z + M.y * L.z

private def finishAdd {R : Type*} [CommRing R] (L M : Coords R) (u d : R) : Coords R :=
  let square := d * d
  let z := L.z * M.z
  let v := u * u * z - square * (L.x * M.z + M.x * L.z)
  ⟨d * v, u * (L.x * square * M.z - v) - L.y * d * square * M.z, d * square * z⟩

private def projectiveAdd {R : Type*} [CommRing R] [DecidableEq R] (a : R) :
    RawPoint R → RawPoint R → RawPoint R × R
  | none, M => (M, 1)
  | L, none => (L, 1)
  | some L, some M =>
    let dx := xDiff L M
    if dx = 0 then
      let sy := ySum L M
      if sy = 0 then (none, 1)
      else
        let u := 3 * L.x ^ 2 + a * L.z ^ 2
        let d := 2 * L.y * L.z
        (some (finishAdd L M u d), d * sy)
    else
      (some (finishAdd L M (yDiff L M) dx), dx)

private def Represents {R F : Type*} [CommRing R] [Field F] (f : R →+* F)
    (W : WeierstrassCurve.Affine F) : RawPoint R → W.Point → Prop
  | none, .zero => True
  | some T, .some x y _ => f T.z ≠ 0 ∧ f T.x / f T.z = x ∧ f T.y / f T.z = y
  | _, _ => False

private theorem finishAdd_sound {R F : Type*} [CommRing R] [Field F] [DecidableEq F]
    (f : R →+* F) {a b : F} {L M : Coords R} {u d : R}
    {x₁ x₂ y₁ y₂ : F} {h₁ : (shortCurve a b).Nonsingular x₁ y₁}
    {h₂ : (shortCurve a b).Nonsingular x₂ y₂}
    (hz₁ : f L.z ≠ 0) (hz₂ : f M.z ≠ 0) (hd : f d ≠ 0)
    (hx₁ : f L.x = x₁ * f L.z) (hy₁ : f L.y = y₁ * f L.z)
    (hx₂ : f M.x = x₂ * f M.z)
    (hnot : ¬ (x₁ = x₂ ∧ y₁ = (shortCurve a b).negY x₂ y₂))
    (hslope : (shortCurve a b).slope x₁ x₂ y₁ y₂ = f u / f d) :
    Represents f (shortCurve a b) (some (finishAdd L M u d))
      (Point.some _ _ h₁ + Point.some _ _ h₂) := by
  rw [Point.add_some hnot]
  simp only [Represents, finishAdd, map_mul, map_sub, map_add, addX, addY, negAddY, negY]
  rw [hslope]
  simp only [shortCurve, zero_mul, add_zero, sub_zero]
  refine ⟨mul_ne_zero (mul_ne_zero hd (mul_ne_zero hd hd)) (mul_ne_zero hz₁ hz₂), ?_, ?_⟩
  · rw [hx₁, hx₂]
    field_simp
    ring
  · rw [hx₁, hx₂, hy₁]
    field_simp
    ring

private theorem projectiveAdd_sound {R F : Type*} [CommRing R] [DecidableEq R]
    [Field F] [DecidableEq F] (f : R →+* F) {a : R} {b : F}
    {L M : RawPoint R} {P Q : (shortCurve (f a) b).Point}
    (hP : Represents f (shortCurve (f a) b) L P)
    (hQ : Represents f (shortCurve (f a) b) M Q)
    (hnz : f (projectiveAdd a L M).2 ≠ 0) :
    Represents f (shortCurve (f a) b) (projectiveAdd a L M).1 (P + Q) := by
  cases L with
  | none =>
    cases P with
    | zero => simpa only [projectiveAdd, ← Point.zero_def, zero_add] using hQ
    | some x y h => exact False.elim hP
  | some L =>
    cases M with
    | none =>
      cases Q with
      | zero => simpa only [projectiveAdd, ← Point.zero_def, add_zero] using hP
      | some x y h => exact False.elim hQ
    | some M =>
      cases P with
      | zero => exact False.elim hP
      | some x₁ y₁ hp =>
        cases Q with
        | zero => exact False.elim hQ
        | some x₂ y₂ hq =>
          obtain ⟨hz₁, hx₁, hy₁⟩ := hP
          obtain ⟨hz₂, hx₂, hy₂⟩ := hQ
          replace hx₁ := (div_eq_iff hz₁).mp hx₁
          replace hx₂ := (div_eq_iff hz₂).mp hx₂
          replace hy₁ := (div_eq_iff hz₁).mp hy₁
          replace hy₂ := (div_eq_iff hz₂).mp hy₂
          have hz := mul_ne_zero hz₁ hz₂
          have hdx : f (xDiff L M) = (x₁ - x₂) * (f L.z * f M.z) := by
            simp only [xDiff, map_sub, map_mul, hx₁, hx₂]
            ring
          have hdy : f (yDiff L M) = (y₁ - y₂) * (f L.z * f M.z) := by
            simp only [yDiff, map_sub, map_mul, hy₁, hy₂]
            ring
          have hsy : f (ySum L M) = (y₁ + y₂) * (f L.z * f M.z) := by
            simp only [ySum, map_add, map_mul, hy₁, hy₂]
            ring
          by_cases hd : xDiff L M = 0
          · have hx : x₁ = x₂ := sub_eq_zero.mp <| (mul_eq_zero.mp <| by
                rw [← hdx, hd, map_zero]).resolve_right hz
            by_cases hs : ySum L M = 0
            · have hy : y₁ = -y₂ := eq_neg_of_add_eq_zero_left <| (mul_eq_zero.mp <| by
                  rw [← hsy, hs, map_zero]).resolve_right hz
              rw [Point.add_of_Y_eq hx (by simpa [shortCurve, negY] using hy)]
              simp [projectiveAdd, hd, hs, Represents, Point.zero_def]
            · have hdsy : f ((2 * L.y * L.z) * ySum L M) ≠ 0 := by
                simpa only [projectiveAdd, if_pos hd, if_neg hs] using hnz
              rw [map_mul] at hdsy
              obtain ⟨hden, hsum⟩ := mul_ne_zero_iff.mp hdsy
              have hy : y₁ + y₂ ≠ 0 := by
                intro he
                exact hsum (by simp [hsy, he])
              have hy' : y₁ ≠ (shortCurve (f a) b).negY x₂ y₂ := by
                simp only [shortCurve, negY, zero_mul, sub_zero]
                exact fun he => hy (by rw [he, neg_add_cancel])
              simp only [projectiveAdd, if_pos hd, if_neg hs]
              apply finishAdd_sound f hz₁ hz₂ hden hx₁ hy₁ hx₂ (fun he => hy' he.2)
              rw [slope_of_Y_ne hx hy']
              simp only [shortCurve, negY, zero_mul, mul_zero, add_zero, sub_zero, map_add,
                map_mul, map_ofNat, map_pow, hx₁, hy₁]
              have htop : 3 * (x₁ * f L.z) ^ 2 + f a * f L.z ^ 2 =
                  (3 * x₁ ^ 2 + f a) * f L.z ^ 2 := by ring
              have hbot : 2 * (y₁ * f L.z) * f L.z = (y₁ - -y₁) * f L.z ^ 2 := by ring
              rw [htop, hbot, mul_div_mul_right _ _ (pow_ne_zero _ hz₁)]
          · simp only [projectiveAdd, if_neg hd] at hnz ⊢
            have hx : x₁ ≠ x₂ := by
              intro he
              exact hnz (by simp [hdx, he])
            apply finishAdd_sound f hz₁ hz₂ hnz hx₁ hy₁ hx₂ (fun he => hx he.1)
            rw [slope_of_X_ne hx, hdx, hdy, mul_div_mul_right _ _ hz]

private def projectiveMul {R : Type*} [CommRing R] [DecidableEq R]
    (a : R) (P : RawPoint R) : ℕ → ℕ → RawPoint R × R
  | 0, _ => (none, 1)
  | fuel + 1, k =>
    if k = 0 then (none, 1) else
      let half := projectiveMul a P fuel (k / 2)
      let double := projectiveAdd a half.1 half.1
      if k % 2 = 0 then (double.1, half.2 * double.2)
      else
        let triple := projectiveAdd a double.1 P
        (triple.1, half.2 * double.2 * triple.2)

private theorem projectiveMul_sound {R F : Type*} [CommRing R] [DecidableEq R]
    [Field F] [DecidableEq F] (f : R →+* F) {a : R} {b : F}
    {L : RawPoint R} {P : (shortCurve (f a) b).Point}
    (hP : Represents f (shortCurve (f a) b) L P) : ∀ fuel k,
    k < 2 ^ fuel → f (projectiveMul a L fuel k).2 ≠ 0 →
    Represents f (shortCurve (f a) b) (projectiveMul a L fuel k).1 (k • P) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k hk _
    have h : k = 0 := by simpa using hk
    simp [h, projectiveMul, Point.zero_def, Represents]
  | succ fuel ih =>
    intro k hk hnz
    by_cases hzero : k = 0
    · simp [hzero, projectiveMul, Point.zero_def, Represents]
    have hb : k / 2 < 2 ^ fuel := by
      rw [pow_succ'] at hk
      omega
    let M := projectiveMul a L fuel (k / 2)
    let D := projectiveAdd a M.1 M.1
    let S := projectiveAdd a D.1 L
    by_cases heven : k % 2 = 0
    · have hDs : f (M.2 * D.2) ≠ 0 := by simpa only [projectiveMul, if_neg hzero, if_pos heven] using hnz
      rw [map_mul, mul_ne_zero_iff] at hDs
      have hM := ih (k / 2) hb hDs.1
      have hD := projectiveAdd_sound f hM hM hDs.2
      have he : k = k / 2 + k / 2 := by omega
      simpa only [projectiveMul, if_neg hzero, if_pos heven, ← add_nsmul, ← he, M, D] using hD
    · have hSs : f (M.2 * D.2 * S.2) ≠ 0 := by
        simpa only [projectiveMul, if_neg hzero, if_neg heven] using hnz
      rw [map_mul, map_mul, mul_ne_zero_iff, mul_ne_zero_iff] at hSs
      have hM := ih (k / 2) hb hSs.1.1
      have hD := projectiveAdd_sound f hM hM hSs.1.2
      have hS := projectiveAdd_sound f hD hP hSs.2
      have he : k = k / 2 + k / 2 + 1 := by omega
      have hh : (k / 2) • P + (k / 2) • P + P = k • P := by
        rw [← add_nsmul, ← succ_nsmul, ← he]
      simpa only [projectiveMul, if_neg hzero, if_neg heven, M, D, S, hh] using hS

private def pointCode {p : ℕ} [Fact p.Prime] {a b : ZMod p} :
    (shortCurve a b).Point → Option (ZMod p × Bool)
  | .zero => none
  | .some x y _ => some (x, decide (y.val ≤ (-y).val))

private theorem pointCode_injective {p : ℕ} [Fact p.Prime] {a b : ZMod p} :
    Function.Injective (pointCode (a := a) (b := b)) := by
  rintro (_ | ⟨x, y, hy⟩) (_ | ⟨u, v, hv⟩) heq
  · rfl
  · cases heq
  · cases heq
  simp only [pointCode, Option.some.injEq, Prod.mk.injEq] at heq
  obtain ⟨rfl, hbit⟩ := heq
  rcases Y_eq_of_X_eq hy.1 hv.1 (rfl : x = x) with h | h
  · rw [Point.some.injEq]
    exact ⟨rfl, h⟩
  have hyv : y = -v := by
    simpa only [negY, shortCurve, zero_mul, sub_zero] using h
  have hvy : -y = v := by rw [hyv, neg_neg]
  rw [hvy, ← hyv] at hbit
  have hle : y.val ≤ v.val ↔ v.val ≤ y.val := by
    constructor
    · intro h
      exact of_decide_eq_true (hbit.symm.trans (decide_eq_true h))
    · intro h
      exact of_decide_eq_true (hbit.trans (decide_eq_true h))
  have hval : y.val = v.val := by omega
  rw [Point.some.injEq]
  exact ⟨rfl, ZMod.val_injective p hval⟩

private theorem pointCard_bound {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    Nat.card (shortCurve a b).Point ≤ 2 * p + 1 := by
  have h := Nat.card_le_card_of_injective pointCode (pointCode_injective (a := a) (b := b))
  simpa [Nat.card_eq_fintype_card, ZMod.card, mul_comm] using h

private theorem start_nonsingular {F : Type*} [Field F] (a x y : F) (hy : 2 * y ≠ 0) :
    (shortCurve a (y ^ 2 - x ^ 3 - a * x)).Nonsingular x y := by
  rw [nonsingular_iff', equation_iff]
  simp only [shortCurve, zero_mul, add_zero]
  exact ⟨by ring, Or.inr hy⟩

private def curveCertificate (n q fuel a x y : ℕ) : Bool :=
  let result := projectiveMul (a : ZMod n) (some ⟨(x : ZMod n), (y : ZMod n), 1⟩) fuel q
  decide (2 ≤ n ∧ q < 2 ^ fuel ∧ 4 * n < (q - 1) ^ 2 ∧ (2 * y).Coprime n) &&
    (result.1.isNone && decide (result.2.val.Coprime n))

private theorem certifyCurve {n q : ℕ} (fuel a x y : ℕ) (hq : q.Prime)
    (hcheck : curveCertificate n q fuel a x y = true) : n.Prime := by
  simp only [curveCertificate, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at hcheck
  obtain ⟨⟨hn, hfuel, hlarge, hstart⟩, hinfty, hunit⟩ := hcheck
  by_contra hcomp
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hdiv : p ∣ n := Nat.minFac_dvd n
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  let : NeZero n := ⟨by omega⟩
  let f := ZMod.castHom hdiv (ZMod p)
  let a' := f (a : ZMod n)
  let x' := f (x : ZMod n)
  let y' := f (y : ZMod n)
  let b' := y' ^ 2 - x' ^ 3 - a' * x'
  have hY : 2 * y' ≠ 0 := by
    have hu := (ZMod.isUnit_iff_coprime (2 * y) n).mpr hstart
    simpa only [y', Nat.cast_mul, Nat.cast_two, map_mul, map_ofNat] using (hu.map f).ne_zero
  let P : (shortCurve a' b').Point := .some x' y' (start_nonsingular a' x' y' hY)
  have hP : Represents f (shortCurve a' b') (some ⟨(x : ZMod n), (y : ZMod n), 1⟩) P := by
    simp [Represents, P, x', y']
  let result := projectiveMul (a : ZMod n) (some ⟨(x : ZMod n), (y : ZMod n), 1⟩) fuel q
  have hnz : f result.2 ≠ 0 := by
    have hu := (ZMod.isUnit_iff_coprime result.2.val n).mpr hunit
    rw [ZMod.natCast_zmod_val] at hu
    exact (hu.map f).ne_zero
  have hrep := projectiveMul_sound f hP fuel q hfuel (show f result.2 ≠ 0 from hnz)
  change Represents f (shortCurve a' b') result.1 (q • P) at hrep
  rw [show result.1 = none from hinfty] at hrep
  have hadd : q • P = 0 := by
    cases hpq : q • P with
    | zero => rfl
    | some x y h => simp [hpq, Represents] at hrep
  have horder : addOrderOf P = q := addOrderOf_eq_prime hadd (Point.some_ne_zero _)
  have hcard := addOrderOf_dvd_natCard P
  rw [horder] at hcard
  let : Finite (shortCurve a' b').Point := Finite.of_injective _ (pointCode_injective (a := a') (b := b'))
  have hle := (Nat.le_of_dvd Nat.card_pos hcard).trans (pointCard_bound a' b')
  have hqle : q - 1 ≤ 2 * p := by omega
  have hpSq : p ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hcomp
  have hcontr : (q - 1) ^ 2 ≤ 4 * n := calc
    (q - 1) ^ 2 ≤ (2 * p) ^ 2 := by simpa only [pow_two] using Nat.mul_le_mul hqle hqle
    _ = 4 * p ^ 2 := by ring
    _ ≤ 4 * n := Nat.mul_le_mul_left _ hpSq
  exact (not_le_of_gt hlarge) hcontr


private structure NCoords where
  x : ℕ
  y : ℕ
  z : ℕ

private def subM (n a b : ℕ) : ℕ := (n + a % n - b % n) % n
private def addM (n a b : ℕ) : ℕ := (a + b) % n
private def mulM (n a b : ℕ) : ℕ := (a * b) % n

private lemma subM_cast (n a b : ℕ) (hn : 0 < n) :
    ((subM n a b : ℕ) : ZMod n) = (a : ZMod n) - (b : ZMod n) := by
  have hb : b % n < n := Nat.mod_lt b hn
  have hle : b % n ≤ n + a % n := by omega
  simp only [subM, ZMod.natCast_mod]
  apply eq_sub_of_add_eq
  rw [← ZMod.natCast_mod b n, ← Nat.cast_add, Nat.sub_add_cancel hle, Nat.cast_add,
    ZMod.natCast_self, zero_add, ZMod.natCast_mod]

private lemma addM_cast (n a b : ℕ) :
    ((addM n a b : ℕ) : ZMod n) = (a : ZMod n) + (b : ZMod n) := by
  simp only [addM, ZMod.natCast_mod, Nat.cast_add]

private lemma mulM_cast (n a b : ℕ) :
    ((mulM n a b : ℕ) : ZMod n) = (a : ZMod n) * (b : ZMod n) := by
  simp only [mulM, ZMod.natCast_mod, Nat.cast_mul]

private lemma mod_eq_zero_iff_zmod {n x : ℕ} (_hn : 0 < n) (hx : x < n) :
    x = 0 ↔ (x : ZMod n) = 0 := by
  constructor
  · rintro rfl; simp
  · intro h
    have hd : n ∣ x := (ZMod.natCast_eq_zero_iff x n).mp h
    exact Nat.eq_zero_of_dvd_of_lt hd hx

private def toZMod (n : ℕ) (c : NCoords) : Coords (ZMod n) :=
  ⟨(c.x : ZMod n), (c.y : ZMod n), (c.z : ZMod n)⟩

private def toRawZMod (n : ℕ) : Option NCoords → RawPoint (ZMod n) :=
  Option.map (toZMod n)

private def nFinishAdd (n : ℕ) (L M : NCoords) (u d : ℕ) : NCoords :=
  let sq := mulM n d d
  let z := mulM n L.z M.z
  let v := subM n (mulM n (mulM n u u) z) (mulM n sq (addM n (mulM n L.x M.z) (mulM n M.x L.z)))
  ⟨mulM n d v,
   subM n (mulM n u (subM n (mulM n (mulM n L.x sq) M.z) v)) (mulM n (mulM n (mulM n L.y d) sq) M.z),
   mulM n (mulM n d sq) z⟩

private lemma nFinishAdd_cast (n : ℕ) (hn : 0 < n) (L M : NCoords) (u d : ℕ) :
    toZMod n (nFinishAdd n L M u d) = finishAdd (toZMod n L) (toZMod n M) (u : ZMod n) (d : ZMod n) := by
  simp only [nFinishAdd, finishAdd, toZMod]
  congr 1 <;> simp only [subM_cast n _ _ hn, addM_cast, mulM_cast]

private def nProjAdd (n a : ℕ) : Option NCoords → Option NCoords → Option NCoords × ℕ
  | none, M => (M, 1)
  | L, none => (L, 1)
  | some L, some M =>
    let dx := subM n (mulM n L.x M.z) (mulM n M.x L.z)
    if dx = 0 then
      let sy := addM n (mulM n L.y M.z) (mulM n M.y L.z)
      if sy = 0 then (none, 1)
      else
        let u := addM n (mulM n 3 (mulM n L.x L.x)) (mulM n a (mulM n L.z L.z))
        let d := mulM n 2 (mulM n L.y L.z)
        (some (nFinishAdd n L M u d), mulM n d sy)
    else
      (some (nFinishAdd n L M (subM n (mulM n L.y M.z) (mulM n M.y L.z)) dx), dx)

private lemma nProjAdd_cast (n a : ℕ) (hn : 0 < n) (L M : Option NCoords) :
    toRawZMod n (nProjAdd n a L M).1 =
      (projectiveAdd (a : ZMod n) (toRawZMod n L) (toRawZMod n M)).1 ∧
    ((nProjAdd n a L M).2 : ZMod n) =
      (projectiveAdd (a : ZMod n) (toRawZMod n L) (toRawZMod n M)).2 := by
  cases L with
  | none =>
    cases M <;> simp [nProjAdd, projectiveAdd, toRawZMod]
  | some L =>
    cases M with
    | none => simp [nProjAdd, projectiveAdd, toRawZMod]
    | some M =>
      dsimp only [nProjAdd, toRawZMod, Option.map_some, projectiveAdd]
      have hdx_lt : subM n (mulM n L.x M.z) (mulM n M.x L.z) < n := Nat.mod_lt _ hn
      have hdx_eq : ((subM n (mulM n L.x M.z) (mulM n M.x L.z) : ℕ) : ZMod n) =
          xDiff (toZMod n L) (toZMod n M) := by
        simp [xDiff, toZMod, subM_cast n _ _ hn, mulM_cast]
      have hdx_iff : subM n (mulM n L.x M.z) (mulM n M.x L.z) = 0 ↔
          xDiff (toZMod n L) (toZMod n M) = 0 := by
        rw [← hdx_eq]; exact mod_eq_zero_iff_zmod hn hdx_lt
      by_cases hdx : subM n (mulM n L.x M.z) (mulM n M.x L.z) = 0
      · have hdx' : xDiff (toZMod n L) (toZMod n M) = 0 := hdx_iff.mp hdx
        simp only [if_pos hdx, if_pos hdx']
        have hsy_lt : addM n (mulM n L.y M.z) (mulM n M.y L.z) < n := Nat.mod_lt _ hn
        have hsy_eq : ((addM n (mulM n L.y M.z) (mulM n M.y L.z) : ℕ) : ZMod n) =
            ySum (toZMod n L) (toZMod n M) := by
          simp [ySum, toZMod, addM_cast, mulM_cast]
        have hsy_iff : addM n (mulM n L.y M.z) (mulM n M.y L.z) = 0 ↔
            ySum (toZMod n L) (toZMod n M) = 0 := by
          rw [← hsy_eq]; exact mod_eq_zero_iff_zmod hn hsy_lt
        by_cases hsy : addM n (mulM n L.y M.z) (mulM n M.y L.z) = 0
        · have hsy' : ySum (toZMod n L) (toZMod n M) = 0 := hsy_iff.mp hsy
          simp [hsy, hsy']
        · have hsy' : ySum (toZMod n L) (toZMod n M) ≠ 0 := fun h => hsy (hsy_iff.mpr h)
          simp only [if_neg hsy, if_neg hsy', Option.map_some, mulM_cast, hsy_eq]
          constructor
          · congr 1
            rw [nFinishAdd_cast n hn]
            simp only [toZMod, addM_cast, mulM_cast, Nat.cast_ofNat, pow_two, mul_assoc]
          · simp only [toZMod, Nat.cast_ofNat, mul_assoc]
      · have hdx' : xDiff (toZMod n L) (toZMod n M) ≠ 0 := fun h => hdx (hdx_iff.mpr h)
        simp only [if_neg hdx, if_neg hdx', Option.map_some]
        constructor
        · congr 1
          rw [nFinishAdd_cast n hn]
          simp only [xDiff, yDiff, toZMod, subM_cast n _ _ hn, mulM_cast]
        · exact hdx_eq

private def nProjMul (n a : ℕ) (P : Option NCoords) : ℕ → ℕ → Option NCoords × ℕ
  | 0, _ => (none, 1)
  | fuel + 1, k =>
    if k = 0 then (none, 1) else
      let half := nProjMul n a P fuel (k / 2)
      let dbl := nProjAdd n a half.1 half.1
      if k % 2 = 0 then (dbl.1, mulM n half.2 dbl.2)
      else
        let trp := nProjAdd n a dbl.1 P
        (trp.1, mulM n (mulM n half.2 dbl.2) trp.2)

private lemma nProjMul_cast (n a : ℕ) (hn : 0 < n) (P : Option NCoords) : ∀ fuel k,
    toRawZMod n (nProjMul n a P fuel k).1 =
      (projectiveMul (a : ZMod n) (toRawZMod n P) fuel k).1 ∧
    ((nProjMul n a P fuel k).2 : ZMod n) =
      (projectiveMul (a : ZMod n) (toRawZMod n P) fuel k).2 := by
  intro fuel
  induction fuel with
  | zero => intro k; simp [nProjMul, projectiveMul, toRawZMod]
  | succ fuel ih =>
    intro k
    by_cases hk : k = 0
    · simp [hk, nProjMul, projectiveMul, toRawZMod]
    · dsimp only [nProjMul, projectiveMul]
      simp only [if_neg hk]
      obtain ⟨ih1, ih2⟩ := ih (k / 2)
      have hdbl := nProjAdd_cast n a hn (nProjMul n a P fuel (k / 2)).1 (nProjMul n a P fuel (k / 2)).1
      rw [ih1] at hdbl
      by_cases he : k % 2 = 0
      · simp only [if_pos he, hdbl.1, mulM_cast, ih2, hdbl.2, and_self]
      · simp only [if_neg he]
        have htrp := nProjAdd_cast n a hn (nProjAdd n a (nProjMul n a P fuel (k / 2)).1 (nProjMul n a P fuel (k / 2)).1).1 P
        rw [hdbl.1] at htrp
        simp only [htrp.1, mulM_cast, ih2, hdbl.2, htrp.2, and_self]

private def natCurveCertificate (n q fuel a x y : ℕ) : Bool :=
  let result := nProjMul n (a % n) (some ⟨x % n, y % n, 1⟩) fuel q
  decide (2 ≤ n ∧ q < 2 ^ fuel ∧ 4 * n < (q - 1) ^ 2 ∧ (2 * y).Coprime n) &&
    (result.1.isNone && decide (result.2.Coprime n))

private theorem certifyCurveNat {n q : ℕ} (fuel a x y : ℕ) (hq : q.Prime)
    (hcheck : natCurveCertificate n q fuel a x y = true) : n.Prime := by
  simp only [natCurveCertificate, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at hcheck
  obtain ⟨⟨hn, hfuel, hlarge, hstart⟩, hinfty, hunit⟩ := hcheck
  have hn0 : 0 < n := by omega
  let P0 : Option NCoords := some ⟨x % n, y % n, 1⟩
  have hcast := nProjMul_cast n (a % n) hn0 P0 fuel q
  have hP0 : toRawZMod n P0 = some ⟨(x : ZMod n), (y : ZMod n), 1⟩ := by
    simp [P0, toRawZMod, toZMod, ZMod.natCast_mod]
  have ha0 : ((a % n : ℕ) : ZMod n) = (a : ZMod n) := ZMod.natCast_mod a n
  rw [hP0, ha0] at hcast
  have h1 : (projectiveMul (a : ZMod n) (some ⟨(x : ZMod n), (y : ZMod n), 1⟩) fuel q).1 = none := by
    rw [← hcast.1, hinfty]; rfl
  have h2 : (projectiveMul (a : ZMod n) (some ⟨(x : ZMod n), (y : ZMod n), 1⟩) fuel q).2.val.Coprime n := by
    rw [← hcast.2]
    let : NeZero n := ⟨by omega⟩
    have hu : IsUnit ((nProjMul n (a % n) P0 fuel q).2 : ZMod n) :=
      (ZMod.isUnit_iff_coprime _ n).mpr hunit
    rw [← ZMod.natCast_zmod_val ((nProjMul n (a % n) P0 fuel q).2 : ZMod n)] at hu
    exact (ZMod.isUnit_iff_coprime _ n).mp hu
  refine certifyCurve fuel a x y hq ?_
  simp only [curveCertificate, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none]
  exact ⟨⟨hn, hfuel, hlarge, hstart⟩, h1, h2⟩

end EllipticCertificate

private theorem from_factors {n : ℕ} (ps : List ℕ) (hn : 0 < n)
    (product : ps.prod = Nat.fib n) (distinct : ps.Nodup) (prime : ∀ q ∈ ps, Nat.Prime q) :
    Squarefree (Nat.fib n) :=
  (Nat.squarefree_iff_nodup_primeFactorsList (Nat.fib_pos.mpr hn).ne').2
    ((Nat.primeFactorsList_unique product prime).nodup_iff.mp distinct)


private theorem P_2 : Nat.Prime 2 := trialPrime_sound (by decide +kernel)

private theorem P_3 : Nat.Prime 3 := trialPrime_sound (by decide +kernel)

private theorem P_61363 : Nat.Prime 61363 := trialPrime_sound (by decide +kernel)

private theorem P_736357 : Nat.Prime 736357 := by
  refine certLucas 21 736357 5 [(2, 2), (3, 1), (61363, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_61363

private theorem P_13 : Nat.Prime 13 := trialPrime_sound (by decide +kernel)

private theorem P_353 : Nat.Prime 353 := trialPrime_sound (by decide +kernel)

private theorem P_6163 : Nat.Prime 6163 := trialPrime_sound (by decide +kernel)

private theorem P_5 : Nat.Prime 5 := trialPrime_sound (by decide +kernel)

private theorem P_3881 : Nat.Prime 3881 := trialPrime_sound (by decide +kernel)

private theorem P_349291 : Nat.Prime 349291 := by
  refine certLucas 20 349291 3 [(2, 1), (3, 2), (5, 1), (3881, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_3881

private theorem P_17 : Nat.Prime 17 := trialPrime_sound (by decide +kernel)

private theorem P_7 : Nat.Prime 7 := trialPrime_sound (by decide +kernel)

private theorem P_19 : Nat.Prime 19 := trialPrime_sound (by decide +kernel)

private theorem P_239 : Nat.Prime 239 := trialPrime_sound (by decide +kernel)

private theorem P_36713 : Nat.Prime 36713 := trialPrime_sound (by decide +kernel)

private theorem P_220279 : Nat.Prime 220279 := by
  refine certLucas 19 220279 3 [(2, 1), (3, 1), (36713, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_36713

private theorem P_947640259 : Nat.Prime 947640259 := by
  refine certLucas 31 947640259 3 [(2, 1), (3, 2), (239, 1), (220279, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_239
  · exact P_220279

private theorem P_756216926683 : Nat.Prime 756216926683 := by
  refine certLucas 41 756216926683 5 [(2, 1), (3, 1), (7, 1), (19, 1), (947640259, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_7
  · exact P_19
  · exact P_947640259

private theorem P_79 : Nat.Prime 79 := trialPrime_sound (by decide +kernel)

private theorem P_89 : Nat.Prime 89 := trialPrime_sound (by decide +kernel)

private theorem P_307 : Nat.Prime 307 := trialPrime_sound (by decide +kernel)

private theorem P_11 : Nat.Prime 11 := trialPrime_sound (by decide +kernel)

private theorem P_29 : Nat.Prime 29 := trialPrime_sound (by decide +kernel)

private theorem P_5189 : Nat.Prime 5189 := trialPrime_sound (by decide +kernel)

private theorem P_129112699 : Nat.Prime 129112699 := by
  refine certLucas 28 129112699 2 [(2, 1), (3, 1), (11, 1), (13, 1), (29, 1), (5189, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_11
  · exact P_13
  · exact P_29
  · exact P_5189

private theorem P_43 : Nat.Prime 43 := trialPrime_sound (by decide +kernel)

private theorem P_1579 : Nat.Prime 1579 := trialPrime_sound (by decide +kernel)

private theorem P_1657 : Nat.Prime 1657 := trialPrime_sound (by decide +kernel)

private theorem P_9151 : Nat.Prime 9151 := trialPrime_sound (by decide +kernel)

private theorem P_193 : Nat.Prime 193 := trialPrime_sound (by decide +kernel)

private theorem P_5563 : Nat.Prime 5563 := trialPrime_sound (by decide +kernel)

private theorem P_77303449 : Nat.Prime 77303449 := by
  refine certLucas 28 77303449 7 [(2, 3), (3, 2), (193, 1), (5563, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_193
  · exact P_5563

private theorem P_147076229375583865657609 : Nat.Prime 147076229375583865657609 := by
  refine certLucas 78 147076229375583865657609 19 [(2, 3), (3, 1), (7, 1), (11, 1), (43, 1), (1579, 1), (1657, 1), (9151, 1), (77303449, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_7
  · exact P_11
  · exact P_43
  · exact P_1579
  · exact P_1657
  · exact P_9151
  · exact P_77303449

private theorem P_327911696021992969207720435808571417977 : Nat.Prime 327911696021992969207720435808571417977 := by
  refine certLucas 129 327911696021992969207720435808571417977 3 [(2, 3), (79, 1), (89, 1), (307, 1), (129112699, 1), (147076229375583865657609, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_79
  · exact P_89
  · exact P_307
  · exact P_129112699
  · exact P_147076229375583865657609

private theorem P_16862121499262991516660941695431965667167200288259789 : Nat.Prime 16862121499262991516660941695431965667167200288259789 := by
  refine certLucas 175 16862121499262991516660941695431965667167200288259789 2 [(2, 2), (17, 1), (756216926683, 1), (327911696021992969207720435808571417977, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_17
  · exact P_756216926683
  · exact P_327911696021992969207720435808571417977

set_option maxHeartbeats 4000000 in
private theorem P_35980201101257391549860360923563262525974949247991832187257385201689 : Nat.Prime 35980201101257391549860360923563262525974949247991832187257385201689 := by
  refine certLucas 226 35980201101257391549860360923563262525974949247991832187257385201689 23 [(2, 3), (3, 3), (13, 1), (353, 1), (6163, 1), (349291, 1), (16862121499262991516660941695431965667167200288259789, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_13
  · exact P_353
  · exact P_6163
  · exact P_349291
  · exact P_16862121499262991516660941695431965667167200288259789

private theorem P_317 : Nat.Prime 317 := trialPrime_sound (by decide +kernel)

private theorem P_953 : Nat.Prime 953 := trialPrime_sound (by decide +kernel)

private theorem P_53 : Nat.Prime 53 := trialPrime_sound (by decide +kernel)

private theorem P_73 : Nat.Prime 73 := trialPrime_sound (by decide +kernel)

private theorem P_241 : Nat.Prime 241 := trialPrime_sound (by decide +kernel)

private theorem P_55945741 : Nat.Prime 55945741 := by
  refine certLucas 27 55945741 6 [(2, 2), (3, 1), (5, 1), (53, 1), (73, 1), (241, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_53
  · exact P_73
  · exact P_241

private theorem P_97 : Nat.Prime 97 := trialPrime_sound (by decide +kernel)

private theorem P_22877 : Nat.Prime 22877 := trialPrime_sound (by decide +kernel)

private theorem P_97639037 : Nat.Prime 97639037 := by
  refine certLucas 28 97639037 2 [(2, 2), (11, 1), (97, 1), (22877, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_11
  · exact P_97
  · exact P_22877

private theorem P_269 : Nat.Prime 269 := trialPrime_sound (by decide +kernel)

private theorem P_63907 : Nat.Prime 63907 := trialPrime_sound (by decide +kernel)

private theorem P_229602768949 : Nat.Prime 229602768949 := by
  refine certLucas 39 229602768949 10 [(2, 2), (3, 2), (7, 1), (53, 1), (269, 1), (63907, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_7
  · exact P_53
  · exact P_269
  · exact P_63907

private theorem P_23741 : Nat.Prime 23741 := trialPrime_sound (by decide +kernel)

private theorem P_173 : Nat.Prime 173 := trialPrime_sound (by decide +kernel)

private theorem P_947 : Nat.Prime 947 := trialPrime_sound (by decide +kernel)

private theorem P_1638311 : Nat.Prime 1638311 := by
  refine certLucas 22 1638311 11 [(2, 1), (5, 1), (173, 1), (947, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_173
  · exact P_947

private theorem P_1558450527658669 : Nat.Prime 1558450527658669 := by
  refine certLucas 52 1558450527658669 2 [(2, 2), (3, 3), (7, 1), (53, 1), (23741, 1), (1638311, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_7
  · exact P_53
  · exact P_23741
  · exact P_1638311

private theorem P_349 : Nat.Prime 349 := trialPrime_sound (by decide +kernel)

private theorem P_31 : Nat.Prime 31 := trialPrime_sound (by decide +kernel)

private theorem P_1823 : Nat.Prime 1823 := trialPrime_sound (by decide +kernel)

private theorem P_113027 : Nat.Prime 113027 := by
  refine certLucas 18 113027 2 [(2, 1), (31, 1), (1823, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_31
  · exact P_1823

private theorem P_101 : Nat.Prime 101 := trialPrime_sound (by decide +kernel)

private theorem P_149 : Nat.Prime 149 := trialPrime_sound (by decide +kernel)

private theorem P_653 : Nat.Prime 653 := trialPrime_sound (by decide +kernel)

private theorem P_283 : Nat.Prime 283 := trialPrime_sound (by decide +kernel)

private theorem P_26777 : Nat.Prime 26777 := trialPrime_sound (by decide +kernel)

private theorem P_1820837 : Nat.Prime 1820837 := by
  refine certLucas 22 1820837 2 [(2, 2), (17, 1), (26777, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_17
  · exact P_26777

private theorem P_293 : Nat.Prime 293 := trialPrime_sound (by decide +kernel)

private theorem P_11173 : Nat.Prime 11173 := trialPrime_sound (by decide +kernel)

private theorem P_23 : Nat.Prime 23 := trialPrime_sound (by decide +kernel)

private theorem P_619 : Nat.Prime 619 := trialPrime_sound (by decide +kernel)

private theorem P_8707 : Nat.Prime 8707 := trialPrime_sound (by decide +kernel)

private theorem P_247923119 : Nat.Prime 247923119 := by
  refine certLucas 29 247923119 11 [(2, 1), (23, 1), (619, 1), (8707, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_23
  · exact P_619
  · exact P_8707

private theorem P_22160360068697 : Nat.Prime 22160360068697 := by
  refine certLucas 46 22160360068697 3 [(2, 3), (11173, 1), (247923119, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_11173
  · exact P_247923119

private theorem P_38957913000769327 : Nat.Prime 38957913000769327 := by
  refine certLucas 57 38957913000769327 3 [(2, 1), (3, 1), (293, 1), (22160360068697, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_293
  · exact P_22160360068697

private theorem P_1324942784219119216527803923 : Nat.Prime 1324942784219119216527803923 := by
  refine certLucas 92 1324942784219119216527803923 5 [(2, 1), (3, 1), (11, 1), (283, 1), (1820837, 1), (38957913000769327, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_11
  · exact P_283
  · exact P_1820837
  · exact P_38957913000769327

private theorem P_1546955496914011708926068859553573 : Nat.Prime 1546955496914011708926068859553573 := by
  refine certLucas 112 1546955496914011708926068859553573 2 [(2, 2), (3, 1), (149, 1), (653, 1), (1324942784219119216527803923, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_149
  · exact P_653
  · exact P_1324942784219119216527803923

private theorem P_3749820124519564382436790915557860953 : Nat.Prime 3749820124519564382436790915557860953 := by
  refine certLucas 123 3749820124519564382436790915557860953 10 [(2, 3), (3, 1), (101, 1), (1546955496914011708926068859553573, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_101
  · exact P_1546955496914011708926068859553573

private theorem P_44997841494234772589241490986694331437 : Nat.Prime 44997841494234772589241490986694331437 := by
  refine certLucas 127 44997841494234772589241490986694331437 13 [(2, 2), (3, 1), (3749820124519564382436790915557860953, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_3749820124519564382436790915557860953

private theorem P_162751072978203956526214336056099206378553569 : Nat.Prime 162751072978203956526214336056099206378553569 := by
  refine certLucas 148 162751072978203956526214336056099206378553569 3 [(2, 5), (113027, 1), (44997841494234772589241490986694331437, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_113027
  · exact P_44997841494234772589241490986694331437

private theorem P_108374637487602189019153916665068012733827793168549 : Nat.Prime 108374637487602189019153916665068012733827793168549 := by
  refine certLucas 168 108374637487602189019153916665068012733827793168549 2 [(2, 2), (3, 2), (53, 1), (349, 1), (162751072978203956526214336056099206378553569, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_53
  · exact P_349
  · exact P_162751072978203956526214336056099206378553569

private theorem P_557 : Nat.Prime 557 := trialPrime_sound (by decide +kernel)

private theorem P_3187 : Nat.Prime 3187 := trialPrime_sound (by decide +kernel)

private theorem P_414311 : Nat.Prime 414311 := by
  refine certLucas 20 414311 7 [(2, 1), (5, 1), (13, 1), (3187, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_13
  · exact P_3187

private theorem P_852652039 : Nat.Prime 852652039 := by
  refine certLucas 31 852652039 12 [(2, 1), (3, 1), (7, 3), (414311, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_7
  · exact P_414311

private theorem P_6899660299589 : Nat.Prime 6899660299589 := by
  refine certLucas 44 6899660299589 2 [(2, 2), (7, 1), (17, 2), (852652039, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_7
  · exact P_17
  · exact P_852652039

private theorem P_753249714226730309 : Nat.Prime 753249714226730309 := by
  refine certLucas 61 753249714226730309 2 [(2, 2), (7, 2), (557, 1), (6899660299589, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_7
  · exact P_557
  · exact P_6899660299589

private theorem P_67 : Nat.Prime 67 := trialPrime_sound (by decide +kernel)

private theorem P_15461 : Nat.Prime 15461 := trialPrime_sound (by decide +kernel)

private theorem P_74747 : Nat.Prime 74747 := trialPrime_sound (by decide +kernel)

private theorem P_7331 : Nat.Prime 7331 := trialPrime_sound (by decide +kernel)

private theorem P_509 : Nat.Prime 509 := trialPrime_sound (by decide +kernel)

private theorem P_139 : Nat.Prime 139 := trialPrime_sound (by decide +kernel)

private theorem P_223 : Nat.Prime 223 := trialPrime_sound (by decide +kernel)

private theorem P_379 : Nat.Prime 379 := trialPrime_sound (by decide +kernel)

private theorem P_15061 : Nat.Prime 15061 := trialPrime_sound (by decide +kernel)

private theorem P_57081191 : Nat.Prime 57081191 := by
  refine certLucas 27 57081191 13 [(2, 1), (5, 1), (379, 1), (15061, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_379
  · exact P_15061

private theorem P_114162383 : Nat.Prime 114162383 := by
  refine certLucas 28 114162383 5 [(2, 1), (57081191, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact P_2
  · exact P_57081191

private theorem P_7077382771703 : Nat.Prime 7077382771703 := by
  refine certLucas 44 7077382771703 5 [(2, 1), (139, 1), (223, 1), (114162383, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_139
  · exact P_223
  · exact P_114162383

private theorem P_14154765543407 : Nat.Prime 14154765543407 := by
  refine certLucas 45 14154765543407 5 [(2, 1), (7077382771703, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact P_2
  · exact P_7077382771703

private theorem P_43228653969564979 : Nat.Prime 43228653969564979 := by
  refine certLucas 57 43228653969564979 2 [(2, 1), (3, 1), (509, 1), (14154765543407, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_509
  · exact P_14154765543407

private theorem P_47536389337632129157351 : Nat.Prime 47536389337632129157351 := by
  refine certLucas 77 47536389337632129157351 3 [(2, 1), (3, 1), (5, 2), (7331, 1), (43228653969564979, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_7331
  · exact P_43228653969564979

private theorem P_3936305209623645367566417846428600876161 : Nat.Prime 3936305209623645367566417846428600876161 := by
  refine certLucas 133 3936305209623645367566417846428600876161 7 [(2, 7), (3, 1), (5, 1), (67, 1), (557, 1), (15461, 1), (74747, 1), (47536389337632129157351, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_67
  · exact P_557
  · exact P_15461
  · exact P_74747
  · exact P_47536389337632129157351

private theorem P_7057 : Nat.Prime 7057 := trialPrime_sound (by decide +kernel)

private theorem P_1947733 : Nat.Prime 1947733 := by
  refine certLucas 22 1947733 2 [(2, 2), (3, 1), (23, 1), (7057, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_23
  · exact P_7057

private theorem P_59 : Nat.Prime 59 := trialPrime_sound (by decide +kernel)

private theorem P_331 : Nat.Prime 331 := trialPrime_sound (by decide +kernel)

private theorem P_468697 : Nat.Prime 468697 := by
  refine certLucas 20 468697 7 [(2, 3), (3, 1), (59, 1), (331, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_59
  · exact P_331

private theorem P_7499153 : Nat.Prime 7499153 := by
  refine certLucas 24 7499153 3 [(2, 4), (468697, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact P_2
  · exact P_468697

private theorem P_181 : Nat.Prime 181 := trialPrime_sound (by decide +kernel)

private theorem P_21107 : Nat.Prime 21107 := trialPrime_sound (by decide +kernel)

private theorem P_548783 : Nat.Prime 548783 := by
  refine certLucas 21 548783 5 [(2, 1), (13, 1), (21107, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_13
  · exact P_21107

private theorem P_24616210249 : Nat.Prime 24616210249 := by
  refine certLucas 36 24616210249 13 [(2, 3), (3, 2), (7, 1), (89, 1), (548783, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_7
  · exact P_89
  · exact P_548783

private theorem P_98464840997 : Nat.Prime 98464840997 := by
  refine certLucas 38 98464840997 2 [(2, 2), (24616210249, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact P_2
  · exact P_24616210249

private theorem P_20759 : Nat.Prime 20759 := trialPrime_sound (by decide +kernel)

private theorem P_13763 : Nat.Prime 13763 := trialPrime_sound (by decide +kernel)

private theorem P_1844243 : Nat.Prime 1844243 := by
  refine certLucas 22 1844243 2 [(2, 1), (67, 1), (13763, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_67
  · exact P_13763

private theorem P_382846404371 : Nat.Prime 382846404371 := by
  refine certLucas 40 382846404371 6 [(2, 1), (5, 1), (20759, 1), (1844243, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_20759
  · exact P_1844243

private theorem P_983 : Nat.Prime 983 := trialPrime_sound (by decide +kernel)

private theorem P_129757 : Nat.Prime 129757 := by
  refine certLucas 18 129757 2 [(2, 2), (3, 1), (11, 1), (983, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_11
  · exact P_983

private theorem P_21937631 : Nat.Prime 21937631 := by
  refine certLucas 26 21937631 14 [(2, 1), (5, 1), (11, 1), (13, 1), (23, 2), (29, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_11
  · exact P_13
  · exact P_23
  · exact P_29

private theorem P_74010590827343 : Nat.Prime 74010590827343 := by
  refine certLucas 48 74010590827343 5 [(2, 1), (13, 1), (129757, 1), (21937631, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_13
  · exact P_129757
  · exact P_21937631

private theorem P_34338958219704151606579382056349127958229 : Nat.Prime 34338958219704151606579382056349127958229 := by
  refine certLucas 136 34338958219704151606579382056349127958229 2 [(2, 2), (17, 1), (181, 1), (98464840997, 1), (382846404371, 1), (74010590827343, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_17
  · exact P_181
  · exact P_98464840997
  · exact P_382846404371
  · exact P_74010590827343

private theorem P_266833519417099397935522931484572343387716016158236456373 : Nat.Prime 266833519417099397935522931484572343387716016158236456373 := by
  refine certLucas 189 266833519417099397935522931484572343387716016158236456373 3 [(2, 2), (7, 1), (19, 1), (1947733, 1), (7499153, 1), (34338958219704151606579382056349127958229, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_7
  · exact P_19
  · exact P_1947733
  · exact P_7499153
  · exact P_34338958219704151606579382056349127958229

private theorem P_38424026796062313302715302133778417447831106326786049717713 : Nat.Prime 38424026796062313302715302133778417447831106326786049717713 := by
  refine certLucas 196 38424026796062313302715302133778417447831106326786049717713 5 [(2, 4), (3, 2), (266833519417099397935522931484572343387716016158236456373, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_266833519417099397935522931484572343387716016158236456373

private theorem P_389 : Nat.Prime 389 := trialPrime_sound (by decide +kernel)

private theorem P_7951 : Nat.Prime 7951 := trialPrime_sound (by decide +kernel)

private theorem P_3084989 : Nat.Prime 3084989 := by
  refine certLucas 23 3084989 2 [(2, 2), (97, 1), (7951, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_97
  · exact P_7951

private theorem P_77543 : Nat.Prime 77543 := trialPrime_sound (by decide +kernel)

private theorem P_361040209 : Nat.Prime 361040209 := by
  refine certLucas 30 361040209 7 [(2, 4), (3, 1), (97, 1), (77543, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_97
  · exact P_77543

private theorem P_2297 : Nat.Prime 2297 := trialPrime_sound (by decide +kernel)

private theorem P_5849 : Nat.Prime 5849 := trialPrime_sound (by decide +kernel)

private theorem P_71 : Nat.Prime 71 := trialPrime_sound (by decide +kernel)

private theorem P_281 : Nat.Prime 281 := trialPrime_sound (by decide +kernel)

private theorem P_541 : Nat.Prime 541 := trialPrime_sound (by decide +kernel)

private theorem P_4560631 : Nat.Prime 4560631 := by
  refine certLucas 24 4560631 12 [(2, 1), (3, 1), (5, 1), (281, 1), (541, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_281
  · exact P_541

private theorem P_1310114224847 : Nat.Prime 1310114224847 := by
  refine certLucas 42 1310114224847 5 [(2, 1), (7, 1), (17, 2), (71, 1), (4560631, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_7
  · exact P_17
  · exact P_71
  · exact P_4560631

private theorem P_491 : Nat.Prime 491 := trialPrime_sound (by decide +kernel)

private theorem P_103 : Nat.Prime 103 := trialPrime_sound (by decide +kernel)

private theorem P_2503931 : Nat.Prime 2503931 := by
  refine certLucas 23 2503931 2 [(2, 1), (5, 1), (11, 1), (13, 1), (17, 1), (103, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_11
  · exact P_13
  · exact P_17
  · exact P_103

private theorem P_9087947454433 : Nat.Prime 9087947454433 := by
  refine certLucas 45 9087947454433 10 [(2, 5), (3, 1), (7, 1), (11, 1), (491, 1), (2503931, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_7
  · exact P_11
  · exact P_491
  · exact P_2503931

private theorem P_28239740933183761240827618406950395621 : Nat.Prime 28239740933183761240827618406950395621 := by
  refine certLucas 126 28239740933183761240827618406950395621 3 [(2, 2), (5, 1), (7, 1), (13, 1), (97, 1), (2297, 1), (5849, 1), (1310114224847, 1), (9087947454433, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_7
  · exact P_13
  · exact P_97
  · exact P_2297
  · exact P_5849
  · exact P_1310114224847
  · exact P_9087947454433

private theorem P_1427 : Nat.Prime 1427 := trialPrime_sound (by decide +kernel)

private theorem P_18919 : Nat.Prime 18919 := trialPrime_sound (by decide +kernel)

private theorem P_19319 : Nat.Prime 19319 := trialPrime_sound (by decide +kernel)

private theorem P_1361 : Nat.Prime 1361 := trialPrime_sound (by decide +kernel)

private theorem P_979921 : Nat.Prime 979921 := by
  refine certLucas 21 979921 13 [(2, 4), (3, 2), (5, 1), (1361, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_1361

private theorem P_364530613 : Nat.Prime 364530613 := by
  refine certLucas 30 364530613 5 [(2, 2), (3, 1), (31, 1), (979921, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_31
  · exact P_979921

private theorem P_367 : Nat.Prime 367 := trialPrime_sound (by decide +kernel)

private theorem P_19937 : Nat.Prime 19937 := trialPrime_sound (by decide +kernel)

private theorem P_175605097 : Nat.Prime 175605097 := by
  refine certLucas 29 175605097 5 [(2, 3), (3, 1), (367, 1), (19937, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_367
  · exact P_19937

private theorem P_2203 : Nat.Prime 2203 := trialPrime_sound (by decide +kernel)

private theorem P_12763 : Nat.Prime 12763 := trialPrime_sound (by decide +kernel)

private theorem P_151 : Nat.Prime 151 := trialPrime_sound (by decide +kernel)

private theorem P_1277 : Nat.Prime 1277 := trialPrime_sound (by decide +kernel)

private theorem P_263016029 : Nat.Prime 263016029 := by
  refine certLucas 29 263016029 2 [(2, 2), (11, 1), (31, 1), (151, 1), (1277, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_11
  · exact P_31
  · exact P_151
  · exact P_1277

private theorem P_15352419614666209357 : Nat.Prime 15352419614666209357 := by
  refine certLucas 65 15352419614666209357 2 [(2, 2), (3, 1), (173, 1), (2203, 1), (12763, 1), (263016029, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_173
  · exact P_2203
  · exact P_12763
  · exact P_263016029

private theorem P_4831 : Nat.Prime 4831 := trialPrime_sound (by decide +kernel)

private theorem P_229 : Nat.Prime 229 := trialPrime_sound (by decide +kernel)

private theorem P_2767 : Nat.Prime 2767 := trialPrime_sound (by decide +kernel)

private theorem P_8663 : Nat.Prime 8663 := trialPrime_sound (by decide +kernel)

private theorem P_94651 : Nat.Prime 94651 := trialPrime_sound (by decide +kernel)

private theorem P_946511 : Nat.Prime 946511 := by
  refine certLucas 21 946511 13 [(2, 1), (5, 1), (94651, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_94651

private theorem P_47 : Nat.Prime 47 := trialPrime_sound (by decide +kernel)

private theorem P_6323 : Nat.Prime 6323 := trialPrime_sound (by decide +kernel)

private theorem P_1783087 : Nat.Prime 1783087 := by
  refine certLucas 22 1783087 3 [(2, 1), (3, 1), (47, 1), (6323, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_47
  · exact P_6323

private theorem P_37057075850462875060853 : Nat.Prime 37057075850462875060853 := by
  refine certLucas 76 37057075850462875060853 2 [(2, 2), (229, 1), (2767, 1), (8663, 1), (946511, 1), (1783087, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_229
  · exact P_2767
  · exact P_8663
  · exact P_946511
  · exact P_1783087

private theorem P_358045466867172298837961687 : Nat.Prime 358045466867172298837961687 := by
  refine certLucas 90 358045466867172298837961687 5 [(2, 1), (4831, 1), (37057075850462875060853, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_4831
  · exact P_37057075850462875060853

private theorem P_9017621279747605082708881211155389300374441898714230859067 : Nat.Prime 9017621279747605082708881211155389300374441898714230859067 := by
  refine certLucas 194 9017621279747605082708881211155389300374441898714230859067 3 [(2, 1), (3, 3), (173, 1), (175605097, 1), (15352419614666209357, 1), (358045466867172298837961687, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_173
  · exact P_175605097
  · exact P_15352419614666209357
  · exact P_358045466867172298837961687

set_option maxHeartbeats 4000000 in
private theorem P_116413290472394402926216875991548249057292238942295926977194737909310659185853512301 : Nat.Prime 116413290472394402926216875991548249057292238942295926977194737909310659185853512301 := by
  refine certLucas 277 116413290472394402926216875991548249057292238942295926977194737909310659185853512301 2 [(2, 2), (5, 2), (7, 1), (97, 1), (1427, 1), (18919, 1), (19319, 1), (364530613, 1), (9017621279747605082708881211155389300374441898714230859067, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_7
  · exact P_97
  · exact P_1427
  · exact P_18919
  · exact P_19319
  · exact P_364530613
  · exact P_9017621279747605082708881211155389300374441898714230859067

private theorem P_26737 : Nat.Prime 26737 := trialPrime_sound (by decide +kernel)

private theorem P_821 : Nat.Prime 821 := trialPrime_sound (by decide +kernel)

private theorem P_921197 : Nat.Prime 921197 := by
  refine certLucas 21 921197 2 [(2, 2), (17, 1), (19, 1), (23, 1), (31, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_17
  · exact P_19
  · exact P_23
  · exact P_31

private theorem P_21176476637 : Nat.Prime 21176476637 := by
  refine certLucas 36 21176476637 2 [(2, 2), (7, 1), (821, 1), (921197, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_7
  · exact P_821
  · exact P_921197

private theorem P_461 : Nat.Prime 461 := trialPrime_sound (by decide +kernel)

private theorem P_563 : Nat.Prime 563 := trialPrime_sound (by decide +kernel)

private theorem P_73783 : Nat.Prime 73783 := trialPrime_sound (by decide +kernel)

private theorem P_442699 : Nat.Prime 442699 := by
  refine certLucas 20 442699 2 [(2, 1), (3, 1), (73783, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_73783

private theorem P_2757586237369 : Nat.Prime 2757586237369 := by
  refine certLucas 43 2757586237369 13 [(2, 3), (3, 1), (461, 1), (563, 1), (442699, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_461
  · exact P_563
  · exact P_442699

private theorem P_2053 : Nat.Prime 2053 := trialPrime_sound (by decide +kernel)

private theorem P_263 : Nat.Prime 263 := trialPrime_sound (by decide +kernel)

private theorem P_4217 : Nat.Prime 4217 := trialPrime_sound (by decide +kernel)

private theorem P_151813 : Nat.Prime 151813 := by
  refine certLucas 19 151813 2 [(2, 2), (3, 2), (4217, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_4217

private theorem P_65959104989 : Nat.Prime 65959104989 := by
  refine certLucas 37 65959104989 2 [(2, 2), (7, 1), (59, 1), (263, 1), (151813, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_7
  · exact P_59
  · exact P_263
  · exact P_151813

private theorem P_9208154892884357 : Nat.Prime 9208154892884357 := by
  refine certLucas 55 9208154892884357 2 [(2, 2), (17, 1), (2053, 1), (65959104989, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_17
  · exact P_2053
  · exact P_65959104989

private theorem P_2129 : Nat.Prime 2129 := trialPrime_sound (by decide +kernel)

private theorem P_2878409 : Nat.Prime 2878409 := by
  refine certLucas 23 2878409 3 [(2, 3), (13, 2), (2129, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_13
  · exact P_2129

private theorem P_10457 : Nat.Prime 10457 := trialPrime_sound (by decide +kernel)

private theorem P_666073 : Nat.Prime 666073 := by
  refine certLucas 21 666073 5 [(2, 3), (3, 2), (11, 1), (29, 2)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_11
  · exact P_29

private theorem P_3996439 : Nat.Prime 3996439 := by
  refine certLucas 23 3996439 3 [(2, 1), (3, 1), (666073, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_666073

private theorem P_45217605158087 : Nat.Prime 45217605158087 := by
  refine certLucas 47 45217605158087 5 [(2, 1), (541, 1), (10457, 1), (3996439, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_541
  · exact P_10457
  · exact P_3996439

private theorem P_14650504071220189 : Nat.Prime 14650504071220189 := by
  refine certLucas 55 14650504071220189 10 [(2, 2), (3, 4), (45217605158087, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_45217605158087

private theorem P_69853603411577861153 : Nat.Prime 69853603411577861153 := by
  refine certLucas 67 69853603411577861153 3 [(2, 5), (149, 1), (14650504071220189, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_149
  · exact P_14650504071220189

private theorem P_57907365333787128886141126177 : Nat.Prime 57907365333787128886141126177 := by
  refine certLucas 97 57907365333787128886141126177 5 [(2, 5), (3, 2), (2878409, 1), (69853603411577861153, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_2878409
  · exact P_69853603411577861153

private theorem P_4441 : Nat.Prime 4441 := trialPrime_sound (by decide +kernel)

private theorem P_293107 : Nat.Prime 293107 := by
  refine certLucas 20 293107 11 [(2, 1), (3, 1), (11, 1), (4441, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_11
  · exact P_4441

private theorem P_1172429 : Nat.Prime 1172429 := by
  refine certLucas 22 1172429 2 [(2, 2), (293107, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact P_2
  · exact P_293107

private theorem P_2383 : Nat.Prime 2383 := trialPrime_sound (by decide +kernel)

private theorem P_16649 : Nat.Prime 16649 := trialPrime_sound (by decide +kernel)

private theorem P_1723 : Nat.Prime 1723 := trialPrime_sound (by decide +kernel)

private theorem P_3023 : Nat.Prime 3023 := trialPrime_sound (by decide +kernel)

private theorem P_32749 : Nat.Prime 32749 := trialPrime_sound (by decide +kernel)

private theorem P_1364619128969 : Nat.Prime 1364619128969 := by
  refine certLucas 42 1364619128969 3 [(2, 3), (1723, 1), (3023, 1), (32749, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_1723
  · exact P_3023
  · exact P_32749

private theorem P_2271954387820488101 : Nat.Prime 2271954387820488101 := by
  refine certLucas 62 2271954387820488101 2 [(2, 2), (5, 2), (16649, 1), (1364619128969, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_16649
  · exact P_1364619128969

private theorem P_10828134612352446289367 : Nat.Prime 10828134612352446289367 := by
  refine certLucas 75 10828134612352446289367 5 [(2, 1), (2383, 1), (2271954387820488101, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_2383
  · exact P_2271954387820488101

private theorem P_319312180414074540857597288368326881 : Nat.Prime 319312180414074540857597288368326881 := by
  refine certLucas 119 319312180414074540857597288368326881 3 [(2, 5), (5, 1), (11, 1), (31, 1), (461, 1), (1172429, 1), (10828134612352446289367, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_11
  · exact P_31
  · exact P_461
  · exact P_1172429
  · exact P_10828134612352446289367

private theorem P_1549 : Nat.Prime 1549 := trialPrime_sound (by decide +kernel)

private theorem P_37 : Nat.Prime 37 := trialPrime_sound (by decide +kernel)

private theorem P_10781 : Nat.Prime 10781 := trialPrime_sound (by decide +kernel)

private theorem P_449 : Nat.Prime 449 := trialPrime_sound (by decide +kernel)

private theorem P_856693 : Nat.Prime 856693 := by
  refine certLucas 21 856693 6 [(2, 2), (3, 2), (53, 1), (449, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_53
  · exact P_449

private theorem P_1171 : Nat.Prime 1171 := trialPrime_sound (by decide +kernel)

private theorem P_251 : Nat.Prime 251 := trialPrime_sound (by decide +kernel)

private theorem P_5591 : Nat.Prime 5591 := trialPrime_sound (by decide +kernel)

private theorem P_16840093 : Nat.Prime 16840093 := by
  refine certLucas 26 16840093 2 [(2, 2), (3, 1), (251, 1), (5591, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_251
  · exact P_5591

private theorem P_591592467091 : Nat.Prime 591592467091 := by
  refine certLucas 41 591592467091 3 [(2, 1), (3, 1), (5, 1), (1171, 1), (16840093, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_1171
  · exact P_16840093

private theorem P_67927855056267107113131697 : Nat.Prime 67927855056267107113131697 := by
  refine certLucas 87 67927855056267107113131697 10 [(2, 4), (3, 1), (7, 1), (37, 1), (10781, 1), (856693, 1), (591592467091, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_7
  · exact P_37
  · exact P_10781
  · exact P_856693
  · exact P_591592467091

private theorem P_1222701391012807928036370547 : Nat.Prime 1222701391012807928036370547 := by
  refine certLucas 91 1222701391012807928036370547 2 [(2, 1), (3, 2), (67927855056267107113131697, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_67927855056267107113131697

private theorem P_3265459874889974301958128640187194421 : Nat.Prime 3265459874889974301958128640187194421 := by
  refine certLucas 123 3265459874889974301958128640187194421 2 [(2, 2), (5, 1), (11, 1), (17, 1), (461, 1), (1549, 1), (1222701391012807928036370547, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_11
  · exact P_17
  · exact P_461
  · exact P_1549
  · exact P_1222701391012807928036370547

private theorem P_257 : Nat.Prime 257 := trialPrime_sound (by decide +kernel)

private theorem P_227189 : Nat.Prime 227189 := by
  refine certLucas 19 227189 2 [(2, 2), (13, 1), (17, 1), (257, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_13
  · exact P_17
  · exact P_257

private theorem P_454379 : Nat.Prime 454379 := by
  refine certLucas 20 454379 2 [(2, 1), (227189, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact P_2
  · exact P_227189

private theorem P_908759 : Nat.Prime 908759 := by
  refine certLucas 21 908759 11 [(2, 1), (454379, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact P_2
  · exact P_454379

private theorem P_431 : Nat.Prime 431 := trialPrime_sound (by decide +kernel)

private theorem P_12157 : Nat.Prime 12157 := trialPrime_sound (by decide +kernel)

private theorem P_2844739 : Nat.Prime 2844739 := by
  refine certLucas 23 2844739 3 [(2, 1), (3, 2), (13, 1), (12157, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_13
  · exact P_12157

private theorem P_83373610613 : Nat.Prime 83373610613 := by
  refine certLucas 38 83373610613 2 [(2, 2), (17, 1), (431, 1), (2844739, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_17
  · exact P_431
  · exact P_2844739

private theorem P_439 : Nat.Prime 439 := trialPrime_sound (by decide +kernel)

private theorem P_13103 : Nat.Prime 13103 := trialPrime_sound (by decide +kernel)

private theorem P_7039 : Nat.Prime 7039 := trialPrime_sound (by decide +kernel)

private theorem P_492731 : Nat.Prime 492731 := by
  refine certLucas 20 492731 2 [(2, 1), (5, 1), (7, 1), (7039, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_7
  · exact P_7039

private theorem P_11953 : Nat.Prime 11953 := trialPrime_sound (by decide +kernel)

private theorem P_853 : Nat.Prime 853 := trialPrime_sound (by decide +kernel)

private theorem P_1567 : Nat.Prime 1567 := trialPrime_sound (by decide +kernel)

private theorem P_3673116949 : Nat.Prime 3673116949 := by
  refine certLucas 33 3673116949 2 [(2, 2), (3, 1), (229, 1), (853, 1), (1567, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_229
  · exact P_853
  · exact P_1567

private theorem P_702476270262353 : Nat.Prime 702476270262353 := by
  refine certLucas 51 702476270262353 3 [(2, 4), (11953, 1), (3673116949, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_11953
  · exact P_3673116949

private theorem P_3982050852467287527842594663 : Nat.Prime 3982050852467287527842594663 := by
  refine certLucas 93 3982050852467287527842594663 5 [(2, 1), (439, 1), (13103, 1), (492731, 1), (702476270262353, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_439
  · exact P_13103
  · exact P_492731
  · exact P_702476270262353

private theorem P_2503557480021275090919649516098944327787405990259 : Nat.Prime 2503557480021275090919649516098944327787405990259 := by
  refine certLucas 162 2503557480021275090919649516098944327787405990259 2 [(2, 1), (3, 2), (461, 1), (908759, 1), (83373610613, 1), (3982050852467287527842594663, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_461
  · exact P_908759
  · exact P_83373610613
  · exact P_3982050852467287527842594663

private theorem P_199 : Nat.Prime 199 := trialPrime_sound (by decide +kernel)

private theorem P_6709 : Nat.Prime 6709 := trialPrime_sound (by decide +kernel)

private theorem P_31219 : Nat.Prime 31219 := trialPrime_sound (by decide +kernel)

private theorem P_144481 : Nat.Prime 144481 := by
  refine certLucas 19 144481 11 [(2, 5), (3, 1), (5, 1), (7, 1), (43, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_7
  · exact P_43

private theorem P_761 : Nat.Prime 761 := trialPrime_sound (by decide +kernel)

private theorem P_2159719 : Nat.Prime 2159719 := by
  refine certLucas 23 2159719 3 [(2, 1), (3, 1), (11, 1), (43, 1), (761, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_11
  · exact P_43
  · exact P_761

private theorem P_211 : Nat.Prime 211 := trialPrime_sound (by decide +kernel)

private theorem P_433494437 : Nat.Prime 433494437 := by
  refine certLucas 30 433494437 2 [(2, 2), (29, 1), (89, 1), (199, 1), (211, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_29
  · exact P_89
  · exact P_199
  · exact P_211

private theorem P_911 : Nat.Prime 911 := trialPrime_sound (by decide +kernel)

private theorem P_481009 : Nat.Prime 481009 := by
  refine certLucas 20 481009 29 [(2, 4), (3, 1), (11, 1), (911, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_11
  · exact P_911

private theorem P_400892271029643691 : Nat.Prime 400892271029643691 := by
  refine certLucas 60 400892271029643691 7 [(2, 1), (3, 2), (5, 1), (11, 1), (19, 2), (43, 1), (193, 1), (281, 1), (481009, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_11
  · exact P_19
  · exact P_43
  · exact P_193
  · exact P_281
  · exact P_481009

private theorem P_5297 : Nat.Prime 5297 := trialPrime_sound (by decide +kernel)

private theorem P_421 : Nat.Prime 421 := trialPrime_sound (by decide +kernel)

private theorem P_891679 : Nat.Prime 891679 := by
  refine certLucas 21 891679 15 [(2, 1), (3, 1), (353, 1), (421, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_353
  · exact P_421

private theorem P_2550540778021 : Nat.Prime 2550540778021 := by
  refine certLucas 43 2550540778021 6 [(2, 2), (3, 3), (5, 1), (5297, 1), (891679, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_5297
  · exact P_891679

private theorem P_40163 : Nat.Prime 40163 := trialPrime_sound (by decide +kernel)

private theorem P_3614671 : Nat.Prime 3614671 := by
  refine certLucas 23 3614671 3 [(2, 1), (3, 2), (5, 1), (40163, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_40163

private theorem P_2174494897 : Nat.Prime 2174494897 := by
  refine certLucas 33 2174494897 10 [(2, 4), (3, 4), (7, 1), (281, 1), (853, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_7
  · exact P_281
  · exact P_853

private theorem P_125761338301342193 : Nat.Prime 125761338301342193 := by
  refine certLucas 58 125761338301342193 3 [(2, 4), (3614671, 1), (2174494897, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_3614671
  · exact P_2174494897

private theorem P_2515226766026843861 : Nat.Prime 2515226766026843861 := by
  refine certLucas 63 2515226766026843861 2 [(2, 2), (5, 1), (125761338301342193, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_125761338301342193

private theorem P_233 : Nat.Prime 233 := trialPrime_sound (by decide +kernel)

private theorem P_3061 : Nat.Prime 3061 := trialPrime_sound (by decide +kernel)

private theorem P_196846789 : Nat.Prime 196846789 := by
  refine certLucas 29 196846789 2 [(2, 2), (3, 1), (23, 1), (233, 1), (3061, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_23
  · exact P_233
  · exact P_3061

private theorem P_191 : Nat.Prime 191 := trialPrime_sound (by decide +kernel)

private theorem P_14723 : Nat.Prime 14723 := trialPrime_sound (by decide +kernel)

private theorem P_206123 : Nat.Prime 206123 := by
  refine certLucas 19 206123 2 [(2, 1), (7, 1), (14723, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_7
  · exact P_14723

private theorem P_14330495453 : Nat.Prime 14330495453 := by
  refine certLucas 35 14330495453 2 [(2, 2), (7, 1), (13, 1), (191, 1), (206123, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_7
  · exact P_13
  · exact P_191
  · exact P_206123

private theorem P_135403776705703220017 : Nat.Prime 135403776705703220017 := by
  refine certLucas 68 135403776705703220017 11 [(2, 4), (3, 1), (196846789, 1), (14330495453, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_196846789
  · exact P_14330495453

private theorem P_136140803975431579096921434427867417119576043373923793863351 : Nat.Prime 136140803975431579096921434427867417119576043373923793863351 := by
  refine certLucas 198 136140803975431579096921434427867417119576043373923793863351 12 [(2, 1), (3, 1), (5, 2), (11, 1), (43, 1), (47, 2), (2550540778021, 1), (2515226766026843861, 1), (135403776705703220017, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_11
  · exact P_43
  · exact P_47
  · exact P_2550540778021
  · exact P_2515226766026843861
  · exact P_135403776705703220017

private theorem P_1951 : Nat.Prime 1951 := trialPrime_sound (by decide +kernel)

private theorem P_30307 : Nat.Prime 30307 := trialPrime_sound (by decide +kernel)

private theorem P_121229 : Nat.Prime 121229 := by
  refine certLucas 18 121229 2 [(2, 2), (30307, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact P_2
  · exact P_30307

private theorem P_71549 : Nat.Prime 71549 := trialPrime_sound (by decide +kernel)

private theorem P_86146570079 : Nat.Prime 86146570079 := by
  refine certLucas 38 86146570079 11 [(2, 1), (29, 1), (20759, 1), (71549, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_29
  · exact P_20759
  · exact P_71549

private theorem P_61 : Nat.Prime 61 := trialPrime_sound (by decide +kernel)

private theorem P_3403313 : Nat.Prime 3403313 := by
  refine certLucas 23 3403313 5 [(2, 4), (11, 1), (61, 1), (317, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_11
  · exact P_61
  · exact P_317

private theorem P_47646383 : Nat.Prime 47646383 := by
  refine certLucas 27 47646383 5 [(2, 1), (7, 1), (3403313, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_7
  · exact P_3403313

private theorem P_1715269789 : Nat.Prime 1715269789 := by
  refine certLucas 32 1715269789 2 [(2, 2), (3, 2), (47646383, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_47646383

private theorem P_41 : Nat.Prime 41 := trialPrime_sound (by decide +kernel)

private theorem P_3529199 : Nat.Prime 3529199 := by
  refine certLucas 23 3529199 7 [(2, 1), (41, 1), (193, 1), (223, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_41
  · exact P_193
  · exact P_223

private theorem P_1901 : Nat.Prime 1901 := trialPrime_sound (by decide +kernel)

private theorem P_5519 : Nat.Prime 5519 := trialPrime_sound (by decide +kernel)

private theorem P_1061 : Nat.Prime 1061 := trialPrime_sound (by decide +kernel)

private theorem P_763921 : Nat.Prime 763921 := by
  refine certLucas 21 763921 26 [(2, 4), (3, 2), (5, 1), (1061, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_1061

private theorem P_82503469 : Nat.Prime 82503469 := by
  refine certLucas 28 82503469 6 [(2, 2), (3, 3), (763921, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_763921

private theorem P_566377827331869666143 : Nat.Prime 566377827331869666143 := by
  refine certLucas 70 566377827331869666143 5 [(2, 1), (19, 1), (67, 1), (257, 1), (1901, 1), (5519, 1), (82503469, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_19
  · exact P_67
  · exact P_257
  · exact P_1901
  · exact P_5519
  · exact P_82503469

private theorem P_19988600618418070938822094571 : Nat.Prime 19988600618418070938822094571 := by
  refine certLucas 96 19988600618418070938822094571 6 [(2, 1), (5, 1), (3529199, 1), (566377827331869666143, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_3529199
  · exact P_566377827331869666143

private theorem P_473130176637955739121918978495571 : Nat.Prime 473130176637955739121918978495571 := by
  refine certLucas 110 473130176637955739121918978495571 14 [(2, 1), (3, 2), (5, 1), (263, 1), (19988600618418070938822094571, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_263
  · exact P_19988600618418070938822094571

private theorem P_9738550779015828840419916138230323279254229 : Nat.Prime 9738550779015828840419916138230323279254229 := by
  refine certLucas 144 9738550779015828840419916138230323279254229 2 [(2, 2), (3, 1), (1715269789, 1), (473130176637955739121918978495571, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_1715269789
  · exact P_473130176637955739121918978495571

set_option maxHeartbeats 4000000 in
private theorem P_9153377126508306673756433839282102516595581472885747157405511 : Nat.Prime 9153377126508306673756433839282102516595581472885747157405511 := by
  refine certLucas 204 9153377126508306673756433839282102516595581472885747157405511 3 [(2, 1), (3, 2), (5, 1), (121229, 1), (86146570079, 1), (9738550779015828840419916138230323279254229, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_121229
  · exact P_86146570079
  · exact P_9738550779015828840419916138230323279254229

set_option maxHeartbeats 4000000 in
private theorem P_1210534124980723557604288375245058057819765649789140061566878829751 : Nat.Prime 1210534124980723557604288375245058057819765649789140061566878829751 := by
  refine certLucas 221 1210534124980723557604288375245058057819765649789140061566878829751 7 [(2, 1), (5, 3), (23, 2), (9153377126508306673756433839282102516595581472885747157405511, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_23
  · exact P_9153377126508306673756433839282102516595581472885747157405511

set_option maxHeartbeats 4000000 in
private theorem P_8228019283366277070501055486275876886810133303013218656073515564031086075210462502794801 : Nat.Prime 8228019283366277070501055486275876886810133303013218656073515564031086075210462502794801 := by
  refine certLucas 294 8228019283366277070501055486275876886810133303013218656073515564031086075210462502794801 7 [(2, 4), (3, 2), (5, 2), (11, 1), (13, 1), (29, 1), (43, 1), (199, 1), (211, 1), (307, 1), (421, 1), (1951, 1), (1210534124980723557604288375245058057819765649789140061566878829751, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_11
  · exact P_13
  · exact P_29
  · exact P_43
  · exact P_199
  · exact P_211
  · exact P_307
  · exact P_421
  · exact P_1951
  · exact P_1210534124980723557604288375245058057819765649789140061566878829751

private theorem P_109 : Nat.Prime 109 := trialPrime_sound (by decide +kernel)

private theorem P_157 : Nat.Prime 157 := trialPrime_sound (by decide +kernel)

private theorem P_616069 : Nat.Prime 616069 := by
  refine certLucas 21 616069 2 [(2, 2), (3, 2), (109, 1), (157, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_109
  · exact P_157

private theorem P_1746181 : Nat.Prime 1746181 := by
  refine certLucas 22 1746181 2 [(2, 2), (3, 2), (5, 1), (89, 1), (109, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_89
  · exact P_109

private theorem P_373 : Nat.Prime 373 := trialPrime_sound (by decide +kernel)

private theorem P_827728777 : Nat.Prime 827728777 := by
  refine certLucas 31 827728777 5 [(2, 3), (3, 2), (7, 2), (17, 1), (37, 1), (373, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_7
  · exact P_17
  · exact P_37
  · exact P_373

private theorem P_1873 : Nat.Prime 1873 := trialPrime_sound (by decide +kernel)

private theorem P_1877 : Nat.Prime 1877 := trialPrime_sound (by decide +kernel)

private theorem P_32529675488417 : Nat.Prime 32529675488417 := by
  refine certLucas 46 32529675488417 3 [(2, 5), (17, 1), (73, 1), (233, 1), (1873, 1), (1877, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_17
  · exact P_73
  · exact P_233
  · exact P_1873
  · exact P_1877

private theorem P_38351 : Nat.Prime 38351 := trialPrime_sound (by decide +kernel)

private theorem P_230107 : Nat.Prime 230107 := by
  refine certLucas 19 230107 5 [(2, 1), (3, 1), (38351, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_38351

private theorem P_20101 : Nat.Prime 20101 := trialPrime_sound (by decide +kernel)

private theorem P_9286663 : Nat.Prime 9286663 := by
  refine certLucas 25 9286663 5 [(2, 1), (3, 1), (7, 1), (11, 1), (20101, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_7
  · exact P_11
  · exact P_20101

private theorem P_928666301 : Nat.Prime 928666301 := by
  refine certLucas 31 928666301 3 [(2, 2), (5, 2), (9286663, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_9286663

private theorem P_24788343516808013 : Nat.Prime 24788343516808013 := by
  refine certLucas 56 24788343516808013 2 [(2, 2), (29, 1), (230107, 1), (928666301, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_29
  · exact P_230107
  · exact P_928666301

private theorem P_12583 : Nat.Prime 12583 := trialPrime_sound (by decide +kernel)

private theorem P_20208299 : Nat.Prime 20208299 := by
  refine certLucas 26 20208299 2 [(2, 1), (11, 1), (73, 1), (12583, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_11
  · exact P_73
  · exact P_12583

private theorem P_1212497941 : Nat.Prime 1212497941 := by
  refine certLucas 32 1212497941 2 [(2, 2), (3, 1), (5, 1), (20208299, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_20208299

private theorem P_3889 : Nat.Prime 3889 := trialPrime_sound (by decide +kernel)

private theorem P_4861 : Nat.Prime 4861 := trialPrime_sound (by decide +kernel)

private theorem P_40493286919 : Nat.Prime 40493286919 := by
  refine certLucas 37 40493286919 3 [(2, 1), (3, 2), (7, 1), (17, 1), (3889, 1), (4861, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_7
  · exact P_17
  · exact P_3889
  · exact P_4861

private theorem P_196392108054438935117 : Nat.Prime 196392108054438935117 := by
  refine certLucas 69 196392108054438935117 2 [(2, 2), (1212497941, 1), (40493286919, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_1212497941
  · exact P_40493286919

private theorem P_3697 : Nat.Prime 3697 := trialPrime_sound (by decide +kernel)

private theorem P_1685833 : Nat.Prime 1685833 := by
  refine certLucas 22 1685833 5 [(2, 3), (3, 1), (19, 1), (3697, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_19
  · exact P_3697

private theorem P_60689989 : Nat.Prime 60689989 := by
  refine certLucas 27 60689989 2 [(2, 2), (3, 2), (1685833, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_1685833

private theorem P_67422161 : Nat.Prime 67422161 := by
  refine certLucas 28 67422161 6 [(2, 4), (5, 1), (13, 1), (241, 1), (269, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_13
  · exact P_241
  · exact P_269

private theorem P_83 : Nat.Prime 83 := trialPrime_sound (by decide +kernel)

private theorem P_127 : Nat.Prime 127 := trialPrime_sound (by decide +kernel)

private theorem P_7706869 : Nat.Prime 7706869 := by
  refine certLucas 24 7706869 2 [(2, 2), (3, 1), (13, 1), (127, 1), (389, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_13
  · exact P_127
  · exact P_389

private theorem P_21258797000719 : Nat.Prime 21258797000719 := by
  refine certLucas 46 21258797000719 6 [(2, 1), (3, 1), (29, 1), (83, 1), (191, 1), (7706869, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_29
  · exact P_83
  · exact P_191
  · exact P_7706869

private theorem P_255105564008629 : Nat.Prime 255105564008629 := by
  refine certLucas 49 255105564008629 6 [(2, 2), (3, 1), (21258797000719, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_21258797000719

private theorem P_479241609989095708599374537599903429 : Nat.Prime 479241609989095708599374537599903429 := by
  refine certLucas 120 479241609989095708599374537599903429 2 [(2, 2), (3, 4), (13, 1), (109, 1), (60689989, 1), (67422161, 1), (255105564008629, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_13
  · exact P_109
  · exact P_60689989
  · exact P_67422161
  · exact P_255105564008629

private theorem P_419 : Nat.Prime 419 := trialPrime_sound (by decide +kernel)

private theorem P_113 : Nat.Prime 113 := trialPrime_sound (by decide +kernel)

private theorem P_463 : Nat.Prime 463 := trialPrime_sound (by decide +kernel)

private theorem P_1674209 : Nat.Prime 1674209 := by
  refine certLucas 22 1674209 3 [(2, 5), (113, 1), (463, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_113
  · exact P_463

private theorem P_3348419 : Nat.Prime 3348419 := by
  refine certLucas 23 3348419 2 [(2, 1), (1674209, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact P_2
  · exact P_1674209

private theorem P_6696839 : Nat.Prime 6696839 := by
  refine certLucas 24 6696839 7 [(2, 1), (3348419, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact P_2
  · exact P_3348419

private theorem P_14657 : Nat.Prime 14657 := trialPrime_sound (by decide +kernel)

private theorem P_263827 : Nat.Prime 263827 := by
  refine certLucas 20 263827 7 [(2, 1), (3, 2), (14657, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_14657

private theorem P_2046769867 : Nat.Prime 2046769867 := by
  refine certLucas 32 2046769867 2 [(2, 1), (3, 2), (431, 1), (263827, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_431
  · exact P_263827

private theorem P_8187079469 : Nat.Prime 8187079469 := by
  refine certLucas 34 8187079469 2 [(2, 2), (2046769867, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact P_2
  · exact P_2046769867

private theorem P_1117 : Nat.Prime 1117 := trialPrime_sound (by decide +kernel)

private theorem P_311 : Nat.Prime 311 := trialPrime_sound (by decide +kernel)

private theorem P_162343 : Nat.Prime 162343 := by
  refine certLucas 19 162343 3 [(2, 1), (3, 2), (29, 1), (311, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_29
  · exact P_311

private theorem P_99367 : Nat.Prime 99367 := trialPrime_sound (by decide +kernel)

private theorem P_3974681 : Nat.Prime 3974681 := by
  refine certLucas 23 3974681 3 [(2, 3), (5, 1), (99367, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_99367

private theorem P_8649086990162533 : Nat.Prime 8649086990162533 := by
  refine certLucas 54 8649086990162533 2 [(2, 2), (3, 1), (1117, 1), (162343, 1), (3974681, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_1117
  · exact P_162343
  · exact P_3974681

private theorem P_1589546141427272679433846364366380457 : Nat.Prime 1589546141427272679433846364366380457 := by
  refine certLucas 122 1589546141427272679433846364366380457 3 [(2, 3), (419, 1), (6696839, 1), (8187079469, 1), (8649086990162533, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_419
  · exact P_6696839
  · exact P_8187079469
  · exact P_8649086990162533

private theorem P_282487 : Nat.Prime 282487 := by
  refine certLucas 20 282487 3 [(2, 1), (3, 1), (23, 2), (89, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_23
  · exact P_89

private theorem P_3926569301 : Nat.Prime 3926569301 := by
  refine certLucas 33 3926569301 2 [(2, 2), (5, 2), (139, 1), (282487, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_139
  · exact P_282487

private theorem P_1162264513097 : Nat.Prime 1162264513097 := by
  refine certLucas 42 1162264513097 3 [(2, 3), (37, 1), (3926569301, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_37
  · exact P_3926569301

private theorem P_10151 : Nat.Prime 10151 := trialPrime_sound (by decide +kernel)

private theorem P_70009 : Nat.Prime 70009 := trialPrime_sound (by decide +kernel)

private theorem P_86811161 : Nat.Prime 86811161 := by
  refine certLucas 28 86811161 3 [(2, 3), (5, 1), (31, 1), (70009, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_31
  · exact P_70009

private theorem P_132183014296651 : Nat.Prime 132183014296651 := by
  refine certLucas 48 132183014296651 2 [(2, 1), (3, 1), (5, 2), (10151, 1), (86811161, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_10151
  · exact P_86811161

private theorem P_3391 : Nat.Prime 3391 := trialPrime_sound (by decide +kernel)

private theorem P_91957139 : Nat.Prime 91957139 := by
  refine certLucas 28 91957139 6 [(2, 1), (7, 1), (13, 1), (149, 1), (3391, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_7
  · exact P_13
  · exact P_149
  · exact P_3391

private theorem P_5209 : Nat.Prime 5209 := trialPrime_sound (by decide +kernel)

private theorem P_12626617 : Nat.Prime 12626617 := by
  refine certLucas 25 12626617 10 [(2, 3), (3, 1), (101, 1), (5209, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_101
  · exact P_5209

private theorem P_502362583963 : Nat.Prime 502362583963 := by
  refine certLucas 40 502362583963 2 [(2, 1), (3, 1), (19, 1), (349, 1), (12626617, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_19
  · exact P_349
  · exact P_12626617

private theorem P_1036449551280846517023653 : Nat.Prime 1036449551280846517023653 := by
  refine certLucas 81 1036449551280846517023653 2 [(2, 2), (71, 1), (79, 1), (91957139, 1), (502362583963, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_71
  · exact P_79
  · exact P_91957139
  · exact P_502362583963

private theorem P_1949451297172088990006815932944725165641955731022375894081 : Nat.Prime 1949451297172088990006815932944725165641955731022375894081 := by
  refine certLucas 192 1949451297172088990006815932944725165641955731022375894081 17 [(2, 6), (3, 3), (5, 1), (13, 1), (109, 1), (1162264513097, 1), (132183014296651, 1), (1036449551280846517023653, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_13
  · exact P_109
  · exact P_1162264513097
  · exact P_132183014296651
  · exact P_1036449551280846517023653

private theorem P_6673 : Nat.Prime 6673 := trialPrime_sound (by decide +kernel)

private theorem P_9941 : Nat.Prime 9941 := trialPrime_sound (by decide +kernel)

private theorem P_2011 : Nat.Prime 2011 := trialPrime_sound (by decide +kernel)

private theorem P_173907259 : Nat.Prime 173907259 := by
  refine certLucas 29 173907259 3 [(2, 1), (3, 1), (7, 1), (29, 1), (71, 1), (2011, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_7
  · exact P_29
  · exact P_71
  · exact P_2011

private theorem P_2357 : Nat.Prime 2357 := trialPrime_sound (by decide +kernel)

private theorem P_8501 : Nat.Prime 8501 := trialPrime_sound (by decide +kernel)

private theorem P_102013 : Nat.Prime 102013 := by
  refine certLucas 18 102013 5 [(2, 2), (3, 1), (8501, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_8501

private theorem P_46165371073 : Nat.Prime 46165371073 := by
  refine certLucas 37 46165371073 7 [(2, 6), (3, 1), (2357, 1), (102013, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_2357
  · exact P_102013

private theorem P_215833 : Nat.Prime 215833 := by
  refine certLucas 19 215833 5 [(2, 3), (3, 1), (17, 1), (23, 2)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_17
  · exact P_23

private theorem P_849570487921 : Nat.Prime 849570487921 := by
  refine certLucas 41 849570487921 41 [(2, 4), (3, 2), (5, 1), (7, 1), (11, 1), (71, 1), (215833, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_7
  · exact P_11
  · exact P_71
  · exact P_215833

private theorem P_1447 : Nat.Prime 1447 := trialPrime_sound (by decide +kernel)

private theorem P_94439 : Nat.Prime 94439 := trialPrime_sound (by decide +kernel)

private theorem P_17754533 : Nat.Prime 17754533 := by
  refine certLucas 26 17754533 2 [(2, 2), (47, 1), (94439, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_47
  · exact P_94439

private theorem P_51073328790989 : Nat.Prime 51073328790989 := by
  refine certLucas 47 51073328790989 2 [(2, 2), (7, 1), (71, 1), (1447, 1), (17754533, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_7
  · exact P_71
  · exact P_1447
  · exact P_17754533

private theorem P_103681 : Nat.Prime 103681 := by
  refine certLucas 18 103681 11 [(2, 8), (3, 4), (5, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5

private theorem P_688846502588399 : Nat.Prime 688846502588399 := by
  refine certLucas 51 688846502588399 7 [(2, 1), (7, 1), (11, 1), (23, 1), (29, 1), (71, 1), (911, 1), (103681, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_7
  · exact P_11
  · exact P_23
  · exact P_29
  · exact P_71
  · exact P_911
  · exact P_103681

private theorem P_11483 : Nat.Prime 11483 := trialPrime_sound (by decide +kernel)

private theorem P_711947 : Nat.Prime 711947 := by
  refine certLucas 21 711947 2 [(2, 1), (31, 1), (11483, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_31
  · exact P_11483

private theorem P_2371 : Nat.Prime 2371 := trialPrime_sound (by decide +kernel)

private theorem P_4483 : Nat.Prime 4483 := trialPrime_sound (by decide +kernel)

private theorem P_7673 : Nat.Prime 7673 := trialPrime_sound (by decide +kernel)

private theorem P_10772893 : Nat.Prime 10772893 := by
  refine certLucas 25 10772893 2 [(2, 2), (3, 3), (13, 1), (7673, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_13
  · exact P_7673

private theorem P_560190437 : Nat.Prime 560190437 := by
  refine certLucas 31 560190437 3 [(2, 2), (13, 1), (10772893, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_13
  · exact P_10772893

private theorem P_240649980513474606597517 : Nat.Prime 240649980513474606597517 := by
  refine certLucas 79 240649980513474606597517 2 [(2, 2), (3, 1), (7, 1), (29, 1), (47, 1), (353, 1), (2371, 1), (4483, 1), (560190437, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_7
  · exact P_29
  · exact P_47
  · exact P_353
  · exact P_2371
  · exact P_4483
  · exact P_560190437

private theorem P_1370640253413013645946259484793 : Nat.Prime 1370640253413013645946259484793 := by
  refine certLucas 102 1370640253413013645946259484793 3 [(2, 3), (711947, 1), (240649980513474606597517, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_711947
  · exact P_240649980513474606597517

private theorem P_10891 : Nat.Prime 10891 := trialPrime_sound (by decide +kernel)

private theorem P_53791 : Nat.Prime 53791 := trialPrime_sound (by decide +kernel)

private theorem P_50348377 : Nat.Prime 50348377 := by
  refine certLucas 27 50348377 10 [(2, 3), (3, 2), (13, 1), (53791, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_13
  · exact P_53791

private theorem P_1560119233014805423 : Nat.Prime 1560119233014805423 := by
  refine certLucas 62 1560119233014805423 3 [(2, 1), (3, 1), (23, 1), (53, 1), (389, 1), (10891, 1), (50348377, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_23
  · exact P_53
  · exact P_389
  · exact P_10891
  · exact P_50348377

private theorem P_6823961525206758920203 : Nat.Prime 6823961525206758920203 := by
  refine certLucas 74 6823961525206758920203 2 [(2, 1), (3, 7), (1560119233014805423, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_1560119233014805423

private theorem P_167 : Nat.Prime 167 := trialPrime_sound (by decide +kernel)

private theorem P_5203721 : Nat.Prime 5203721 := by
  refine certLucas 24 5203721 3 [(2, 3), (5, 1), (19, 1), (41, 1), (167, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_19
  · exact P_41
  · exact P_167

private theorem P_10407443 : Nat.Prime 10407443 := by
  refine certLucas 25 10407443 2 [(2, 1), (5203721, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact P_2
  · exact P_5203721

private theorem P_14813 : Nat.Prime 14813 := trialPrime_sound (by decide +kernel)

private theorem P_863 : Nat.Prime 863 := trialPrime_sound (by decide +kernel)

private theorem P_51956053 : Nat.Prime 51956053 := by
  refine certLucas 27 51956053 2 [(2, 2), (3, 1), (29, 1), (173, 1), (863, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_29
  · exact P_173
  · exact P_863

private theorem P_47716750811519 : Nat.Prime 47716750811519 := by
  refine certLucas 47 47716750811519 11 [(2, 1), (31, 1), (14813, 1), (51956053, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_31
  · exact P_14813
  · exact P_51956053

private theorem P_53633811335337475479037 : Nat.Prime 53633811335337475479037 := by
  refine certLucas 77 53633811335337475479037 2 [(2, 2), (3, 3), (10407443, 1), (47716750811519, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_10407443
  · exact P_47716750811519

private theorem P_49112877772690986784155213416124904587079758531091 : Nat.Prime 49112877772690986784155213416124904587079758531091 := by
  refine certLucas 167 49112877772690986784155213416124904587079758531091 10 [(2, 1), (3, 3), (5, 1), (7, 1), (71, 1), (6823961525206758920203, 1), (53633811335337475479037, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_7
  · exact P_71
  · exact P_6823961525206758920203
  · exact P_53633811335337475479037

private theorem P_8999 : Nat.Prime 8999 := trialPrime_sound (by decide +kernel)

private theorem P_857 : Nat.Prime 857 := trialPrime_sound (by decide +kernel)

private theorem P_859 : Nat.Prime 859 := trialPrime_sound (by decide +kernel)

private theorem P_39752803 : Nat.Prime 39752803 := by
  refine certLucas 27 39752803 3 [(2, 1), (3, 3), (857, 1), (859, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_857
  · exact P_859

private theorem P_3191 : Nat.Prime 3191 := trialPrime_sound (by decide +kernel)

private theorem P_2309 : Nat.Prime 2309 := trialPrime_sound (by decide +kernel)

private theorem P_318572731 : Nat.Prime 318572731 := by
  refine certLucas 30 318572731 11 [(2, 1), (3, 3), (5, 1), (7, 1), (73, 1), (2309, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_7
  · exact P_73
  · exact P_2309

private theorem P_4197514303657 : Nat.Prime 4197514303657 := by
  refine certLucas 43 4197514303657 5 [(2, 3), (3, 3), (61, 1), (318572731, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_61
  · exact P_318572731

private theorem P_225666629672749916977 : Nat.Prime 225666629672749916977 := by
  refine certLucas 69 225666629672749916977 11 [(2, 4), (3, 4), (13, 1), (3191, 1), (4197514303657, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_13
  · exact P_3191
  · exact P_4197514303657

private theorem P_4073 : Nat.Prime 4073 := trialPrime_sound (by decide +kernel)

private theorem P_15607 : Nat.Prime 15607 := trialPrime_sound (by decide +kernel)

private theorem P_131 : Nat.Prime 131 := trialPrime_sound (by decide +kernel)

private theorem P_773 : Nat.Prime 773 := trialPrime_sound (by decide +kernel)

private theorem P_11399 : Nat.Prime 11399 := trialPrime_sound (by decide +kernel)

private theorem P_158605687 : Nat.Prime 158605687 := by
  refine certLucas 29 158605687 3 [(2, 1), (3, 2), (773, 1), (11399, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_773
  · exact P_11399

private theorem P_124664069983 : Nat.Prime 124664069983 := by
  refine certLucas 38 124664069983 3 [(2, 1), (3, 1), (131, 1), (158605687, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_131
  · exact P_158605687

private theorem P_4487906519389 : Nat.Prime 4487906519389 := by
  refine certLucas 44 4487906519389 7 [(2, 2), (3, 2), (124664069983, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_124664069983

private theorem P_5135114690224705673623 : Nat.Prime 5135114690224705673623 := by
  refine certLucas 74 5135114690224705673623 11 [(2, 1), (3, 2), (4073, 1), (15607, 1), (4487906519389, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_4073
  · exact P_15607
  · exact P_4487906519389

private theorem P_18541184402016585014395527076338145740762737 : Nat.Prime 18541184402016585014395527076338145740762737 := by
  refine certLucas 145 18541184402016585014395527076338145740762737 3 [(2, 4), (225666629672749916977, 1), (5135114690224705673623, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_225666629672749916977
  · exact P_5135114690224705673623

private theorem P_5996086812383398322557746546772499944741874012058987858857 : Nat.Prime 5996086812383398322557746546772499944741874012058987858857 := by
  refine certLucas 193 5996086812383398322557746546772499944741874012058987858857 3 [(2, 3), (113, 1), (8999, 1), (39752803, 1), (18541184402016585014395527076338145740762737, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_113
  · exact P_8999
  · exact P_39752803
  · exact P_18541184402016585014395527076338145740762737

private theorem P_9377 : Nat.Prime 9377 := trialPrime_sound (by decide +kernel)

private theorem P_521 : Nat.Prime 521 := trialPrime_sound (by decide +kernel)

private theorem P_4019 : Nat.Prime 4019 := trialPrime_sound (by decide +kernel)

private theorem P_4107419 : Nat.Prime 4107419 := by
  refine certLucas 23 4107419 2 [(2, 1), (7, 1), (73, 1), (4019, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_7
  · exact P_73
  · exact P_4019

private theorem P_338870282339 : Nat.Prime 338870282339 := by
  refine certLucas 40 338870282339 2 [(2, 1), (7, 1), (71, 1), (83, 1), (4107419, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_7
  · exact P_71
  · exact P_83
  · exact P_4107419

private theorem P_138259075194313 : Nat.Prime 138259075194313 := by
  refine certLucas 48 138259075194313 5 [(2, 3), (3, 1), (17, 1), (338870282339, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_17
  · exact P_338870282339

private theorem P_113372441659336661 : Nat.Prime 113372441659336661 := by
  refine certLucas 58 113372441659336661 2 [(2, 2), (5, 1), (41, 1), (138259075194313, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_41
  · exact P_138259075194313

private theorem P_226744883318673323 : Nat.Prime 226744883318673323 := by
  refine certLucas 59 226744883318673323 2 [(2, 1), (113372441659336661, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact P_2
  · exact P_113372441659336661

private theorem P_26698303031240509089959 : Nat.Prime 26698303031240509089959 := by
  refine certLucas 76 26698303031240509089959 13 [(2, 1), (113, 1), (521, 1), (226744883318673323, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_113
  · exact P_521
  · exact P_226744883318673323

private theorem P_227 : Nat.Prime 227 := trialPrime_sound (by decide +kernel)

private theorem P_15217 : Nat.Prime 15217 := trialPrime_sound (by decide +kernel)

private theorem P_22129 : Nat.Prime 22129 := trialPrime_sound (by decide +kernel)

private theorem P_26699 : Nat.Prime 26699 := trialPrime_sound (by decide +kernel)

private theorem P_4726577369 : Nat.Prime 4726577369 := by
  refine certLucas 34 4726577369 3 [(2, 3), (22129, 1), (26699, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_22129
  · exact P_26699

private theorem P_143848655648147 : Nat.Prime 143848655648147 := by
  refine certLucas 49 143848655648147 2 [(2, 1), (15217, 1), (4726577369, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_15217
  · exact P_4726577369

private theorem P_90166509474958826619701 : Nat.Prime 90166509474958826619701 := by
  refine certLucas 78 90166509474958826619701 2 [(2, 2), (5, 2), (53, 1), (227, 1), (521, 1), (143848655648147, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_53
  · exact P_227
  · exact P_521
  · exact P_143848655648147

private theorem P_751 : Nat.Prime 751 := trialPrime_sound (by decide +kernel)

private theorem P_617 : Nat.Prime 617 := trialPrime_sound (by decide +kernel)

private theorem P_156719 : Nat.Prime 156719 := by
  refine certLucas 19 156719 19 [(2, 1), (127, 1), (617, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_127
  · exact P_617

private theorem P_163 : Nat.Prime 163 := trialPrime_sound (by decide +kernel)

private theorem P_118081 : Nat.Prime 118081 := by
  refine certLucas 18 118081 13 [(2, 6), (3, 2), (5, 1), (41, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_41

private theorem P_692899309 : Nat.Prime 692899309 := by
  refine certLucas 31 692899309 2 [(2, 2), (3, 2), (163, 1), (118081, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_163
  · exact P_118081

private theorem P_20123 : Nat.Prime 20123 := trialPrime_sound (by decide +kernel)

private theorem P_45289 : Nat.Prime 45289 := trialPrime_sound (by decide +kernel)

private theorem P_181157 : Nat.Prime 181157 := by
  refine certLucas 19 181157 2 [(2, 2), (45289, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact P_2
  · exact P_45289

private theorem P_8539 : Nat.Prime 8539 := trialPrime_sound (by decide +kernel)

private theorem P_80949721 : Nat.Prime 80949721 := by
  refine certLucas 28 80949721 7 [(2, 3), (3, 1), (5, 1), (79, 1), (8539, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_79
  · exact P_8539

private theorem P_1065886459437482334373 : Nat.Prime 1065886459437482334373 := by
  refine certLucas 71 1065886459437482334373 2 [(2, 2), (3, 1), (7, 1), (43, 1), (20123, 1), (181157, 1), (80949721, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_7
  · exact P_43
  · exact P_20123
  · exact P_181157
  · exact P_80949721

private theorem P_2081 : Nat.Prime 2081 := trialPrime_sound (by decide +kernel)

private theorem P_116537 : Nat.Prime 116537 := by
  refine certLucas 18 116537 3 [(2, 3), (7, 1), (2081, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_7
  · exact P_2081

private theorem P_1631519 : Nat.Prime 1631519 := by
  refine certLucas 22 1631519 7 [(2, 1), (7, 1), (116537, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_7
  · exact P_116537

private theorem P_17207 : Nat.Prime 17207 := trialPrime_sound (by decide +kernel)

private theorem P_11700761 : Nat.Prime 11700761 := by
  refine certLucas 25 11700761 3 [(2, 3), (5, 1), (17, 1), (17207, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_17
  · exact P_17207

private theorem P_23401523 : Nat.Prime 23401523 := by
  refine certLucas 26 23401523 2 [(2, 1), (11700761, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact P_2
  · exact P_11700761

private theorem P_46803047 : Nat.Prime 46803047 := by
  refine certLucas 27 46803047 5 [(2, 1), (23401523, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact P_2
  · exact P_23401523

private theorem P_6491 : Nat.Prime 6491 := trialPrime_sound (by decide +kernel)

private theorem P_10372619 : Nat.Prime 10372619 := by
  refine certLucas 25 10372619 2 [(2, 1), (17, 1), (47, 1), (6491, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_17
  · exact P_47
  · exact P_6491

private theorem P_20745239 : Nat.Prime 20745239 := by
  refine certLucas 26 20745239 7 [(2, 1), (10372619, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact P_2
  · exact P_10372619

private theorem P_63541 : Nat.Prime 63541 := trialPrime_sound (by decide +kernel)

private theorem P_13100247971 : Nat.Prime 13100247971 := by
  refine certLucas 35 13100247971 2 [(2, 1), (5, 1), (53, 1), (389, 1), (63541, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_53
  · exact P_389
  · exact P_63541

private theorem P_31676399593879 : Nat.Prime 31676399593879 := by
  refine certLucas 46 31676399593879 3 [(2, 1), (3, 1), (13, 1), (31, 1), (13100247971, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_13
  · exact P_31
  · exact P_13100247971

private theorem P_98570172035178418812151 : Nat.Prime 98570172035178418812151 := by
  refine certLucas 78 98570172035178418812151 3 [(2, 1), (3, 1), (5, 2), (20745239, 1), (31676399593879, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_20745239
  · exact P_31676399593879

private theorem P_92128329358915199906679968163873835318321 : Nat.Prime 92128329358915199906679968163873835318321 := by
  refine certLucas 138 92128329358915199906679968163873835318321 29 [(2, 4), (3, 2), (5, 1), (17, 1), (1631519, 1), (46803047, 1), (98570172035178418812151, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_17
  · exact P_1631519
  · exact P_46803047
  · exact P_98570172035178418812151

set_option maxHeartbeats 4000000 in
private theorem P_4036141602565042506796807411189386353445847393842345956712607766030499464438698873 : Nat.Prime 4036141602565042506796807411189386353445847393842345956712607766030499464438698873 := by
  refine certLucas 273 4036141602565042506796807411189386353445847393842345956712607766030499464438698873 5 [(2, 3), (3, 2), (7, 1), (751, 1), (156719, 1), (692899309, 1), (1065886459437482334373, 1), (92128329358915199906679968163873835318321, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_7
  · exact P_751
  · exact P_156719
  · exact P_692899309
  · exact P_1065886459437482334373
  · exact P_92128329358915199906679968163873835318321

private theorem P_3347 : Nat.Prime 3347 := trialPrime_sound (by decide +kernel)

private theorem P_271 : Nat.Prime 271 := trialPrime_sound (by decide +kernel)

private theorem P_1069 : Nat.Prime 1069 := trialPrime_sound (by decide +kernel)

private theorem P_164627 : Nat.Prime 164627 := by
  refine certLucas 19 164627 2 [(2, 1), (7, 1), (11, 1), (1069, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_7
  · exact P_11
  · exact P_1069

private theorem P_23377692509 : Nat.Prime 23377692509 := by
  refine certLucas 36 23377692509 2 [(2, 2), (131, 1), (271, 1), (164627, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_131
  · exact P_271
  · exact P_164627

private theorem P_20947 : Nat.Prime 20947 := trialPrime_sound (by decide +kernel)

private theorem P_45691 : Nat.Prime 45691 := trialPrime_sound (by decide +kernel)

private theorem P_1177219933711 : Nat.Prime 1177219933711 := by
  refine certLucas 42 1177219933711 29 [(2, 1), (3, 1), (5, 1), (41, 1), (20947, 1), (45691, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_41
  · exact P_20947
  · exact P_45691

private theorem P_368446939157689891574795813 : Nat.Prime 368446939157689891574795813 := by
  refine certLucas 90 368446939157689891574795813 2 [(2, 2), (3347, 1), (23377692509, 1), (1177219933711, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3347
  · exact P_23377692509
  · exact P_1177219933711

private theorem P_10159 : Nat.Prime 10159 := trialPrime_sound (by decide +kernel)

private theorem P_9497 : Nat.Prime 9497 := trialPrime_sound (by decide +kernel)

private theorem P_6803 : Nat.Prime 6803 := trialPrime_sound (by decide +kernel)

private theorem P_6871031 : Nat.Prime 6871031 := by
  refine certLucas 24 6871031 13 [(2, 1), (5, 1), (101, 1), (6803, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_101
  · exact P_6803

private theorem P_577 : Nat.Prime 577 := trialPrime_sound (by decide +kernel)

private theorem P_2647 : Nat.Prime 2647 := trialPrime_sound (by decide +kernel)

private theorem P_121763 : Nat.Prime 121763 := by
  refine certLucas 18 121763 2 [(2, 1), (23, 1), (2647, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_23
  · exact P_2647

private theorem P_243527 : Nat.Prime 243527 := by
  refine certLucas 19 243527 5 [(2, 1), (121763, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact P_2
  · exact P_121763

private theorem P_10117085689 : Nat.Prime 10117085689 := by
  refine certLucas 35 10117085689 11 [(2, 3), (3, 2), (577, 1), (243527, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_577
  · exact P_243527

private theorem P_2640728579440678337693 : Nat.Prime 2640728579440678337693 := by
  refine certLucas 73 2640728579440678337693 2 [(2, 2), (9497, 1), (6871031, 1), (10117085689, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_9497
  · exact P_6871031
  · exact P_10117085689

private theorem P_1583 : Nat.Prime 1583 := trialPrime_sound (by decide +kernel)

private theorem P_110161 : Nat.Prime 110161 := by
  refine certLucas 18 110161 22 [(2, 4), (3, 4), (5, 1), (17, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_17

private theorem P_2709960601 : Nat.Prime 2709960601 := by
  refine certLucas 33 2709960601 11 [(2, 3), (3, 1), (5, 2), (41, 1), (110161, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_41
  · exact P_110161

private theorem P_401 : Nat.Prime 401 := trialPrime_sound (by decide +kernel)

private theorem P_773491 : Nat.Prime 773491 := by
  refine certLucas 21 773491 19 [(2, 1), (3, 1), (5, 1), (19, 1), (23, 1), (59, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_19
  · exact P_23
  · exact P_59

private theorem P_30396649319 : Nat.Prime 30396649319 := by
  refine certLucas 36 30396649319 7 [(2, 1), (7, 2), (401, 1), (773491, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_7
  · exact P_401
  · exact P_773491

private theorem P_364759791829 : Nat.Prime 364759791829 := by
  refine certLucas 40 364759791829 2 [(2, 2), (3, 1), (30396649319, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_30396649319

private theorem P_93886273451833703242170421 : Nat.Prime 93886273451833703242170421 := by
  refine certLucas 88 93886273451833703242170421 2 [(2, 2), (3, 1), (5, 1), (1583, 1), (2709960601, 1), (364759791829, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_1583
  · exact P_2709960601
  · exact P_364759791829

private theorem P_261945032287360012476734877303710369304363461535779609 : Nat.Prime 261945032287360012476734877303710369304363461535779609 := by
  refine certLucas 179 261945032287360012476734877303710369304363461535779609 3 [(2, 3), (13, 1), (10159, 1), (2640728579440678337693, 1), (93886273451833703242170421, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_13
  · exact P_10159
  · exact P_2640728579440678337693
  · exact P_93886273451833703242170421

set_option maxHeartbeats 4000000 in
private theorem P_285809665827656462061359689537471254854679455632852724704875653927701601046927851107589 : Nat.Prime 285809665827656462061359689537471254854679455632852724704875653927701601046927851107589 := by
  refine certLucas 289 285809665827656462061359689537471254854679455632852724704875653927701601046927851107589 2 [(2, 2), (7, 2), (29, 1), (521, 1), (368446939157689891574795813, 1), (261945032287360012476734877303710369304363461535779609, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_7
  · exact P_29
  · exact P_521
  · exact P_368446939157689891574795813
  · exact P_261945032287360012476734877303710369304363461535779609

private theorem P_1123 : Nat.Prime 1123 := trialPrime_sound (by decide +kernel)

private theorem P_7867 : Nat.Prime 7867 := trialPrime_sound (by decide +kernel)

private theorem P_174221 : Nat.Prime 174221 := by
  refine certLucas 19 174221 2 [(2, 2), (5, 1), (31, 1), (281, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_31
  · exact P_281

private theorem P_1979 : Nat.Prime 1979 := trialPrime_sound (by decide +kernel)

private theorem P_119468273 : Nat.Prime 119468273 := by
  refine certLucas 28 119468273 3 [(2, 4), (7, 3), (11, 1), (1979, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_7
  · exact P_11
  · exact P_1979

private theorem P_16943 : Nat.Prime 16943 := trialPrime_sound (by decide +kernel)

private theorem P_1524871 : Nat.Prime 1524871 := by
  refine certLucas 22 1524871 3 [(2, 1), (3, 2), (5, 1), (16943, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_16943

private theorem P_20567460049 : Nat.Prime 20567460049 := by
  refine certLucas 36 20567460049 7 [(2, 4), (3, 1), (281, 1), (1524871, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_281
  · exact P_1524871

private theorem P_677 : Nat.Prime 677 := trialPrime_sound (by decide +kernel)

private theorem P_1475861 : Nat.Prime 1475861 := by
  refine certLucas 22 1475861 2 [(2, 2), (5, 1), (109, 1), (677, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_109
  · exact P_677

private theorem P_661 : Nat.Prime 661 := trialPrime_sound (by decide +kernel)

private theorem P_9326711 : Nat.Prime 9326711 := by
  refine certLucas 25 9326711 7 [(2, 1), (5, 1), (17, 1), (83, 1), (661, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_17
  · exact P_83
  · exact P_661

private theorem P_18653423 : Nat.Prime 18653423 := by
  refine certLucas 26 18653423 5 [(2, 1), (9326711, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact P_2
  · exact P_9326711

private theorem P_46415343154434259 : Nat.Prime 46415343154434259 := by
  refine certLucas 57 46415343154434259 2 [(2, 1), (3, 1), (281, 1), (1475861, 1), (18653423, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_281
  · exact P_1475861
  · exact P_18653423

private theorem P_8807 : Nat.Prime 8807 := trialPrime_sound (by decide +kernel)

private theorem P_334667 : Nat.Prime 334667 := by
  refine certLucas 20 334667 2 [(2, 1), (19, 1), (8807, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_19
  · exact P_8807

private theorem P_4721 : Nat.Prime 4721 := trialPrime_sound (by decide +kernel)

private theorem P_575963 : Nat.Prime 575963 := by
  refine certLucas 21 575963 2 [(2, 1), (61, 1), (4721, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_61
  · exact P_4721

private theorem P_812465736288015001 : Nat.Prime 812465736288015001 := by
  refine certLucas 61 812465736288015001 14 [(2, 3), (3, 1), (5, 4), (281, 1), (334667, 1), (575963, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_281
  · exact P_334667
  · exact P_575963

private theorem P_1607 : Nat.Prime 1607 := trialPrime_sound (by decide +kernel)

private theorem P_24705169 : Nat.Prime 24705169 := by
  refine certLucas 26 24705169 13 [(2, 4), (3, 1), (19, 1), (103, 1), (263, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_19
  · exact P_103
  · exact P_263

private theorem P_443 : Nat.Prime 443 := trialPrime_sound (by decide +kernel)

private theorem P_92399287 : Nat.Prime 92399287 := by
  refine certLucas 28 92399287 17 [(2, 1), (3, 1), (7, 1), (37, 2), (1607, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_7
  · exact P_37
  · exact P_1607

private theorem P_104780791459 : Nat.Prime 104780791459 := by
  refine certLucas 38 104780791459 2 [(2, 1), (3, 4), (7, 1), (92399287, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_7
  · exact P_92399287

private theorem P_10397607498059489 : Nat.Prime 10397607498059489 := by
  refine certLucas 55 10397607498059489 3 [(2, 5), (7, 1), (443, 1), (104780791459, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_7
  · exact P_443
  · exact P_104780791459

private theorem P_55678135331080359350346681814561 : Nat.Prime 55678135331080359350346681814561 := by
  refine certLucas 107 55678135331080359350346681814561 17 [(2, 5), (3, 1), (5, 1), (281, 1), (1607, 1), (24705169, 1), (10397607498059489, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_281
  · exact P_1607
  · exact P_24705169
  · exact P_10397607498059489

private theorem P_72383 : Nat.Prime 72383 := trialPrime_sound (by decide +kernel)

private theorem P_450893 : Nat.Prime 450893 := by
  refine certLucas 20 450893 2 [(2, 2), (13, 2), (23, 1), (29, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_13
  · exact P_23
  · exact P_29

private theorem P_2705359 : Nat.Prime 2705359 := by
  refine certLucas 23 2705359 3 [(2, 1), (3, 1), (450893, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_450893

private theorem P_32464309 : Nat.Prime 32464309 := by
  refine certLucas 26 32464309 2 [(2, 2), (3, 1), (2705359, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_2705359

private theorem P_5428186020981571 : Nat.Prime 5428186020981571 := by
  refine certLucas 54 5428186020981571 3 [(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (72383, 1), (32464309, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_7
  · exact P_11
  · exact P_72383
  · exact P_32464309

private theorem P_18797 : Nat.Prime 18797 := trialPrime_sound (by decide +kernel)

private theorem P_28309 : Nat.Prime 28309 := trialPrime_sound (by decide +kernel)

private theorem P_38113 : Nat.Prime 38113 := trialPrime_sound (by decide +kernel)

private theorem P_38875261 : Nat.Prime 38875261 := by
  refine certLucas 27 38875261 2 [(2, 2), (3, 1), (5, 1), (17, 1), (38113, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_17
  · exact P_38113

private theorem P_10418569949 : Nat.Prime 10418569949 := by
  refine certLucas 35 10418569949 2 [(2, 2), (67, 1), (38875261, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_67
  · exact P_38875261

private theorem P_853771989810935899859 : Nat.Prime 853771989810935899859 := by
  refine certLucas 71 853771989810935899859 2 [(2, 1), (7, 1), (11, 1), (18797, 1), (28309, 1), (10418569949, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_7
  · exact P_11
  · exact P_18797
  · exact P_28309
  · exact P_10418569949

private theorem P_2643656794445411672732625898826887277068183 : Nat.Prime 2643656794445411672732625898826887277068183 := by
  refine certLucas 142 2643656794445411672732625898826887277068183 10 [(2, 1), (3, 2), (11, 1), (43, 1), (67, 1), (5428186020981571, 1), (853771989810935899859, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_11
  · exact P_43
  · exact P_67
  · exact P_5428186020981571
  · exact P_853771989810935899859

private theorem P_1142059735200417842620494388293215303693455057 : Nat.Prime 1142059735200417842620494388293215303693455057 := by
  refine certLucas 151 1142059735200417842620494388293215303693455057 5 [(2, 4), (3, 3), (2643656794445411672732625898826887277068183, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_2643656794445411672732625898826887277068183

private theorem P_5987 : Nat.Prime 5987 := trialPrime_sound (by decide +kernel)

private theorem P_5784761 : Nat.Prime 5784761 := by
  refine certLucas 24 5784761 3 [(2, 3), (5, 1), (17, 1), (47, 1), (181, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_17
  · exact P_47
  · exact P_181

private theorem P_1593134748923 : Nat.Prime 1593134748923 := by
  refine certLucas 42 1593134748923 2 [(2, 1), (23, 1), (5987, 1), (5784761, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_23
  · exact P_5987
  · exact P_5784761

private theorem P_31013 : Nat.Prime 31013 := trialPrime_sound (by decide +kernel)

private theorem P_255299017 : Nat.Prime 255299017 := by
  refine certLucas 29 255299017 10 [(2, 3), (3, 1), (7, 3), (31013, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_7
  · exact P_31013

private theorem P_168497351221 : Nat.Prime 168497351221 := by
  refine certLucas 39 168497351221 2 [(2, 2), (3, 1), (5, 1), (11, 1), (255299017, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_11
  · exact P_255299017

private theorem P_6067 : Nat.Prime 6067 := trialPrime_sound (by decide +kernel)

private theorem P_4793 : Nat.Prime 4793 := trialPrime_sound (by decide +kernel)

private theorem P_397 : Nat.Prime 397 := trialPrime_sound (by decide +kernel)

private theorem P_1917511 : Nat.Prime 1917511 := by
  refine certLucas 22 1917511 6 [(2, 1), (3, 1), (5, 1), (7, 1), (23, 1), (397, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_7
  · exact P_23
  · exact P_397

private theorem P_3529202005633 : Nat.Prime 3529202005633 := by
  refine certLucas 43 3529202005633 5 [(2, 7), (3, 1), (4793, 1), (1917511, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_4793
  · exact P_1917511

private theorem P_416885187022375252171 : Nat.Prime 416885187022375252171 := by
  refine certLucas 70 416885187022375252171 3 [(2, 1), (3, 1), (5, 1), (11, 1), (59, 1), (6067, 1), (3529202005633, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_11
  · exact P_59
  · exact P_6067
  · exact P_3529202005633

private theorem P_6121 : Nat.Prime 6121 := trialPrime_sound (by decide +kernel)

private theorem P_63803 : Nat.Prime 63803 := trialPrime_sound (by decide +kernel)

private theorem P_127607 : Nat.Prime 127607 := by
  refine certLucas 18 127607 5 [(2, 1), (63803, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact P_2
  · exact P_63803

private theorem P_1418581 : Nat.Prime 1418581 := by
  refine certLucas 22 1418581 2 [(2, 2), (3, 3), (5, 1), (37, 1), (71, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_37
  · exact P_71

private theorem P_56209 : Nat.Prime 56209 := trialPrime_sound (by decide +kernel)

private theorem P_137 : Nat.Prime 137 := trialPrime_sound (by decide +kernel)

private theorem P_971 : Nat.Prime 971 := trialPrime_sound (by decide +kernel)

private theorem P_390343 : Nat.Prime 390343 := by
  refine certLucas 20 390343 3 [(2, 1), (3, 1), (67, 1), (971, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_67
  · exact P_971

private theorem P_218506985227 : Nat.Prime 218506985227 := by
  refine certLucas 39 218506985227 2 [(2, 1), (3, 2), (137, 1), (227, 1), (390343, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_137
  · exact P_227
  · exact P_390343

private theorem P_13903290938130869477 : Nat.Prime 13903290938130869477 := by
  refine certLucas 65 13903290938130869477 2 [(2, 2), (283, 1), (56209, 1), (218506985227, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_283
  · exact P_56209
  · exact P_218506985227

private theorem P_61620982578215010321210634040156957 : Nat.Prime 61620982578215010321210634040156957 := by
  refine certLucas 117 61620982578215010321210634040156957 2 [(2, 2), (6121, 1), (127607, 1), (1418581, 1), (13903290938130869477, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_6121
  · exact P_127607
  · exact P_1418581
  · exact P_13903290938130869477

private theorem P_94033619414356105750167427545279516383 : Nat.Prime 94033619414356105750167427545279516383 := by
  refine certLucas 128 94033619414356105750167427545279516383 5 [(2, 1), (7, 1), (109, 1), (61620982578215010321210634040156957, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_7
  · exact P_109
  · exact P_61620982578215010321210634040156957

set_option maxHeartbeats 4000000 in
private theorem P_159280258283129582046596948150438381851510661517294034812428213843869692643 : Nat.Prime 159280258283129582046596948150438381851510661517294034812428213843869692643 := by
  refine certLucas 248 159280258283129582046596948150438381851510661517294034812428213843869692643 3 [(2, 1), (3, 1), (4019, 1), (168497351221, 1), (416885187022375252171, 1), (94033619414356105750167427545279516383, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_4019
  · exact P_168497351221
  · exact P_416885187022375252171
  · exact P_94033619414356105750167427545279516383

set_option maxHeartbeats 4000000 in
private theorem P_131201440883614482281337343582542333331680164595088521457792131014467782167284048785804752561 : Nat.Prime 131201440883614482281337343582542333331680164595088521457792131014467782167284048785804752561 := by
  refine certLucas 308 131201440883614482281337343582542333331680164595088521457792131014467782167284048785804752561 3 [(2, 4), (5, 1), (23, 1), (281, 1), (1593134748923, 1), (159280258283129582046596948150438381851510661517294034812428213843869692643, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_23
  · exact P_281
  · exact P_1593134748923
  · exact P_159280258283129582046596948150438381851510661517294034812428213843869692643

private theorem P_613 : Nat.Prime 613 := trialPrime_sound (by decide +kernel)

private theorem P_1229 : Nat.Prime 1229 := trialPrime_sound (by decide +kernel)

private theorem P_9143689 : Nat.Prime 9143689 := by
  refine certLucas 25 9143689 19 [(2, 3), (3, 1), (17, 1), (73, 1), (307, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_17
  · exact P_73
  · exact P_307

private theorem P_127761121 : Nat.Prime 127761121 := by
  refine certLucas 28 127761121 7 [(2, 5), (3, 2), (5, 1), (17, 2), (307, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_17
  · exact P_307

private theorem P_347 : Nat.Prime 347 := trialPrime_sound (by decide +kernel)

private theorem P_1201 : Nat.Prime 1201 := trialPrime_sound (by decide +kernel)

private theorem P_5717 : Nat.Prime 5717 := trialPrime_sound (by decide +kernel)

private theorem P_30937 : Nat.Prime 30937 := trialPrime_sound (by decide +kernel)

private theorem P_5307027867738937 : Nat.Prime 5307027867738937 := by
  refine certLucas 54 5307027867738937 5 [(2, 3), (3, 2), (347, 1), (1201, 1), (5717, 1), (30937, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_347
  · exact P_1201
  · exact P_5717
  · exact P_30937

private theorem P_479 : Nat.Prime 479 := trialPrime_sound (by decide +kernel)

private theorem P_1429 : Nat.Prime 1429 := trialPrime_sound (by decide +kernel)

private theorem P_74699 : Nat.Prime 74699 := trialPrime_sound (by decide +kernel)

private theorem P_149399 : Nat.Prime 149399 := by
  refine certLucas 19 149399 17 [(2, 1), (74699, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact P_2
  · exact P_74699

private theorem P_1063 : Nat.Prime 1063 := trialPrime_sound (by decide +kernel)

private theorem P_191341 : Nat.Prime 191341 := by
  refine certLucas 19 191341 2 [(2, 2), (3, 2), (5, 1), (1063, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_1063

private theorem P_1148047 : Nat.Prime 1148047 := by
  refine certLucas 22 1148047 6 [(2, 1), (3, 1), (191341, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_191341

private theorem P_349006289 : Nat.Prime 349006289 := by
  refine certLucas 30 349006289 3 [(2, 4), (19, 1), (1148047, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_19
  · exact P_1148047

private theorem P_212195823713 : Nat.Prime 212195823713 := by
  refine certLucas 39 212195823713 3 [(2, 5), (19, 1), (349006289, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_19
  · exact P_349006289

private theorem P_53473347575677 : Nat.Prime 53473347575677 := by
  refine certLucas 47 53473347575677 2 [(2, 2), (3, 2), (7, 1), (212195823713, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_7
  · exact P_212195823713

private theorem P_2329619860481944183 : Nat.Prime 2329619860481944183 := by
  refine certLucas 63 2329619860481944183 3 [(2, 1), (3, 1), (53, 1), (137, 1), (53473347575677, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_53
  · exact P_137
  · exact P_53473347575677

private theorem P_81172648156244249193325060843 : Nat.Prime 81172648156244249193325060843 := by
  refine certLucas 98 81172648156244249193325060843 3 [(2, 1), (3, 3), (7, 1), (617, 1), (149399, 1), (2329619860481944183, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_7
  · exact P_617
  · exact P_149399
  · exact P_2329619860481944183

private theorem P_463982856861092128389046047778589 : Nat.Prime 463982856861092128389046047778589 := by
  refine certLucas 110 463982856861092128389046047778589 2 [(2, 2), (1429, 1), (81172648156244249193325060843, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_1429
  · exact P_81172648156244249193325060843

private theorem P_216913841513988014390392583520681471857 : Nat.Prime 216913841513988014390392583520681471857 := by
  refine certLucas 129 216913841513988014390392583520681471857 3 [(2, 4), (61, 1), (479, 1), (463982856861092128389046047778589, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_61
  · exact P_479
  · exact P_463982856861092128389046047778589

private theorem P_4363 : Nat.Prime 4363 := trialPrime_sound (by decide +kernel)

private theorem P_323586259 : Nat.Prime 323586259 := by
  refine certLucas 30 323586259 10 [(2, 1), (3, 1), (47, 1), (263, 1), (4363, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_47
  · exact P_263
  · exact P_4363

private theorem P_47890766333 : Nat.Prime 47890766333 := by
  refine certLucas 37 47890766333 2 [(2, 2), (37, 1), (323586259, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_37
  · exact P_323586259

private theorem P_409 : Nat.Prime 409 := trialPrime_sound (by decide +kernel)

private theorem P_19709 : Nat.Prime 19709 := trialPrime_sound (by decide +kernel)

private theorem P_5279 : Nat.Prime 5279 := trialPrime_sound (by decide +kernel)

private theorem P_158371 : Nat.Prime 158371 := by
  refine certLucas 19 158371 2 [(2, 1), (3, 1), (5, 1), (5279, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_5279

private theorem P_2134992482677 : Nat.Prime 2134992482677 := by
  refine certLucas 42 2134992482677 5 [(2, 2), (3, 2), (19, 1), (19709, 1), (158371, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_19
  · exact P_19709
  · exact P_158371

private theorem P_65793025732310527979 : Nat.Prime 65793025732310527979 := by
  refine certLucas 67 65793025732310527979 2 [(2, 1), (101, 1), (373, 1), (409, 1), (2134992482677, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_101
  · exact P_373
  · exact P_409
  · exact P_2134992482677

private theorem P_331339 : Nat.Prime 331339 := by
  refine certLucas 20 331339 2 [(2, 1), (3, 1), (7, 4), (23, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_7
  · exact P_23

private theorem P_3783709 : Nat.Prime 3783709 := by
  refine certLucas 23 3783709 10 [(2, 2), (3, 2), (61, 1), (1723, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_61
  · exact P_1723

private theorem P_44221 : Nat.Prime 44221 := trialPrime_sound (by decide +kernel)

private theorem P_1072359251 : Nat.Prime 1072359251 := by
  refine certLucas 31 1072359251 2 [(2, 1), (5, 3), (97, 1), (44221, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_97
  · exact P_44221

private theorem P_1083591599927120051199407 : Nat.Prime 1083591599927120051199407 := by
  refine certLucas 81 1083591599927120051199407 5 [(2, 1), (13, 1), (31, 1), (331339, 1), (3783709, 1), (1072359251, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_13
  · exact P_31
  · exact P_331339
  · exact P_3783709
  · exact P_1072359251

private theorem P_8668732799416960409595257 : Nat.Prime 8668732799416960409595257 := by
  refine certLucas 84 8668732799416960409595257 3 [(2, 3), (1083591599927120051199407, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact P_2
  · exact P_1083591599927120051199407

set_option maxHeartbeats 4000000 in
private theorem P_11739610117429203651282768407085324070169775523763828726810201 : Nat.Prime 11739610117429203651282768407085324070169775523763828726810201 := by
  refine certLucas 204 11739610117429203651282768407085324070169775523763828726810201 3 [(2, 3), (5, 2), (7, 1), (307, 1), (47890766333, 1), (65793025732310527979, 1), (8668732799416960409595257, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_7
  · exact P_307
  · exact P_47890766333
  · exact P_65793025732310527979
  · exact P_8668732799416960409595257

private theorem P_1049 : Nat.Prime 1049 := trialPrime_sound (by decide +kernel)

private theorem P_35677 : Nat.Prime 35677 := trialPrime_sound (by decide +kernel)

private theorem P_467 : Nat.Prime 467 := trialPrime_sound (by decide +kernel)

private theorem P_14591 : Nat.Prime 14591 := trialPrime_sound (by decide +kernel)

private theorem P_33161 : Nat.Prime 33161 := trialPrime_sound (by decide +kernel)

private theorem P_22143977542667 : Nat.Prime 22143977542667 := by
  refine certLucas 46 22143977542667 2 [(2, 1), (7, 2), (467, 1), (14591, 1), (33161, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_7
  · exact P_467
  · exact P_14591
  · exact P_33161

private theorem P_37217 : Nat.Prime 37217 := trialPrime_sound (by decide +kernel)

private theorem P_1063810729 : Nat.Prime 1063810729 := by
  refine certLucas 31 1063810729 13 [(2, 3), (3, 2), (397, 1), (37217, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_397
  · exact P_37217

private theorem P_36807851223401 : Nat.Prime 36807851223401 := by
  refine certLucas 47 36807851223401 3 [(2, 3), (5, 2), (173, 1), (1063810729, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_173
  · exact P_1063810729

private theorem P_22469 : Nat.Prime 22469 := trialPrime_sound (by decide +kernel)

private theorem P_2441 : Nat.Prime 2441 := trialPrime_sound (by decide +kernel)

private theorem P_2981412991 : Nat.Prime 2981412991 := by
  refine certLucas 33 2981412991 3 [(2, 1), (3, 2), (5, 1), (41, 1), (331, 1), (2441, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_41
  · exact P_331
  · exact P_2441

private theorem P_7841775475998829741 : Nat.Prime 7841775475998829741 := by
  refine certLucas 64 7841775475998829741 6 [(2, 2), (3, 1), (5, 1), (1951, 1), (22469, 1), (2981412991, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_1951
  · exact P_22469
  · exact P_2981412991

private theorem P_2887 : Nat.Prime 2887 := trialPrime_sound (by decide +kernel)

private theorem P_101089 : Nat.Prime 101089 := by
  refine certLucas 18 101089 31 [(2, 5), (3, 5), (13, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_13

private theorem P_93406237 : Nat.Prime 93406237 := by
  refine certLucas 28 93406237 5 [(2, 2), (3, 1), (7, 1), (11, 1), (101089, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_7
  · exact P_11
  · exact P_101089

private theorem P_757 : Nat.Prime 757 := trialPrime_sound (by decide +kernel)

private theorem P_18702443 : Nat.Prime 18702443 := by
  refine certLucas 26 18702443 2 [(2, 1), (11, 1), (757, 1), (1123, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_11
  · exact P_757
  · exact P_1123

private theorem P_87190789267 : Nat.Prime 87190789267 := by
  refine certLucas 38 87190789267 3 [(2, 1), (3, 2), (7, 1), (37, 1), (18702443, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_7
  · exact P_37
  · exact P_18702443

private theorem P_94048800403911812205893 : Nat.Prime 94048800403911812205893 := by
  refine certLucas 78 94048800403911812205893 2 [(2, 2), (2887, 1), (93406237, 1), (87190789267, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_2887
  · exact P_93406237
  · exact P_87190789267

private theorem P_701 : Nat.Prime 701 := trialPrime_sound (by decide +kernel)

private theorem P_3833 : Nat.Prime 3833 := trialPrime_sound (by decide +kernel)

private theorem P_12379 : Nat.Prime 12379 := trialPrime_sound (by decide +kernel)

private theorem P_13148029 : Nat.Prime 13148029 := by
  refine certLucas 25 13148029 6 [(2, 2), (3, 3), (53, 1), (2297, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_53
  · exact P_2297

private theorem P_10273051027649939 : Nat.Prime 10273051027649939 := by
  refine certLucas 55 10273051027649939 2 [(2, 1), (11, 1), (19, 1), (151, 1), (12379, 1), (13148029, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_11
  · exact P_19
  · exact P_151
  · exact P_12379
  · exact P_13148029

private theorem P_1575064183559288647481 : Nat.Prime 1575064183559288647481 := by
  refine certLucas 72 1575064183559288647481 3 [(2, 3), (5, 1), (3833, 1), (10273051027649939, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_3833
  · exact P_10273051027649939

private theorem P_223350225078252808727067206129 : Nat.Prime 223350225078252808727067206129 := by
  refine certLucas 99 223350225078252808727067206129 3 [(2, 4), (47, 1), (269, 1), (701, 1), (1575064183559288647481, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_47
  · exact P_269
  · exact P_701
  · exact P_1575064183559288647481

private theorem P_248365450287017123304498733215449 : Nat.Prime 248365450287017123304498733215449 := by
  refine certLucas 109 248365450287017123304498733215449 3 [(2, 3), (139, 1), (223350225078252808727067206129, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_139
  · exact P_223350225078252808727067206129

set_option maxHeartbeats 4000000 in
private theorem P_543114184049568099466426395886054770774163944962181576895192466333569393190902830346308838313557313978577456387951745961 : Nat.Prime 543114184049568099466426395886054770774163944962181576895192466333569393190902830346308838313557313978577456387951745961 := by
  refine certLucas 399 543114184049568099466426395886054770774163944962181576895192466333569393190902830346308838313557313978577456387951745961 3 [(2, 3), (5, 1), (17, 2), (61, 1), (307, 1), (449, 1), (1049, 1), (35677, 1), (22143977542667, 1), (36807851223401, 1), (7841775475998829741, 1), (94048800403911812205893, 1), (248365450287017123304498733215449, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_17
  · exact P_61
  · exact P_307
  · exact P_449
  · exact P_1049
  · exact P_35677
  · exact P_22143977542667
  · exact P_36807851223401
  · exact P_7841775475998829741
  · exact P_94048800403911812205893
  · exact P_248365450287017123304498733215449

private theorem P_11789 : Nat.Prime 11789 := trialPrime_sound (by decide +kernel)

private theorem P_70729 : Nat.Prime 70729 := trialPrime_sound (by decide +kernel)

private theorem P_644049169 : Nat.Prime 644049169 := by
  refine certLucas 31 644049169 38 [(2, 4), (3, 1), (7, 1), (29, 1), (157, 1), (421, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_7
  · exact P_29
  · exact P_157
  · exact P_421

private theorem P_246394249 : Nat.Prime 246394249 := by
  refine certLucas 29 246394249 7 [(2, 3), (3, 1), (37, 1), (293, 1), (947, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_37
  · exact P_293
  · exact P_947

private theorem P_985576997 : Nat.Prime 985576997 := by
  refine certLucas 31 985576997 2 [(2, 2), (246394249, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact P_2
  · exact P_246394249

private theorem P_3853 : Nat.Prime 3853 := trialPrime_sound (by decide +kernel)

private theorem P_88019 : Nat.Prime 88019 := trialPrime_sound (by decide +kernel)

private theorem P_45688564527041 : Nat.Prime 45688564527041 := by
  refine certLucas 47 45688564527041 3 [(2, 6), (5, 1), (421, 1), (3853, 1), (88019, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_421
  · exact P_3853
  · exact P_88019

private theorem P_5503 : Nat.Prime 5503 := trialPrime_sound (by decide +kernel)

private theorem P_1783 : Nat.Prime 1783 := trialPrime_sound (by decide +kernel)

private theorem P_3869111 : Nat.Prime 3869111 := by
  refine certLucas 23 3869111 7 [(2, 1), (5, 1), (7, 1), (31, 1), (1783, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_7
  · exact P_31
  · exact P_1783

private theorem P_1183947967 : Nat.Prime 1183947967 := by
  refine certLucas 32 1183947967 3 [(2, 1), (3, 2), (17, 1), (3869111, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_17
  · exact P_3869111

private theorem P_47726927083352285401 : Nat.Prime 47726927083352285401 := by
  refine certLucas 67 47726927083352285401 7 [(2, 3), (3, 1), (5, 2), (29, 1), (421, 1), (5503, 1), (1183947967, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_29
  · exact P_421
  · exact P_5503
  · exact P_1183947967

private theorem P_601 : Nat.Prime 601 := trialPrime_sound (by decide +kernel)

private theorem P_733 : Nat.Prime 733 := trialPrime_sound (by decide +kernel)

private theorem P_4713999233 : Nat.Prime 4713999233 := by
  refine certLucas 34 4713999233 3 [(2, 7), (47, 1), (733, 1), (1069, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_47
  · exact P_733
  · exact P_1069

private theorem P_1747 : Nat.Prime 1747 := trialPrime_sound (by decide +kernel)

private theorem P_3919 : Nat.Prime 3919 := trialPrime_sound (by decide +kernel)

private theorem P_41078959 : Nat.Prime 41078959 := by
  refine certLucas 27 41078959 3 [(2, 1), (3, 1), (1747, 1), (3919, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_1747
  · exact P_3919

private theorem P_2218263787 : Nat.Prime 2218263787 := by
  refine certLucas 33 2218263787 2 [(2, 1), (3, 3), (41078959, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_41078959

private theorem P_193597 : Nat.Prime 193597 := by
  refine certLucas 19 193597 2 [(2, 2), (3, 1), (13, 1), (17, 1), (73, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_13
  · exact P_17
  · exact P_73

private theorem P_5501 : Nat.Prime 5501 := trialPrime_sound (by decide +kernel)

private theorem P_1103 : Nat.Prime 1103 := trialPrime_sound (by decide +kernel)

private theorem P_1699 : Nat.Prime 1699 := trialPrime_sound (by decide +kernel)

private theorem P_26235959 : Nat.Prime 26235959 := by
  refine certLucas 26 26235959 17 [(2, 1), (7, 1), (1103, 1), (1699, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_7
  · exact P_1103
  · exact P_1699

private theorem P_1151 : Nat.Prime 1151 := trialPrime_sound (by decide +kernel)

private theorem P_60310099 : Nat.Prime 60310099 := by
  refine certLucas 27 60310099 3 [(2, 1), (3, 2), (41, 1), (71, 1), (1151, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_41
  · exact P_71
  · exact P_1151

private theorem P_385473995662444086480127 : Nat.Prime 385473995662444086480127 := by
  refine certLucas 80 385473995662444086480127 3 [(2, 1), (3, 1), (11, 2), (61, 1), (5501, 1), (26235959, 1), (60310099, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_11
  · exact P_61
  · exact P_5501
  · exact P_26235959
  · exact P_60310099

private theorem P_895519309659146253723517761829 : Nat.Prime 895519309659146253723517761829 := by
  refine certLucas 101 895519309659146253723517761829 2 [(2, 2), (3, 1), (193597, 1), (385473995662444086480127, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_193597
  · exact P_385473995662444086480127

private theorem P_1442197588057865623227376780315823711743099 : Nat.Prime 1442197588057865623227376780315823711743099 := by
  refine certLucas 142 1442197588057865623227376780315823711743099 3 [(2, 1), (3, 1), (11, 2), (2218263787, 1), (895519309659146253723517761829, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_11
  · exact P_2218263787
  · exact P_895519309659146253723517761829

set_option maxHeartbeats 4000000 in
private theorem P_12419612272955106811356207991726829826708946646468147276038541 : Nat.Prime 12419612272955106811356207991726829826708946646468147276038541 := by
  refine certLucas 204 12419612272955106811356207991726829826708946646468147276038541 2 [(2, 2), (5, 1), (19, 2), (421, 1), (601, 1), (4713999233, 1), (1442197588057865623227376780315823711743099, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_19
  · exact P_421
  · exact P_601
  · exact P_4713999233
  · exact P_1442197588057865623227376780315823711743099

private theorem P_7013 : Nat.Prime 7013 := trialPrime_sound (by decide +kernel)

private theorem P_12641 : Nat.Prime 12641 := trialPrime_sound (by decide +kernel)

private theorem P_24859 : Nat.Prime 24859 := trialPrime_sound (by decide +kernel)

private theorem P_696053 : Nat.Prime 696053 := by
  refine certLucas 21 696053 2 [(2, 2), (7, 1), (24859, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_7
  · exact P_24859

private theorem P_148921 : Nat.Prime 148921 := by
  refine certLucas 19 148921 13 [(2, 3), (3, 1), (5, 1), (17, 1), (73, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_17
  · exact P_73

private theorem P_5361157 : Nat.Prime 5361157 := by
  refine certLucas 24 5361157 2 [(2, 2), (3, 2), (148921, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_148921

private theorem P_1187 : Nat.Prime 1187 := trialPrime_sound (by decide +kernel)

private theorem P_1373 : Nat.Prime 1373 := trialPrime_sound (by decide +kernel)

private theorem P_2649975127 : Nat.Prime 2649975127 := by
  refine certLucas 33 2649975127 5 [(2, 1), (3, 1), (271, 1), (1187, 1), (1373, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_271
  · exact P_1187
  · exact P_1373

private theorem P_1321 : Nat.Prime 1321 := trialPrime_sound (by decide +kernel)

private theorem P_14266801 : Nat.Prime 14266801 := by
  refine certLucas 25 14266801 7 [(2, 4), (3, 3), (5, 2), (1321, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_1321

private theorem P_829 : Nat.Prime 829 := trialPrime_sound (by decide +kernel)

private theorem P_991 : Nat.Prime 991 := trialPrime_sound (by decide +kernel)

private theorem P_13829 : Nat.Prime 13829 := trialPrime_sound (by decide +kernel)

private theorem P_22722125663 : Nat.Prime 22722125663 := by
  refine certLucas 36 22722125663 5 [(2, 1), (829, 1), (991, 1), (13829, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_829
  · exact P_991
  · exact P_13829

private theorem P_1553 : Nat.Prime 1553 := trialPrime_sound (by decide +kernel)

private theorem P_4373 : Nat.Prime 4373 := trialPrime_sound (by decide +kernel)

private theorem P_7390544159099 : Nat.Prime 7390544159099 := by
  refine certLucas 44 7390544159099 2 [(2, 1), (509, 1), (1069, 1), (1553, 1), (4373, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_509
  · exact P_1069
  · exact P_1553
  · exact P_4373

private theorem P_1581339952634094833 : Nat.Prime 1581339952634094833 := by
  refine certLucas 62 1581339952634094833 3 [(2, 4), (43, 1), (311, 1), (7390544159099, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_43
  · exact P_311
  · exact P_7390544159099

private theorem P_3821 : Nat.Prime 3821 := trialPrime_sound (by decide +kernel)

private theorem P_213977 : Nat.Prime 213977 := by
  refine certLucas 19 213977 5 [(2, 3), (7, 1), (3821, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_7
  · exact P_3821

private theorem P_71896273 : Nat.Prime 71896273 := by
  refine certLucas 28 71896273 10 [(2, 4), (3, 1), (7, 1), (213977, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_7
  · exact P_213977

private theorem P_1249 : Nat.Prime 1249 := trialPrime_sound (by decide +kernel)

private theorem P_240569891 : Nat.Prime 240569891 := by
  refine certLucas 29 240569891 2 [(2, 1), (5, 1), (11, 1), (17, 1), (103, 1), (1249, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_11
  · exact P_17
  · exact P_103
  · exact P_1249

private theorem P_1142225842469 : Nat.Prime 1142225842469 := by
  refine certLucas 42 1142225842469 2 [(2, 2), (1187, 1), (240569891, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_1187
  · exact P_240569891

private theorem P_816947477366176257032077 : Nat.Prime 816947477366176257032077 := by
  refine certLucas 81 816947477366176257032077 6 [(2, 2), (3, 1), (829, 1), (71896273, 1), (1142225842469, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_829
  · exact P_71896273
  · exact P_1142225842469

private theorem P_4723 : Nat.Prime 4723 := trialPrime_sound (by decide +kernel)

private theorem P_44641 : Nat.Prime 44641 := trialPrime_sound (by decide +kernel)

private theorem P_18975549871 : Nat.Prime 18975549871 := by
  refine certLucas 36 18975549871 6 [(2, 1), (3, 2), (5, 1), (4723, 1), (44641, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_4723
  · exact P_44641

private theorem P_227706598453 : Nat.Prime 227706598453 := by
  refine certLucas 39 227706598453 5 [(2, 2), (3, 1), (18975549871, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_18975549871

private theorem P_4987 : Nat.Prime 4987 := trialPrime_sound (by decide +kernel)

private theorem P_10253 : Nat.Prime 10253 := trialPrime_sound (by decide +kernel)

private theorem P_246073 : Nat.Prime 246073 := by
  refine certLucas 19 246073 5 [(2, 3), (3, 1), (10253, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_10253

private theorem P_179 : Nat.Prime 179 := trialPrime_sound (by decide +kernel)

private theorem P_997 : Nat.Prime 997 := trialPrime_sound (by decide +kernel)

private theorem P_5393 : Nat.Prime 5393 := trialPrime_sound (by decide +kernel)

private theorem P_679519 : Nat.Prime 679519 := by
  refine certLucas 21 679519 3 [(2, 1), (3, 2), (7, 1), (5393, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_7
  · exact P_5393

private theorem P_1096743667 : Nat.Prime 1096743667 := by
  refine certLucas 32 1096743667 3 [(2, 1), (3, 1), (269, 1), (679519, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_269
  · exact P_679519

private theorem P_391456330087643 : Nat.Prime 391456330087643 := by
  refine certLucas 50 391456330087643 2 [(2, 1), (179, 1), (997, 1), (1096743667, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_179
  · exact P_997
  · exact P_1096743667

private theorem P_528420110605865878628572301 : Nat.Prime 528420110605865878628572301 := by
  refine certLucas 90 528420110605865878628572301 3 [(2, 2), (5, 2), (11, 1), (4987, 1), (246073, 1), (391456330087643, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_11
  · exact P_4987
  · exact P_246073
  · exact P_391456330087643

private theorem P_491665201273120804429450949024504758700411657 : Nat.Prime 491665201273120804429450949024504758700411657 := by
  refine certLucas 150 491665201273120804429450949024504758700411657 3 [(2, 3), (7, 1), (131, 1), (557, 1), (227706598453, 1), (528420110605865878628572301, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_7
  · exact P_131
  · exact P_557
  · exact P_227706598453
  · exact P_528420110605865878628572301

set_option maxHeartbeats 4000000 in
private theorem P_19031690424983301115072593917614430984191183874148842593908990985341948977969472448850430532651431472207458331 : Nat.Prime 19031690424983301115072593917614430984191183874148842593908990985341948977969472448850430532651431472207458331 := by
  refine certLucas 365 19031690424983301115072593917614430984191183874148842593908990985341948977969472448850430532651431472207458331 3 [(2, 1), (3, 2), (5, 1), (13, 1), (79, 1), (14266801, 1), (22722125663, 1), (1581339952634094833, 1), (816947477366176257032077, 1), (491665201273120804429450949024504758700411657, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_13
  · exact P_79
  · exact P_14266801
  · exact P_22722125663
  · exact P_1581339952634094833
  · exact P_816947477366176257032077
  · exact P_491665201273120804429450949024504758700411657

set_option maxHeartbeats 4000000 in
private theorem P_13947987363248722088645416541522772029244355071628251354604354611648346348698106146125930112640333544617781580049783990652101588039887821698277 : Nat.Prime 13947987363248722088645416541522772029244355071628251354604354611648346348698106146125930112640333544617781580049783990652101588039887821698277 := by
  refine certLucas 474 13947987363248722088645416541522772029244355071628251354604354611648346348698106146125930112640333544617781580049783990652101588039887821698277 2 [(2, 2), (11, 1), (19, 1), (7013, 1), (12641, 1), (696053, 1), (5361157, 1), (2649975127, 1), (19031690424983301115072593917614430984191183874148842593908990985341948977969472448850430532651431472207458331, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_11
  · exact P_19
  · exact P_7013
  · exact P_12641
  · exact P_696053
  · exact P_5361157
  · exact P_2649975127
  · exact P_19031690424983301115072593917614430984191183874148842593908990985341948977969472448850430532651431472207458331

private theorem P_2621 : Nat.Prime 2621 := trialPrime_sound (by decide +kernel)

private theorem P_149341 : Nat.Prime 149341 := by
  refine certLucas 19 149341 2 [(2, 2), (3, 1), (5, 1), (19, 1), (131, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_19
  · exact P_131

private theorem P_1031 : Nat.Prime 1031 := trialPrime_sound (by decide +kernel)

private theorem P_2901110281 : Nat.Prime 2901110281 := by
  refine certLucas 33 2901110281 7 [(2, 3), (3, 1), (5, 1), (131, 1), (179, 1), (1031, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_131
  · exact P_179
  · exact P_1031

private theorem P_2719 : Nat.Prime 2719 := trialPrime_sound (by decide +kernel)

private theorem P_22627519 : Nat.Prime 22627519 := by
  refine certLucas 26 22627519 6 [(2, 1), (3, 1), (19, 1), (73, 1), (2719, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_19
  · exact P_73
  · exact P_2719

private theorem P_414988698461 : Nat.Prime 414988698461 := by
  refine certLucas 40 414988698461 2 [(2, 2), (5, 1), (7, 1), (131, 1), (22627519, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_7
  · exact P_131
  · exact P_22627519

private theorem P_2707 : Nat.Prime 2707 := trialPrime_sound (by decide +kernel)

private theorem P_2027 : Nat.Prime 2027 := trialPrime_sound (by decide +kernel)

private theorem P_514859 : Nat.Prime 514859 := by
  refine certLucas 20 514859 2 [(2, 1), (127, 1), (2027, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_127
  · exact P_2027

private theorem P_5477332620091 : Nat.Prime 5477332620091 := by
  refine certLucas 44 5477332620091 12 [(2, 1), (3, 1), (5, 1), (131, 1), (2707, 1), (514859, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_131
  · exact P_2707
  · exact P_514859

private theorem P_19219 : Nat.Prime 19219 := trialPrime_sound (by decide +kernel)

private theorem P_72277 : Nat.Prime 72277 := trialPrime_sound (by decide +kernel)

private theorem P_289109 : Nat.Prime 289109 := by
  refine certLucas 20 289109 2 [(2, 2), (72277, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact P_2
  · exact P_72277

private theorem P_480405122406661 : Nat.Prime 480405122406661 := by
  refine certLucas 50 480405122406661 14 [(2, 2), (3, 1), (5, 1), (11, 1), (131, 1), (19219, 1), (289109, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_11
  · exact P_131
  · exact P_19219
  · exact P_289109

private theorem P_9901 : Nat.Prime 9901 := trialPrime_sound (by decide +kernel)

private theorem P_19801 : Nat.Prime 19801 := trialPrime_sound (by decide +kernel)

private theorem P_24571 : Nat.Prime 24571 := trialPrime_sound (by decide +kernel)

private theorem P_1066340417491710595814572169 : Nat.Prime 1066340417491710595814572169 := by
  refine certLucas 91 1066340417491710595814572169 3 [(2, 3), (11, 1), (89, 1), (131, 1), (199, 1), (521, 1), (2081, 1), (9901, 1), (19801, 1), (24571, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_11
  · exact P_89
  · exact P_131
  · exact P_199
  · exact P_521
  · exact P_2081
  · exact P_9901
  · exact P_19801
  · exact P_24571

private theorem P_1217 : Nat.Prime 1217 := trialPrime_sound (by decide +kernel)

private theorem P_22397 : Nat.Prime 22397 := trialPrime_sound (by decide +kernel)

private theorem P_2179 : Nat.Prime 2179 := trialPrime_sound (by decide +kernel)

private theorem P_31391 : Nat.Prime 31391 := trialPrime_sound (by decide +kernel)

private theorem P_2134589 : Nat.Prime 2134589 := by
  refine certLucas 23 2134589 2 [(2, 2), (17, 1), (31391, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_17
  · exact P_31391

private theorem P_3001 : Nat.Prime 3001 := trialPrime_sound (by decide +kernel)

private theorem P_31193 : Nat.Prime 31193 := trialPrime_sound (by decide +kernel)

private theorem P_1463127316591 : Nat.Prime 1463127316591 := by
  refine certLucas 42 1463127316591 13 [(2, 1), (3, 1), (5, 1), (521, 1), (3001, 1), (31193, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_521
  · exact P_3001
  · exact P_31193

private theorem P_21987155348186449336961 : Nat.Prime 21987155348186449336961 := by
  refine certLucas 76 21987155348186449336961 3 [(2, 7), (5, 1), (11, 1), (2134589, 1), (1463127316591, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_11
  · exact P_2134589
  · exact P_1463127316591

private theorem P_8009787363234292090826112968497 : Nat.Prime 8009787363234292090826112968497 := by
  refine certLucas 104 8009787363234292090826112968497 7 [(2, 4), (3, 5), (43, 1), (2179, 1), (21987155348186449336961, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_43
  · exact P_2179
  · exact P_21987155348186449336961

private theorem P_197197788140611781209503311338276667637976401152221 : Nat.Prime 197197788140611781209503311338276667637976401152221 := by
  refine certLucas 169 197197788140611781209503311338276667637976401152221 2 [(2, 2), (3, 1), (5, 1), (13, 1), (17, 2), (73, 1), (131, 1), (419, 1), (1217, 1), (22397, 1), (8009787363234292090826112968497, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_13
  · exact P_17
  · exact P_73
  · exact P_131
  · exact P_419
  · exact P_1217
  · exact P_22397
  · exact P_8009787363234292090826112968497

private theorem P_5685409429881978264051189958530450429753391663473961961 : Nat.Prime 5685409429881978264051189958530450429753391663473961961 := by
  refine certLucas 183 5685409429881978264051189958530450429753391663473961961 3 [(2, 3), (5, 1), (11, 1), (89, 1), (131, 1), (199, 1), (521, 1), (2081, 1), (9901, 1), (19801, 1), (24571, 1), (1066340417491710595814572169, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_11
  · exact P_89
  · exact P_131
  · exact P_199
  · exact P_521
  · exact P_2081
  · exact P_9901
  · exact P_19801
  · exact P_24571
  · exact P_1066340417491710595814572169

private theorem P_40519 : Nat.Prime 40519 := trialPrime_sound (by decide +kernel)

private theorem P_425801 : Nat.Prime 425801 := by
  refine certLucas 20 425801 6 [(2, 3), (5, 2), (2129, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_2129

private theorem P_313 : Nat.Prime 313 := trialPrime_sound (by decide +kernel)

private theorem P_1632781 : Nat.Prime 1632781 := by
  refine certLucas 22 1632781 6 [(2, 2), (3, 2), (5, 1), (47, 1), (193, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_47
  · exact P_193

private theorem P_6730323283 : Nat.Prime 6730323283 := by
  refine certLucas 34 6730323283 14 [(2, 1), (3, 2), (229, 1), (1632781, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_229
  · exact P_1632781

private theorem P_269212931321 : Nat.Prime 269212931321 := by
  refine certLucas 39 269212931321 7 [(2, 3), (5, 1), (6730323283, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_6730323283

private theorem P_113250342244667713 : Nat.Prime 113250342244667713 := by
  refine certLucas 58 113250342244667713 5 [(2, 6), (3, 1), (7, 1), (313, 1), (269212931321, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_7
  · exact P_313
  · exact P_269212931321

private theorem P_739 : Nat.Prime 739 := trialPrime_sound (by decide +kernel)

private theorem P_424187 : Nat.Prime 424187 := by
  refine certLucas 20 424187 2 [(2, 1), (7, 1), (41, 1), (739, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_7
  · exact P_41
  · exact P_739

private theorem P_71887 : Nat.Prime 71887 := trialPrime_sound (by decide +kernel)

private theorem P_15280387 : Nat.Prime 15280387 := by
  refine certLucas 25 15280387 3 [(2, 1), (3, 1), (11, 1), (127, 1), (1823, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_11
  · exact P_127
  · exact P_1823

private theorem P_91682323 : Nat.Prime 91682323 := by
  refine certLucas 28 91682323 2 [(2, 1), (3, 1), (15280387, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_15280387

private theorem P_228733 : Nat.Prime 228733 := by
  refine certLucas 19 228733 2 [(2, 2), (3, 1), (7, 2), (389, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_7
  · exact P_389

private theorem P_509159659 : Nat.Prime 509159659 := by
  refine certLucas 30 509159659 3 [(2, 1), (3, 1), (7, 1), (53, 1), (228733, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_7
  · exact P_53
  · exact P_228733

private theorem P_1483 : Nat.Prime 1483 := trialPrime_sound (by decide +kernel)

private theorem P_3119 : Nat.Prime 3119 := trialPrime_sound (by decide +kernel)

private theorem P_7187991259 : Nat.Prime 7187991259 := by
  refine certLucas 34 7187991259 3 [(2, 1), (3, 1), (7, 1), (37, 1), (1483, 1), (3119, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_7
  · exact P_37
  · exact P_1483
  · exact P_3119

private theorem P_5483092928998335664331677403451223 : Nat.Prime 5483092928998335664331677403451223 := by
  refine certLucas 114 5483092928998335664331677403451223 5 [(2, 1), (3, 3), (23, 1), (59, 1), (223, 1), (91682323, 1), (509159659, 1), (7187991259, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_23
  · exact P_59
  · exact P_223
  · exact P_91682323
  · exact P_509159659
  · exact P_7187991259

private theorem P_4729957216642840270821735522022776813613 : Nat.Prime 4729957216642840270821735522022776813613 := by
  refine certLucas 133 4729957216642840270821735522022776813613 2 [(2, 2), (3, 1), (71887, 1), (5483092928998335664331677403451223, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_71887
  · exact P_5483092928998335664331677403451223

private theorem P_36114954513409376747263071465844961308249037359 : Nat.Prime 36114954513409376747263071465844961308249037359 := by
  refine certLucas 156 36114954513409376747263071465844961308249037359 3 [(2, 1), (3, 2), (424187, 1), (4729957216642840270821735522022776813613, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_424187
  · exact P_4729957216642840270821735522022776813613

private theorem P_1011218726375462548923366001043658916630973046053 : Nat.Prime 1011218726375462548923366001043658916630973046053 := by
  refine certLucas 161 1011218726375462548923366001043658916630973046053 3 [(2, 2), (7, 1), (36114954513409376747263071465844961308249037359, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_7
  · exact P_36114954513409376747263071465844961308249037359

set_option maxHeartbeats 4000000 in
private theorem P_31060079569208377514122294198026973414306830592884457560395953893681595228694521 : Nat.Prime 31060079569208377514122294198026973414306830592884457560395953893681595228694521 := by
  refine certLucas 266 31060079569208377514122294198026973414306830592884457560395953893681595228694521 7 [(2, 3), (3, 1), (5, 1), (131, 1), (40519, 1), (425801, 1), (113250342244667713, 1), (1011218726375462548923366001043658916630973046053, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_131
  · exact P_40519
  · exact P_425801
  · exact P_113250342244667713
  · exact P_1011218726375462548923366001043658916630973046053

private theorem P_4729 : Nat.Prime 4729 := trialPrime_sound (by decide +kernel)

private theorem P_15761 : Nat.Prime 15761 := trialPrime_sound (by decide +kernel)

private theorem P_197 : Nat.Prime 197 := trialPrime_sound (by decide +kernel)

private theorem P_25795969 : Nat.Prime 25795969 := by
  refine certLucas 26 25795969 7 [(2, 7), (3, 1), (11, 1), (31, 1), (197, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_11
  · exact P_31
  · exact P_197

private theorem P_547 : Nat.Prime 547 := trialPrime_sound (by decide +kernel)

private theorem P_1487 : Nat.Prime 1487 := trialPrime_sound (by decide +kernel)

private theorem P_2909 : Nat.Prime 2909 := trialPrime_sound (by decide +kernel)

private theorem P_227150265697 : Nat.Prime 227150265697 := by
  refine certLucas 39 227150265697 5 [(2, 5), (3, 1), (547, 1), (1487, 1), (2909, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_547
  · exact P_1487
  · exact P_2909

private theorem P_3923 : Nat.Prime 3923 := trialPrime_sound (by decide +kernel)

private theorem P_22221540969737 : Nat.Prime 22221540969737 := by
  refine certLucas 46 22221540969737 3 [(2, 3), (17, 2), (43, 1), (227, 1), (251, 1), (3923, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_17
  · exact P_43
  · exact P_227
  · exact P_251
  · exact P_3923

private theorem P_27673 : Nat.Prime 27673 := trialPrime_sound (by decide +kernel)

private theorem P_6445370525529421 : Nat.Prime 6445370525529421 := by
  refine certLucas 54 6445370525529421 2 [(2, 2), (3, 4), (5, 1), (191, 1), (197, 1), (3821, 1), (27673, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_191
  · exact P_197
  · exact P_3821
  · exact P_27673

private theorem P_3559 : Nat.Prime 3559 := trialPrime_sound (by decide +kernel)

private theorem P_2534009 : Nat.Prime 2534009 := by
  refine certLucas 23 2534009 3 [(2, 3), (89, 1), (3559, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_89
  · exact P_3559

private theorem P_81088289 : Nat.Prime 81088289 := by
  refine certLucas 28 81088289 3 [(2, 5), (2534009, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact P_2
  · exact P_2534009

private theorem P_162176579 : Nat.Prime 162176579 := by
  refine certLucas 29 162176579 2 [(2, 1), (81088289, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact P_2
  · exact P_81088289

private theorem P_20238150224323729 : Nat.Prime 20238150224323729 := by
  refine certLucas 56 20238150224323729 7 [(2, 4), (3, 2), (53, 1), (83, 1), (197, 1), (162176579, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_53
  · exact P_83
  · exact P_197
  · exact P_162176579

private theorem P_12821 : Nat.Prime 12821 := trialPrime_sound (by decide +kernel)

private theorem P_13463 : Nat.Prime 13463 := trialPrime_sound (by decide +kernel)

private theorem P_1478910551 : Nat.Prime 1478910551 := by
  refine certLucas 32 1478910551 51 [(2, 1), (5, 2), (13, 3), (13463, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_13
  · exact P_13463

private theorem P_2957821103 : Nat.Prime 2957821103 := by
  refine certLucas 33 2957821103 5 [(2, 1), (1478910551, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact P_2
  · exact P_1478910551

private theorem P_151688897446253 : Nat.Prime 151688897446253 := by
  refine certLucas 49 151688897446253 2 [(2, 2), (12821, 1), (2957821103, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_12821
  · exact P_2957821103

private theorem P_303377794892507 : Nat.Prime 303377794892507 := by
  refine certLucas 50 303377794892507 2 [(2, 1), (151688897446253, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact P_2
  · exact P_151688897446253

private theorem P_717185107125886549 : Nat.Prime 717185107125886549 := by
  refine certLucas 61 717185107125886549 2 [(2, 2), (3, 1), (197, 1), (303377794892507, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_197
  · exact P_303377794892507

private theorem P_1087 : Nat.Prime 1087 := trialPrime_sound (by decide +kernel)

private theorem P_8179 : Nat.Prime 8179 := trialPrime_sound (by decide +kernel)

private theorem P_867007 : Nat.Prime 867007 := by
  refine certLucas 21 867007 3 [(2, 1), (3, 2), (7, 2), (983, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_7
  · exact P_983

private theorem P_8670071 : Nat.Prime 8670071 := by
  refine certLucas 25 8670071 7 [(2, 1), (5, 1), (867007, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_867007

private theorem P_4155639346472501897 : Nat.Prime 4155639346472501897 := by
  refine certLucas 63 4155639346472501897 3 [(2, 3), (23, 1), (293, 1), (1087, 1), (8179, 1), (8670071, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_23
  · exact P_293
  · exact P_1087
  · exact P_8179
  · exact P_8670071

private theorem P_2579 : Nat.Prime 2579 := trialPrime_sound (by decide +kernel)

private theorem P_5230213 : Nat.Prime 5230213 := by
  refine certLucas 24 5230213 6 [(2, 2), (3, 1), (13, 2), (2579, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_13
  · exact P_2579

private theorem P_277421 : Nat.Prime 277421 := by
  refine certLucas 20 277421 2 [(2, 2), (5, 1), (11, 1), (13, 1), (97, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_11
  · exact P_13
  · exact P_97

private theorem P_44768788352269 : Nat.Prime 44768788352269 := by
  refine certLucas 47 44768788352269 6 [(2, 2), (3, 1), (29, 1), (37, 1), (83, 1), (151, 1), (277421, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_29
  · exact P_37
  · exact P_83
  · exact P_151
  · exact P_277421

private theorem P_6556208367360005292317 : Nat.Prime 6556208367360005292317 := by
  refine certLucas 74 6556208367360005292317 2 [(2, 2), (7, 1), (5230213, 1), (44768788352269, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_7
  · exact P_5230213
  · exact P_44768788352269

private theorem P_2795501 : Nat.Prime 2795501 := by
  refine certLucas 23 2795501 2 [(2, 2), (5, 3), (5591, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_5591

private theorem P_1279 : Nat.Prime 1279 := trialPrime_sound (by decide +kernel)

private theorem P_1453 : Nat.Prime 1453 := trialPrime_sound (by decide +kernel)

private theorem P_7433549 : Nat.Prime 7433549 := by
  refine certLucas 24 7433549 2 [(2, 2), (1279, 1), (1453, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_1279
  · exact P_1453

private theorem P_179792831172699949 : Nat.Prime 179792831172699949 := by
  refine certLucas 59 179792831172699949 6 [(2, 2), (3, 1), (7, 1), (103, 1), (2795501, 1), (7433549, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_7
  · exact P_103
  · exact P_2795501
  · exact P_7433549

private theorem P_10093 : Nat.Prime 10093 := trialPrime_sound (by decide +kernel)

private theorem P_100931 : Nat.Prime 100931 := by
  refine certLucas 18 100931 2 [(2, 1), (5, 1), (10093, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_10093

private theorem P_659 : Nat.Prime 659 := trialPrime_sound (by decide +kernel)

private theorem P_683 : Nat.Prime 683 := trialPrime_sound (by decide +kernel)

private theorem P_4638937 : Nat.Prime 4638937 := by
  refine certLucas 24 4638937 5 [(2, 3), (3, 1), (283, 1), (683, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_283
  · exact P_683

private theorem P_96633650257631 : Nat.Prime 96633650257631 := by
  refine certLucas 48 96633650257631 7 [(2, 1), (5, 1), (29, 1), (109, 1), (659, 1), (4638937, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_29
  · exact P_109
  · exact P_659
  · exact P_4638937

private theorem P_936319771598683628257 : Nat.Prime 936319771598683628257 := by
  refine certLucas 71 936319771598683628257 5 [(2, 5), (3, 1), (100931, 1), (96633650257631, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_100931
  · exact P_96633650257631

private theorem P_15918569172424565344075680728122279296922081 : Nat.Prime 15918569172424565344075680728122279296922081 := by
  refine certLucas 145 15918569172424565344075680728122279296922081 21 [(2, 5), (3, 1), (5, 1), (197, 1), (179792831172699949, 1), (936319771598683628257, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_197
  · exact P_179792831172699949
  · exact P_936319771598683628257

private theorem P_228707 : Nat.Prime 228707 := by
  refine certLucas 19 228707 2 [(2, 1), (173, 1), (661, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_173
  · exact P_661

private theorem P_6397 : Nat.Prime 6397 := trialPrime_sound (by decide +kernel)

private theorem P_1637633 : Nat.Prime 1637633 := by
  refine certLucas 22 1637633 3 [(2, 8), (6397, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact P_2
  · exact P_6397

private theorem P_32089 : Nat.Prime 32089 := trialPrime_sound (by decide +kernel)

private theorem P_962671 : Nat.Prime 962671 := by
  refine certLucas 21 962671 13 [(2, 1), (3, 1), (5, 1), (32089, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_32089

private theorem P_4717087901 : Nat.Prime 4717087901 := by
  refine certLucas 34 4717087901 2 [(2, 2), (5, 2), (7, 2), (962671, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_7
  · exact P_962671

private theorem P_459350019799381 : Nat.Prime 459350019799381 := by
  refine certLucas 50 459350019799381 10 [(2, 2), (3, 2), (5, 1), (541, 1), (4717087901, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_541
  · exact P_4717087901

private theorem P_3181 : Nat.Prime 3181 := trialPrime_sound (by decide +kernel)

private theorem P_523 : Nat.Prime 523 := trialPrime_sound (by decide +kernel)

private theorem P_2699 : Nat.Prime 2699 := trialPrime_sound (by decide +kernel)

private theorem P_494051951 : Nat.Prime 494051951 := by
  refine certLucas 30 494051951 19 [(2, 1), (5, 2), (7, 1), (523, 1), (2699, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_7
  · exact P_523
  · exact P_2699

private theorem P_169831 : Nat.Prime 169831 := by
  refine certLucas 19 169831 7 [(2, 1), (3, 3), (5, 1), (17, 1), (37, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_17
  · exact P_37

private theorem P_185455453 : Nat.Prime 185455453 := by
  refine certLucas 29 185455453 5 [(2, 2), (3, 1), (7, 1), (13, 1), (169831, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_7
  · exact P_13
  · exact P_169831

private theorem P_1633123315494343 : Nat.Prime 1633123315494343 := by
  refine certLucas 52 1633123315494343 3 [(2, 1), (3, 2), (7, 1), (47, 1), (1487, 1), (185455453, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_7
  · exact P_47
  · exact P_1487
  · exact P_185455453

private theorem P_17021 : Nat.Prime 17021 := trialPrime_sound (by decide +kernel)

private theorem P_13411 : Nat.Prime 13411 := trialPrime_sound (by decide +kernel)

private theorem P_160933 : Nat.Prime 160933 := by
  refine certLucas 19 160933 2 [(2, 2), (3, 1), (13411, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_13411

private theorem P_11923 : Nat.Prime 11923 := trialPrime_sound (by decide +kernel)

private theorem P_548459 : Nat.Prime 548459 := by
  refine certLucas 21 548459 2 [(2, 1), (23, 1), (11923, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_23
  · exact P_11923

private theorem P_29616787 : Nat.Prime 29616787 := by
  refine certLucas 26 29616787 2 [(2, 1), (3, 3), (548459, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_548459

private theorem P_925502579146312554929 : Nat.Prime 925502579146312554929 := by
  refine certLucas 71 925502579146312554929 3 [(2, 4), (23, 1), (31, 1), (17021, 1), (160933, 1), (29616787, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_23
  · exact P_31
  · exact P_17021
  · exact P_160933
  · exact P_29616787

private theorem P_172709051379837900559633587086572701631387266536935957 : Nat.Prime 172709051379837900559633587086572701631387266536935957 := by
  refine certLucas 178 172709051379837900559633587086572701631387266536935957 6 [(2, 2), (3, 1), (73, 1), (83, 1), (3181, 1), (494051951, 1), (1633123315494343, 1), (925502579146312554929, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_73
  · exact P_83
  · exact P_3181
  · exact P_494051951
  · exact P_1633123315494343
  · exact P_925502579146312554929

set_option maxHeartbeats 4000000 in
private theorem P_289119720205552467941526757798786019090981534080813186088744763255131499647293579586449 : Nat.Prime 289119720205552467941526757798786019090981534080813186088744763255131499647293579586449 := by
  refine certLucas 289 289119720205552467941526757798786019090981534080813186088744763255131499647293579586449 13 [(2, 4), (3, 2), (7, 3), (197, 1), (228707, 1), (1637633, 1), (459350019799381, 1), (172709051379837900559633587086572701631387266536935957, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_7
  · exact P_197
  · exact P_228707
  · exact P_1637633
  · exact P_459350019799381
  · exact P_172709051379837900559633587086572701631387266536935957

private theorem P_375103 : Nat.Prime 375103 := by
  refine certLucas 20 375103 5 [(2, 1), (3, 2), (7, 1), (13, 1), (229, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_7
  · exact P_13
  · exact P_229

private theorem P_1500413 : Nat.Prime 1500413 := by
  refine certLucas 22 1500413 2 [(2, 2), (375103, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact P_2
  · exact P_375103

private theorem P_18004957 : Nat.Prime 18004957 := by
  refine certLucas 26 18004957 2 [(2, 2), (3, 1), (1500413, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_1500413

private theorem P_111120760997933 : Nat.Prime 111120760997933 := by
  refine certLucas 48 111120760997933 2 [(2, 2), (7, 1), (227, 1), (971, 1), (18004957, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_7
  · exact P_227
  · exact P_971
  · exact P_18004957

private theorem P_17886219931749291547 : Nat.Prime 17886219931749291547 := by
  refine certLucas 65 17886219931749291547 2 [(2, 1), (3, 1), (139, 1), (193, 1), (111120760997933, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_139
  · exact P_193
  · exact P_111120760997933

private theorem P_3583 : Nat.Prime 3583 := trialPrime_sound (by decide +kernel)

private theorem P_50461 : Nat.Prime 50461 := trialPrime_sound (by decide +kernel)

private theorem P_262049 : Nat.Prime 262049 := by
  refine certLucas 19 262049 3 [(2, 5), (19, 1), (431, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_19
  · exact P_431

private theorem P_524099 : Nat.Prime 524099 := by
  refine certLucas 20 524099 2 [(2, 1), (262049, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact P_2
  · exact P_262049

private theorem P_16771169 : Nat.Prime 16771169 := by
  refine certLucas 25 16771169 3 [(2, 5), (524099, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact P_2
  · exact P_524099

private theorem P_33542339 : Nat.Prime 33542339 := by
  refine certLucas 26 33542339 2 [(2, 1), (16771169, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact P_2
  · exact P_16771169

private theorem P_268338713 : Nat.Prime 268338713 := by
  refine certLucas 29 268338713 3 [(2, 3), (33542339, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact P_2
  · exact P_33542339

private theorem P_127015182241080567743 : Nat.Prime 127015182241080567743 := by
  refine certLucas 68 127015182241080567743 10 [(2, 1), (7, 1), (11, 1), (17, 1), (3583, 1), (50461, 1), (268338713, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_7
  · exact P_11
  · exact P_17
  · exact P_3583
  · exact P_50461
  · exact P_268338713

private theorem P_254030364482161135487 : Nat.Prime 254030364482161135487 := by
  refine certLucas 69 254030364482161135487 5 [(2, 1), (127015182241080567743, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact P_2
  · exact P_127015182241080567743

private theorem P_117679 : Nat.Prime 117679 := by
  refine certLucas 18 117679 3 [(2, 1), (3, 1), (11, 1), (1783, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_11
  · exact P_1783

private theorem P_81637 : Nat.Prime 81637 := trialPrime_sound (by decide +kernel)

private theorem P_326549 : Nat.Prime 326549 := by
  refine certLucas 20 326549 2 [(2, 2), (81637, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact P_2
  · exact P_81637

private theorem P_1181 : Nat.Prime 1181 := trialPrime_sound (by decide +kernel)

private theorem P_7927 : Nat.Prime 7927 := trialPrime_sound (by decide +kernel)

private theorem P_1398501189209 : Nat.Prime 1398501189209 := by
  refine certLucas 42 1398501189209 3 [(2, 3), (71, 1), (263, 1), (1181, 1), (7927, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_71
  · exact P_263
  · exact P_1181
  · exact P_7927

private theorem P_44034971 : Nat.Prime 44034971 := by
  refine certLucas 27 44034971 2 [(2, 1), (5, 1), (7, 1), (19, 1), (113, 1), (293, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_7
  · exact P_19
  · exact P_113
  · exact P_293

private theorem P_5322859224539 : Nat.Prime 5322859224539 := by
  refine certLucas 44 5322859224539 2 [(2, 1), (19, 1), (3181, 1), (44034971, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_19
  · exact P_3181
  · exact P_44034971

private theorem P_10607 : Nat.Prime 10607 := trialPrime_sound (by decide +kernel)

private theorem P_51169 : Nat.Prime 51169 := trialPrime_sound (by decide +kernel)

private theorem P_1085499167 : Nat.Prime 1085499167 := by
  refine certLucas 32 1085499167 5 [(2, 1), (10607, 1), (51169, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_10607
  · exact P_51169

private theorem P_5616372690059 : Nat.Prime 5616372690059 := by
  refine certLucas 44 5616372690059 2 [(2, 1), (13, 1), (199, 1), (1085499167, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_13
  · exact P_199
  · exact P_1085499167

private theorem P_16937 : Nat.Prime 16937 := trialPrime_sound (by decide +kernel)

private theorem P_22695581 : Nat.Prime 22695581 := by
  refine certLucas 26 22695581 2 [(2, 2), (5, 1), (67, 1), (16937, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_67
  · exact P_16937

private theorem P_3425444040331 : Nat.Prime 3425444040331 := by
  refine certLucas 43 3425444040331 2 [(2, 1), (3, 3), (5, 1), (13, 1), (43, 1), (22695581, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_13
  · exact P_43
  · exact P_22695581

private theorem P_178123090097213 : Nat.Prime 178123090097213 := by
  refine certLucas 49 178123090097213 3 [(2, 2), (13, 1), (3425444040331, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_13
  · exact P_3425444040331

set_option maxHeartbeats 4000000 in
private theorem P_207762856679979568516393585288261730887162183286199696137264190283 : Nat.Prime 207762856679979568516393585288261730887162183286199696137264190283 := by
  refine certLucas 218 207762856679979568516393585288261730887162183286199696137264190283 5 [(2, 1), (3, 1), (11, 2), (117679, 1), (326549, 1), (1398501189209, 1), (5322859224539, 1), (5616372690059, 1), (178123090097213, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_11
  · exact P_117679
  · exact P_326549
  · exact P_1398501189209
  · exact P_5322859224539
  · exact P_5616372690059
  · exact P_178123090097213

set_option maxHeartbeats 4000000 in
private theorem P_3961025019054431769353307291160130063427592917863966066838687561481724562683338703416449751533600057387789053 : Nat.Prime 3961025019054431769353307291160130063427592917863966066838687561481724562683338703416449751533600057387789053 := by
  refine certLucas 362 3961025019054431769353307291160130063427592917863966066838687561481724562683338703416449751533600057387789053 2 [(2, 2), (1049, 1), (17886219931749291547, 1), (254030364482161135487, 1), (207762856679979568516393585288261730887162183286199696137264190283, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_1049
  · exact P_17886219931749291547
  · exact P_254030364482161135487
  · exact P_207762856679979568516393585288261730887162183286199696137264190283

private theorem P_1597 : Nat.Prime 1597 := trialPrime_sound (by decide +kernel)

private theorem P_3571 : Nat.Prime 3571 := trialPrime_sound (by decide +kernel)

private theorem P_4021 : Nat.Prime 4021 := trialPrime_sound (by decide +kernel)

private theorem P_13669 : Nat.Prime 13669 := trialPrime_sound (by decide +kernel)

private theorem P_116849 : Nat.Prime 116849 := by
  refine certLucas 18 116849 3 [(2, 4), (67, 1), (109, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_67
  · exact P_109

private theorem P_16249 : Nat.Prime 16249 := trialPrime_sound (by decide +kernel)

private theorem P_1429913 : Nat.Prime 1429913 := by
  refine certLucas 22 1429913 3 [(2, 3), (11, 1), (16249, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_11
  · exact P_16249

private theorem P_3739 : Nat.Prime 3739 := trialPrime_sound (by decide +kernel)

private theorem P_2589302369 : Nat.Prime 2589302369 := by
  refine certLucas 33 2589302369 6 [(2, 5), (17, 1), (19, 1), (67, 1), (3739, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_17
  · exact P_19
  · exact P_67
  · exact P_3739

private theorem P_2113 : Nat.Prime 2113 := trialPrime_sound (by decide +kernel)

private theorem P_2091871 : Nat.Prime 2091871 := by
  refine certLucas 22 2091871 3 [(2, 1), (3, 2), (5, 1), (11, 1), (2113, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_11
  · exact P_2113

private theorem P_4765282139 : Nat.Prime 4765282139 := by
  refine certLucas 34 4765282139 2 [(2, 1), (17, 1), (67, 1), (2091871, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_17
  · exact P_67
  · exact P_2091871

private theorem P_15329 : Nat.Prime 15329 := trialPrime_sound (by decide +kernel)

private theorem P_24994118449 : Nat.Prime 24994118449 := by
  refine certLucas 36 24994118449 7 [(2, 4), (3, 2), (13, 2), (67, 1), (15329, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_13
  · exact P_67
  · exact P_15329

private theorem P_6353 : Nat.Prime 6353 := trialPrime_sound (by decide +kernel)

private theorem P_5711 : Nat.Prime 5711 := trialPrime_sound (by decide +kernel)

private theorem P_2459 : Nat.Prime 2459 := trialPrime_sound (by decide +kernel)

private theorem P_354097 : Nat.Prime 354097 := by
  refine certLucas 20 354097 5 [(2, 4), (3, 2), (2459, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_2459

private theorem P_37003136501 : Nat.Prime 37003136501 := by
  refine certLucas 37 37003136501 2 [(2, 2), (5, 3), (11, 1), (19, 1), (354097, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_11
  · exact P_19
  · exact P_354097

private theorem P_490273797132729521 : Nat.Prime 490273797132729521 := by
  refine certLucas 60 490273797132729521 6 [(2, 4), (5, 1), (29, 1), (5711, 1), (37003136501, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_29
  · exact P_5711
  · exact P_37003136501

private theorem P_462755993551123640919414829081 : Nat.Prime 462755993551123640919414829081 := by
  refine certLucas 100 462755993551123640919414829081 22 [(2, 3), (3, 1), (5, 1), (17, 1), (67, 1), (1087, 1), (6353, 1), (490273797132729521, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_17
  · exact P_67
  · exact P_1087
  · exact P_6353
  · exact P_490273797132729521

private theorem P_4091 : Nat.Prime 4091 := trialPrime_sound (by decide +kernel)

private theorem P_725867 : Nat.Prime 725867 := by
  refine certLucas 21 725867 2 [(2, 1), (17, 1), (37, 1), (577, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_17
  · exact P_37
  · exact P_577

private theorem P_21776011 : Nat.Prime 21776011 := by
  refine certLucas 26 21776011 2 [(2, 1), (3, 1), (5, 1), (725867, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_725867

private theorem P_1301 : Nat.Prime 1301 := trialPrime_sound (by decide +kernel)

private theorem P_5981 : Nat.Prime 5981 := trialPrime_sound (by decide +kernel)

private theorem P_487 : Nat.Prime 487 := trialPrime_sound (by decide +kernel)

private theorem P_5598553 : Nat.Prime 5598553 := by
  refine certLucas 24 5598553 5 [(2, 3), (3, 1), (479, 1), (487, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_479
  · exact P_487

private theorem P_3067 : Nat.Prime 3067 := trialPrime_sound (by decide +kernel)

private theorem P_17903 : Nat.Prime 17903 := trialPrime_sound (by decide +kernel)

private theorem P_109817003 : Nat.Prime 109817003 := by
  refine certLucas 28 109817003 2 [(2, 1), (3067, 1), (17903, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_3067
  · exact P_17903

private theorem P_50402050964893 : Nat.Prime 50402050964893 := by
  refine certLucas 47 50402050964893 6 [(2, 2), (3, 2), (11, 1), (19, 1), (61, 1), (109817003, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_11
  · exact P_19
  · exact P_61
  · exact P_109817003

private theorem P_171265428204982804696536074023 : Nat.Prime 171265428204982804696536074023 := by
  refine certLucas 99 171265428204982804696536074023 3 [(2, 1), (3, 1), (13, 1), (1301, 1), (5981, 1), (5598553, 1), (50402050964893, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_13
  · exact P_1301
  · exact P_5981
  · exact P_5598553
  · exact P_50402050964893

private theorem P_47269258184575254096243956430349 : Nat.Prime 47269258184575254096243956430349 := by
  refine certLucas 107 47269258184575254096243956430349 2 [(2, 2), (3, 1), (23, 1), (171265428204982804696536074023, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_23
  · exact P_171265428204982804696536074023

private theorem P_2349537710382807411130476982283733091755542313749851541 : Nat.Prime 2349537710382807411130476982283733091755542313749851541 := by
  refine certLucas 182 2349537710382807411130476982283733091755542313749851541 2 [(2, 2), (5, 1), (7, 1), (11, 1), (17, 1), (31, 2), (67, 1), (331, 1), (4091, 1), (21776011, 1), (47269258184575254096243956430349, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_7
  · exact P_11
  · exact P_17
  · exact P_31
  · exact P_67
  · exact P_331
  · exact P_4091
  · exact P_21776011
  · exact P_47269258184575254096243956430349

private theorem P_107 : Nat.Prime 107 := trialPrime_sound (by decide +kernel)

private theorem P_43399 : Nat.Prime 43399 := trialPrime_sound (by decide +kernel)

private theorem P_58603 : Nat.Prime 58603 := trialPrime_sound (by decide +kernel)

private theorem P_10079717 : Nat.Prime 10079717 := by
  refine certLucas 25 10079717 2 [(2, 2), (43, 1), (58603, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_43
  · exact P_58603

private theorem P_1733 : Nat.Prime 1733 := trialPrime_sound (by decide +kernel)

private theorem P_25933 : Nat.Prime 25933 := trialPrime_sound (by decide +kernel)

private theorem P_414929 : Nat.Prime 414929 := by
  refine certLucas 20 414929 3 [(2, 4), (25933, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact P_2
  · exact P_25933

private theorem P_89164922669 : Nat.Prime 89164922669 := by
  refine certLucas 38 89164922669 2 [(2, 2), (31, 1), (1733, 1), (414929, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_31
  · exact P_1733
  · exact P_414929

private theorem P_936123915630065577684649 : Nat.Prime 936123915630065577684649 := by
  refine certLucas 81 936123915630065577684649 33 [(2, 3), (3, 1), (43399, 1), (10079717, 1), (89164922669, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_43399
  · exact P_10079717
  · exact P_89164922669

private theorem P_2141 : Nat.Prime 2141 := trialPrime_sound (by decide +kernel)

private theorem P_1549925567 : Nat.Prime 1549925567 := by
  refine certLucas 32 1549925567 7 [(2, 1), (7, 2), (83, 1), (89, 1), (2141, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_7
  · exact P_83
  · exact P_89
  · exact P_2141

private theorem P_1097 : Nat.Prime 1097 := trialPrime_sound (by decide +kernel)

private theorem P_5119 : Nat.Prime 5119 := trialPrime_sound (by decide +kernel)

private theorem P_54629 : Nat.Prime 54629 := trialPrime_sound (by decide +kernel)

private theorem P_103358069 : Nat.Prime 103358069 := by
  refine certLucas 28 103358069 3 [(2, 2), (11, 1), (43, 1), (54629, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_11
  · exact P_43
  · exact P_54629

private theorem P_9286586893863473 : Nat.Prime 9286586893863473 := by
  refine certLucas 55 9286586893863473 3 [(2, 4), (1097, 1), (5119, 1), (103358069, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_1097
  · exact P_5119
  · exact P_103358069

private theorem P_11831472171626144236713865003 : Nat.Prime 11831472171626144236713865003 := by
  refine certLucas 95 11831472171626144236713865003 2 [(2, 1), (3, 1), (137, 1), (1549925567, 1), (9286586893863473, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_137
  · exact P_1549925567
  · exact P_9286586893863473

set_option maxHeartbeats 4000000 in
private theorem P_45651308702597830308001103527569159750327469669665245801062421 : Nat.Prime 45651308702597830308001103527569159750327469669665245801062421 := by
  refine certLucas 206 45651308702597830308001103527569159750327469669665245801062421 2 [(2, 2), (5, 1), (17, 1), (19, 1), (67, 1), (89, 1), (107, 1), (936123915630065577684649, 1), (11831472171626144236713865003, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_17
  · exact P_19
  · exact P_67
  · exact P_89
  · exact P_107
  · exact P_936123915630065577684649
  · exact P_11831472171626144236713865003

private theorem P_82013 : Nat.Prime 82013 := trialPrime_sound (by decide +kernel)

private theorem P_2829679 : Nat.Prime 2829679 := by
  refine certLucas 23 2829679 3 [(2, 1), (3, 1), (67, 1), (7039, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_67
  · exact P_7039

private theorem P_2857 : Nat.Prime 2857 := trialPrime_sound (by decide +kernel)

private theorem P_7853 : Nat.Prime 7853 := trialPrime_sound (by decide +kernel)

private theorem P_989479 : Nat.Prime 989479 := by
  refine certLucas 21 989479 3 [(2, 1), (3, 2), (7, 1), (7853, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_7
  · exact P_7853

private theorem P_59368741 : Nat.Prime 59368741 := by
  refine certLucas 27 59368741 2 [(2, 2), (3, 1), (5, 1), (989479, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_989479

private theorem P_177631273073 : Nat.Prime 177631273073 := by
  refine certLucas 39 177631273073 5 [(2, 4), (11, 1), (17, 1), (59368741, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_11
  · exact P_17
  · exact P_59368741

private theorem P_1014985094339123 : Nat.Prime 1014985094339123 := by
  refine certLucas 51 1014985094339123 2 [(2, 1), (2857, 1), (177631273073, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_2857
  · exact P_177631273073

private theorem P_3049 : Nat.Prime 3049 := trialPrime_sound (by decide +kernel)

private theorem P_20123401 : Nat.Prime 20123401 := by
  refine certLucas 26 20123401 29 [(2, 3), (3, 1), (5, 2), (11, 1), (3049, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_11
  · exact P_3049

private theorem P_967 : Nat.Prime 967 := trialPrime_sound (by decide +kernel)

private theorem P_1879 : Nat.Prime 1879 := trialPrime_sound (by decide +kernel)

private theorem P_33196462111 : Nat.Prime 33196462111 := by
  refine certLucas 36 33196462111 3 [(2, 1), (3, 2), (5, 1), (7, 1), (29, 1), (967, 1), (1879, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_7
  · exact P_29
  · exact P_967
  · exact P_1879

private theorem P_9319 : Nat.Prime 9319 := trialPrime_sound (by decide +kernel)

private theorem P_276774301 : Nat.Prime 276774301 := by
  refine certLucas 30 276774301 7 [(2, 2), (3, 3), (5, 2), (11, 1), (9319, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_11
  · exact P_9319

private theorem P_71407769659 : Nat.Prime 71407769659 := by
  refine certLucas 38 71407769659 3 [(2, 1), (3, 1), (43, 1), (276774301, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_43
  · exact P_276774301

private theorem P_7283592505219 : Nat.Prime 7283592505219 := by
  refine certLucas 44 7283592505219 15 [(2, 1), (3, 1), (17, 1), (71407769659, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_17
  · exact P_71407769659

private theorem P_2053973086471759 : Nat.Prime 2053973086471759 := by
  refine certLucas 52 2053973086471759 3 [(2, 1), (3, 1), (47, 1), (7283592505219, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_47
  · exact P_7283592505219

private theorem P_2082858194611686702368499182875870783 : Nat.Prime 2082858194611686702368499182875870783 := by
  refine certLucas 122 2082858194611686702368499182875870783 5 [(2, 1), (3, 1), (11, 1), (23, 1), (20123401, 1), (33196462111, 1), (2053973086471759, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_11
  · exact P_23
  · exact P_20123401
  · exact P_33196462111
  · exact P_2053973086471759

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_39222302662732672292153428032035520733957 : Nat.Prime 39222302662732672292153428032035520733957 :=
  certifyCurveNat 123 0 29233064332467944188740994212543834141539 12523653457266752058134459242571652003030 P_2082858194611686702368499182875870783 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_1458010656881761627116277444045153389886731931 : Nat.Prime 1458010656881761627116277444045153389886731931 :=
  certifyCurveNat 137 0 825780077337927380297204218492002410442497162 1268784716022831830207229747899173448145504432 P_39222302662732672292153428032035520733957 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_221932119644023591669139172041438801861578179162600183967 : Nat.Prime 221932119644023591669139172041438801861578179162600183967 :=
  certifyCurveNat 153 0 211467059266764992917695656469430159952906709224456494147 165386421182688877117247714244754956224635045238920059734 P_1458010656881761627116277444045153389886731931 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_641987297376864858841618363700476805191629700451855939089571017603 : Nat.Prime 641987297376864858841618363700476805191629700451855939089571017603 :=
  certifyCurveNat 190 0 37007421443978604109169822536874304289708034106134838418133148983 250775003229130317189877079680929601878390151094097262394772910291 P_221932119644023591669139172041438801861578179162600183967 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_515081133948098609397897663397300738680473012887595641717969607413559584321 : Nat.Prime 515081133948098609397897663397300738680473012887595641717969607413559584321 :=
  certifyCurveNat 221 0 429963133308385797841223564763621575160373418982311085974718259499518666614 52727567317219691326449213913394695477392565174804484256226560050424626903 P_641987297376864858841618363700476805191629700451855939089571017603 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_43379102938840968686272145415993873610179037410508345383116455114740208412658893 : Nat.Prime 43379102938840968686272145415993873610179037410508345383116455114740208412658893 :=
  certifyCurveNat 251 41848720360095809994884782889878078606026234247609247504287447845665617514343250 11172436612209443508754807091097831238970716124130959363796183146801672645950748 24613139916235190176183725293744011202618536702406982436063227652263076523940445 P_515081133948098609397897663397300738680473012887595641717969607413559584321 (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem P_116381466541726832746970579943087552701449937325359843564042924446795836824545724254237332940548799839456315671 : Nat.Prime 116381466541726832746970579943087552701449937325359843564042924446795836824545724254237332940548799839456315671 := by
  refine certLucas 367 116381466541726832746970579943087552701449937325359843564042924446795836824545724254237332940548799839456315671 13 [(2, 1), (5, 1), (17, 1), (67, 1), (82013, 1), (2829679, 1), (1014985094339123, 1), (43379102938840968686272145415993873610179037410508345383116455114740208412658893, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_17
  · exact P_67
  · exact P_82013
  · exact P_2829679
  · exact P_1014985094339123
  · exact P_43379102938840968686272145415993873610179037410508345383116455114740208412658893

private theorem P_719 : Nat.Prime 719 := trialPrime_sound (by decide +kernel)

private theorem P_21529 : Nat.Prime 21529 := trialPrime_sound (by decide +kernel)

private theorem P_48137164739 : Nat.Prime 48137164739 := by
  refine certLucas 37 48137164739 2 [(2, 1), (13, 1), (23, 1), (3739, 1), (21529, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_13
  · exact P_23
  · exact P_3739
  · exact P_21529

private theorem P_41779483 : Nat.Prime 41779483 := by
  refine certLucas 27 41779483 2 [(2, 1), (3, 1), (109, 1), (193, 1), (331, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_109
  · exact P_193
  · exact P_331

private theorem P_5437432594519 : Nat.Prime 5437432594519 := by
  refine certLucas 44 5437432594519 3 [(2, 1), (3, 1), (109, 1), (199, 1), (41779483, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_109
  · exact P_199
  · exact P_41779483

private theorem P_228372168969799 : Nat.Prime 228372168969799 := by
  refine certLucas 49 228372168969799 7 [(2, 1), (3, 1), (7, 1), (5437432594519, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_7
  · exact P_5437432594519

private theorem P_12332097124369147 : Nat.Prime 12332097124369147 := by
  refine certLucas 55 12332097124369147 3 [(2, 1), (3, 3), (228372168969799, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_228372168969799

private theorem P_13905240438543150272971148395393 : Nat.Prime 13905240438543150272971148395393 := by
  refine certLucas 105 13905240438543150272971148395393 5 [(2, 7), (3, 1), (61, 1), (48137164739, 1), (12332097124369147, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_61
  · exact P_48137164739
  · exact P_12332097124369147

private theorem P_472778174910467109281019045443363 : Nat.Prime 472778174910467109281019045443363 := by
  refine certLucas 110 472778174910467109281019045443363 2 [(2, 1), (17, 1), (13905240438543150272971148395393, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_17
  · exact P_13905240438543150272971148395393

private theorem P_152287523476760381504727606765852542657 : Nat.Prime 152287523476760381504727606765852542657 := by
  refine certLucas 128 152287523476760381504727606765852542657 3 [(2, 6), (7, 1), (719, 1), (472778174910467109281019045443363, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_7
  · exact P_719
  · exact P_472778174910467109281019045443363

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_411621754393422554178701807233921743217967011 : Nat.Prime 411621754393422554178701807233921743217967011 :=
  certifyCurveNat 129 411621754393422554178701804885643787658543011 338845776400333606520954629507754206161224472 215390814103007271778533678059891073676487165 P_152287523476760381504727606765852542657 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_244843813994493467166618758552895104542617060204312411913 : Nat.Prime 244843813994493467166618758552895104542617060204312411913 :=
  certifyCurveNat 151 0 33715017074330701199202954840301601082131499198813169179 155799512651969306082222109348816120820651208452009058941 P_411621754393422554178701807233921743217967011 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_124507447674685403812173358369418865964827704771540013314077252717 : Nat.Prime 124507447674685403812173358369418865964827704771540013314077252717 :=
  certifyCurveNat 190 0 45652939553716642848058539353374586171532920434004474047108419431 14229890768268386133842955220191099569454787579198633647700989668 P_244843813994493467166618758552895104542617060204312411913 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_12937878164376584228666003106788504005984666299954515497030362684459339313 : Nat.Prime 12937878164376584228666003106788504005984666299954515497030362684459339313 :=
  certifyCurveNat 219 6818679403193382457959664581129569576464155935100701684711696489702684813 947338781431941368191890926356154515192620457011367289893478031510769257 12157713370423329985286662693398473401798355929174179699638952351946009379 P_124507447674685403812173358369418865964827704771540013314077252717 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_231348021502391672055679701253883294957801259995836593016936611166941163087016501 : Nat.Prime 231348021502391672055679701253883294957801259995836593016936611166941163087016501 :=
  certifyCurveNat 245 215943938852303602181274220763968700034036372511267714880236717774077599345912619 83073794110580695582893435296711030936772705805108954035463717353480400127577489 3828412235186044679234762378717517917796841544620046853226594986447085403073580 P_12937878164376584228666003106788504005984666299954515497030362684459339313 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_1708277955038047149509235916293296819867713826233278143545246297833339065395742006449393 : Nat.Prime 1708277955038047149509235916293296819867713826233278143545246297833339065395742006449393 :=
  certifyCurveNat 269 656167358216796072603419578854011044328439713385244117809545138197278654581605168064616 27838625736310240253627552133862166363784585657888867757058960260803183574515590188727 302682313225774247010687734503376553519939744512753389628521508220294471806608880755748 P_231348021502391672055679701253883294957801259995836593016936611166941163087016501 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_1177932814228755183661196570664545062358862862631211555247965812458810924153192900584681426541 : Nat.Prime 1177932814228755183661196570664545062358862862631211555247965812458810924153192900584681426541 :=
  certifyCurveNat 292 1177932814228755183661196570664545062358862862631211555247965812458810924153192900584681426540 46891327985679381301413333139729691879115590431575149901918332678028214525784353513293328774 775929607895650894579127754463254979665336034316466711130734503952521133147283281866398702748 P_1708277955038047149509235916293296819867713826233278143545246297833339065395742006449393 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_25090233328914706241855704527063898914718480358455451435739466110542463525089719880795488854038160280177 : Nat.Prime 25090233328914706241855704527063898914718480358455451435739466110542463525089719880795488854038160280177 :=
  certifyCurveNat 312 0 19609670930570690232211510003271053921239931581212113164081706465368420170019327108071432646429116600080 16283562218847681791387400229066223819718425136837459449217993362982077963951456323489781511704132182045 P_1177932814228755183661196570664545062358862862631211555247965812458810924153192900584681426541 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_571041842885734137408583437287733038074805951117236525258000835485392770046165749861415107520997430659955824057 : Nat.Prime 571041842885734137408583437287733038074805951117236525258000835485392770046165749861415107520997430659955824057 :=
  certifyCurveNat 346 0 174873620415593547731973673830403640857526381250895436020713231996759666477561625382632580592201533953608383988 133272257859173237250099193376164086434282048382868542852452214417852391674546992051574391413856909656321427659 P_25090233328914706241855704527063898914718480358455451435739466110542463525089719880795488854038160280177 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_5139376585971607236677250935589597342673253560055128727178628653747255926064261333948807178365137168629368412819 : Nat.Prime 5139376585971607236677250935589597342673253560055128727178628653747255926064261333948807178365137168629368412819 :=
  certifyCurveNat 370 5139376585971607236677250935589597342673253560055128727178628653747255926064054556269698850336436974610155100819 2790114960405809770066395986665510547888458490888595644280506427049392738049158556438318181197234554079994782126 2572702363908762214080110966546223403186470056819689571160143918029972907186915626409360964867353007505970338720 P_571041842885734137408583437287733038074805951117236525258000835485392770046165749861415107520997430659955824057 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_403945872124551643228379584739680744009237142122010460047619628017337275543643435541386665786100603104418342647924329989 : Nat.Prime 403945872124551643228379584739680744009237142122010460047619628017337275543643435541386665786100603104418342647924329989 :=
  certifyCurveNat 374 0 196579333340489626742670175238005790001274374531933061345099779606277660959491217341522746267217576393973587671534346390 27482676177359637442409510462419370732087450965862526799981583259239683506143566285929852043484788486264206612394603957 P_5139376585971607236677250935589597342673253560055128727178628653747255926064261333948807178365137168629368412819 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_437473379510889429616335090273074245762003824918137328231572045941941308462222212560725208598120035776212365527667334469953 : Nat.Prime 437473379510889429616335090273074245762003824918137328231572045941941308462222212560725208598120035776212365527667334469953 :=
  certifyCurveNat 400 0 228550225707378156886682046924412998091134269197799657397614395733870648731142014428755424131601096654793883361142601580796 206858763573254501288163101188543308036988827603499486162734788181053473892206651411989145580421988214687472938424142514645 P_403945872124551643228379584739680744009237142122010460047619628017337275543643435541386665786100603104418342647924329989 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_7067819919377929624881509718451787514530933795377426674909277976086107230595266880341310524953541195900090889824240903092070629 : Nat.Prime 7067819919377929624881509718451787514530933795377426674909277976086107230595266880341310524953541195900090889824240903092070629 :=
  certifyCurveNat 410 0 3023056245600784429009498383061395713011067784752466201004657355555487381425804778318617123087564681517817327103423311751960543 4527546160004449337038363275921935049922736845786981360014155348975900362916349807207669508915939242823679295800939265140139689 P_437473379510889429616335090273074245762003824918137328231572045941941308462222212560725208598120035776212365527667334469953 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_2677471766320286303203229792690593915689132488989664230544354046682670858968023791257506215868552698411491856117950601986882487302776514267 : Nat.Prime 2677471766320286303203229792690593915689132488989664230544354046682670858968023791257506215868552698411491856117950601986882487302776514267 :=
  certifyCurveNat 424 0 2158920633617508850992261889839644974467328861206266323632915287798419327624880742760605627349407670819050199576671004642965527208747976958 743797643422100824505192592348286029151269054539717478951743639124027058409200037124350033276087192858542759135617944469769575266334668472 P_7067819919377929624881509718451787514530933795377426674909277976086107230595266880341310524953541195900090889824240903092070629 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_2610534972162279145623149047873329067796904176764922624780745195515604185926873798065648221927097331941049028153257055795299527267883401428551 : Nat.Prime 2610534972162279145623149047873329067796904176764922624780745195515604185926873798065648221927097331941049028153257055795299527267883401428551 :=
  certifyCurveNat 462 0 1766197726581049898700066238679233766842492878958758464101932909518120759129251821463407401312994892469249458649804451083633175616274056621053 538750576069205983806143715174247988695883546716242609686192566082153633884334986109698431706920569072384529529731706284574844390585130486265 P_2677471766320286303203229792690593915689132488989664230544354046682670858968023791257506215868552698411491856117950601986882487302776514267 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_533770386960176986650190390484288087015077996381305851262829073760313777332080280441350924576279785716859378200056862751605441592412030690123666495677 : Nat.Prime 533770386960176986650190390484288087015077996381305851262829073760313777332080280441350924576279785716859378200056862751605441592412030690123666495677 :=
  certifyCurveNat 472 0 479255624343428820517787248629961968365951648351524504912061132770322613822705286024667697224040871677732640946983309247626787344418084285325747865638 169676002025456199547761618606503873979166555266255469301810687750115801198691319914853091194337531376031704867739505223391441509047864402957991683302 P_2610534972162279145623149047873329067796904176764922624780745195515604185926873798065648221927097331941049028153257055795299527267883401428551 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_111024240487716813223239601220731922099136223247311617062668447342145265685083810513002058059161898243278085179377259857863778828939186238361254414665301 : Nat.Prime 111024240487716813223239601220731922099136223247311617062668447342145265685083810513002058059161898243278085179377259857863778828939186238361254414665301 :=
  certifyCurveNat 500 0 101973263212465456520425981869397895200058668823420515947308039817982365737534576529933874182514398384796819941111587739196058467243421024401733543148578 50391641375587462460811093247127635219705016036776654383979069512278232985510309499718255902850791919770329833464459726960115835402380439082363501352110 P_533770386960176986650190390484288087015077996381305851262829073760313777332080280441350924576279785716859378200056862751605441592412030690123666495677 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_2897732676729408825126553591861103166787455426754833205335646475629991434380689555792269316845733351618152643692013994527624657616108910052579433189728006401 : Nat.Prime 2897732676729408825126553591861103166787455426754833205335646475629991434380689555792269316845733351618152643692013994527624657616108910052579433189728006401 :=
  certifyCurveNat 508 831333609804995768952438796533901666346822441166893753431206160926210142060481020468018361667315261936818459273762533240334338652539459897990450098108309041 2020626381499983223188135075762403047409493551033582429063476733840491116901875796948258167040538950500892070251021215304382002471984211161428991460567831933 2876436590785176832430944726094760805255218302910666057072129104768022122961268375816150035030780971274436501600342827400164688342621930310431339302283997645 P_111024240487716813223239601220731922099136223247311617062668447342145265685083810513002058059161898243278085179377259857863778828939186238361254414665301 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_2112157348068066092634744913107558098271376260561597923369152716086700756520084618229799030139836189386836895456341506251655195403691108112679498318624798878662849 : Nat.Prime 2112157348068066092634744913107558098271376260561597923369152716086700756520084618229799030139836189386836895456341506251655195403691108112679498318624798878662849 :=
  certifyCurveNat 522 228598196227159084496718048475856063097015788708303226833547530007837903390579477091594415817200230272817443913106753534375100942305217713022645079469271615935225 1623107543141752585546905762095427177826004271783147447255264370385416893502500801889137762606717691539765366022183360283114974814266196548029249430520798555189481 679716477698683645644843908770237737449358854336592153462743933450015243317470889745185095072549833863635442712681736167581455859452406967677850685379054681010864 P_2897732676729408825126553591861103166787455426754833205335646475629991434380689555792269316845733351618152643692013994527624657616108910052579433189728006401 (by decide +kernel)

private theorem P_4261 : Nat.Prime 4261 := trialPrime_sound (by decide +kernel)

private theorem P_141961 : Nat.Prime 141961 := by
  refine certLucas 19 141961 31 [(2, 3), (3, 1), (5, 1), (7, 1), (13, 2)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_7
  · exact P_13

private theorem P_6719441 : Nat.Prime 6719441 := by
  refine certLucas 24 6719441 3 [(2, 4), (5, 1), (7, 1), (13, 2), (71, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_7
  · exact P_13
  · exact P_71

private theorem P_75309701 : Nat.Prime 75309701 := by
  refine certLucas 28 75309701 2 [(2, 2), (5, 2), (71, 1), (10607, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_71
  · exact P_10607

private theorem P_309273161 : Nat.Prime 309273161 := by
  refine certLucas 30 309273161 6 [(2, 3), (5, 1), (7, 1), (47, 1), (71, 1), (331, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_7
  · exact P_47
  · exact P_71
  · exact P_331

private theorem P_12409 : Nat.Prime 12409 := trialPrime_sound (by decide +kernel)

private theorem P_7743217 : Nat.Prime 7743217 := by
  refine certLucas 24 7743217 5 [(2, 4), (3, 1), (13, 1), (12409, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_13
  · exact P_12409

private theorem P_511052323 : Nat.Prime 511052323 := by
  refine certLucas 30 511052323 2 [(2, 1), (3, 1), (11, 1), (7743217, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_11
  · exact P_7743217

private theorem P_9207609261398081 : Nat.Prime 9207609261398081 := by
  refine certLucas 55 9207609261398081 3 [(2, 6), (5, 1), (13, 1), (61, 1), (71, 1), (511052323, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_13
  · exact P_61
  · exact P_71
  · exact P_511052323

private theorem P_135281 : Nat.Prime 135281 := by
  refine certLucas 19 135281 6 [(2, 4), (5, 1), (19, 1), (89, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_19
  · exact P_89

private theorem P_2969 : Nat.Prime 2969 := trialPrime_sound (by decide +kernel)

private theorem P_95419 : Nat.Prime 95419 := trialPrime_sound (by decide +kernel)

private theorem P_1699794067 : Nat.Prime 1699794067 := by
  refine certLucas 32 1699794067 2 [(2, 1), (3, 1), (2969, 1), (95419, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_2969
  · exact P_95419

private theorem P_49279722643391864192801 : Nat.Prime 49279722643391864192801 := by
  refine certLucas 77 49279722643391864192801 13 [(2, 5), (5, 2), (7, 3), (11, 1), (71, 1), (135281, 1), (1699794067, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_7
  · exact P_11
  · exact P_71
  · exact P_135281
  · exact P_1699794067

private theorem P_15737 : Nat.Prime 15737 := trialPrime_sound (by decide +kernel)

private theorem P_63463 : Nat.Prime 63463 := trialPrime_sound (by decide +kernel)

private theorem P_10331 : Nat.Prime 10331 := trialPrime_sound (by decide +kernel)

private theorem P_4607627 : Nat.Prime 4607627 := by
  refine certLucas 24 4607627 2 [(2, 1), (223, 1), (10331, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_223
  · exact P_10331

private theorem P_64463590777 : Nat.Prime 64463590777 := by
  refine certLucas 37 64463590777 5 [(2, 3), (3, 1), (13, 1), (17, 1), (163, 1), (173, 1), (431, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_13
  · exact P_17
  · exact P_163
  · exact P_173
  · exact P_431

private theorem P_2000431595074894762369853945343139 : Nat.Prime 2000431595074894762369853945343139 := by
  refine certLucas 112 2000431595074894762369853945343139 2 [(2, 1), (3, 1), (7, 1), (307, 1), (523, 1), (15737, 1), (63463, 1), (4607627, 1), (64463590777, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_7
  · exact P_307
  · exact P_523
  · exact P_15737
  · exact P_63463
  · exact P_4607627
  · exact P_64463590777

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_213846558931682242101209550332894898212201501847803 : Nat.Prime 213846558931682242101209550332894898212201501847803 :=
  certifyCurveNat 113 213846558931682242101209550332894898212201450179928 73184710801231040445979665106555131420710798018646 56011704493589330611164473519115140771433955565222 P_2000431595074894762369853945343139 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_1974821116509703280041147559220126010260920863013969669180449 : Nat.Prime 1974821116509703280041147559220126010260920863013969669180449 :=
  certifyCurveNat 170 1974821116509703280041147559220126010260920863013969518652449 459044845276541402975309181614258440098384675310464243002629 730617043000398897164185141111089588350588347592647711731890 P_213846558931682242101209550332894898212201501847803 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_236854120250824282298295114810183823380757189320027280584875497819 : Nat.Prime 236854120250824282298295114810183823380757189320027280584875497819 :=
  certifyCurveNat 203 0 221641613751988591353771600629761912162217022460061129390785168759 71314329678214845465205918513713819264237429308978324126905573736 P_1974821116509703280041147559220126010260920863013969669180449 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_378019175920315554548079003237053415614368559562258248473439493692803 : Nat.Prime 378019175920315554548079003237053415614368559562258248473439493692803 :=
  certifyCurveNat 220 0 359475134986833363127034200052237837838726070350650090429440108739789 287599156970008352185404964539524102111173399344358491626654792841691 P_236854120250824282298295114810183823380757189320027280584875497819 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_16612856005296555085112728610788195333697287916379118333904859930442715598448549 : Nat.Prime 16612856005296555085112728610788195333697287916379118333904859930442715598448549 :=
  certifyCurveNat 230 0 4085566331027497985521519098176662765925036493599524154601877780354196785052139 3441136315715403668677972871506197083974383534378606107104686327685140118874583 P_378019175920315554548079003237053415614368559562258248473439493692803 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_778129562432085343631595095400708281235048561306593391435790266903969350048650804813 : Nat.Prime 778129562432085343631595095400708281235048561306593391435790266903969350048650804813 :=
  certifyCurveNat 266 0 509056963996695392105491169213011064979140742972488987249085691988200230311268330038 627884302820543670674788745555601822109831418226353593632375573822834225103651234561 P_16612856005296555085112728610788195333697287916379118333904859930442715598448549 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_6592190291460355290907500886786968382238534026108724192830332279810884037698368178538506406306437 : Nat.Prime 6592190291460355290907500886786968382238534026108724192830332279810884037698368178538506406306437 :=
  certifyCurveNat 281 3462831671496633522135121387190392581491830141601974882887392796843806189835268186320122902561439 5182275378380975020388854689594341796091748708665201545316368380879937177381211507213257307390696 4092178067449758201989507827832647635196578000311552453704146583164601599558856179369006572713197 P_778129562432085343631595095400708281235048561306593391435790266903969350048650804813 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_2136298146802100037347939274876618908790130529170925504620028707770373590018637451753566967645378406593 : Nat.Prime 2136298146802100037347939274876618908790130529170925504620028707770373590018637451753566967645378406593 :=
  certifyCurveNat 324 142183362357821630874587501512526791435878795304951811199098007836719259778827411308838450212302718351 1263312780415172031793110162508364738002105083684256416530935400478144737581424959575191681554436178008 1535326193412435563028242472479772109338503282474895810212493040419734989261653945547818788096483808467 P_6592190291460355290907500886786968382238534026108724192830332279810884037698368178538506406306437 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_1182970826195369291481346677584377967504717200267341658346539441367627647506952803075210334096261996296534593 : Nat.Prime 1182970826195369291481346677584377967504717200267341658346539441367627647506952803075210334096261996296534593 :=
  certifyCurveNat 342 196760223781042474105465658616522181967635354786592349525440792913018352815974985054577232215813859386892514 625391538003188675073360341315393242249153085018302372771166837386226745949809946779402908899356427975392979 1144614191505714728291481220065318690530053373950959574331002324875053514916301063587210443748175964898433311 P_2136298146802100037347939274876618908790130529170925504620028707770373590018637451753566967645378406593 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_6448433122132267776329394806846323519766588694517292746734974459619781222144578554444452867804687827109510144922953 : Nat.Prime 6448433122132267776329394806846323519766588694517292746734974459619781222144578554444452867804687827109510144922953 :=
  certifyCurveNat 362 5485844874205736330714002220310036228090697567911255761961154399921016463153019078575245394988556987576337092656117 5471961003753267680162829459328100163079000899530234921075129117860510316742726519817819753479663432350749597207066 2507300302006494346488024411853313368421577322268105804174845873011666368813706622807370626748406531363563870759952 P_1182970826195369291481346677584377967504717200267341658346539441367627647506952803075210334096261996296534593 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_631107206308906744295640334966224599717195681838614142799161444245526991327813941575993570712107178875776874447919325088441857 : Nat.Prime 631107206308906744295640334966224599717195681838614142799161444245526991327813941575993570712107178875776874447919325088441857 :=
  certifyCurveNat 384 105979894521767591418902617705516908810564397121306259225415168290821108136657200194675586056620425042428774566242094170040861 153910944955741417048007471184948788635371847668745282583119411468807339139309742423824721688866804575278601999641034966342524 392588067181959739007600872042632215847150349694852259128383135736695611176007905678177378598310636860826478539360066888773409 P_6448433122132267776329394806846323519766588694517292746734974459619781222144578554444452867804687827109510144922953 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_675336461541447546749367400921327552114576189613227899154812276581131785768606824174692087765766467041923050564905036835648813259161 : Nat.Prime 675336461541447546749367400921327552114576189613227899154812276581131785768606824174692087765766467041923050564905036835648813259161 :=
  certifyCurveNat 420 31138013236122898874628711862286211874680244146207125708660546489775167854721243285556034855084967974412095082439469889720331050350 175066976202926880270099480447759143171959656575951380985254038417477182874784483822279044081758287851416976069903004729952337367215 240063037847368058455760594673689534504367410719178549364865887945304964772979635553838516729128069203857274027339257190598975892894 P_631107206308906744295640334966224599717195681838614142799161444245526991327813941575993570712107178875776874447919325088441857 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_3147352338188634210066631238865428022851083826963964275576344846225728208695639323864115610831571388982591768403364247632362762485446240938173 : Nat.Prime 3147352338188634210066631238865428022851083826963964275576344846225728208695639323864115610831571388982591768403364247632362762485446240938173 :=
  certifyCurveNat 440 0 2304593621306463025181855073381509663289445554996388594890345870947397851318481133373836720941968926305952328756704233793171727138800803281467 2670496897610980892069245932504818747755637744845778056054393815748664362187497459592039007362700132461819900536647909181662423112262193103165 P_675336461541447546749367400921327552114576189613227899154812276581131785768606824174692087765766467041923050564905036835648813259161 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_97567922483847660512065568404828268708383598635882892542866690232997575035983342197616827703741155585824019055904233972811068491402103433110267 : Nat.Prime 97567922483847660512065568404828268708383598635882892542866690232997575035983342197616827703741155585824019055904233972811068491402103433110267 :=
  certifyCurveNat 473 43917563830631777712962693456780760800927072322421297764145961142815197987382903996095368625003106182972686950803641757294860662255349895995182 46184428682762380223740722636357638746116078357400067821606256222291982112070531510999621641057909039366035165961399308053551679340487526684724 97189770367928522032359074460891962090318282181645912373511809708417068444814526688394390295948526505620568749774739802240782167373153766498176 P_3147352338188634210066631238865428022851083826963964275576344846225728208695639323864115610831571388982591768403364247632362762485446240938173 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_8000569643675508161989376609195918034087455088142397188515068599105801158247428950134580757243059955733249753485698544295681688090172801913359107 : Nat.Prime 8000569643675508161989376609195918034087455088142397188515068599105801158247428950134580757243059955733249753485698544295681688090172801913359107 :=
  certifyCurveNat 478 5573766682369627275405218073324049308682199495294169681604864790952649059277648645623723653287669625219186093753185643434111959210962286738102233 6297899187270379226295374400430966859641315731861687204070300935175388071454020635505082676468601256831274822297415992233766271982839238639431562 5454280739262989772256496479517494324786926101969018875970039215752998987902529176562104389869940389401492856481546537665858501824559027204256577 P_97567922483847660512065568404828268708383598635882892542866690232997575035983342197616827703741155585824019055904233972811068491402103433110267 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_133354576345788371742907775207996969505565467385423746515563504065383789426974407282196500847296561558027042924061074526153013370760593287792496331292479327 : Nat.Prime 133354576345788371742907775207996969505565467385423746515563504065383789426974407282196500847296561558027042924061074526153013370760593287792496331292479327 :=
  certifyCurveNat 484 34878551441624329964542063497175283234061679620658638227612321833794853943488776964431035828314856069476837639991563537409271829599221293530082928315031747 43656797001034336151629873500782757611772048967294848680429324751253232590381321634899865486053631478912076652447516676811713442439534210146903726029876648 86508765636925881569810606186759199495886739823359624323718754924760059628680602530889732833141710510167446705941882025085168791027990259745090692707470851 P_8000569643675508161989376609195918034087455088142397188515068599105801158247428950134580757243059955733249753485698544295681688090172801913359107 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_276444036764819294623047818006177717785037213889983426526763143927540595482117933102149865324123118412247920168993850772903891448269343921689956738042819410719 : Nat.Prime 276444036764819294623047818006177717785037213889983426526763143927540595482117933102149865324123118412247920168993850772903891448269343921689956738042819410719 :=
  certifyCurveNat 518 0 162057845609347747670128467905420176128379844435182347497317141773143740694532697270286814796810523719748984215783389795889859741066493948298565615248770041329 95655787232844079458786384071162138887059491642771834217515916615340620599499327507119738557281632211768359224878662748967783026909536015661748441494291905619 P_133354576345788371742907775207996969505565467385423746515563504065383789426974407282196500847296561558027042924061074526153013370760593287792496331292479327 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_1018781166778162232432043627752234849632769641361611705123498165401466240866939755519832350753736989079229203350728440010539803681706935181593824889542878338929986118232761 : Nat.Prime 1018781166778162232432043627752234849632769641361611705123498165401466240866939755519832350753736989079229203350728440010539803681706935181593824889542878338929986118232761 :=
  certifyCurveNat 529 0 126019803294071797375298993820471626900371703780455020365214929485448780317668531656664492376068878096039290414853412094805490331302861963924613732116600735021493351112110 513043581792850366633339130489618549881394856299477888349953820138139654602467339573157292220255134172692898790240264084979714441715345140113530913128261693160528610105839 P_276444036764819294623047818006177717785037213889983426526763143927540595482117933102149865324123118412247920168993850772903891448269343921689956738042819410719 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_51957839505686273854034225015363977331271251709442196961298406435474778284213927531511448720204783098133401799719653952502526826527487941491399782747446089754435624717213819 : Nat.Prime 51957839505686273854034225015363977331271251709442196961298406435474778284213927531511448720204783098133401799719653952502526826527487941491399782747446089754435624717213819 :=
  certifyCurveNat 571 14923322552430407960127173879006374650482283965534429165615283843351950180486946043720906635125518176644591310701794645176439550107838358944176629639922562468339924836689687 42255296025275495700537308678635160102565520861350544207005588432873163779581378497520645948352433129208267576869419748580038804356424177919287539770338359965701695609821260 9728979974640443375056687393329086048122954653220150933244379099952804298487197471040857129272918683340694990106349978190931942622914100672635505027857865780452706001888642 P_1018781166778162232432043627752234849632769641361611705123498165401466240866939755519832350753736989079229203350728440010539803681706935181593824889542878338929986118232761 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_1506777345664901941766992525445555342606866299573823711877653786628768570242203898413834455769684453229450434259836666372336637058017241622679542750133054610711957320112525153 : Nat.Prime 1506777345664901941766992525445555342606866299573823711877653786628768570242203898413834455769684453229450434259836666372336637058017241622679542750133054610711957320112525153 :=
  certifyCurveNat 576 1506777345664901941766992525445555342606866299573823711877653786628768570242203898413834455769684453229450434259836666372336637058017241622679542750132989608999975263017357153 1065145689271498776196718721842561846294769660445425783114698612719310318770619512366816747321333891532762553895187698566963856091161070870251212329556404009113164852550656986 102174461610865858321657635188528653616630879121548542172516751923005351158280809356103290613626747255253543422809475952955914193535194635194389355725034288021721037787683619 P_51957839505686273854034225015363977331271251709442196961298406435474778284213927531511448720204783098133401799719653952502526826527487941491399782747446089754435624717213819 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_549959674577441461984578702273387145755815000723354897595579659556313909153001804722679624553009354743516940385254617981140738991953737984145060252517595313670134765991082645035014310197 : Nat.Prime 549959674577441461984578702273387145755815000723354897595579659556313909153001804722679624553009354743516940385254617981140738991953737984145060252517595313670134765991082645035014310197 :=
  certifyCurveNat 581 322418732816855130303224441141391931496508991035218643187226016580563807883555267758153795899329303794858433039404389783221604441679726422397092172820318477778876509617283870700795149359 102204093948833619259507176016030860588605478594847690089358570840668264914180046892597328083957267736054183372261462449067547837801418206272827237441453561175537675539309507207746911891 472406254970188917844037208765674455527722035240816413642805792001738572448377303602597746562946548031857081932318123649303643420996852077408389534191366092559440844091896247644357552493 P_1506777345664901941766992525445555342606866299573823711877653786628768570242203898413834455769684453229450434259836666372336637058017241622679542750133054610711957320112525153 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_126877795082311075403095635345197263514750934546196664844647025142153034613398127076309805030948331021203184884968724012320913571008595903258371433519261110022862869336718663316227596634670633129828023 : Nat.Prime 126877795082311075403095635345197263514750934546196664844647025142153034613398127076309805030948331021203184884968724012320913571008595903258371433519261110022862869336718663316227596634670633129828023 :=
  certifyCurveNat 620 71225730833396416200132466316010614781662594632079186290090249991204178734313025840196288098572060855085774526909148987628733001665351481102942117269381222827302572146737395976637869760494755036082122 108534429155620148020301209687102679803606938736230755729138660305504775602044856558642678516638160561296689463226488040001459855065794304115718897271350231484518884172131533345439305371412421123648740 99326016032017342471186151229647754021981048149665054968709097443909497850395910755869031543471780046653067322976169006193664506758373099187767341295525044950857734809554531428827622433493717653626083 P_549959674577441461984578702273387145755815000723354897595579659556313909153001804722679624553009354743516940385254617981140738991953737984145060252517595313670134765991082645035014310197 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_607871516239352362256231188938840089499171727410828221270703897456055188832790426822600275903273453922481328904731578948891314618830366511979130743721965410825071761730312152830377075569113975292138443761 : Nat.Prime 607871516239352362256231188938840089499171727410828221270703897456055188832790426822600275903273453922481328904731578948891314618830366511979130743721965410825071761730312152830377075569113975292138443761 :=
  certifyCurveNat 667 0 400114228305920088658351959270503442159273548155369199956477800884006288130772831377725785391856649019646513095445655177806146267422613172441384538296885454464920960708021864735131530182966287812730460532 564646272774815162930843782504245733623814703311938555927076283314747306728061614106001284016583384529263569438487419647833078704053946741226272478293360595009776719115071065479742238287675238593771340856 P_126877795082311075403095635345197263514750934546196664844647025142153034613398127076309805030948331021203184884968724012320913571008595903258371433519261110022862869336718663316227596634670633129828023 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_516546949382304822447020543124237856221597958291690218619755468715799679080648737266092056259695996043254338685255943623860840307019568989418694351602630714233230481342666483354842695168837419163563243121109803997 : Nat.Prime 516546949382304822447020543124237856221597958291690218619755468715799679080648737266092056259695996043254338685255943623860840307019568989418694351602630714233230481342666483354842695168837419163563243121109803997 :=
  certifyCurveNat 679 0 164525795205365120710576160183387277463367363975949325272607537602411614175865801814084540763993005396117445632442018896474814195765733865126972147992266821998545614351361537519571436716357228050600027050497013368 467323902786199549070668838061318224886248427609460240008364067636157855842364928040044593884373408621805605207157391865931809312368168086909669393314761790376976713026921028921080795415845595980268629630777456088 P_607871516239352362256231188938840089499171727410828221270703897456055188832790426822600275903273453922481328904731578948891314618830366511979130743721965410825071761730312152830377075569113975292138443761 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_341954080491085792459927599548245460818697848389098924726278120289859387551389464070152941243918749380634373368889191534327739967094710943168698349848203712000478493881429567954980558065165925063018133519916751958931 : Nat.Prime 341954080491085792459927599548245460818697848389098924726278120289859387551389464070152941243918749380634373368889191534327739967094710943168698349848203712000478493881429567954980558065165925063018133519916751958931 :=
  certifyCurveNat 709 158040679152636482842136630609259067966666904708162295266284022377352333981781110265539363663665740536733167489632910592048194132157380089448594787063709351931855630108021969807656516067940702165044511534421590266616 302397479662749550548387931632305966658893631743928659179263044058599358344179594307015302444493009434829833012495121519760720737753481330118648937131627343051174879997923842331158560044352870415816417679899859493167 170191742449725516373561885054516022072011887613964619020479449770463269247239389635851561782407273045438017732691437317943709293294669804707849522013040707820397714964269114596164908778215297086898238427631678234871 P_516546949382304822447020543124237856221597958291690218619755468715799679080648737266092056259695996043254338685255943623860840307019568989418694351602630714233230481342666483354842695168837419163563243121109803997 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_179281984619103681331759342444333492600505452877769352556662952399648308719964363765456191743738646034949824655366653401772140294191828587250963469855442958121703925580259192667700579968950621092962314339696806004033881094591 : Nat.Prime 179281984619103681331759342444333492600505452877769352556662952399648308719964363765456191743738646034949824655366653401772140294191828587250963469855442958121703925580259192667700579968950621092962314339696806004033881094591 :=
  certifyCurveNat 718 51946514411654820877961073034357955821632439871768340753830066285132850120838089373005908601401484991184350993607519910278572064518984683467834713481300954072964964304266847737652686589961563088106716984551575534454468728617 43193134751998768174841666971636533183301460661369483155275762737529569868607645958871543352637553840155506411991603193548518334491667026531777464680566136519011473414909078948428262289837334118632223456419153393207359166438 133416318614415861639510641046047487243699940409947659602564872713841103108664170935228448858910012326835678174015616759154015742315463968629275320508610570598366440547846312688283595138392898355968209393101151221471510292125 P_341954080491085792459927599548245460818697848389098924726278120289859387551389464070152941243918749380634373368889191534327739967094710943168698349848203712000478493881429567954980558065165925063018133519916751958931 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_1640788723234036891548261502050540124279825904737345114598579340361581321405113857181455066838696088511860795245913092101761799097665602409377959964924357701377029080427158602325965507988592763480154394811357262125409001990828017 : Nat.Prime 1640788723234036891548261502050540124279825904737345114598579340361581321405113857181455066838696088511860795245913092101761799097665602409377959964924357701377029080427158602325965507988592763480154394811357262125409001990828017 :=
  certifyCurveNat 747 60482106961310033186834077333148220480428837772426983781294028608281955595305498605059208864690866788337290253708615928689815100488626485388081617682547850264168654686529014920321483879362194459627925951485096040081529735094230 969903139190711663774257167751594830243704900881345941886382327081421372292225767083407371372340827937469693540967341948259915394148386930980025560877621454149068468095202543988783471329645326785266546648431423795394265305051489 564535831711802241203169860144340629334574041320248573447434861250462640711366515483836293797610411369472388398657498296133343508562155571114577166216054613693882954131427066027971270223542097474072554985457713066185606350636983 P_179281984619103681331759342444333492600505452877769352556662952399648308719964363765456191743738646034949824655366653401772140294191828587250963469855442958121703925580259192667700579968950621092962314339696806004033881094591 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_244744968323758644854013330430364716557951671428336609328867890146354554644750998278757382134860424650694691801266133567857974264617118986588682330370234652381790426976604119110483188087329008844496095167785467699044871911243681844427 : Nat.Prime 244744968323758644854013330430364716557951671428336609328867890146354554644750998278757382134860424650694691801266133567857974264617118986588682330370234652381790426976604119110483188087329008844496095167785467699044871911243681844427 :=
  certifyCurveNat 761 43340588620634093343059005041875855649638632376575620015909252261612849961706111294647359336222430762769190417413527462323741423516617717652318709191389390641112497911685825494807869480968051714615125844951526965263908513604069733305 92683124720486146002675370030196216299526478857690710802146739576912686163311074704720792328197335088569776172662478796294673509156045134245794491443039275701704364507648246318585892072372295841950839639477394940596862919834466740968 47660566067614069642874430039554724425861354776468514974197396195341505205450514087733815432157769799062299091368154188898938879426246770984441474362685976264458477442151138470855363882381093930681782445353475688568746525770882919969 P_1640788723234036891548261502050540124279825904737345114598579340361581321405113857181455066838696088511860795245913092101761799097665602409377959964924357701377029080427158602325965507988592763480154394811357262125409001990828017 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_36498613376276805035887937561459210172311741993877755277354103760170975088769553628156946386856274068992135096038835604641110840098429782827202737016125317215724693876584541131991411872778399476471177955454850830004846888319595060273257566859354040163 : Nat.Prime 36498613376276805035887937561459210172311741993877755277354103760170975088769553628156946386856274068992135096038835604641110840098429782827202737016125317215724693876584541131991411872778399476471177955454850830004846888319595060273257566859354040163 :=
  certifyCurveNat 778 4408492771502220312522440236910404070891352379793873786716380837039990956724201368034361892822951871184307188320935130037222559478110916536364310814047162866141688873638786815447293103616384205442642984983028100569480252514444053101821554209973318132 24624812533413651833370026034861006812422144220196579483267984204083535162093508491126791867783830383984025553820922684341417290505969639437223066246407586988234776624491330723479528067555879687765874680517815703730796676991469347820061283545707433732 23869441566262301646722692001855800277168457360884949717327547459048990101376464268574968234993256701446920520889007457921082674120960319207108797469297679717822075487299632480595381813705033078981841762021737924794848020456779356380745766765839159672 P_244744968323758644854013330430364716557951671428336609328867890146354554644750998278757382134860424650694691801266133567857974264617118986588682330370234652381790426976604119110483188087329008844496095167785467699044871911243681844427 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_13819615977113191797958393350645546584383084118109909991685693723128576981761171168443577238240938475838768079953568480327682361613291334673522947267144122549803903273040449166806692569513665198580960587024328229191429366586103291194222871133444614884201649 : Nat.Prime 13819615977113191797958393350645546584383084118109909991685693723128576981761171168443577238240938475838768079953568480327682361613291334673522947267144122549803903273040449166806692569513665198580960587024328229191429366586103291194222871133444614884201649 :=
  certifyCurveNat 835 9169415374034621806623631240918342208277350174323590427940659310556308458116482406141494106456452519283785606982570388397706078996473687620597570754120052275391251759568865393538192861537392135792208800022587701258060013411600486325780080740839463340793265 11831416071125818249616096037741538691543950996749135259940751981332902534258984281511713812173417595524840999723580995506153051581854305950935654062062945387991540333794089141512344934035481121713831443081976747252938024003539032868225549090822594365843623 8699678824328393335660270830036368268199378819408249747123219929714865806585546998101479154609953474102100752339955675992859941349094370094351993496234868822722604226566821767473654187560233781237238855187654150869243309060387987184660677282113044328626103 P_36498613376276805035887937561459210172311741993877755277354103760170975088769553628156946386856274068992135096038835604641110840098429782827202737016125317215724693876584541131991411872778399476471177955454850830004846888319595060273257566859354040163 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_381680090359799675460917639642947819715486188611440415175659511259151968529129911612144827097772534060479224906407140905427287066654759962846578848913166537102528606731540330192504572868371437248478426004249929066451061275957349415508425394410593513366828639613091 : Nat.Prime 381680090359799675460917639642947819715486188611440415175659511259151968529129911612144827097772534060479224906407140905427287066654759962846578848913166537102528606731540330192504572868371437248478426004249929066451061275957349415508425394410593513366828639613091 :=
  certifyCurveNat 853 315337049602777067820420576745204225950889895424433045010835476515908915606387873496860440624369745316417714798449687332298814124371026134326388624231995158104439571109307394515742347940357870453909217458370990707804847738135805536190692718640010746214581172878384 86503133923872552975281684537150284432392792564562735519989051774147905513506973278101340218142013347559381932201208786823493752076168624811803378767587406708024782946356916972300404636089048891989747718155818451039411882978815192763806658409322883338755403775518 302942320042897386453605807495561232725410947323487067777684588982790154321037258459286732296520639385834674716788452087023037769702222395335470315199146356309862621689587757333655198490726141064200595350669695993930885198978328683653754064604142349780216102507194 P_13819615977113191797958393350645546584383084118109909991685693723128576981761171168443577238240938475838768079953568480327682361613291334673522947267144122549803903273040449166806692569513665198580960587024328229191429366586103291194222871133444614884201649 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_3435120813238197079148258756786530377439375697502963736580935601332367716762169204509303443879952806544313024157664268148845583599890645519874340955432438554280429064136876578243983160496357174842228051110349650524609008158035304506241767328874076959220969262828399 : Nat.Prime 3435120813238197079148258756786530377439375697502963736580935601332367716762169204509303443879952806544313024157664268148845583599890645519874340955432438554280429064136876578243983160496357174842228051110349650524609008158035304506241767328874076959220969262828399 :=
  certifyCurveNat 878 2740019791456309609230135337284138194649808582547764751039936747678735242390421132969637744483717424751156569075155126981649893312279341489941273705720889283469194194450985642147296489577050972428672370478881000181269801814464024066443408849609306647364536271248116 2550347096279665781654066647745568622275980116593970304628100486433390252606180522338787882989492783754742744604204153464475685943987490695840417841988763101297900853150725580405654014206881781260590431363231866618800511896927592151500333296707069129587532322780720 3234095443429377970672480795340600525488555730678098206773160979435950092435260820366884931938458472424642124789487065152068869871088253511366087678772332637791814687357507572059451841043951108610555734496480066014168702543489333373868098104610247733205322448665499 P_381680090359799675460917639642947819715486188611440415175659511259151968529129911612144827097772534060479224906407140905427287066654759962846578848913166537102528606731540330192504572868371437248478426004249929066451061275957349415508425394410593513366828639613091 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_4265782151541943252342736623425994226875144501671030357970602673694568884865979133941446704158676322371814303619545966943935242355035265773310560240926241023988079125169870522010410560971612997968081679438947764416234368547619809534522039895169054194198197503442323639718713 : Nat.Prime 4265782151541943252342736623425994226875144501671030357970602673694568884865979133941446704158676322371814303619545966943935242355035265773310560240926241023988079125169870522010410560971612997968081679438947764416234368547619809534522039895169054194198197503442323639718713 :=
  certifyCurveNat 881 0 3520626212560774197612356153772394137379567590932529034656803458733768401080876448466163498444457081854986630481516542300218799321288210071350377129874312151328164387095149979258229291134448001533873515924565267686852023082885821407197571789892023048073629847511830870724395 3440271105427586895275459765002368461540238809228202915058720615973282407121114645475320365066863712220285975992352941658686214780166163896540442166421454585352525294493222235660630179542261279570771574484419497820503667728746824505216616522594823902012386707077962701755227 P_3435120813238197079148258756786530377439375697502963736580935601332367716762169204509303443879952806544313024157664268148845583599890645519874340955432438554280429064136876578243983160496357174842228051110349650524609008158035304506241767328874076959220969262828399 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_6630167893278639640817880751955956302642859555233634949104060556949908873811209744181816871958040500468384629342962542285147539276818010893839409356787690020432050269337461949648634873569175442378206973848081421817053650385892685838970788904737242383927959082595682644851280060321562413 : Nat.Prime 6630167893278639640817880751955956302642859555233634949104060556949908873811209744181816871958040500468384629342962542285147539276818010893839409356787690020432050269337461949648634873569175442378206973848081421817053650385892685838970788904737242383927959082595682644851280060321562413 :=
  certifyCurveNat 911 1 2218185378608862825475921910092021334586343393290247841908750306083317814347538546081979026723773581449545344583401716113105622834727863995977004050997529055624595831166581561801557605700386004162407783302840010503108538613425448091293420142757999818309411446129081713085658145484147065 3620235360700994678308201805632712600523081691436215204577233224490808781928538984791332588247879664727800544285445570058708339764415026279776047191316392730345477342653714963865082235391943505298177269996305219725462514409795463079915396291843204652913636753965096828361863590216719015 P_4265782151541943252342736623425994226875144501671030357970602673694568884865979133941446704158676322371814303619545966943935242355035265773310560240926241023988079125169870522010410560971612997968081679438947764416234368547619809534522039895169054194198197503442323639718713 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_27276510712948323482324761413546804229072724210231174180614105131291925106859316887563994611235378618926934365116947898961096976584829296817255329321822618463107844829350715395979051125701055181859215914911639272430005434175341604514163065471179836523535037718679512110106253923959025794377 : Nat.Prime 27276510712948323482324761413546804229072724210231174180614105131291925106859316887563994611235378618926934365116947898961096976584829296817255329321822618463107844829350715395979051125701055181859215914911639272430005434175341604514163065471179836523535037718679512110106253923959025794377 :=
  certifyCurveNat 952 17398883233240465569873713186276282230457176501712208704948372157936203681726826705355281530665986927347240932836065135904676353843678635650415758430646963655624884069948114599753379504175562763536283098080880927180080351778345260769087040520417346459128549519372273578541201290771978773397 26228655309373203686798848178181634324820268233212111369845414725154606564039550338174403321853955634148326898393878206245046322678237186340066793554765413755626704986146124457885005675546423791514812916205163506998260350315641485500038205748402860751512677638473577870871071674006467431360 18249952672655374894427206005503885172460631726981435850192469192552352650977015104213785896540825174279714878563137080117193119208941230807669105122649456075398074354978516617016085608320908991894309005862401355643739178848972510207460140535741101430051322250377641007041120897962609250885 P_6630167893278639640817880751955956302642859555233634949104060556949908873811209744181816871958040500468384629342962542285147539276818010893839409356787690020432050269337461949648634873569175442378206973848081421817053650385892685838970788904737242383927959082595682644851280060321562413 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_879047448127567403963896831435193103980664303685932602504505351260425187946608950491767609050832969069006805129968096398804092799485995067610531339770450822468202748383716018965063511517144906975647512743041607710392642045223655537122620068588804127899717233833510999138828408326195564769162418277 : Nat.Prime 879047448127567403963896831435193103980664303685932602504505351260425187946608950491767609050832969069006805129968096398804092799485995067610531339770450822468202748383716018965063511517144906975647512743041607710392642045223655537122620068588804127899717233833510999138828408326195564769162418277 :=
  certifyCurveNat 964 540877268209551831995812444612639339705756549830826314499031628475115223478357295374274695037269745122511685520351337017011079144854482409170465845813696591429898275580720171291544450912975724203648833113473308237272023897813829864727945701606200938940980155656103796259626384883704773187254145880 672270666336592014236647492676831922727621561651387506995093573722542190959386237206768172753664097209030698543723802059442329846172031150974130913690187104669008410962038039185292235141999106478432198990169873907314932265216904179308758421230930402857558982977293058646643355681570471796990275633 424782541895837352244489230726251085030179233427509578497234332635461303637012848387024320674593716263400677877560524157781646572675227536949508168538198797237509510294736214568300801809934983326351315882212764070075108482141362964167106809947304440450059539790644399784257721055594958913645357399 P_27276510712948323482324761413546804229072724210231174180614105131291925106859316887563994611235378618926934365116947898961096976584829296817255329321822618463107844829350715395979051125701055181859215914911639272430005434175341604514163065471179836523535037718679512110106253923959025794377 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_1758094896255134807927793662870386207961328607371865205009010702520850375893217900983535218101665938138013610259936192797608185598971990135221062679494057765480540813269968539762190158678744735274843451229199972546242789556159943134757365137399968483246755299932907390229262214013382898807144730859 : Nat.Prime 1758094896255134807927793662870386207961328607371865205009010702520850375893217900983535218101665938138013610259936192797608185598971990135221062679494057765480540813269968539762190158678744735274843451229199972546242789556159943134757365137399968483246755299932907390229262214013382898807144730859 :=
  certifyCurveNat 989 1621380686808419370755454704855711922864692084125071086937915320505617179878655818717403554130051425972949940605365593279272284103402152013688412024162943544420684901803852893998850005651620205741609159377084585585786079716039928043940973603161257192962686619713688481702586202331867258505990350827 1284159889651942872008646760744199982384183080775260782229962950252665244261679217107770772949713402209289163437729258485025502941145502611937180007759892252099359098033953024232868218592193574946928501817584745764127782396489281833269399992573282943251662000319028863913397625721446598793759645357 1071752883630678759955133316488015008298224246246848508679265474596707990171334631059465423631474676290169710543074968285571480525380478081985430510467430691471039061610851942120080913552891803430037185695801968543046881574785859768711002793711891501528633716770741830321145695085768382960072356993 P_879047448127567403963896831435193103980664303685932602504505351260425187946608950491767609050832969069006805129968096398804092799485995067610531339770450822468202748383716018965063511517144906975647512743041607710392642045223655537122620068588804127899717233833510999138828408326195564769162418277 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_302392322155883186963580510013706427769348520467960815261549840833586264653633478969168057513486541359738340964709025161188607923023182303258022780873841371713550992292746592756614863912682544024423048742439478323615748357600787805933228261336860960115041143374107575352073933373584231222826214098849 : Nat.Prime 302392322155883186963580510013706427769348520467960815261549840833586264653633478969168057513486541359738340964709025161188607923023182303258022780873841371713550992292746592756614863912682544024423048742439478323615748357600787805933228261336860960115041143374107575352073933373584231222826214098849 :=
  certifyCurveNat 990 276382570508558462964260588716862811034194518662958918010683635181936284933729592860645684688320775082055556345389758648426636242196582677102863783452006881667861845617793972726261757166369920181176210439133414780524110351451272378044948205978121658693901170382427175404467359001066096962231307504023 246115069800529208662164601786769736442790606307999748590838350540836132962742909662261218632748305442454842131541213972413071212246503728098551892696792256090172779760185493369168130089168970000810159949823014223584318935810946230411640248009163638745190405044428817360887918333380130327468783384981 141234165036026772567997313003553227053366941455774001476464410485115498161085049545545436560771868431579274577948013657241982064701448164946555918717863255710396899937654000045819406670034023085949080671276853837329174419774360118562208270509954754688037765356355755315079282722804449524108034908033 P_1758094896255134807927793662870386207961328607371865205009010702520850375893217900983535218101665938138013610259936192797608185598971990135221062679494057765480540813269968539762190158678744735274843451229199972546242789556159943134757365137399968483246755299932907390229262214013382898807144730859 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_182631052535334274299402303344818051877009116330706806220474072570807758882620554157344925007500250600379409978999874582200504509541543044781895890599880842322965843502501362324540369577917828696576629800669892060589728788942307994430099636954168458163927947515140301530492395408928992778673735249781098069 : Nat.Prime 182631052535334274299402303344818051877009116330706806220474072570807758882620554157344925007500250600379409978999874582200504509541543044781895890599880842322965843502501362324540369577917828696576629800669892060589728788942307994430099636954168458163927947515140301530492395408928992778673735249781098069 :=
  certifyCurveNat 997 179145400850676618501320570534801129692729627503276384330136622503739275361673416157538601659157481999059008285953818980795825378985109119157830048553410298930824614068893474862253380772652486944682682201009395577569271722480051363256672371138093240635223455893506032534708080610439123680262999421275319851 40088033465016713230728014019745613072211519188845055381874376078480053151783578425222699686385954749595620245129039084425166779472073469220559842180038170790271130340798808876241820688804818508425223772550217792898817372179949277110909901747490500567509437641952662945578259137749418065523214179832098957 80991723667061875924558932497090615799321130247758619870082240126169380571335249569444709030780253154877560428425449223945175279069193324526700476120125804109022379168990737242596035783160994121057492586839538277658389137999252606807160531866121205966650120056726945037389433847700696132127389179720207054 P_302392322155883186963580510013706427769348520467960815261549840833586264653633478969168057513486541359738340964709025161188607923023182303258022780873841371713550992292746592756614863912682544024423048742439478323615748357600787805933228261336860960115041143374107575352073933373584231222826214098849 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_5756383416554170370141785455686848751911732141219920651178338334091414951024968150667563258128713112403237290922274101424011653658697058882932708494062553873639415997597180279059318473150382034724229751840627804875195990094598908126268732515512207262936634099251963490277673391273021570789174262301613771838127082320349 : Nat.Prime 5756383416554170370141785455686848751911732141219920651178338334091414951024968150667563258128713112403237290922274101424011653658697058882932708494062553873639415997597180279059318473150382034724229751840627804875195990094598908126268732515512207262936634099251963490277673391273021570789174262301613771838127082320349 :=
  certifyCurveNat 1017 2843212261859231706384366100819173264938761587289252053559226995572102537198050946100466953064819752658304464847682811593726348722616778868723436096427368395889488067907734077277218836384702401452152826524551164536047401547103445725424324467249523418739447183547248342589657251413898462948503500730032160371147674956370 1682972569625140918965917194975916753682047177994973592167660595533907053392963806819156135029214748907785391287839094691661651992526593884527849729871566302583236832135358001115949982572364609734846590440676285151657171680847847441580918462454246210915152936196475183819824085857181204373715987440849401686594420820467 2138068523417982446554367829556496808683699286227212607414171686153430803832116199387967348484447091092530147974683115395006895680539268331961045286082597613372764807855192070657153724201756776484539479869252258704798796709172114457036274328889569343840305262975609228043644940190071941336060351100184098739485655071566 P_182631052535334274299402303344818051877009116330706806220474072570807758882620554157344925007500250600379409978999874582200504509541543044781895890599880842322965843502501362324540369577917828696576629800669892060589728788942307994430099636954168458163927947515140301530492395408928992778673735249781098069 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_258556928736771812712639499595575968168885534509744211177584094058628380525201996202207627461216422780437254902606437093948205963953790540717616158712779742296732012129035796361393266932154982357202245642410504139104065411253351057018240986725048352951762958915900730263859700453711813486318006903195247715089657496612289299770583481146451 : Nat.Prime 258556928736771812712639499595575968168885534509744211177584094058628380525201996202207627461216422780437254902606437093948205963953790540717616158712779742296732012129035796361393266932154982357202245642410504139104065411253351057018240986725048352951762958915900730263859700453711813486318006903195247715089657496612289299770583481146451 :=
  certifyCurveNat 1061 258556928736771812712639499595575968168885534509744211177584094058628380525201996202207627461216422780437254902606437093948205963953790540717616158712779742296732012129035796361393266932154982357202245642410504139104065411253351057018240986725048352951762958915900730263859700453711813486318006903195247715089657496547287587788526385978451 38964439943379827730847012728109332030763832537698984365322654807727425804120427313655304820011162386665239977826167064790628800791522804206533522159585839592230064222715763606164903848846813765401037837398894025679354818911580823965322459547388556791522038148234113318274695485251784568789725927102025381347407592251949436494921438923472 145685860464564432486483781575209339366243607085886307316545911741521918125573617800256712697883383602993610799903189532164809041357798728647346540430886804421208982484123548865495167872748935553801598582834146555349414755810174820462988125527005997659762681921998445244399029468558227317554975559250056782621965986043425506349961477998967 P_5756383416554170370141785455686848751911732141219920651178338334091414951024968150667563258128713112403237290922274101424011653658697058882932708494062553873639415997597180279059318473150382034724229751840627804875195990094598908126268732515512207262936634099251963490277673391273021570789174262301613771838127082320349 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_607091668673940216249277545050412373260543235028879407844967452849659437473174287082783509278936160688466674511319914296590387603363500189604962740657606834912726764478974496530175329198976683295862130087099420948906440336518992975497844376452132997228405120779398341237907332534869514879966899852806463360584686422212306162709849048123607329 : Nat.Prime 607091668673940216249277545050412373260543235028879407844967452849659437473174287082783509278936160688466674511319914296590387603363500189604962740657606834912726764478974496530175329198976683295862130087099420948906440336518992975497844376452132997228405120779398341237907332534869514879966899852806463360584686422212306162709849048123607329 :=
  certifyCurveNat 1127 61159720546011009545408687053367383387136889012004969519280586986017877981067546924533095312166625460277714147957406325840112233821202699045776291128733980635170018204874558119636843915182510462737312011207143855756514322653726739333465817255425943561687746168268726931994515830037582931955693053369009575426068621505463402134284019872355391 468268550374553588661520759101522970003867538678878635859588887116382571655105208708663633814669791382203426775087920801272718182924728087755606771825509703884308278827931123672163815153762831258785609846228729581896220676806610786743172207245243641399428834202745632139469912249303416104829451100993016425996714648988362986216164545674251584 25829532988981816856110172400463632369529080455023913028157391957308158656630757037644975248874201015173527555376673591610309592067905056308446870038998564945373740793769015756908713666950659004234368102623856638290677868199814385575737483595651881791305463639135087647865940109579384356610370590155984207958000268995986137436513883003333114 P_258556928736771812712639499595575968168885534509744211177584094058628380525201996202207627461216422780437254902606437093948205963953790540717616158712779742296732012129035796361393266932154982357202245642410504139104065411253351057018240986725048352951762958915900730263859700453711813486318006903195247715089657496612289299770583481146451 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_136595625451636548656087447636342783983622227881497866765117676891173373431464214593626289587760636154905001765046980716732837210756787542661116616647961537855363522007769265975832858487159783358347896319375463520320273218429600921527376442430410387650990011758533411675226312014707388167622790205931529227745637373564299432337503376538204952561 : Nat.Prime 136595625451636548656087447636342783983622227881497866765117676891173373431464214593626289587760636154905001765046980716732837210756787542661116616647961537855363522007769265975832858487159783358347896319375463520320273218429600921527376442430410387650990011758533411675226312014707388167622790205931529227745637373564299432337503376538204952561 :=
  certifyCurveNat 1138 55601296192960255887900312576647523639290559522648553909925968951303459371528443137987831409283974758171209122230895731124441525300883568656223780510349012289715785648744420968172384811537311493808319057996893046911943074137130392420632008116321162794635288961048698958196403698405619171145539115523710146186840054500675096054257945823962584368 17726001337819083679740696020465811558735912276189352957287375109280145832973930047959399287061467585043669746916828001234496454884854067597056858400654648417194178126167574211699688784318324424025112584113142683769382309075297800465358524700948549150189091665172673997770041088093294477877996174902864387662460957714399445106407617230176906284 27757975976038207287845450260288397252844947281287549673986221562374660144286314805092421258475362221497837106106229212956660223564365888192406696914030650464161182171418765407516035517810171812689245845813391879438320964950756858637677820598072741980320149640499275518031621091458518091073646775289602240711608504385639543853253177215712746189 P_607091668673940216249277545050412373260543235028879407844967452849659437473174287082783509278936160688466674511319914296590387603363500189604962740657606834912726764478974496530175329198976683295862130087099420948906440336518992975497844376452132997228405120779398341237907332534869514879966899852806463360584686422212306162709849048123607329 (by decide +kernel)

private theorem P_413071 : Nat.Prime 413071 := by
  refine certLucas 20 413071 7 [(2, 1), (3, 1), (5, 1), (7, 2), (281, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_7
  · exact P_281

private theorem P_196331 : Nat.Prime 196331 := by
  refine certLucas 19 196331 2 [(2, 1), (5, 1), (29, 1), (677, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_29
  · exact P_677

private theorem P_1177987 : Nat.Prime 1177987 := by
  refine certLucas 22 1177987 3 [(2, 1), (3, 1), (196331, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_196331

private theorem P_18847793 : Nat.Prime 18847793 := by
  refine certLucas 26 18847793 3 [(2, 4), (1177987, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact P_2
  · exact P_1177987

private theorem P_5303 : Nat.Prime 5303 := trialPrime_sound (by decide +kernel)

private theorem P_52583 : Nat.Prime 52583 := trialPrime_sound (by decide +kernel)

private theorem P_105167 : Nat.Prime 105167 := by
  refine certLucas 18 105167 5 [(2, 1), (52583, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact P_2
  · exact P_52583

private theorem P_54476507 : Nat.Prime 54476507 := by
  refine certLucas 27 54476507 2 [(2, 1), (7, 1), (37, 1), (105167, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_7
  · exact P_37
  · exact P_105167

private theorem P_3847 : Nat.Prime 3847 := trialPrime_sound (by decide +kernel)

private theorem P_6563 : Nat.Prime 6563 := trialPrime_sound (by decide +kernel)

private theorem P_7725845467 : Nat.Prime 7725845467 := by
  refine certLucas 34 7725845467 3 [(2, 1), (3, 2), (17, 1), (3847, 1), (6563, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_17
  · exact P_3847
  · exact P_6563

private theorem P_95159762808337220355550453 : Nat.Prime 95159762808337220355550453 := by
  refine certLucas 88 95159762808337220355550453 5 [(2, 2), (3, 1), (11, 1), (17, 1), (19, 1), (5303, 1), (54476507, 1), (7725845467, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_11
  · exact P_17
  · exact P_19
  · exact P_5303
  · exact P_54476507
  · exact P_7725845467

private theorem P_19708747 : Nat.Prime 19708747 := by
  refine certLucas 26 19708747 5 [(2, 1), (3, 1), (17, 1), (23, 1), (31, 1), (271, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_17
  · exact P_23
  · exact P_31
  · exact P_271

private theorem P_16831 : Nat.Prime 16831 := trialPrime_sound (by decide +kernel)

private theorem P_884881 : Nat.Prime 884881 := by
  refine certLucas 21 884881 19 [(2, 4), (3, 2), (5, 1), (1229, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_1229

private theorem P_2207 : Nat.Prime 2207 := trialPrime_sound (by decide +kernel)

private theorem P_24953 : Nat.Prime 24953 := trialPrime_sound (by decide +kernel)

private theorem P_1211567963 : Nat.Prime 1211567963 := by
  refine certLucas 32 1211567963 2 [(2, 1), (11, 1), (2207, 1), (24953, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_11
  · exact P_2207
  · exact P_24953

private theorem P_2423135927 : Nat.Prime 2423135927 := by
  refine certLucas 33 2423135927 5 [(2, 1), (1211567963, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact P_2
  · exact P_1211567963

private theorem P_72694077811 : Nat.Prime 72694077811 := by
  refine certLucas 38 72694077811 3 [(2, 1), (3, 1), (5, 1), (2423135927, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_2423135927

private theorem P_824990206315408551634003 : Nat.Prime 824990206315408551634003 := by
  refine certLucas 81 824990206315408551634003 2 [(2, 1), (3, 1), (127, 1), (16831, 1), (884881, 1), (72694077811, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_127
  · exact P_16831
  · exact P_884881
  · exact P_72694077811

private theorem P_222086356675411948549378732319145734369 : Nat.Prime 222086356675411948549378732319145734369 := by
  refine certLucas 129 222086356675411948549378732319145734369 3 [(2, 5), (7, 2), (31, 1), (281, 1), (19708747, 1), (824990206315408551634003, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_7
  · exact P_31
  · exact P_281
  · exact P_19708747
  · exact P_824990206315408551634003

private theorem P_1033 : Nat.Prime 1033 := trialPrime_sound (by decide +kernel)

private theorem P_10181 : Nat.Prime 10181 := trialPrime_sound (by decide +kernel)

private theorem P_8474161 : Nat.Prime 8474161 := by
  refine certLucas 25 8474161 7 [(2, 4), (3, 1), (5, 1), (17, 1), (31, 1), (67, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_17
  · exact P_31
  · exact P_67

private theorem P_813519457 : Nat.Prime 813519457 := by
  refine certLucas 31 813519457 5 [(2, 5), (3, 1), (8474161, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_8474161

private theorem P_3254077829 : Nat.Prime 3254077829 := by
  refine certLucas 33 3254077829 2 [(2, 2), (813519457, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact P_2
  · exact P_813519457

private theorem P_587 : Nat.Prime 587 := trialPrime_sound (by decide +kernel)

private theorem P_10889 : Nat.Prime 10889 := trialPrime_sound (by decide +kernel)

private theorem P_413783 : Nat.Prime 413783 := by
  refine certLucas 20 413783 5 [(2, 1), (19, 1), (10889, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_19
  · exact P_10889

private theorem P_231718481 : Nat.Prime 231718481 := by
  refine certLucas 29 231718481 3 [(2, 4), (5, 1), (7, 1), (413783, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_7
  · exact P_413783

private theorem P_6528899920657 : Nat.Prime 6528899920657 := by
  refine certLucas 44 6528899920657 15 [(2, 4), (3, 1), (587, 1), (231718481, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_587
  · exact P_231718481

private theorem P_10725065267031680054712606353713 : Nat.Prime 10725065267031680054712606353713 := by
  refine certLucas 105 10725065267031680054712606353713 10 [(2, 4), (3, 1), (1033, 1), (10181, 1), (3254077829, 1), (6528899920657, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_1033
  · exact P_10181
  · exact P_3254077829
  · exact P_6528899920657

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_804411331807275605754131274819633306526657736683 : Nat.Prime 804411331807275605754131274819633306526657736683 :=
  certifyCurveNat 106 0 667488217530896137512550357971710875464317708515 729094188718436524541465462871383900706011153700 P_10725065267031680054712606353713 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_267266469404299127287415869304789904708027420083682613 : Nat.Prime 267266469404299127287415869304789904708027420083682613 :=
  certifyCurveNat 162 2352859840512 201823883159982822988426714187984591793304455434200176 124360673560957959064120431119930094775359868829266490 P_804411331807275605754131274819633306526657736683 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_10296912600503084781581596989019152185560396964484425026900288309 : Nat.Prime 10296912600503084781581596989019152185560396964484425026900288309 :=
  certifyCurveNat 180 0 8208751029308754006707377181075351768429461995255228841082005309 1061101913523616937874750843151803656170688338452658204377241759 P_267266469404299127287415869304789904708027420083682613 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_15272821991771106905224715425544186000105970608359455801257899205378700101 : Nat.Prime 15272821991771106905224715425544186000105970608359455801257899205378700101 :=
  certifyCurveNat 215 3428085368621936401407631413581095134370600876010014702865494062828478649 4089167475907953668025656772782743559671275933442418301297721770161324820 6239951436182510745086772343840009213906834616842963741556795405636308055 P_10296912600503084781581596989019152185560396964484425026900288309 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_797656185749260503114159562923898502117832114104162903936488189623802251635971812793 : Nat.Prime 797656185749260503114159562923898502117832114104162903936488189623802251635971812793 :=
  certifyCurveNat 246 1 234255844325730803777977489952290876225130897655218504787280568330545021313304577706 23513662832923250401667898769935422088881901728508895307318834480689899971428264197 P_15272821991771106905224715425544186000105970608359455801257899205378700101 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_228502527127067509718746323970647244569326948340724927063702567054676735044128476930784903689 : Nat.Prime 228502527127067509718746323970647244569326948340724927063702567054676735044128476930784903689 :=
  certifyCurveNat 281 72636000413468723636521674359295692416331303488942949462462795482829135641013436193075016205 204401911280519360690195178855140496609069847171925908244957579294107943486998116031501524790 160458351801809401251860440674215925829552286802827132889312074086954184937303023696904270782 P_797656185749260503114159562923898502117832114104162903936488189623802251635971812793 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_1101448903490386500557195155465119147819570134471260951398171050674716077650524520863903299719537849 : Nat.Prime 1101448903490386500557195155465119147819570134471260951398171050674716077650524520863903299719537849 :=
  certifyCurveNat 309 932441414185003715002163879935673758955254807792167716552292343355593622629932853395851699151281053 740004595679317608395377840708082322737071374273719545741207764406028469337433208397523064755969203 792205600040388918834406532149711950791866095623807335336062412247538650936065330826355252463453456 P_228502527127067509718746323970647244569326948340724927063702567054676735044128476930784903689 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_8811591227923092004457561243720953182556561075769935496866725569032688294921261287974249411266572621 : Nat.Prime 8811591227923092004457561243720953182556561075769935496866725569032688294921261287974249411266572621 :=
  certifyCurveNat 332 8811591227923092004457561243720953182556561075769935496866725569032688294921261287974249411266572620 1634761605296398961748147687545851115541042120285899655523658329986131390932486784507770153058929807 2394603679733708219275173741265984205181483975276745529190522272785606734461423296372535499429379240 P_1101448903490386500557195155465119147819570134471260951398171050674716077650524520863903299719537849 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_5119534503423316454589843082601873799065361985022337048786675874901478241920306646647267696286732242967 : Nat.Prime 5119534503423316454589843082601873799065361985022337048786675874901478241920306646647267696286732242967 :=
  certifyCurveNat 335 5119534503423316454589843082601873799065361985022337048786675874901478241920306646647267693933872402455 2886615312572866101713341043855794563545130374395295005266719123917026896053726965819376797851414424627 4743430130928632710474742518055878827758678725341341660487767172817599924332357590650350191766481326665 P_8811591227923092004457561243720953182556561075769935496866725569032688294921261287974249411266572621 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_11736739125382164904413803600822279879056454292228808204137322878177524990314197749083368851286736853242480025893 : Nat.Prime 11736739125382164904413803600822279879056454292228808204137322878177524990314197749083368851286736853242480025893 :=
  certifyCurveNat 344 0 5330246165066819604973582020304720200167792885649032420145631360319676147968811764065551309633007203300216692209 7728560086587410256614653475259848378874818621338688961067148770194104868000107446007452796157521977303388519617 P_5119534503423316454589843082601873799065361985022337048786675874901478241920306646647267696286732242967 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_5876984329209112961246741532254143492959454583564900047290347638434654993153233526787763443431462699476663569206241397 : Nat.Prime 5876984329209112961246741532254143492959454583564900047290347638434654993153233526787763443431462699476663569206241397 :=
  certifyCurveNat 375 1194104076057438755601290967930627689655987049702574793657026014620985925975600943160583577824633380476546043828876177 1891686364917619376912069379649744877107751278414549859669590158673678772418050829730313555537239990933275329486338264 2640380302128050089855868564750013890583049843958791655575790311347448232152480185305941258416211378272164482076888830 P_11736739125382164904413803600822279879056454292228808204137322878177524990314197749083368851286736853242480025893 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_19338005059022819420814363507086095185588440648006142747197210399280372793509819537397576761504827518419522125554349451961348945741 : Nat.Prime 19338005059022819420814363507086095185588440648006142747197210399280372793509819537397576761504827518419522125554349451961348945741 :=
  certifyCurveNat 394 19338005059022819420814363507086095185588440648006142747197210399280372793509819537397576761504827518419522125554349451961348945740 4759507634939108560268162080960184276881700591440507563236245165502757053217097942345270070630307992864539092965993356455923548316 5425448072879101204833174157947082563012956508881467512156433956486178445324418901193838836142789415483142840058530030651563603184 P_5876984329209112961246741532254143492959454583564900047290347638434654993153233526787763443431462699476663569206241397 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_29151981941805872537131937251694909451370928001041308920731215126360418950779522339864452580617027283789752996653803455603100963700171610611949 : Nat.Prime 29151981941805872537131937251694909451370928001041308920731215126360418950779522339864452580617027283789752996653803455603100963700171610611949 :=
  certifyCurveNat 435 29151981941805872537131937251694909451370928001041308920731215126360418950779522339864452580617027283789752996653803455603100963700171610611948 3049847628146406770870159067903150288958148422285349160592542423976114089352825784097374914484887612750103057402661551323852250048096999257291 28479838916240526940660659671294744221168076506819551349035697432403038178914131226242447226514543244179786576270523143142600121892023223437285 P_19338005059022819420814363507086095185588440648006142747197210399280372793509819537397576761504827518419522125554349451961348945741 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_145759909709029362685659686258474547256854640005206544603656075631802094749390126027532272555089070951902780718787011349237063287570652946359419 : Nat.Prime 145759909709029362685659686258474547256854640005206544603656075631802094749390126027532272555089070951902780718787011349237063287570652946359419 :=
  certifyCurveNat 476 145759909709029362685659686258474547256854640005206544603656075631802094749390126027532272555089070951902780718787011349237063287570649555264635 10843529919097072542688157187381087601513415741409406780044640225703868566096504333207393630056373001770435514661950518722519805195713941959856 94456116997320027585994354653257057727005096179050025382648914528711291327505144880681321216742967266705046318542097928263552087377462503370725 P_29151981941805872537131937251694909451370928001041308920731215126360418950779522339864452580617027283789752996653803455603100963700171610611949 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_1137364575459556117036202531874876892245236755960626667542328358154951745290098186863850479217198230960479996152146576325457713158003993887569126947 : Nat.Prime 1137364575459556117036202531874876892245236755960626667542328358154951745290098186863850479217198230960479996152146576325457713158003993887569126947 :=
  certifyCurveNat 478 0 421092098110949746306760438911632141122619871001511653318028328458420323472874858221225580558176777074648855707146553156628365104521869648623737650 807146408106432716454275070878118996196200465085889028259990655929571327939042627793316052424500381545024189134642009170572064958757941758127474400 P_145759909709029362685659686258474547256854640005206544603656075631802094749390126027532272555089070951902780718787011349237063287570652946359419 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_22346504091089082719466977059509783447459415133729046869722358716104776190313296384721746938218085005640281030002802751231034564858125553348424505485252997710002937 : Nat.Prime 22346504091089082719466977059509783447459415133729046869722358716104776190313296384721746938218085005640281030002802751231034564858125553348424505485252997710002937 :=
  certifyCurveNat 491 0 14651436555758588250004089019808371106316607708679848159384883864278550768179684524743520009802299906793878389547116156983325724607836763132591487013593031006307023 10860011060407841654661614678801817564567507372801093973983626871726946427866973254302436425010843607415861511492690716364204560607579887386611141570318025466694242 P_1137364575459556117036202531874876892245236755960626667542328358154951745290098186863850479217198230960479996152146576325457713158003993887569126947 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_122471528807017225873992015816611751144073698709910152541500042128639834382233111001752987653122082909298299457646309889078603763350898344806916313006005116206601931210130000667 : Nat.Prime 122471528807017225873992015816611751144073698709910152541500042128639834382233111001752987653122082909298299457646309889078603763350898344806916313006005116206601931210130000667 :=
  certifyCurveNat 545 0 5167798474233522722736360350759026445553976110573409937669696078212896898797500389721704027687571929321719786070816895655500592232698429086813786006605858564196879517466824912 43679014486380756255352171749809314814500253935941213608737806755612426724342067901801398683393922870074257571626585141823332923579146871764358600729174369310303840011235853674 P_22346504091089082719466977059509783447459415133729046869722358716104776190313296384721746938218085005640281030002802751231034564858125553348424505485252997710002937 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_312624104412623261735764091186358759178320675012623802797624735177711059363529970499184435922534180499492692288670734213412333184236350014295983782897624314588938319249909391578641922568888784533 : Nat.Prime 312624104412623261735764091186358759178320675012623802797624735177711059363529970499184435922534180499492692288670734213412333184236350014295983782897624314588938319249909391578641922568888784533 :=
  certifyCurveNat 587 0 9638216861036003396486487930098090323636719587052457303513360613401867360245527495613131741914707861371104083533047792093956673900520403100537732702439748318106288025478289754887756264539909513 118523079015402284985242830208987411830582741909337632031698683584631803864668986517270137547122223019234946585810692440164090687231516260466216590693990184580601189683157302321036060083182458033 P_122471528807017225873992015816611751144073698709910152541500042128639834382233111001752987653122082909298299457646309889078603763350898344806916313006005116206601931210130000667 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_167493179600767284523659389563152339900111684489691096805885746482879377515169617510603630982548637919695738753896917218763191405450708072281057990051797668369646301264013959171705531771150731832315167997 : Nat.Prime 167493179600767284523659389563152339900111684489691096805885746482879377515169617510603630982548637919695738753896917218763191405450708072281057990051797668369646301264013959171705531771150731832315167997 :=
  certifyCurveNat 649 19480761422033661517950433069419148270431682943845890135466588732818525676206972444514724534616999386325200212871609192363103112242018898847074871582526875137594106733044154495316505210047749352285007957 14047239581276167754532413619305520088106889099392886720891443809566894682432227112721606109581112406897691048264463468817710776870953865894696460372898682249973667883081713151852781894047697713263241250 94147724589059345018251331836688732522266271210344674387124364674616532017285676107356068428846131208903799291251921976650445077456683590493694331800450944267117532978273091455372355685929248758935977330 P_312624104412623261735764091186358759178320675012623802797624735177711059363529970499184435922534180499492692288670734213412333184236350014295983782897624314588938319249909391578641922568888784533 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_27722206681506194742125233055761163063252580073627457665220421126345995309890013074912525453421163288800372537690827973650016446626635168103799670191446307726138901898180660732735397008340166068494010749721019287 : Nat.Prime 27722206681506194742125233055761163063252580073627457665220421126345995309890013074912525453421163288800372537690827973650016446626635168103799670191446307726138901898180660732735397008340166068494010749721019287 :=
  certifyCurveNat 678 0 16762102408535196362101758191499668321630186072952107085932432777855629049126978248877699607716868304423868809690903207814791651403818844432586730416519340494438222146913047113280902412919127428962095531370784518 18275959907004158972660883537848439058060796884197232200981071778806496189647027940122503330806726165424825515759877763132018263145586522651443287996620366179300598255091924666767392223268349805692539275526578165 P_167493179600767284523659389563152339900111684489691096805885746482879377515169617510603630982548637919695738753896917218763191405450708072281057990051797668369646301264013959171705531771150731832315167997 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_257562182008309671048989759997510663177370040626844433887082042864572403539752999992619407335704386234555199991931586020100018600128342345036502925501441473092479153621688791657198542518110992618775010673586231954178506791 : Nat.Prime 257562182008309671048989759997510663177370040626844433887082042864572403539752999992619407335704386234555199991931586020100018600128342345036502925501441473092479153621688791657198542518110992618775010673586231954178506791 :=
  certifyCurveNat 705 223998898988031847001131695770683294504805193670761647706213472850706116502889502459974784930107770643962713591139755332550032379880906770745440185632669264197600884027611126444198350953186129737253342733268190370033725230 150933265996297008736831503541492203813079692851956827230602027782964165068947549032699907873178702725827909126638810574778147684757272130867548258533944518144339703734706773511738147391690177054553405521264609233551140242 207015245672931584221572143349355702988955694876498938336585237588587453250866554926509838430095259802815360860350628752745931332382519805940488516168171728050747824973593324840766062055397211577375539616059189146504969902 P_27722206681506194742125233055761163063252580073627457665220421126345995309890013074912525453421163288800372537690827973650016446626635168103799670191446307726138901898180660732735397008340166068494010749721019287 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_1822114384379234468687920293471029276264429967093148381134541977291874344235455167339786262897776595058456318355720131419860463291982752609556179436652411519282971555732292710045462724810813714805996145399539484236141308399815489 : Nat.Prime 1822114384379234468687920293471029276264429967093148381134541977291874344235455167339786262897776595058456318355720131419860463291982752609556179436652411519282971555732292710045462724810813714805996145399539484236141308399815489 :=
  certifyCurveNat 738 1005940281497173414261218496006313789078736760889906812856822165905719875186955025132786809760036044584463565336733086635479208020262254505961451476089351601902670215697066246609117758071924987715716175450879880876643204573042627 1744823247864243072609143850254476984076543866706572051093729645209276078774252411646687004084702171761207247006782287484650619127515425683144386835184523800038970313049492718737354509009533870195651887685352481879079439766630830 70572966083681746996332880802284328358136108969084078767613233351166071721583837410398986138523626979204814378935696588914835147990906888292231862307184951012893113594626619924829874544765387964863619242957168294756784809038312 P_257562182008309671048989759997510663177370040626844433887082042864572403539752999992619407335704386234555199991931586020100018600128342345036502925501441473092479153621688791657198542518110992618775010673586231954178506791 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_246032884283422735400730466999270057484964142520628235757562767003865785004087306137063171506126909742097140005183245595557058960743857336128334212490992761901680265774475864219536536099547440131233952838721317588425078895459179033905627 : Nat.Prime 246032884283422735400730466999270057484964142520628235757562767003865785004087306137063171506126909742097140005183245595557058960743857336128334212490992761901680265774475864219536536099547440131233952838721317588425078895459179033905627 :=
  certifyCurveNat 761 0 73867779709118370905141213436975511147071034453016018574725479775560464282043117644230923510576580247010488302101511330561869547902530850195273596758541982414595653030348613739597884379479839694361078097054530556255824052686605915992753 142748910908945751207876252196603962884427496266454918401312795758101003093471488003848811667778507735810658695478955986516866148417238929959905432579855619301901321461939335837218273700216890134735670961473184512627558945314969556088199 P_1822114384379234468687920293471029276264429967093148381134541977291874344235455167339786262897776595058456318355720131419860463291982752609556179436652411519282971555732292710045462724810813714805996145399539484236141308399815489 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_798130676615423353639969634945632066481223678336917996797533616160540606553259221108632928365875695203363122176814448713353410006308286419910609764428681718823833221372557687043702684272951798044359677147968942196080114160892349318259868569 : Nat.Prime 798130676615423353639969634945632066481223678336917996797533616160540606553259221108632928365875695203363122176814448713353410006308286419910609764428681718823833221372557687043702684272951798044359677147968942196080114160892349318259868569 :=
  certifyCurveNat 788 126088606055095683785572612048755843823006895473459164196175910451423593017105910353243214790324769204456487375570787056907308739145115366406584133020315006789170084234516638368129928337509708943918616590316463241961635991004756243489134865 542252046575542013859319124027733784191911055908484383284578742564030813946388390818019484790453777943067848075965405963963192633573309173440798019010182784502583852308927494998847435075582705386405672791926359969140835451134188859488086138 334756449171362564138371376880213143627643731001245522177345540595880535754768404039163640840018860813857773435423747700488681095545928737707687085336575210245001361061472695484001592359320337665476182286890303478727233041885038419450865402 P_246032884283422735400730466999270057484964142520628235757562767003865785004087306137063171506126909742097140005183245595557058960743857336128334212490992761901680265774475864219536536099547440131233952838721317588425078895459179033905627 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_337242970941768723579860676958165526502117792404448870783054504392637331818488605996387037181760186957206236362416974107253710579078151881077230967995538080936925695657538490656139175584133111106019123868864960200826753700910875687843478562011442039 : Nat.Prime 337242970941768723579860676958165526502117792404448870783054504392637331818488605996387037181760186957206236362416974107253710579078151881077230967995538080936925695657538490656139175584133111106019123868864960200826753700910875687843478562011442039 :=
  certifyCurveNat 799 167210872456396866625624591731795525100514751705067525821740612356280306152299730623382030601343777971320983592231848750671197778718394704954175278543498035394706355704140809890581365284740327372407620601089267903993379101499888556587646226773676732 148738705133261241583066371106494222075216414859056955157368207101776009096437451155379294571889553187318341916531007658409982081214944706967816136664123367650401984205753806054796778292923285325603998235798144109229342106545970467136826348960118701 332093071779893131457073535443080417998694227342568554974426139316106280881102466795235859508081139734477482233710073166704581730143169427210369013296615502309199998175538322528945913597213575111111108943170097166538753672350826514278162231301752 P_798130676615423353639969634945632066481223678336917996797533616160540606553259221108632928365875695203363122176814448713353410006308286419910609764428681718823833221372557687043702684272951798044359677147968942196080114160892349318259868569 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_920348781760091351330318748166355044664628585312514616089384263642322880960064962784586288260325302565264105708146785458619219637018951617177521390198923371664522265724275297886527843876918529832582697351541878369279403468202635426860000007747678038530898901 : Nat.Prime 920348781760091351330318748166355044664628585312514616089384263642322880960064962784586288260325302565264105708146785458619219637018951617177521390198923371664522265724275297886527843876918529832582697351541878369279403468202635426860000007747678038530898901 :=
  certifyCurveNat 828 2348277955559424000 178346162722353438483524813601887260434026291764705591894560176785881276221373717643075308897958983346983472234358735548844903504216453140788074761806749973092934675373857711460712621459683363014839125479856191735638088851942928786945802568632877458120577663 214230391675846815523961483283868158151789896501023335922420090108795801851237590021913187367608495930052012259221502467001363561912086149779777857808647166675681681343132333016594965470052167678587683645675878178657073249780333651566277599527461995025981256 P_337242970941768723579860676958165526502117792404448870783054504392637331818488605996387037181760186957206236362416974107253710579078151881077230967995538080936925695657538490656139175584133111106019123868864960200826753700910875687843478562011442039 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_3629855595261800289646777142768104296157295140472557645856531535805321442506496213222408320898722993317401632912930921848794202248456931606137115300850480364365707674427739774515868467717317717811931077961931421547720885511924771176378130363046970474289548503487 : Nat.Prime 3629855595261800289646777142768104296157295140472557645856531535805321442506496213222408320898722993317401632912930921848794202248456931606137115300850480364365707674427739774515868467717317717811931077961931421547720885511924771176378130363046970474289548503487 :=
  certifyCurveNat 859 27325991648164555513517020962003187067355765363730803804168330584805664409751616396172295334584325195514355903402862990260719803770816902779410976315320176273326063818493108727303579021983660201172409605082237425786039264720232127782596176316693329598324403257 1590081396611775618846969910055265297314800292162379432075688662934708402245917910111381436219367390482264512768709325251379839483650925842999997018265774914956926171491033582976927178625606258797257057494113751781773332054221131697776594543950873853734291014350 1034780158639704787807565444654833076834157333817485535291613424606838330483708566520205056442963957608555713170852608039928888676746643628009702017250630399726736631951348889442769055054297481640320694289470549509816001905120942134312023512832640029601183858765 P_920348781760091351330318748166355044664628585312514616089384263642322880960064962784586288260325302565264105708146785458619219637018951617177521390198923371664522265724275297886527843876918529832582697351541878369279403468202635426860000007747678038530898901 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_36221155763344962836189084684493733961331559298105651827823674497473762765566823410836441863241686862698160903180561417529149855079806385067472105952029875481985237006171581631341546169853327561592836674784353823187861633859393793333881492211971022715625554629540913657130657 : Nat.Prime 36221155763344962836189084684493733961331559298105651827823674497473762765566823410836441863241686862698160903180561417529149855079806385067472105952029875481985237006171581631341546169853327561592836674784353823187861633859393793333881492211971022715625554629540913657130657 :=
  certifyCurveNat 871 0 30875646926639457694437032197989317010408871083819505695519736404008386369486926047645662038599080571572055237178101544160574485979710482193938200433612037343184028584868391353862944023098926507580714533968890878944552897526409793627669456337871719051643882119806747554215372 10268206754139978830515370510137237817516299029219746194297299205526234645577018342841296211788244926372712741080622081766587507634930137679600857248320384843316457282494266401119330447370967152802890833351588757687744504986524955981333571287598497261662416950124043626171442 P_3629855595261800289646777142768104296157295140472557645856531535805321442506496213222408320898722993317401632912930921848794202248456931606137115300850480364365707674427739774515868467717317717811931077961931421547720885511924771176378130363046970474289548503487 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_4354941999738491571720686029786050621638816037529838730562896032180265444829630312331687078101274494875925281711205260352364745375955281289497006224485486411563584501147376316570191809661834607294062966744057085797509621225901318467359823588741754756659705073094983300382582572901 : Nat.Prime 4354941999738491571720686029786050621638816037529838730562896032180265444829630312331687078101274494875925281711205260352364745375955281289497006224485486411563584501147376316570191809661834607294062966744057085797509621225901318467359823588741754756659705073094983300382582572901 :=
  certifyCurveNat 915 841184186901110034359627815877721546134889584998539326998332520579510152924494889604326155780713439013231721425612694219069218472848776991917310602174952474977888030117369703370096870201156332111072242636538462871307511281805683943449331240248342418409844645301181011172616802305 2448933754754822979384687609872617263514305255608187843868396507906718216007102189548987127364805136569998221302547827848213372255337263043057326984627010673856198858719113098440135930211799752605405549245806786695521067366634984145812428456294550066888519239252515463374808183465 626387601835424491726258970197391829569712761653302324065653740318304988417975613354296045331314902309921025954874434211092235746865387992159821134201856648922856288388692357204650088106636990381513582644043331597690318293289617688785189094773415269070092608630129072494914652981 P_36221155763344962836189084684493733961331559298105651827823674497473762765566823410836441863241686862698160903180561417529149855079806385067472105952029875481985237006171581631341546169853327561592836674784353823187861633859393793333881492211971022715625554629540913657130657 (by decide +kernel)

private theorem P_333323 : Nat.Prime 333323 := by
  refine certLucas 20 333323 2 [(2, 1), (11, 1), (109, 1), (139, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_11
  · exact P_109
  · exact P_139

private theorem P_260762081 : Nat.Prime 260762081 := by
  refine certLucas 29 260762081 3 [(2, 5), (5, 1), (19, 1), (31, 1), (2767, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_19
  · exact P_31
  · exact P_2767

private theorem P_53334157 : Nat.Prime 53334157 := by
  refine certLucas 27 53334157 2 [(2, 2), (3, 1), (157, 1), (28309, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_157
  · exact P_28309

private theorem P_13333539251 : Nat.Prime 13333539251 := by
  refine certLucas 35 13333539251 2 [(2, 1), (5, 3), (53334157, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_53334157

private theorem P_104641616041849 : Nat.Prime 104641616041849 := by
  refine certLucas 48 104641616041849 7 [(2, 3), (3, 2), (109, 1), (13333539251, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_109
  · exact P_13333539251

private theorem P_16316860365496446628261721818279 : Nat.Prime 16316860365496446628261721818279 := by
  refine certLucas 105 16316860365496446628261721818279 3 [(2, 1), (3, 1), (13, 1), (23, 1), (333323, 1), (260762081, 1), (104641616041849, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_13
  · exact P_23
  · exact P_333323
  · exact P_260762081
  · exact P_104641616041849

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_45256485501418016018276131060188178102273 : Nat.Prime 45256485501418016018276131060188178102273 :=
  certifyCurveNat 106 0 15798847764054637746372138127024351043162 37740952377557758419607583544207559790088 P_16316860365496446628261721818279 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_848414582826464304000708445484158160818094117767370413 : Nat.Prime 848414582826464304000708445484158160818094117767370413 :=
  certifyCurveNat 138 0 95971051216434136810910235657211571984225135784908135 506610934219767839091952229677590200044635233934854830 P_45256485501418016018276131060188178102273 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_44117558306976143808036839160968399762505184626515006617 : Nat.Prime 44117558306976143808036839160968399762505184626515006617 :=
  certifyCurveNat 182 14150990747602890231177044619777157761039742422394710218 18299547233989997969974927464148712889634076144876022944 18482523948302820488468559184277018319964254868151581936 P_848414582826464304000708445484158160818094117767370413 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_30254939135758099900675503559817020925054862824196181168716157 : Nat.Prime 30254939135758099900675503559817020925054862824196181168716157 :=
  certifyCurveNat 187 1 12558162310054964628450972661020714665481662743690411760418157 2589780829512914017022221121605203566745634393833944022207203 P_44117558306976143808036839160968399762505184626515006617 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_619084221390320720414148902209613460876881906484192739262210247063480112621 : Nat.Prime 619084221390320720414148902209613460876881906484192739262210247063480112621 :=
  certifyCurveNat 207 437380814764355608590720248618956497084128047606627268165919444664079826102 150686674443917425880511107955237481309996688211341492691377107488044131901 240566442852345034995331145075401495475131957824213823103842767712899028459 P_30254939135758099900675503559817020925054862824196181168716157 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_106894796170581117511029434348925117835770027283475611563206998754815662895352497 : Nat.Prime 106894796170581117511029434348925117835770027283475611563206998754815662895352497 :=
  certifyCurveNat 251 87264301586665154247685730796268566202734948403753313652570485077698529992834002 102713478370713595586802204048547288875670593715570965497780757587643732508607953 105360409754960396858995934538448688731918512283700953158755290326599814167026852 P_619084221390320720414148902209613460876881906484192739262210247063480112621 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_27867279133825855389234855994282566222846138743336951098959362168645283879294331289771953 : Nat.Prime 27867279133825855389234855994282566222846138743336951098959362168645283879294331289771953 :=
  certifyCurveNat 268 0 17466265446910440434560660887955028424522482761698375285077953176432377821698971475034381 23754201529683470451203076468827509227619470700886047130518914519344360142610583647051744 P_106894796170581117511029434348925117835770027283475611563206998754815662895352497 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_11397717165734774854197056101661569585144070743467005707714844304263015382620261381327655109 : Nat.Prime 11397717165734774854197056101661569585144070743467005707714844304263015382620261381327655109 :=
  certifyCurveNat 296 0 7355791431342441762731716789321056985651678549926881361536020157346043630086088840075010726 6782571572269739580931846100921909659346786183124778416914420324494682341537719632088269768 P_27867279133825855389234855994282566222846138743336951098959362168645283879294331289771953 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_898140112659900258510728020810931683309352774584992724190842548889782125426167648489755226114481 : Nat.Prime 898140112659900258510728020810931683309352774584992724190842548889782125426167648489755226114481 :=
  certifyCurveNat 305 1 173701073005110216350951221260193660641374249723309885608780019055063490434772098774223250502946 671948121011815598299441291189778681582827624305225529791815827935134779428986467653524965750678 P_11397717165734774854197056101661569585144070743467005707714844304263015382620261381327655109 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_5952872666709818913409105321934855196974390189949245255279568931416694718199223021939141470328329733 : Nat.Prime 5952872666709818913409105321934855196974390189949245255279568931416694718199223021939141470328329733 :=
  certifyCurveNat 321 1 3539995103088627679472879983576930393321725751249439769135547888865571552231007264455643440477660873 4332948664210619804905991948985680877683326911263251304390751674556105137424953493317090992055295454 P_898140112659900258510728020810931683309352774584992724190842548889782125426167648489755226114481 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_42003469536304482253014647151572338269851297180281863362915155006404656304254154241237017370797189268021 : Nat.Prime 42003469536304482253014647151572338269851297180281863362915155006404656304254154241237017370797189268021 :=
  certifyCurveNat 334 0 26217527740187393925101232454957275909170477326218063859783111484932531818441614780843497180699609031971 13643003973015641678500906002830851054880716576527093046036329421924432524370491536458690289160152776516 P_5952872666709818913409105321934855196974390189949245255279568931416694718199223021939141470328329733 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_17262921937786706552201983803530412160849644925529682466201456258547894868637429326111984279094328116824990053 : Nat.Prime 17262921937786706552201983803530412160849644925529682466201456258547894868637429326111984279094328116824990053 :=
  certifyCurveNat 347 14331417412523645370917548164357571142192619627093612675411634820856263406159287766174393724607060366829604335 7786794604604837212270518376081465449997217641281289098401353023308610200488495057998529189821110957434565970 5359022270723559966067601265703140944386524091126935613033221598276574893843100440248020505181624910908011198 P_42003469536304482253014647151572338269851297180281863362915155006404656304254154241237017370797189268021 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_48008185908984830921673716957618076219322862537898046938588058642601308323134547060105522688289591921114034354703 : Nat.Prime 48008185908984830921673716957618076219322862537898046938588058642601308323134547060105522688289591921114034354703 :=
  certifyCurveNat 365 48008185908984830921673716957618076219322862537898046938588058642601308323134547060105522688289591921110643259919 13334399010433882936442054134214456230789629266547639427581630038141383595704540718200086072708495921062787448303 18923143159597840543684066213823754658094789468237739230356413705547317421798842072994108600782225981563482188193 P_17262921937786706552201983803530412160849644925529682466201456258547894868637429326111984279094328116824990053 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_40998990766273045607109354281805837091301724607364932085564876774862651377369350116246688574272590149102290748848607 : Nat.Prime 40998990766273045607109354281805837091301724607364932085564876774862651377369350116246688574272590149102290748848607 :=
  certifyCurveNat 377 19872105259120152883784231879276588413878302135215164266779538973224230404465839270343119648982005231035512789568178 39582314100057737752103014259202597353817156476509534424416997370224604061627602412333347369877593362568234336089939 9562764758202474652978068518657047009181890921853026433505437207875055862189532301893711698817905595139762822356291 P_48008185908984830921673716957618076219322862537898046938588058642601308323134547060105522688289591921114034354703 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_7426330913234678586540167977152059667230982433516544707986472772594862501657598858555189881093413638690910633902374771572456539 : Nat.Prime 7426330913234678586540167977152059667230982433516544707986472772594862501657598858555189881093413638690910633902374771572456539 :=
  certifyCurveNat 387 7284582030820430999880257894306585517235892081905649094743234710295900105684285438178263776496775485163125811049968216371819614 4733719471557229480703219632843563357927171499736578502002237673733670112972591480966430682261140819956439353864629803668168713 7247386056697358097576122115614577463162003430526506813735029047245130664675166341670867577077132977098350073175127902510018619 P_40998990766273045607109354281805837091301724607364932085564876774862651377369350116246688574272590149102290748848607 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_62441392362215806900917078690036050104522161247109927691578725611024368240644351529446750270495390224220115982769491158383804302951979 : Nat.Prime 62441392362215806900917078690036050104522161247109927691578725611024368240644351529446750270495390224220115982769491158383804302951979 :=
  certifyCurveNat 424 62441392362215806900917078690036050104522161247109927691578725611024368240644351529446750270495390224220115982704489446401747207783979 13466467633919793270353179029386347451732771632626184194146923493391129660549306401270546723864515961585356323154018505376206214410617 36177585860193436511584484001271453966703820531331402189095234282333372257226560900066652504292018389658812099941371099195597044611182 P_7426330913234678586540167977152059667230982433516544707986472772594862501657598858555189881093413638690910633902374771572456539 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_1524554477705231890677412444479023617446931219667541230837944872938894762414231674210782141176931230668123240186735548557083379805441523324782011 : Nat.Prime 1524554477705231890677412444479023617446931219667541230837944872938894762414231674210782141176931230668123240186735548557083379805441523324782011 :=
  certifyCurveNat 447 1524554477705231890677412444479023617446931219667541230837944872938894762414231674210782141176931230668123240186735548557083379805441523174254011 385789845389839019866370017614265905634571538141993264405184307609615980453655155499546833786352833718665755097407284919535976856648167244306312 317096147941940387622042202342718662000334027969541573938266073669568399508619018403015420980483153156257019368895320735579027710175604689011918 P_62441392362215806900917078690036050104522161247109927691578725611024368240644351529446750270495390224220115982769491158383804302951979 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_41977200379830638180767456407043661167602347616029994650566748653254744683205543035127323147917968997743348568165323263431925380442272658972837735051003 : Nat.Prime 41977200379830638180767456407043661167602347616029994650566748653254744683205543035127323147917968997743348568165323263431925380442272658972837735051003 :=
  certifyCurveNat 481 41977200379830638180767456407043661167602347616029994650566748653254744683205543035127323147917968997743348568165323263431925380377270946990780639883003 40987261120507952468293738511247749330882773163337859270918931955752179762282752184489482687976481244084282277600477321294080691966006702411415595567855 5279046740460869584996175668666483038887590972365754325511693925139257458853920269255868702066148425718860773062950430672684626227852306745150885259247 P_1524554477705231890677412444479023617446931219667541230837944872938894762414231674210782141176931230668123240186735548557083379805441523324782011 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_1511179213673902974507628430653571802033684514177079807420402951517170808595476500617110256211192289289220499910493304586603947668450457906534545685893509 : Nat.Prime 1511179213673902974507628430653571802033684514177079807420402951517170808595476500617110256211192289289220499910493304586603947668450457906534545685893509 :=
  certifyCurveNat 506 51667875 469923365267829060368333723664874765509959043473645934266781036746771848553743848883123252268471370359931454471348505832012115219305984326937882313649055 1422213256633205988101782348922746881405042698659899937927441199548548809787476515118149765343144958574891056380789401256528571620327284739323329924763290 P_41977200379830638180767456407043661167602347616029994650566748653254744683205543035127323147917968997743348568165323263431925380442272658972837735051003 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_204281501691092398709363024947870872037557950415148621403900402416908466664546674617647261095295486659799135952659928772683391414219890930788416354088668001883092281 : Nat.Prime 204281501691092398709363024947870872037557950415148621403900402416908466664546674617647261095295486659799135952659928772683391414219890930788416354088668001883092281 :=
  certifyCurveNat 511 0 67856598476533226283635227673906340419311952452835684926680473387626839997820994878972221722163124223097862027655382885076624235636027547975696773809393236485621694 150724402437940546279001880044691786001303113145688557861275708680091487434968766729674717330859197832112613908513734354968193245753239792980575100554806508415857354 P_1511179213673902974507628430653571802033684514177079807420402951517170808595476500617110256211192289289220499910493304586603947668450457906534545685893509 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_3193328434435156376624762805985117471691105880889603249785771090581113150900193617623698532860122788982041141938525858386608633465958538104445647491251271293404218828137 : Nat.Prime 3193328434435156376624762805985117471691105880889603249785771090581113150900193617623698532860122788982041141938525858386608633465958538104445647491251271293404218828137 :=
  certifyCurveNat 548 3193328434435156376624762805985117471691105880889603249785771090581113150900193617623698532860122788982041141938525858386608633465958538104445647426249559311347123660137 1817569601880374327270594060844903940488745109317344627866113170757865774901159860528576497374634322476084209518321276490213339291021222112920836490829501992699682877102 216713201282473407737993295590262237866272690810552592369885605870150657870898048741925429673959529014717803974769050652668694996485816642487610684081868370294026983731 P_204281501691092398709363024947870872037557950415148621403900402416908466664546674617647261095295486659799135952659928772683391414219890930788416354088668001883092281 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_70245419690524515792550107176312359782190342648298051220224166879739976934444370232047310279536879031582510312319525473505725436003612210481097234787393992459314165427716726195803575107 : Nat.Prime 70245419690524515792550107176312359782190342648298051220224166879739976934444370232047310279536879031582510312319525473505725436003612210481097234787393992459314165427716726195803575107 :=
  certifyCurveNat 562 70245419690524515792550107176312359782190342648298051220224166879739976934444370232047310279536879031582510312319525473505725436003612210481097234787393992459314165427716726195653047107 68403427323151675430733619366022349151638789209863498337270476458898876861770150715216046484111154645877235590568867600139651130974980958916116416070528132192395860609888821184016846725 10556655620150648910849367639906205192197508751130475687989812466088538135978161425425968473626880680651728403508892722018757253511709721156678063499534618724857424770715483357433012682 P_3193328434435156376624762805985117471691105880889603249785771090581113150900193617623698532860122788982041141938525858386608633465958538104445647491251271293404218828137 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_15734974010677491537531224007493968591210636753218763473330213381061754833315538931978597502620775935525275017675416597075875440289501860943332431849134998646545413543773158273623687523949 : Nat.Prime 15734974010677491537531224007493968591210636753218763473330213381061754833315538931978597502620775935525275017675416597075875440289501860943332431849134998646545413543773158273623687523949 :=
  certifyCurveNat 617 15734974010677491537531224007493968591210636753218763473330213381061754833315538931978597502620775935525275017675416597075875440289501860943332431849134998646545413543773158273623635856074 14865833421404572672640704269195533050474580896705071888751541607081138132831063637436718839314504847440967519788760297899623805852927193464955592054749958047309299944817170664336505072537 10645357343215086794862102639062204376714853764439635661719441700060476448473799209496879646505544137213157290528727512773852723713106961502931830721641782912914940337778597610132731503515 P_70245419690524515792550107176312359782190342648298051220224166879739976934444370232047310279536879031582510312319525473505725436003612210481097234787393992459314165427716726195803575107 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_10369347873036466923233076620938525301607809620371165128924610618119696435154940156173895754226985070071171202095036596066886328683429949019613802128317980209094070179624663309208651610337431 : Nat.Prime 10369347873036466923233076620938525301607809620371165128924610618119696435154940156173895754226985070071171202095036596066886328683429949019613802128317980209094070179624663309208651610337431 :=
  certifyCurveNat 624 1749098316874103646936229428794353392857827240109622771838098226156115535168990261782088271233568442519574863818093400461179168238894643611617183261843497110982983135713230745552826725773042 3465942958257122729769166342219629814448814310747319909525388390634527963522103136933146331250074924700557837026455467183344367129657634496590435519757709096497722548616723364730244824309111 9220158749948853223180183599503249515443286252557293286472116896887565691775743842894992330701336345567208268236114984311789953874152150777508611104397325944185233744810292352390156530050133 P_15734974010677491537531224007493968591210636753218763473330213381061754833315538931978597502620775935525275017675416597075875440289501860943332431849134998646545413543773158273623687523949 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_20267834028506220919949062465596853107794910213690896020509883592681195574885929634796091076150277101866738175059668467898273678888490144684252372792393620027820200925271710948144000919798752299033 : Nat.Prime 20267834028506220919949062465596853107794910213690896020509883592681195574885929634796091076150277101866738175059668467898273678888490144684252372792393620027820200925271710948144000919798752299033 :=
  certifyCurveNat 634 0 19153480597928582277715413874900018402487562165680436211934114722096180201475844014282602599553761612942592505321288759760344490618788821278625762675365322736843263602058055057857306219950470207090 3680662273701344177476626752317832509285165361948929837844233156964999512493778093937883012481152237479132276135486043869032762477990745317260210962113016424577291805023481858607164299041055261321 P_10369347873036466923233076620938525301607809620371165128924610618119696435154940156173895754226985070071171202095036596066886328683429949019613802128317980209094070179624663309208651610337431 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_8549128171796267082848505276482863218280879639814722369677882538358221641156073693212164258676198172591460208409876296971514336779588344841930413619308303916462579295132213147766577207095463276429441475851 : Nat.Prime 8549128171796267082848505276482863218280879639814722369677882538358221641156073693212164258676198172591460208409876296971514336779588344841930413619308303916462579295132213147766577207095463276429441475851 :=
  certifyCurveNat 655 8549128171796267082848505276482863218280879639814722369677882538358221641156073693212164258676198172591460208409876296971514336779588344841930413619308303916462579295132213147766577207095463276429290947851 2098420197414603039157429872433310506719418655961130424050771005290842268279583879394238059508122832424624127432904329531542455289923759561330583505374424411298438072875928029906430613704235557566607334805 3000566423579850039578415701234513566005015756516562147493760703990510420201261868836523502021397467000462410543604679268874164206196688487188164235995972763547261118289935427206401702439773368827473717618 P_20267834028506220919949062465596853107794910213690896020509883592681195574885929634796091076150277101866738175059668467898273678888490144684252372792393620027820200925271710948144000919798752299033 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_2530788521355554176254628161276617107834945248796608997461961850520087471968993677824333939021867656670964238911788759471337945788885525486851898846307239146736452518215379312158970173869181049626049425227012947723 : Nat.Prime 2530788521355554176254628161276617107834945248796608997461961850520087471968993677824333939021867656670964238911788759471337945788885525486851898846307239146736452518215379312158970173869181049626049425227012947723 :=
  certifyCurveNat 683 2367519388735620043477161860494221111796697086069365114057515167214663921002420347333062579094332135060513633018825267434701141333674434422482540605163537093922922131945301896797008629993002130935080347218893875147 868722508760315047878038412119760298456616055230449015530069849911361581542033603116467386017740412432936986488808704974445989188349636743654960167018129502967668979484279850801548774379948747474778884740768170033 500844115530177549034797418446206441828305991449686145901348902893858899252186886413372364222968926889059166346429072042750972325428017567616898537212647205849272279667890427608390283804585840562610064492949735818 P_8549128171796267082848505276482863218280879639814722369677882538358221641156073693212164258676198172591460208409876296971514336779588344841930413619308303916462579295132213147766577207095463276429441475851 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_1184409027994399354487165979477456806466754376436813010812198146043400936881489041221788283462234063322011261777541376188004071395967226333981350982481949614217107115378215480128774720411011689473860655880348507525237 : Nat.Prime 1184409027994399354487165979477456806466754376436813010812198146043400936881489041221788283462234063322011261777541376188004071395967226333981350982481949614217107115378215480128774720411011689473860655880348507525237 :=
  certifyCurveNat 711 2348277955559424000 593388319940712298518206212482068736298431844743006525057018747839043363498018078030279587463746936517842658550563737354080105353714324796959038912853771807144251365119647140608461961717949994005457812026055448778005 508644151558252246120430929970557850079779045959273107307696439784114372088810941160203423293941479041266108721955863119014318031833801034170627918348430227361221500101909914366008712641671490037691653268951269688267 P_2530788521355554176254628161276617107834945248796608997461961850520087471968993677824333939021867656670964238911788759471337945788885525486851898846307239146736452518215379312158970173869181049626049425227012947723 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_4834903628317020418748253362459617321593774779158457794465349413946266181428907036028692276055199599904286281819850362198360543825974349020263975920874667127246247860943512063151478220890783787757660004832945118237541896084413 : Nat.Prime 4834903628317020418748253362459617321593774779158457794465349413946266181428907036028692276055199599904286281819850362198360543825974349020263975920874667127246247860943512063151478220890783787757660004832945118237541896084413 :=
  certifyCurveNat 720 0 1617461414786470008564980562921447440341418769614017322049960909009971413973927150484075151471765122685401012186488760937004595788014537942033342992666058460681495807187570574851891176381189908998590205882686234522977856210011 4705443332205953797420588709885384179602988136780292649391882286612758791951412190268994634424638627667137041792040762028011800674281335357991854877501466496767524092806140895220754854866747552553356618455581605373895956162736 P_1184409027994399354487165979477456806466754376436813010812198146043400936881489041221788283462234063322011261777541376188004071395967226333981350982481949614217107115378215480128774720411011689473860655880348507525237 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_24174518141585102093741266812298086607968873895792288972326747069731330907144535180143461380275997999521431409099027793107126194068916704299735651945728678182047619561471297795484800494636518748298344376012124209560752326048721 : Nat.Prime 24174518141585102093741266812298086607968873895792288972326747069731330907144535180143461380275997999521431409099027793107126194068916704299735651945728678182047619561471297795484800494636518748298344376012124209560752326048721 :=
  certifyCurveNat 752 13138441441812987212430870682698084676629819197056780556209787689933421820098265640797398002569655648033755762272250533365714297649943141998289067359718087101003937266453615894710269559959448501409142816698428100779695538141561 20160150168063818695970205052679646071902273787963743853881010968295808789957711765801670355848162530701937216801668063247133077399478173761097170967297240033127048475897130458877999189890891987433968708215433934973595424180862 18984122502276272883851935858651586394844102451013785077109206217718114105580165459285913325102428394340174578532456419811594258898105591463414887162199381683351100079232255673120558744685753252449682340045446647553405784279111 P_4834903628317020418748253362459617321593774779158457794465349413946266181428907036028692276055199599904286281819850362198360543825974349020263975920874667127246247860943512063151478220890783787757660004832945118237541896084413 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_3280965602175930056162564731765096314433535565136929459324186112303936230717656314649070578531058448495048670842920046968035718648051158966689083833291957547365371834550855146081910248109339732854106177548570006929247466215645068613 : Nat.Prime 3280965602175930056162564731765096314433535565136929459324186112303936230717656314649070578531058448495048670842920046968035718648051158966689083833291957547365371834550855146081910248109339732854106177548570006929247466215645068613 :=
  certifyCurveNat 755 3280965602175930056162564731765096314433535565136929459324186112303936230717656314649070578531058448495048670842920046968035718648051158966689083833291957547365371834550855146081910248109339732854106177548570006929247466215645068612 2113470401932162707390081563249623921292824544753511204506399193939066628555487753187794819094970200846754960529077791448211130690687868523989729630471965965612737990040499209004428371474216418471835126740866266336507128786195541799 2959212909128481884108485232786992912910977102042130426921963734315247799861573815116742838582570965865768011375426371600604271911554572150128765927448271078499249288329866945554807493639711851826874204343936501294968630798128895714 P_24174518141585102093741266812298086607968873895792288972326747069731330907144535180143461380275997999521431409099027793107126194068916704299735651945728678182047619561471297795484800494636518748298344376012124209560752326048721 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_501987737132917298592872403960059736108330941465950207276600475182502243299801416141307798515251942619742446638966768263933719070417960300205895427669848569654036229483687262248508511547996481686020301932301806378639507070692162565613 : Nat.Prime 501987737132917298592872403960059736108330941465950207276600475182502243299801416141307798515251942619742446638966768263933719070417960300205895427669848569654036229483687262248508511547996481686020301932301806378639507070692162565613 :=
  certifyCurveNat 772 267923266186056744636925988521526754196794004795117914259532448470356501329631217944214060392034391616250477852641151458100257636605776382204946255677080062808948235996336065453477706240070444026206481027746452250067527935903164146387 481041640305318018578953704118191714413861810370319310101534389953542093879821509621580185840797754693334400508360019254498721320324874779269705584992428547372795771137051255393612882896081481834910181206380538497157629662665623047133 93048550420399964332770216008313404226498272141830173825625622245322290082256910787223088877515928654872786027848447591188334400469228313960866883534355946687166310995254985003650593289390000133824488275221309483348506065693258128673 P_3280965602175930056162564731765096314433535565136929459324186112303936230717656314649070578531058448495048670842920046968035718648051158966689083833291957547365371834550855146081910248109339732854106177548570006929247466215645068613 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_1390716866707776742367665565379028694109242206856097773243239488455107864882635839306201951162624286872586869017526314132433906471935111602422541731644664368875551736953785597738429826288503556103480955595696607288368366311450078093755781267 : Nat.Prime 1390716866707776742367665565379028694109242206856097773243239488455107864882635839306201951162624286872586869017526314132433906471935111602422541731644664368875551736953785597738429826288503556103480955595696607288368366311450078093755781267 :=
  certifyCurveNat 779 79670267263022167336833717437943218386848759087070476172905018294391429203185663224800568665551246009541066538088691467716376226994553891602638999361993725344764983789188168825632954183435400900858728400676236586090439224616558165606543097 1215112957161177536645522600042543147748246900665027422011808983283264207240471035575689942796402571206529059474943970120594952203007988548730681812022747722395773427716526860077418927413066714418706172600562709488600068936975069757417878626 1254053287270709706834668811948833986164632883566726725811791382165100131270695757653440934884901796483192255579298573825435895241075365421984229193539707102035149851453201174192901349399291073191739151052723843367200199921694181174292023232 P_501987737132917298592872403960059736108330941465950207276600475182502243299801416141307798515251942619742446638966768263933719070417960300205895427669848569654036229483687262248508511547996481686020301932301806378639507070692162565613 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_3879401301847126560726771723385099569040349970971793892472534520831724208359199495866701853872878318928357776848336597926695536059092547868665079343705018906789693825779798017940360829720971777301937770161447787161444838417397017376233772866577937578299 : Nat.Prime 3879401301847126560726771723385099569040349970971793892472534520831724208359199495866701853872878318928357776848336597926695536059092547868665079343705018906789693825779798017940360829720971777301937770161447787161444838417397017376233772866577937578299 :=
  certifyCurveNat 800 1367477893620439745459788471863825482773281645750585301889377554658082012528791047620771432609761848753884300470289119982174533875750698938034219911398253957686581785378102144107421072338455367071910443523537445726079792053618774334459383726625196454602 1062381616956903779961332779340098137990810736885412474487680804043228231231389852195981228461702351592420103501463157333663548523651854032550859946369853113528811267561197826884942249223704136174935344023505778408646009479966109346182638397131739269597 3273137764437240327569530846165427352569645914949130534944191092488542164612632738856787812145881205824988061938636715823477478643413202433904740658388680988510445962437395173978903207901685498847378690274371550718722221874564944817983184706479675202338 P_1390716866707776742367665565379028694109242206856097773243239488455107864882635839306201951162624286872586869017526314132433906471935111602422541731644664368875551736953785597738429826288503556103480955595696607288368366311450078093755781267 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_1168223511031734456864456402921571958722965788508591153809716682930661269484247540187819262766009212570491019131223841416655460252968420885309237308406046741990183933781898279169601453708895216540246860481125230651454165919877291705784365543869489145557131539 : Nat.Prime 1168223511031734456864456402921571958722965788508591153809716682930661269484247540187819262766009212570491019131223841416655460252968420885309237308406046741990183933781898279169601453708895216540246860481125230651454165919877291705784365543869489145557131539 :=
  certifyCurveNat 842 1168223511031734456864456402921571958722965788508591153809716682930661269484247540187819262766009212570491019131223841416655460252968420885309237308406046741990183933781898279169601453708895216540246860481125230651454165919877291705784365543869486792697291027 1046270446307509974474732637572000520890906169302917675008603374905077329768249548178119931159869153551713283847615460715923203126503501553969324902824438031860802575621517453205372049890467776566778525830047394641704751951728490656017458776079036016449692238 407364468098527475960586091831040412788973096559788502809251318482839233266314289138853775548414482760558292582693816683772033124452350826049451949381018372374826685271998111857315748754777610942697581454957814100101588185258259528719636378273206469235942831 P_3879401301847126560726771723385099569040349970971793892472534520831724208359199495866701853872878318928357776848336597926695536059092547868665079343705018906789693825779798017940360829720971777301937770161447787161444838417397017376233772866577937578299 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_101222130318004892159837976107735914093045755750204667848409781271980028349308548185116905781114712966243704082829885470603495173481684853736171769053129898732081254554236143325529606058872865294697604149517334920682321126308587519586814916453203278872967849839360627 : Nat.Prime 101222130318004892159837976107735914093045755750204667848409781271980028349308548185116905781114712966243704082829885470603495173481684853736171769053129898732081254554236143325529606058872865294697604149517334920682321126308587519586814916453203278872967849839360627 :=
  certifyCurveNat 860 67658011028285750876807874430074426009121981857043553061133599341951809476980036092562963171521477078586201286900148847536021575408168089798773108182896841178562534641132185459769884347668777760357616911544129424920498749945117140291509552704005800524814378538158926 46570226455845016595660298401775204677529563019808009996618560790737775146643257897573247850169621628962886796266943232713278319565528373930843686335807629224219492409219825589940919336183618800422414421776486449122542289058873918170581883402648943335686190242997410 38440558778287353720590165492268481269763876562808347460504266761109512418226180076792387428085677054564533150743063186566074009546282769424327523938142091383981899407905577694849339040008041052820579888070375755762458335381807276274171250566890166403092364480159186 P_1168223511031734456864456402921571958722965788508591153809716682930661269484247540187819262766009212570491019131223841416655460252968420885309237308406046741990183933781898279169601453708895216540246860481125230651454165919877291705784365543869489145557131539 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_1619554085088078274557407617723774625488732092003274685574556500351680453588936770961870492497835407459899265325278167529655922775706997170571911827009041083344840110198124544434557545152408665902792621598076536328217011344411020394942174156622911545429394557468763397 : Nat.Prime 1619554085088078274557407617723774625488732092003274685574556500351680453588936770961870492497835407459899265325278167529655922775706997170571911827009041083344840110198124544434557545152408665902792621598076536328217011344411020394942174156622911545429394557468763397 :=
  certifyCurveNat 886 0 496595945418792531555732320432251632008948188880510727877336919542145681502416080944107970960182270609921595601452572271310773107905920057599757448065627107521419674412004474139035562645298778965413044138390431418187531602192052795476620070768364216721228394693394823 360866527756663938511368303781790531247215799891148356775738310000786833803653777610686564345003521154378810660559489190575827277513839024287323626128058289476026179484966954233083309034720756505849910913527689251696451104625831079272706714656561526247432520804020428 P_101222130318004892159837976107735914093045755750204667848409781271980028349308548185116905781114712966243704082829885470603495173481684853736171769053129898732081254554236143325529606058872865294697604149517334920682321126308587519586814916453203278872967849839360627 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_227928772514959487799055692408514843861716860438906495605232090524257870509137252687631214087659922951749105805310460296659916349894634492078773907313828349790309435416746615787671344891307231409307033892254498329888131351845035449502237766711620764663684753679460084840885521593 : Nat.Prime 227928772514959487799055692408514843861716860438906495605232090524257870509137252687631214087659922951749105805310460296659916349894634492078773907313828349790309435416746615787671344891307231409307033892254498329888131351845035449502237766711620764663684753679460084840885521593 :=
  certifyCurveNat 890 114335136912860661191507927844432169213818065948007312872383011075065905424852489546517301199824589635460553067081449304450414499521556842508061099571462251156821295288149252996820976936778366453731036312862795920747420418580837581439093411958811260895255946150824179721300385561 109941264928729296781559942607084580118406845535796341289302126923320698561484890712707897076894068815038840749411202629221763314543912947354047173043368183724719746150998304582292625574603728699735654432267557697407932558945008370413672980935881426390495726772357507174574427335 150991946758347060392109387604493882177893797643887787837469777702627039444464302829679491896105712560907564243348040686866815010673587720594146825205520172124164604957426074498395611477437390728193219074078071880894291877352327328101692049198829898944546060470893334613990776482 P_1619554085088078274557407617723774625488732092003274685574556500351680453588936770961870492497835407459899265325278167529655922775706997170571911827009041083344840110198124544434557545152408665902792621598076536328217011344411020394942174156622911545429394557468763397 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_23704592341555786731101792010485543761618553485646275542944137414522818532950274279513646265116631986981907003752287870852631300389041987175964394379020154990672859422199550533168279656835220460445288521778675878179085004176308707085446134415081199088462875011739516702959626195501 : Nat.Prime 23704592341555786731101792010485543761618553485646275542944137414522818532950274279513646265116631986981907003752287870852631300389041987175964394379020154990672859422199550533168279656835220460445288521778675878179085004176308707085446134415081199088462875011739516702959626195501 :=
  certifyCurveNat 927 23704592341555786731101792010485543761618553485646275542944137414522818532950274279513646265116631986981907003752287870852631300389041987175964394379020154990672859422199550533168279656835220460445288521778675878179085004176308707085446134415081199088462875011739516702959626195500 7036160785881672865739141399342346284455416439019606893604430008425177286748485233960163500905666176203530889757362174550830275491625797648335627033565031400237658681756884804740039253062298828035036868010372440037680821663996724908041158232979994708297755365153149456306550110752 22356561893495691753807231624143555715267496649650977148897362827829497964819158083554290377096147094720705966230778032106365418532723361591856671408998615319612545522557729574392540579774122046998642509928636866694884791060436046920334031345571916400040451038812344642574174468453 P_227928772514959487799055692408514843861716860438906495605232090524257870509137252687631214087659922951749105805310460296659916349894634492078773907313828349790309435416746615787671344891307231409307033892254498329888131351845035449502237766711620764663684753679460084840885521593 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_32077552153032463276048298086221258014641220566399738636498408576217983017977503110797735912527393854055643177524674744883068580943759786928245788026192532894319911206640010569873989408232128887757525291277487827796200967893813005247968838298789235786308314520565207474977452047188552233 : Nat.Prime 32077552153032463276048298086221258014641220566399738636498408576217983017977503110797735912527393854055643177524674744883068580943759786928245788026192532894319911206640010569873989408232128887757525291277487827796200967893813005247968838298789235786308314520565207474977452047188552233 :=
  certifyCurveNat 934 19446744028185891486669632925052541356988040248326772002436981634691599756758286897132969308281903322634371083272195895544891591882294891356033716782365193627735787046583208818387422709644452595951802026323611172211065396290662140182048759917575155208348888455421904161194796976305552021 13603781138252559684586470259463536666384546869717422969966940974952129582387781038637339817530988167508728668185036491279922593268587977382167937918198231817582699267710055892845889524073955477518199442367598683101734102085985046169496884485552939137757788089557117028696535266437395908 20294159719839179050618838761021216003124032932253792714311334157130486260795574367675747675688593071696801363222879036306241248078389276203021569576560874119430652695775659729613489017353968085806164981481441810025162787636793233489776953295357695469124095336679076181883863666933922037 P_23704592341555786731101792010485543761618553485646275542944137414522818532950274279513646265116631986981907003752287870852631300389041987175964394379020154990672859422199550533168279656835220460445288521778675878179085004176308707085446134415081199088462875011739516702959626195501 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_1502480465295887547386826234060517504147780130109597357994948959301474106579048268206655152406870600730112270792078240375578049262824764659932104413859944577855210015755824403032504937503526209859422934234229482411295415619443086964481616039432366428627906881096981894374556767281677655244777 : Nat.Prime 1502480465295887547386826234060517504147780130109597357994948959301474106579048268206655152406870600730112270792078240375578049262824764659932104413859944577855210015755824403032504937503526209859422934234229482411295415619443086964481616039432366428627906881096981894374556767281677655244777 :=
  certifyCurveNat 954 0 432803798911559603915963058197554323908819965865549595008952837382897560431247368611383197409605964219289618125192042735149728316425266656812886721922812725013241327996220943881928009643848828018118362967790579565088270461962102191024261640269889162193617757065726711146048501458888197762925 766008577736571561893184156418896198991145776746119494791592350798233806493650932481467774100075720181704689014097159456700406631704834925953786355147429870210638181970522146229566489605663915930192594608448601117635259291707088788006735994343604030838345055998030897876033219730115474158963 P_32077552153032463276048298086221258014641220566399738636498408576217983017977503110797735912527393854055643177524674744883068580943759786928245788026192532894319911206640010569873989408232128887757525291277487827796200967893813005247968838298789235786308314520565207474977452047188552233 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_590616388157851831449182042241381903538660575932810213693572245515372892404847145953565785001707331439888410746620823550975520447122960507966249526568407232785400259255452143592476673399093833848885498580346580107380330811690042828334865367585637249792165392634934802454572758719330105441016768311958849014997 : Nat.Prime 590616388157851831449182042241381903538660575932810213693572245515372892404847145953565785001707331439888410746620823550975520447122960507966249526568407232785400259255452143592476673399093833848885498580346580107380330811690042828334865367585637249792165392634934802454572758719330105441016768311958849014997 :=
  certifyCurveNat 970 378670652844714479605362367900775689730715184360984591636619647083970699220707799627750962004135354911015447807318634445971837703864068924124151561543230867110208222962098706902286271261160133729054078013421085292377583509653541491608342515243881507587840406126736307329290181826209006110123886743791004838236 525277025484625929770017118447298476281009085078569123168554470749203139722636683754237462672430947194809294913850106375382776882557600153376481880820836759128567986872855685190526310124566584128883653768948643306152903368099719407457523231341045419782372865608352142734184028063115424669119984354842441942769 218926003162993128339807680540014629200381142646519103154324580583948391862842734706309672651055301976392715280716882991202343733355241807540158482742959523690732589225714315098239841629261304077986253854036865759385911258673919591822282840185412609890766818434403962459112623864855221087141221379489430002291 P_1502480465295887547386826234060517504147780130109597357994948959301474106579048268206655152406870600730112270792078240375578049262824764659932104413859944577855210015755824403032504937503526209859422934234229482411295415619443086964481616039432366428627906881096981894374556767281677655244777 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_99223553210519107683462583096552159794494976756712115900520137246582645924014320520199051880286831681901253005432298356563887435116657365338329920463492414564095656665104748445699650661255523629377076090295869139972951239212152185569349661378016043329647357759919804896135665716327123084973073436748119363873303 : Nat.Prime 99223553210519107683462583096552159794494976756712115900520137246582645924014320520199051880286831681901253005432298356563887435116657365338329920463492414564095656665104748445699650661255523629377076090295869139972951239212152185569349661378016043329647357759919804896135665716327123084973073436748119363873303 :=
  certifyCurveNat 1028 13028647707746715160615169656963360483909828665416972668800435988738056564568407639995192897353500059099984912232885773825401579242138959940864629529928394757657124923427419713462891764517717340250512079252885364263829274614028312384042814704836681715205406701421002499790197720997732533123966073254788396867358 69780027535410637990604494328510802518633433890158760727879805277806547286082554845896986994820845840014006083809370178594946812420795323171986833472091311663271018570375324333512822549624345504442543917477107646067723197294925500365529802991343888497973494641214173364943327537893903055242472791491727259734177 95112070704420384074896069241275582978774060810981892250405142237648145315847621780064591226951491862722722825047342296178477479175813453499579706051022751843287829478299190411341433832333611800016323193577624119320171313333856799366585004440344193108576873650424079564808156791424671241441394924547891492837012 P_590616388157851831449182042241381903538660575932810213693572245515372892404847145953565785001707331439888410746620823550975520447122960507966249526568407232785400259255452143592476673399093833848885498580346580107380330811690042828334865367585637249792165392634934802454572758719330105441016768311958849014997 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_120228773898524031388458509626515136414312483235138066154242564875883265282854260727797225109818519216678664336261282716845079128522906407801802226871228824433836286708092340905761108175004186214460177953604527445703916826441570802123747682813967743728877126670665200603532864681573040440926478401100825887258712253367567 : Nat.Prime 120228773898524031388458509626515136414312483235138066154242564875883265282854260727797225109818519216678664336261282716845079128522906407801802226871228824433836286708092340905761108175004186214460177953604527445703916826441570802123747682813967743728877126670665200603532864681573040440926478401100825887258712253367567 :=
  certifyCurveNat 1036 120228773898524031388458509626515136414312483235138066154242564875883265282854260727797225109818519216678664336261282716845079128522906407801802226871228824433836286708092340905761108175004186214460177953604527445703916826441570802123747682813967743728877126670665200603532864681573040440926478401100823538980756693943567 52836393633566010289521523583429477341339537246217886642340847850504193423575711779597216219319458398872497220201548262217689571330775627965705243802523023522360825069206471578468114342196641111250873308883175909352134317794628491497004519165110975981449688445405295190416513068511353512448342744807665324484169763016879 13149805011514778896153224758287809811768359608643029584497214747265230709694265556092284357994473268931869587610520470972429004286924122590058502028744437344215282855283423120178335324599211565910315409245914920420514799647740595387257843576049680497591847791992868852139905458252488694493181478023766685905152561503381 P_99223553210519107683462583096552159794494976756712115900520137246582645924014320520199051880286831681901253005432298356563887435116657365338329920463492414564095656665104748445699650661255523629377076090295869139972951239212152185569349661378016043329647357759919804896135665716327123084973073436748119363873303 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_1082058965086716282496126586638636227728812349116242595388183083882949387545688346550175025988366672950107979026351544451605712156706157670216220041841059419904462717061739083863883963653088961473679538831793746019759767561105419500428007267119406579130549992399994949900352407246355708769749669987920735772403031269718129 : Nat.Prime 1082058965086716282496126586638636227728812349116242595388183083882949387545688346550175025988366672950107979026351544451605712156706157670216220041841059419904462717061739083863883963653088961473679538831793746019759767561105419500428007267119406579130549992399994949900352407246355708769749669987920735772403031269718129 :=
  certifyCurveNat 1066 1082058965086716282496126586638636227728812349116242595388183083882949387545688346550175025988366672950107979026351544451605712156706157670216220041841059419904462717061739083863883963653088961473679538831793746019759767561105419500428007267119406579130549992399994949900352407246355708769749669987855734060420974174550129 114023742631961352337991497839347761954762931646464157250445453887211831309685207989319185982726244359299152430532591272827728549787523742848284998138266190770856295636210125458620391188622088346620829412261134623448194889509743805456150818787671488113821248997862005802698244083562409826047353092723394415398519673659752 638053472004795928956471417884659233838054212073202517414556532362767737868572353447215559067247609446229121380505684312606439715041971278723152281362199146123965122742583013928251811117438374108052727012098155058649797840818703392213219557264848179282325164448226824014211582836008166418653418773681803920888722875816771 P_120228773898524031388458509626515136414312483235138066154242564875883265282854260727797225109818519216678664336261282716845079128522906407801802226871228824433836286708092340905761108175004186214460177953604527445703916826441570802123747682813967743728877126670665200603532864681573040440926478401100825887258712253367567 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_41075192829331253327572870614317753396215352437952992884193128345116528702855092412079991805951781363895127360742599008553181829974561468086959578749656283792381480645359135637884508378400975108467265186911867566374498004195850454359594309831708247348825601046843552887718331966845662403430723320084737942081891757369816438496409313 : Nat.Prime 41075192829331253327572870614317753396215352437952992884193128345116528702855092412079991805951781363895127360742599008553181829974561468086959578749656283792381480645359135637884508378400975108467265186911867566374498004195850454359594309831708247348825601046843552887718331966845662403430723320084737942081891757369816438496409313 :=
  certifyCurveNat 1069 37190343388214721006488512932910103387491470941819394365380450791671585915176192973272731761022777272685048580239787939582222058087496523866360588532065669858069349459600064230525502150500766912472295833873537320698363136120500314192854526255883806839696545266774185872605952464753835479310225023922130622798079018885545469704533362 10440982420378321472539125665934495196925296565029093157987128709798372424979883366839966466791061059917687172017482591083331986447574650841752029677538643978456867869980469967113761314541600743555536430147898202423924320717713981885302046914648082756341310536228983518844490575145222786443174279704963280829598188250793051633991087 28412839509651808102689579099250782877257841627471244651284805415960432765208427312695281146158028813483324241850277168733326041924776464581604437677909619331964733931299653796840754410444468880382641378388595173389645387773043734275566658625681486656973147148486798243781971822045925655839958761773566545789562979037205894279750829 P_1082058965086716282496126586638636227728812349116242595388183083882949387545688346550175025988366672950107979026351544451605712156706157670216220041841059419904462717061739083863883963653088961473679538831793746019759767561105419500428007267119406579130549992399994949900352407246355708769749669987920735772403031269718129 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_17822808765973496617856762260902299704761207384452576729042441637669076205886300240637303554946102882049879360302455618892404441916952445985832199501377659172746816036608036482289992220434831852507300175958196179099991238437537163409032771673593733641195446336270198544698519097548491932618449788602124008396490069745303799438804336452618057 : Nat.Prime 17822808765973496617856762260902299704761207384452576729042441637669076205886300240637303554946102882049879360302455618892404441916952445985832199501377659172746816036608036482289992220434831852507300175958196179099991238437537163409032771673593733641195446336270198544698519097548491932618449788602124008396490069745303799438804336452618057 :=
  certifyCurveNat 1104 17166760607484320891150943488717378201825831438665735545591111981026454617478144138459424208814857381478144079290863179868227052166014886699831145639443996149172896601991389749551889602795816713538010314958010127628549186045727179273513941287874212946153751272443924429986679159132736931514342299425812295842899460646167499515523714909586839 8252121672025132515924839068041727355264530272244105400325578094761846972484231923811373650670974127668162435551622288441566005211664916814736566922654234912117952843484747365664765335021909983539799882285389606170063944010124855541349726208718951806739082654597614004125556661004338365838345959895732044921843519876884013721719342023359295 11926682317760554595452772308434904791108853141073886641000811170943179170599001266673861677887479029314684440688617559330312243879825370343615855043066685122240375809785107730518027422241583519168775894202965128964539248890502703895125005395821000313203888531158734239382820896679347658013189624873021182872112245190660906489169398994231859 P_41075192829331253327572870614317753396215352437952992884193128345116528702855092412079991805951781363895127360742599008553181829974561468086959578749656283792381480645359135637884508378400975108467265186911867566374498004195850454359594309831708247348825601046843552887718331966845662403430723320084737942081891757369816438496409313 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_470629088274296151691125664261386126003924442193854741107094713884289626292633644154268637671906792703409114388146643072472831693259046288701885060033378468115552424262671769485901419613354305021110751813837634923549716832840841041822700050015070832389517327311897988823133470039283828963947066990487342837444067365600793217630394230605162255069 : Nat.Prime 470629088274296151691125664261386126003924442193854741107094713884289626292633644154268637671906792703409114388146643072472831693259046288701885060033378468115552424262671769485901419613354305021110751813837634923549716832840841041822700050015070832389517327311897988823133470039283828963947066990487342837444067365600793217630394230605162255069 :=
  certifyCurveNat 1133 437707116155292851175438279904136169531339973706139795642586147033053900314184582001953340821026064241812176121116668522070984033616846745892113822979933539359163934672206099096044948300444489222132399856892902047366569676783924872719933167650249805329343785934142710683208122362447808711163636756962657203879166607764455123701095317519386864619 338975368731001613459718881372745249279293900868205869011814153462844102587578330128760636162430697913896221291586164426215362029509625380112040690265235372030473295731772200346964968221075794738437189349213476179645063679296653205472669297804612151990610477624625305006605674040642707878354745097077602756638172901290826229548801896326450317283 157870802154737396511240073235524574922517721971747873830984218790060419778585522687983781484926036737550588418962132802028469010285251602415491501230650106591485702426195700142130390158751440148735563038951879884693236453335619194025676339416641958740235479699259565335947175411202130734300034110660802823456192260301103938375297239887634607734 P_17822808765973496617856762260902299704761207384452576729042441637669076205886300240637303554946102882049879360302455618892404441916952445985832199501377659172746816036608036482289992220434831852507300175958196179099991238437537163409032771673593733641195446336270198544698519097548491932618449788602124008396490069745303799438804336452618057 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_1882516353097184606764502657045544504015697768775418964428378855537158505170534576617074550687627170813636457552586572289891326773036185154807540240133513872462209697050687164092787964424243909301185953554753585846206108479119446741213829383641417621553118153777516226709387884361423527455099853288994253171789236723714810926723851625309029155031 : Nat.Prime 1882516353097184606764502657045544504015697768775418964428378855537158505170534576617074550687627170813636457552586572289891326773036185154807540240133513872462209697050687164092787964424243909301185953554753585846206108479119446741213829383641417621553118153777516226709387884361423527455099853288994253171789236723714810926723851625309029155031 :=
  certifyCurveNat 1147 182909899815637249895756211994365804072624971170285423738070520508254701820008044277190656585285375483220602690574530265308372402442356833258753641708890513856875123626059547471708298236105456425609119876703489689615081922635357456543744053162315400098783331772528434434709334596687298050190618246881514251482427155033712440636733091730431536595 1787173176778784485336165620062721438131539891321134719894066985256210152123084992918157750757306500390198589882077630624174969729214910754116505517861549348423595474599086477004917069288202857370134690971846438219086182818058166933839272359016929360335475284507592991579640614490665797653860764693229061928396743196001780533924369736154879946122 757492166297875701461191540181996169567892193374819370154965078637842458187790954218807270229667059213908568620403567842539279193352989692806690925153589643955368829094538960201650666570201118627577985603936309112391574266203370555631395294900748030651484601505653963296831662341407987603581959617686214582793567856355016614578911377600630833323 P_470629088274296151691125664261386126003924442193854741107094713884289626292633644154268637671906792703409114388146643072472831693259046288701885060033378468115552424262671769485901419613354305021110751813837634923549716832840841041822700050015070832389517327311897988823133470039283828963947066990487342837444067365600793217630394230605162255069 (by decide +kernel)

private theorem P_2677 : Nat.Prime 2677 := trialPrime_sound (by decide +kernel)

private theorem P_81163 : Nat.Prime 81163 := trialPrime_sound (by decide +kernel)

private theorem P_90481 : Nat.Prime 90481 := trialPrime_sound (by decide +kernel)

private theorem P_1481 : Nat.Prime 1481 := trialPrime_sound (by decide +kernel)

private theorem P_195493 : Nat.Prime 195493 := by
  refine certLucas 19 195493 5 [(2, 2), (3, 1), (11, 1), (1481, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_11
  · exact P_1481

private theorem P_519121 : Nat.Prime 519121 := by
  refine certLucas 20 519121 23 [(2, 4), (3, 2), (5, 1), (7, 1), (103, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_7
  · exact P_103

private theorem P_5644193 : Nat.Prime 5644193 := by
  refine certLucas 24 5644193 3 [(2, 5), (233, 1), (757, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_233
  · exact P_757

private theorem P_499 : Nat.Prime 499 := trialPrime_sound (by decide +kernel)

private theorem P_512119709 : Nat.Prime 512119709 := by
  refine certLucas 30 512119709 2 [(2, 2), (47, 1), (53, 1), (103, 1), (499, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_47
  · exact P_53
  · exact P_103
  · exact P_499

private theorem P_570144539641 : Nat.Prime 570144539641 := by
  refine certLucas 41 570144539641 14 [(2, 3), (3, 1), (5, 1), (13, 1), (103, 1), (997, 1), (3559, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_13
  · exact P_103
  · exact P_997
  · exact P_3559

private theorem P_1949 : Nat.Prime 1949 := trialPrime_sound (by decide +kernel)

private theorem P_1675872893449 : Nat.Prime 1675872893449 := by
  refine certLucas 42 1675872893449 7 [(2, 3), (3, 4), (13, 1), (103, 1), (991, 1), (1949, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_13
  · exact P_103
  · exact P_991
  · exact P_1949

private theorem P_77509 : Nat.Prime 77509 := trialPrime_sound (by decide +kernel)

private theorem P_17850942772001 : Nat.Prime 17850942772001 := by
  refine certLucas 46 17850942772001 3 [(2, 5), (5, 3), (13, 1), (43, 1), (103, 1), (77509, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_13
  · exact P_43
  · exact P_103
  · exact P_77509

private theorem P_2417 : Nat.Prime 2417 := trialPrime_sound (by decide +kernel)

private theorem P_145021 : Nat.Prime 145021 := by
  refine certLucas 19 145021 2 [(2, 2), (3, 1), (5, 1), (2417, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_2417

private theorem P_870127 : Nat.Prime 870127 := by
  refine certLucas 21 870127 3 [(2, 1), (3, 1), (145021, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_145021

private theorem P_292362673 : Nat.Prime 292362673 := by
  refine certLucas 30 292362673 5 [(2, 4), (3, 1), (7, 1), (870127, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_7
  · exact P_870127

private theorem P_103349035454809 : Nat.Prime 103349035454809 := by
  refine certLucas 48 103349035454809 19 [(2, 3), (3, 1), (11, 1), (13, 1), (103, 1), (292362673, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_11
  · exact P_13
  · exact P_103
  · exact P_292362673

private theorem P_2840161 : Nat.Prime 2840161 := by
  refine certLucas 23 2840161 19 [(2, 5), (3, 1), (5, 1), (61, 1), (97, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_61
  · exact P_97

private theorem P_9792875129 : Nat.Prime 9792875129 := by
  refine certLucas 35 9792875129 3 [(2, 3), (431, 1), (2840161, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_431
  · exact P_2840161

private theorem P_262253195954621 : Nat.Prime 262253195954621 := by
  refine certLucas 49 262253195954621 2 [(2, 2), (5, 1), (13, 1), (103, 1), (9792875129, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_13
  · exact P_103
  · exact P_9792875129

private theorem P_2239 : Nat.Prime 2239 := trialPrime_sound (by decide +kernel)

private theorem P_3174346729 : Nat.Prime 3174346729 := by
  refine certLucas 33 3174346729 13 [(2, 3), (3, 2), (7, 1), (29, 1), (97, 1), (2239, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_7
  · exact P_29
  · exact P_97
  · exact P_2239

private theorem P_5257480026438961 : Nat.Prime 5257480026438961 := by
  refine certLucas 54 5257480026438961 7 [(2, 4), (3, 1), (5, 1), (67, 1), (103, 1), (3174346729, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_67
  · exact P_103
  · exact P_3174346729

private theorem P_2411 : Nat.Prime 2411 := trialPrime_sound (by decide +kernel)

private theorem P_9161 : Nat.Prime 9161 := trialPrime_sound (by decide +kernel)

private theorem P_1429117 : Nat.Prime 1429117 := by
  refine certLucas 22 1429117 2 [(2, 2), (3, 1), (13, 1), (9161, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_13
  · exact P_9161

private theorem P_195323903642151649 : Nat.Prime 195323903642151649 := by
  refine certLucas 59 195323903642151649 11 [(2, 5), (3, 3), (7, 2), (13, 1), (103, 1), (2411, 1), (1429117, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_7
  · exact P_13
  · exact P_103
  · exact P_2411
  · exact P_1429117

private theorem P_132697 : Nat.Prime 132697 := by
  refine certLucas 19 132697 7 [(2, 3), (3, 2), (19, 1), (97, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_19
  · exact P_97

private theorem P_149381 : Nat.Prime 149381 := by
  refine certLucas 19 149381 3 [(2, 2), (5, 1), (7, 1), (11, 1), (97, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_7
  · exact P_11
  · exact P_97

private theorem P_180452249 : Nat.Prime 180452249 := by
  refine certLucas 29 180452249 3 [(2, 3), (151, 1), (149381, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_151
  · exact P_149381

private theorem P_153063336737332635587 : Nat.Prime 153063336737332635587 := by
  refine certLucas 69 153063336737332635587 2 [(2, 1), (7, 1), (83, 1), (5501, 1), (132697, 1), (180452249, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_7
  · exact P_83
  · exact P_5501
  · exact P_132697
  · exact P_180452249

private theorem P_2339 : Nat.Prime 2339 := trialPrime_sound (by decide +kernel)

private theorem P_12889 : Nat.Prime 12889 := trialPrime_sound (by decide +kernel)

private theorem P_968089 : Nat.Prime 968089 := by
  refine certLucas 21 968089 13 [(2, 3), (3, 1), (11, 1), (19, 1), (193, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_11
  · exact P_19
  · exact P_193

private theorem P_16587236927 : Nat.Prime 16587236927 := by
  refine certLucas 35 16587236927 5 [(2, 1), (13, 1), (659, 1), (968089, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_13
  · exact P_659
  · exact P_968089

private theorem P_40174947779324590791781 : Nat.Prime 40174947779324590791781 := by
  refine certLucas 77 40174947779324590791781 7 [(2, 2), (3, 1), (5, 1), (13, 1), (103, 1), (2339, 1), (12889, 1), (16587236927, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_13
  · exact P_103
  · exact P_2339
  · exact P_12889
  · exact P_16587236927

private theorem P_8123 : Nat.Prime 8123 := trialPrime_sound (by decide +kernel)

private theorem P_2687 : Nat.Prime 2687 := trialPrime_sound (by decide +kernel)

private theorem P_6101 : Nat.Prime 6101 := trialPrime_sound (by decide +kernel)

private theorem P_65573549 : Nat.Prime 65573549 := by
  refine certLucas 27 65573549 2 [(2, 2), (2687, 1), (6101, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_2687
  · exact P_6101

private theorem P_3934412941 : Nat.Prime 3934412941 := by
  refine certLucas 33 3934412941 6 [(2, 2), (3, 1), (5, 1), (65573549, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_65573549

private theorem P_70819432939 : Nat.Prime 70819432939 := by
  refine certLucas 38 70819432939 2 [(2, 1), (3, 2), (3934412941, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_3934412941

private theorem P_489113355625943990255341 : Nat.Prime 489113355625943990255341 := by
  refine certLucas 80 489113355625943990255341 2 [(2, 2), (3, 1), (5, 1), (13, 1), (19, 1), (103, 1), (557, 1), (8123, 1), (70819432939, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_13
  · exact P_19
  · exact P_103
  · exact P_557
  · exact P_8123
  · exact P_70819432939

private theorem P_51839 : Nat.Prime 51839 := trialPrime_sound (by decide +kernel)

private theorem P_6971 : Nat.Prime 6971 := trialPrime_sound (by decide +kernel)

private theorem P_15935707 : Nat.Prime 15935707 := by
  refine certLucas 25 15935707 3 [(2, 1), (3, 2), (127, 1), (6971, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_127
  · exact P_6971

private theorem P_310670655634579 : Nat.Prime 310670655634579 := by
  refine certLucas 50 310670655634579 2 [(2, 1), (3, 1), (19, 1), (41, 1), (43, 1), (97, 1), (15935707, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_19
  · exact P_41
  · exact P_43
  · exact P_97
  · exact P_15935707

private theorem P_193258273409291289373 : Nat.Prime 193258273409291289373 := by
  refine certLucas 69 193258273409291289373 5 [(2, 2), (3, 1), (51839, 1), (310670655634579, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_51839
  · exact P_310670655634579

private theorem P_10350913123801641458817881 : Nat.Prime 10350913123801641458817881 := by
  refine certLucas 85 10350913123801641458817881 6 [(2, 3), (5, 1), (13, 1), (103, 1), (193258273409291289373, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_13
  · exact P_103
  · exact P_193258273409291289373

private theorem P_1667 : Nat.Prime 1667 := trialPrime_sound (by decide +kernel)

private theorem P_12799 : Nat.Prime 12799 := trialPrime_sound (by decide +kernel)

private theorem P_792991 : Nat.Prime 792991 := by
  refine certLucas 21 792991 6 [(2, 1), (3, 4), (5, 1), (11, 1), (89, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_11
  · exact P_89

private theorem P_2729 : Nat.Prime 2729 := trialPrime_sound (by decide +kernel)

private theorem P_33211 : Nat.Prime 33211 := trialPrime_sound (by decide +kernel)

private theorem P_181265639 : Nat.Prime 181265639 := by
  refine certLucas 29 181265639 7 [(2, 1), (2729, 1), (33211, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_2729
  · exact P_33211

private theorem P_3483913 : Nat.Prime 3483913 := by
  refine certLucas 23 3483913 7 [(2, 3), (3, 1), (17, 1), (8539, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_17
  · exact P_8539

private theorem P_511319975359 : Nat.Prime 511319975359 := by
  refine certLucas 40 511319975359 3 [(2, 1), (3, 1), (61, 1), (401, 1), (3483913, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_61
  · exact P_401
  · exact P_3483913

private theorem P_13867844074560954519253581501701479 : Nat.Prime 13867844074560954519253581501701479 := by
  refine certLucas 115 13867844074560954519253581501701479 3 [(2, 1), (3, 4), (7, 1), (13, 1), (12799, 1), (792991, 1), (181265639, 1), (511319975359, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_7
  · exact P_13
  · exact P_12799
  · exact P_792991
  · exact P_181265639
  · exact P_511319975359

private theorem P_46235392144586222367191440726672730987 : Nat.Prime 46235392144586222367191440726672730987 := by
  refine certLucas 127 46235392144586222367191440726672730987 2 [(2, 1), (1667, 1), (13867844074560954519253581501701479, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_1667
  · exact P_13867844074560954519253581501701479

private theorem P_809 : Nat.Prime 809 := trialPrime_sound (by decide +kernel)

private theorem P_399647 : Nat.Prime 399647 := by
  refine certLucas 20 399647 5 [(2, 1), (13, 1), (19, 1), (809, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_13
  · exact P_19
  · exact P_809

private theorem P_39165407 : Nat.Prime 39165407 := by
  refine certLucas 27 39165407 7 [(2, 1), (7, 2), (399647, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_7
  · exact P_399647

private theorem P_16619 : Nat.Prime 16619 := trialPrime_sound (by decide +kernel)

private theorem P_74623 : Nat.Prime 74623 := trialPrime_sound (by decide +kernel)

private theorem P_42535111 : Nat.Prime 42535111 := by
  refine certLucas 27 42535111 3 [(2, 1), (3, 1), (5, 1), (19, 1), (74623, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_19
  · exact P_74623

private theorem P_480685886602121 : Nat.Prime 480685886602121 := by
  refine certLucas 50 480685886602121 6 [(2, 3), (5, 1), (17, 1), (16619, 1), (42535111, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_17
  · exact P_16619
  · exact P_42535111

private theorem P_249493279838418475357 : Nat.Prime 249493279838418475357 := by
  refine certLucas 69 249493279838418475357 2 [(2, 2), (3, 1), (7, 1), (37, 1), (167, 1), (480685886602121, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_7
  · exact P_37
  · exact P_167
  · exact P_480685886602121

private theorem P_235142398937851862428433070731 : Nat.Prime 235142398937851862428433070731 := by
  refine certLucas 99 235142398937851862428433070731 2 [(2, 1), (5, 1), (11, 2), (61, 1), (113, 2), (249493279838418475357, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_11
  · exact P_61
  · exact P_113
  · exact P_249493279838418475357

private theorem P_4437546468077747584057332569975397873458962129 : Nat.Prime 4437546468077747584057332569975397873458962129 := by
  refine certLucas 153 4437546468077747584057332569975397873458962129 19 [(2, 4), (3, 3), (7, 2), (13, 1), (17, 1), (103, 1), (39165407, 1), (235142398937851862428433070731, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_7
  · exact P_13
  · exact P_17
  · exact P_103
  · exact P_39165407
  · exact P_235142398937851862428433070731

private theorem P_52879 : Nat.Prime 52879 := trialPrime_sound (by decide +kernel)

private theorem P_1163339 : Nat.Prime 1163339 := by
  refine certLucas 22 1163339 2 [(2, 1), (11, 1), (52879, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_11
  · exact P_52879

private theorem P_5059 : Nat.Prime 5059 := trialPrime_sound (by decide +kernel)

private theorem P_98779 : Nat.Prime 98779 := trialPrime_sound (by decide +kernel)

private theorem P_1322266954807 : Nat.Prime 1322266954807 := by
  refine certLucas 42 1322266954807 3 [(2, 1), (3, 3), (7, 2), (5059, 1), (98779, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_7
  · exact P_5059
  · exact P_98779

private theorem P_12101 : Nat.Prime 12101 := trialPrime_sound (by decide +kernel)

private theorem P_4864603 : Nat.Prime 4864603 := by
  refine certLucas 24 4864603 2 [(2, 1), (3, 1), (67, 1), (12101, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_67
  · exact P_12101

private theorem P_1403632549621 : Nat.Prime 1403632549621 := by
  refine certLucas 42 1403632549621 2 [(2, 2), (3, 2), (5, 1), (7, 1), (229, 1), (4864603, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_7
  · exact P_229
  · exact P_4864603

private theorem P_7723 : Nat.Prime 7723 := trialPrime_sound (by decide +kernel)

private theorem P_210299 : Nat.Prime 210299 := by
  refine certLucas 19 210299 2 [(2, 1), (11, 3), (79, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_11
  · exact P_79

private theorem P_665555993342831 : Nat.Prime 665555993342831 := by
  refine certLucas 51 665555993342831 17 [(2, 1), (5, 1), (43, 1), (953, 1), (7723, 1), (210299, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_43
  · exact P_953
  · exact P_7723
  · exact P_210299

private theorem P_5748088589991356719501705898183983594049160893 : Nat.Prime 5748088589991356719501705898183983594049160893 := by
  refine certLucas 154 5748088589991356719501705898183983594049160893 2 [(2, 2), (1163339, 1), (1322266954807, 1), (1403632549621, 1), (665555993342831, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_1163339
  · exact P_1322266954807
  · exact P_1403632549621
  · exact P_665555993342831

private theorem P_85229 : Nat.Prime 85229 := trialPrime_sound (by decide +kernel)

private theorem P_268841 : Nat.Prime 268841 := by
  refine certLucas 20 268841 3 [(2, 3), (5, 1), (11, 1), (13, 1), (47, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_11
  · exact P_13
  · exact P_47

private theorem P_1637 : Nat.Prime 1637 := trialPrime_sound (by decide +kernel)

private theorem P_14369 : Nat.Prime 14369 := trialPrime_sound (by decide +kernel)

private theorem P_36324833 : Nat.Prime 36324833 := by
  refine certLucas 27 36324833 3 [(2, 5), (79, 1), (14369, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_79
  · exact P_14369

private theorem P_6793 : Nat.Prime 6793 := trialPrime_sound (by decide +kernel)

private theorem P_23123189 : Nat.Prime 23123189 := by
  refine certLucas 26 23123189 2 [(2, 2), (11, 1), (23, 1), (73, 1), (313, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_11
  · exact P_23
  · exact P_73
  · exact P_313

private theorem P_94245493726201 : Nat.Prime 94245493726201 := by
  refine certLucas 48 94245493726201 23 [(2, 3), (3, 1), (5, 2), (6793, 1), (23123189, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_6793
  · exact P_23123189

private theorem P_6846903641213598098867 : Nat.Prime 6846903641213598098867 := by
  refine certLucas 74 6846903641213598098867 2 [(2, 1), (36324833, 1), (94245493726201, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_36324833
  · exact P_94245493726201

private theorem P_2690011502559998421082866961 : Nat.Prime 2690011502559998421082866961 := by
  refine certLucas 93 2690011502559998421082866961 19 [(2, 4), (3, 1), (5, 1), (1637, 1), (6846903641213598098867, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_1637
  · exact P_6846903641213598098867

private theorem P_57878287489080926028018965532877 : Nat.Prime 57878287489080926028018965532877 := by
  refine certLucas 107 57878287489080926028018965532877 2 [(2, 2), (3, 1), (11, 1), (163, 1), (2690011502559998421082866961, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_11
  · exact P_163
  · exact P_2690011502559998421082866961

private theorem P_95889908568024383019769730013855372288620107219 : Nat.Prime 95889908568024383019769730013855372288620107219 := by
  refine certLucas 158 95889908568024383019769730013855372288620107219 2 [(2, 1), (3, 3), (13, 1), (103, 1), (85229, 1), (268841, 1), (57878287489080926028018965532877, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_13
  · exact P_103
  · exact P_85229
  · exact P_268841
  · exact P_57878287489080926028018965532877

private theorem P_1499 : Nat.Prime 1499 := trialPrime_sound (by decide +kernel)

private theorem P_8291 : Nat.Prime 8291 := trialPrime_sound (by decide +kernel)

private theorem P_19447 : Nat.Prime 19447 := trialPrime_sound (by decide +kernel)

private theorem P_83641 : Nat.Prime 83641 := trialPrime_sound (by decide +kernel)

private theorem P_20143 : Nat.Prime 20143 := trialPrime_sound (by decide +kernel)

private theorem P_5156609 : Nat.Prime 5156609 := by
  refine certLucas 24 5156609 3 [(2, 8), (20143, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact P_2
  · exact P_20143

private theorem P_4789 : Nat.Prime 4789 := trialPrime_sound (by decide +kernel)

private theorem P_1529501243 : Nat.Prime 1529501243 := by
  refine certLucas 32 1529501243 2 [(2, 1), (23, 1), (53, 1), (131, 1), (4789, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_23
  · exact P_53
  · exact P_131
  · exact P_4789

private theorem P_920759748287 : Nat.Prime 920759748287 := by
  refine certLucas 41 920759748287 5 [(2, 1), (7, 1), (43, 1), (1529501243, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_7
  · exact P_43
  · exact P_1529501243

private theorem P_11708297192082872828066153 : Nat.Prime 11708297192082872828066153 := by
  refine certLucas 85 11708297192082872828066153 3 [(2, 3), (13, 1), (131, 1), (181, 1), (5156609, 1), (920759748287, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_13
  · exact P_131
  · exact P_181
  · exact P_5156609
  · exact P_920759748287

private theorem P_4940901415058972333443916567 : Nat.Prime 4940901415058972333443916567 := by
  refine certLucas 93 4940901415058972333443916567 5 [(2, 1), (211, 1), (11708297192082872828066153, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_211
  · exact P_11708297192082872828066153

private theorem P_3142413299977506404070330936613 : Nat.Prime 3142413299977506404070330936613 := by
  refine certLucas 103 3142413299977506404070330936613 2 [(2, 2), (3, 1), (53, 1), (4940901415058972333443916567, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_53
  · exact P_4940901415058972333443916567

private theorem P_4040682215961447311394152483515350054364047762166028991229 : Nat.Prime 4040682215961447311394152483515350054364047762166028991229 := by
  refine certLucas 193 4040682215961447311394152483515350054364047762166028991229 2 [(2, 2), (3, 1), (11, 1), (13, 2), (19, 1), (31, 1), (47, 1), (103, 1), (1499, 1), (8291, 1), (19447, 1), (83641, 1), (3142413299977506404070330936613, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_11
  · exact P_13
  · exact P_19
  · exact P_31
  · exact P_47
  · exact P_103
  · exact P_1499
  · exact P_8291
  · exact P_19447
  · exact P_83641
  · exact P_3142413299977506404070330936613

private theorem P_62731 : Nat.Prime 62731 := trialPrime_sound (by decide +kernel)

private theorem P_2095717249 : Nat.Prime 2095717249 := by
  refine certLucas 32 2095717249 13 [(2, 7), (3, 2), (29, 1), (62731, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_29
  · exact P_62731

private theorem P_5801 : Nat.Prime 5801 := trialPrime_sound (by decide +kernel)

private theorem P_90208520113 : Nat.Prime 90208520113 := by
  refine certLucas 38 90208520113 5 [(2, 4), (3, 1), (17, 2), (19, 1), (59, 1), (5801, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_17
  · exact P_19
  · exact P_59
  · exact P_5801

private theorem P_509136887517773 : Nat.Prime 509136887517773 := by
  refine certLucas 50 509136887517773 2 [(2, 2), (17, 1), (83, 1), (90208520113, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_17
  · exact P_83
  · exact P_90208520113

private theorem P_9973 : Nat.Prime 9973 := trialPrime_sound (by decide +kernel)

private theorem P_1116977 : Nat.Prime 1116977 := by
  refine certLucas 22 1116977 5 [(2, 4), (7, 1), (9973, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_7
  · exact P_9973

private theorem P_85487 : Nat.Prime 85487 := trialPrime_sound (by decide +kernel)

private theorem P_8849 : Nat.Prime 8849 := trialPrime_sound (by decide +kernel)

private theorem P_5787247 : Nat.Prime 5787247 := by
  refine certLucas 24 5787247 3 [(2, 1), (3, 1), (109, 1), (8849, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_109
  · exact P_8849

private theorem P_4649 : Nat.Prime 4649 := trialPrime_sound (by decide +kernel)

private theorem P_6359 : Nat.Prime 6359 := trialPrime_sound (by decide +kernel)

private theorem P_1182519641 : Nat.Prime 1182519641 := by
  refine certLucas 32 1182519641 3 [(2, 3), (5, 1), (4649, 1), (6359, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_4649
  · exact P_6359

private theorem P_520850312257745982043122709 : Nat.Prime 520850312257745982043122709 := by
  refine certLucas 90 520850312257745982043122709 6 [(2, 2), (3, 1), (13, 2), (439, 1), (85487, 1), (5787247, 1), (1182519641, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_13
  · exact P_439
  · exact P_85487
  · exact P_5787247
  · exact P_1182519641

private theorem P_28751 : Nat.Prime 28751 := trialPrime_sound (by decide +kernel)

private theorem P_277 : Nat.Prime 277 := trialPrime_sound (by decide +kernel)

private theorem P_4871 : Nat.Prime 4871 := trialPrime_sound (by decide +kernel)

private theorem P_8095603 : Nat.Prime 8095603 := by
  refine certLucas 24 8095603 3 [(2, 1), (3, 1), (277, 1), (4871, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_277
  · exact P_4871

private theorem P_194294473 : Nat.Prime 194294473 := by
  refine certLucas 29 194294473 10 [(2, 3), (3, 1), (8095603, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_8095603

private theorem P_777177893 : Nat.Prime 777177893 := by
  refine certLucas 31 777177893 2 [(2, 2), (194294473, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact P_2
  · exact P_194294473

private theorem P_10880490503 : Nat.Prime 10880490503 := by
  refine certLucas 35 10880490503 7 [(2, 1), (7, 1), (777177893, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_7
  · exact P_777177893

private theorem P_8929 : Nat.Prime 8929 := trialPrime_sound (by decide +kernel)

private theorem P_337 : Nat.Prime 337 := trialPrime_sound (by decide +kernel)

private theorem P_189391 : Nat.Prime 189391 := by
  refine certLucas 19 189391 6 [(2, 1), (3, 1), (5, 1), (59, 1), (107, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_59
  · exact P_107

private theorem P_19785677771 : Nat.Prime 19785677771 := by
  refine certLucas 36 19785677771 6 [(2, 1), (5, 1), (31, 1), (337, 1), (189391, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_31
  · exact P_337
  · exact P_189391

private theorem P_2119995801807109 : Nat.Prime 2119995801807109 := by
  refine certLucas 52 2119995801807109 2 [(2, 2), (3, 1), (8929, 1), (19785677771, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_8929
  · exact P_19785677771

private theorem P_18422026527758191351167658847674907 : Nat.Prime 18422026527758191351167658847674907 := by
  refine certLucas 115 18422026527758191351167658847674907 2 [(2, 1), (17, 1), (19, 1), (43, 1), (28751, 1), (10880490503, 1), (2119995801807109, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_17
  · exact P_19
  · exact P_43
  · exact P_28751
  · exact P_10880490503
  · exact P_2119995801807109

set_option maxHeartbeats 4000000 in
private theorem P_2872297080346491834119212643520709310481755938726839895616730958307669 : Nat.Prime 2872297080346491834119212643520709310481755938726839895616730958307669 := by
  refine certLucas 232 2872297080346491834119212643520709310481755938726839895616730958307669 2 [(2, 2), (67, 1), (1116977, 1), (520850312257745982043122709, 1), (18422026527758191351167658847674907, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_67
  · exact P_1116977
  · exact P_520850312257745982043122709
  · exact P_18422026527758191351167658847674907

set_option maxHeartbeats 4000000 in
private theorem P_1728525186000007230834503618331702204103611322587261621825551046116614831733147199485214518031733 : Nat.Prime 1728525186000007230834503618331702204103611322587261621825551046116614831733147199485214518031733 := by
  refine certLucas 321 1728525186000007230834503618331702204103611322587261621825551046116614831733147199485214518031733 5 [(2, 2), (3, 1), (47, 1), (2095717249, 1), (509136887517773, 1), (2872297080346491834119212643520709310481755938726839895616730958307669, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_47
  · exact P_2095717249
  · exact P_509136887517773
  · exact P_2872297080346491834119212643520709310481755938726839895616730958307669

private theorem P_83497 : Nat.Prime 83497 := trialPrime_sound (by decide +kernel)

private theorem P_1613179 : Nat.Prime 1613179 := by
  refine certLucas 22 1613179 2 [(2, 1), (3, 2), (7, 2), (31, 1), (59, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_7
  · exact P_31
  · exact P_59

private theorem P_15619 : Nat.Prime 15619 := trialPrime_sound (by decide +kernel)

private theorem P_15525287 : Nat.Prime 15525287 := by
  refine certLucas 25 15525287 7 [(2, 1), (7, 1), (71, 1), (15619, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_7
  · exact P_71
  · exact P_15619

private theorem P_1359678937 : Nat.Prime 1359678937 := by
  refine certLucas 32 1359678937 13 [(2, 3), (3, 1), (7, 1), (11, 2), (211, 1), (317, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_7
  · exact P_11
  · exact P_211
  · exact P_317

private theorem P_7600605257831 : Nat.Prime 7600605257831 := by
  refine certLucas 44 7600605257831 11 [(2, 1), (5, 1), (13, 1), (43, 1), (1359678937, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_5
  · exact P_13
  · exact P_43
  · exact P_1359678937

private theorem P_238851664605286932215434000248227768611 : Nat.Prime 238851664605286932215434000248227768611 := by
  refine certLucas 129 238851664605286932215434000248227768611 3 [(2, 1), (3, 1), (5, 1), (23, 1), (29, 1), (751, 1), (83497, 1), (1613179, 1), (15525287, 1), (7600605257831, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_23
  · exact P_29
  · exact P_751
  · exact P_83497
  · exact P_1613179
  · exact P_15525287
  · exact P_7600605257831

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_95595495913686568738471578432994453242604713859 : Nat.Prime 95595495913686568738471578432994453242604713859 :=
  certifyCurveNat 130 0 61146393076450868068384436882923366324949330514 58726640944636483708483292087106130995426310622 P_238851664605286932215434000248227768611 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_24672815113338848645124560460479533667750595625847149 : Nat.Prime 24672815113338848645124560460479533667750595625847149 :=
  certifyCurveNat 159 0 23227390968125285926402326611051204120021588225534472 18584000236689074190227634010719929056499210583190524 P_95595495913686568738471578432994453242604713859 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_174560166926872354164256265237482937183081549764919770801 : Nat.Prime 174560166926872354164256265237482937183081549764919770801 :=
  certifyCurveNat 177 0 2213285457985747149160406923692487103364483379648613257 96519131955117479077645020598930867769747615775486003443 P_24672815113338848645124560460479533667750595625847149 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_26385118351330610076635663003178270068221155483651394543930301 : Nat.Prime 26385118351330610076635663003178270068221155483651394543930301 :=
  certifyCurveNat 189 26385118351330610076635663003178270068221155483651391152835517 4650462256349433517842673702578439061544194775115499923810633 3293016669351395562304874201800445494184906883488819192402281 P_174560166926872354164256265237482937183081549764919770801 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_163767785825879262558304072384038937343755334905824196750310508620789 : Nat.Prime 163767785825879262558304072384038937343755334905824196750310508620789 :=
  certifyCurveNat 207 163767785825879262558304072384038937343755334905824196750310508620788 20569521121844198976607017230280640369908860097334244912706879973599 53755894920111919283345077627965463899679560855258508077406258924589 P_26385118351330610076635663003178270068221155483651394543930301 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_10481138292856272803731460632578491876934986063805299871345569244674501 : Nat.Prime 10481138292856272803731460632578491876934986063805299871345569244674501 :=
  certifyCurveNat 229 10481138292856272803731460632578491876934986063805299871345569193006626 6754725206883585186937660898042312182532875638437235563023482892202661 4827494689549799493880515263518625846157716314734490274604138876066880 P_163767785825879262558304072384038937343755334905824196750310508620789 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_25322430115540755093815208888309636383724097812121405533241221730838274869 : Nat.Prime 25322430115540755093815208888309636383724097812121405533241221730838274869 :=
  certifyCurveNat 235 10964359625795756787763900337444402801224137445208227005144061516427872385 10212576337398477478545310359064835304560277736840889990736089297074202280 24653487210677423611790402726270305749324128610801346164314576745355072644 P_10481138292856272803731460632578491876934986063805299871345569244674501 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_311093927523258861645582671343413942865911547212785109018425253193747243781584047707 : Nat.Prime 311093927523258861645582671343413942865911547212785109018425253193747243781584047707 :=
  certifyCurveNat 246 251189348288658245558405312438681160395500383784913650814687323109607280046378717768 186953726786109583548118790590177026856804778915937862850457086100487758612997870194 14096333572951428827493346031210818494972592969822389738463724718948034837120378473 P_25322430115540755093815208888309636383724097812121405533241221730838274869 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_27882004346123314599716139944338366688858012254718705047553370489700301816117270447160336142447 : Nat.Prime 27882004346123314599716139944338366688858012254718705047553370489700301816117270447160336142447 :=
  certifyCurveNat 280 0 1297047469947776157495399235394033937637926585943134056947083387045771408859039832510753397568 13230637476044481459153135994253944069422092368383731786579614000329631542895157379030684621715 P_311093927523258861645582671343413942865911547212785109018425253193747243781584047707 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_4226978580508694766408803936284583191742361095038684056120776533560239451690784830985069292970833040421 : Nat.Prime 4226978580508694766408803936284583191742361095038684056120776533560239451690784830985069292970833040421 :=
  certifyCurveNat 316 0 656777018115889736865281423029798551837964133422322656522775004062738613365357563398508053534635103378 609041419746216104294885218575731956349435572658086122028013162166449674676283068055188167094575868941 P_27882004346123314599716139944338366688858012254718705047553370489700301816117270447160336142447 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_466240240168421174956415766788177286898808912188547530618338303129507465098238346467397250346231655346891132043890498997399971 : Nat.Prime 466240240168421174956415766788177286898808912188547530618338303129507465098238346467397250346231655346891132043890498997399971 :=
  certifyCurveNat 343 466240240168421174956415766788177286898808912188547530618338303129507465098238346467397250346231655346891132043890498945732096 212518532412851915821386862832560837408054002776254005869594531899070559454642002073384201902311379419670739114712488144239756 180956971391780959844977525931342722194579549939611069355326067094834598160139381578410089808537389866410009166486434766947434 P_4226978580508694766408803936284583191742361095038684056120776533560239451690784830985069292970833040421 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_1090535921753937128223056478517546674056314045609012674116293291050075994739771291830110102287405442648582384909675637169831877319 : Nat.Prime 1090535921753937128223056478517546674056314045609012674116293291050075994739771291830110102287405442648582384909675637169831877319 :=
  certifyCurveNat 420 1053775866125784180404545839729762356370029036011313351941757499170071352894900312436027866629344595927837610266459008181292502528 14259312016929485272509905364721559860954857185409993113399806026724577583813937130273617686073144621930996982345447012953430071 683311390909379675962550077533252739715511269378110910175908676205543069185549571789655698371067834769867380580123860247074859196 P_466240240168421174956415766788177286898808912188547530618338303129507465098238346467397250346231655346891132043890498997399971 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_15736950796027218020624864158407520861801344636420611771094815607507391645602172387750512815953792960685764721796511348450616873489805853019 : Nat.Prime 15736950796027218020624864158407520861801344636420611771094815607507391645602172387750512815953792960685764721796511348450616873489805853019 :=
  certifyCurveNat 431 12444836264457232696549297666405538011397605586262298158861885161022444461277963696093139349598435677506581361916253279076694073772448167440 7668868630815097519901780603010926001515192732041393848591919652631058158753020411436439276520848201926865118176401318475507881929014089142 5600524703608141705291051200111973727039221695897526355322015072890684664735237106092898018289575645201061670379175331005715941827352678774 P_1090535921753937128223056478517546674056314045609012674116293291050075994739771291830110102287405442648582384909675637169831877319 (by decide +kernel)

private theorem P_3863 : Nat.Prime 3863 := trialPrime_sound (by decide +kernel)

private theorem P_2237 : Nat.Prime 2237 := trialPrime_sound (by decide +kernel)

private theorem P_313699 : Nat.Prime 313699 := by
  refine certLucas 20 313699 3 [(2, 1), (3, 1), (7, 2), (11, 1), (97, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_7
  · exact P_11
  · exact P_97

private theorem P_13649 : Nat.Prime 13649 := trialPrime_sound (by decide +kernel)

private theorem P_10345943 : Nat.Prime 10345943 := by
  refine certLucas 25 10345943 5 [(2, 1), (379, 1), (13649, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_2
  · exact P_379
  · exact P_13649

private theorem P_20314247 : Nat.Prime 20314247 := by
  refine certLucas 26 20314247 7 [(2, 1), (47, 1), (197, 1), (1097, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_47
  · exact P_197
  · exact P_1097

private theorem P_102142640193261607 : Nat.Prime 102142640193261607 := by
  refine certLucas 58 102142640193261607 5 [(2, 1), (3, 5), (10345943, 1), (20314247, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_10345943
  · exact P_20314247

private theorem P_143356105240701242550106883 : Nat.Prime 143356105240701242550106883 := by
  refine certLucas 88 143356105240701242550106883 2 [(2, 1), (2237, 1), (313699, 1), (102142640193261607, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_2237
  · exact P_313699
  · exact P_102142640193261607

private theorem P_83067695181724334995659433354351 : Nat.Prime 83067695181724334995659433354351 := by
  refine certLucas 108 83067695181724334995659433354351 6 [(2, 1), (3, 1), (5, 2), (3863, 1), (143356105240701242550106883, 1)] (by decide +kernel) ?_ (by decide +kernel)
  intro qe hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_3
  · exact P_5
  · exact P_3863
  · exact P_143356105240701242550106883

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_60156744249968141944195450586186174900689 : Nat.Prime 60156744249968141944195450586186174900689 :=
  certifyCurveNat 109 0 45476269403250840546174087860285111123737 32780645505401085026291254484908673062211 P_83067695181724334995659433354351 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_4723146618041998696606575838801154454408070637 : Nat.Prime 4723146618041998696606575838801154454408070637 :=
  certifyCurveNat 138 1465270963161321751531334644276316895241383609 1675569874336666459958550607825033138389189067 2178404706552464251952362834164926616228110874 P_60156744249968141944195450586186174900689 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_288111943700561920493001642540624924016554853613 : Nat.Prime 288111943700561920493001642540624924016554853613 :=
  certifyCurveNat 154 288111943700355142813893314511924729997341541613 264720539410045248723365748968699316703659263344 130975833651854770349530301056450632816402304673 P_4723146618041998696606575838801154454408070637 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_1726942990541168151435051895665602633815101559273741 : Nat.Prime 1726942990541168151435051895665602633815101559273741 :=
  certifyCurveNat 160 52741993599364791170942749721171766920871899453403 720710866772473478137888504899815303198223572637892 256708584423787462669100258168239587406741698228114 P_288111943700561920493001642540624924016554853613 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_11672407673067755535549515769282320014862631565016868943 : Nat.Prime 11672407673067755535549515769282320014862631565016868943 :=
  certifyCurveNat 173 0 11075552204413809523767031990052335310808680452970521200 5504444226329825838577997053572361151389360688915370194 P_1726942990541168151435051895665602633815101559273741 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_66578543959565356796071128077854309547230606785544706201398796167 : Nat.Prime 66578543959565356796071128077854309547230606785544706201398796167 :=
  certifyCurveNat 185 0 37289917865652134718762523314857898786911634966122667806281134401 21115115187388216641590742848829154832490823593520571311198512311 P_11672407673067755535549515769282320014862631565016868943 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_8854946346622192453877460034354617220186727125764522584936914801393 : Nat.Prime 8854946346622192453877460034354617220186727125764522584936914801393 :=
  certifyCurveNat 218 0 6686294842125582382653325532503939970588149652004977499202432343823 282773079719738576731268242694786035908448597922801442879473313497 P_66578543959565356796071128077854309547230606785544706201398796167 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_120486350516086480640785726880572008216273936264572640006505313162515312453 : Nat.Prime 120486350516086480640785726880572008216273936264572640006505313162515312453 :=
  certifyCurveNat 225 0 29939970417252413891405433909617184190740300055505963758159986323358173331 81757854775963924096814555174536732372172279562798865256790920069052613785 P_8854946346622192453877460034354617220186727125764522584936914801393 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_6548674123250332395787985827412849790565868001500195142335450742664373270358901 : Nat.Prime 6548674123250332395787985827412849790565868001500195142335450742664373270358901 :=
  certifyCurveNat 249 0 38728290589642506462560575963042799705429865021342134548622349207745384577895 3182976280660455176021144172565880524188119575354777678391298978674841092370066 P_120486350516086480640785726880572008216273936264572640006505313162515312453 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_52341312620589755225854011227357933181364621989442840670350656567859919883600138110693 : Nat.Prime 52341312620589755225854011227357933181364621989442840670350656567859919883600138110693 :=
  certifyCurveNat 264 18093129017362122062405984249525091562268661460609118577233709355898039172328025688570 27878313914029516867768856052525474571219393019087516461725117388365314712811922361592 5438363293288150307285420985877263485201812948560438884299656231363886315064704535195 P_6548674123250332395787985827412849790565868001500195142335450742664373270358901 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_418730500964718041806832089818863465450916986779153513311041987400430034185994803870469 : Nat.Prime 418730500964718041806832089818863465450916986779153513311041987400430034185994803870469 :=
  certifyCurveNat 287 418730500964718041806832089818863465450916986779153513311041987400430034185994803870468 261435069278198409008451671499176790030175288124875798048177401621167329406726013631053 279541703870401468401478128613093938442639035229298144223925765635153671196232569437818 P_52341312620589755225854011227357933181364621989442840670350656567859919883600138110693 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_2969636712841780352494053180995379696977903273487015332258607566548651827071085764275099873 : Nat.Prime 2969636712841780352494053180995379696977903273487015332258607566548651827071085764275099873 :=
  certifyCurveNat 290 2869033006290297216271134642177791008973390093431660440333375454489292614939715584824054117 248925917042138263818875081496297503429544218363928800443741655497211172522474048089995235 1827350099411475773609119510843098208135928567070311666105669810705718601054733506377112320 P_418730500964718041806832089818863465450916986779153513311041987400430034185994803870469 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_120058530354467019227139544187051137291525391410453683978546750348050656109536931625327642873951594716058871 : Nat.Prime 120058530354467019227139544187051137291525391410453683978546750348050656109536931625327642873951594716058871 :=
  certifyCurveNat 303 32775317060469940763399747794111948580942636703917128660336184316434293779839653129989413763652207507959756 89267470447972807415041473880856453827587050168816582824593761793941871850653003852148518158692482502161953 46483924190666249923244810355318356668650876659778337880696846431879891299419052302561465587724948128065990 P_2969636712841780352494053180995379696977903273487015332258607566548651827071085764275099873 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_10565150671193097691988279888460500081654234444119924190898772834683450966914175642818402838668155620197277527 : Nat.Prime 10565150671193097691988279888460500081654234444119924190898772834683450966914175642818402838668155620197277527 :=
  certifyCurveNat 358 10565150671193097691988279888460500081654234444119924190898772834683450966914175642818402838668155620145609652 3318884864506161047888087355803433732301168156631471129721144935734548305990702365298091862069260329166506342 4663808130641130958424180374732875867457659885237464742568311784243083610819587930319836108252426708057106712 P_120058530354467019227139544187051137291525391410453683978546750348050656109536931625327642873951594716058871 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_21583768174344474330014388738013613287313150284815919647997925423335743080896379869041533137178063279605444563552007 : Nat.Prime 21583768174344474330014388738013613287313150284815919647997925423335743080896379869041533137178063279605444563552007 :=
  certifyCurveNat 365 19439345126279472053349628901971872033463924837635274162473543846242504785347360042742566585808247093769625186887262 5866396101733063654051053224294205151876369202660805444221732384649705948785962984612640411555724105538744087778885 2121687787560195455754227874934072132754390921096902048273649035117735946211857203041091041248355385117532323856615 P_10565150671193097691988279888460500081654234444119924190898772834683450966914175642818402838668155620197277527 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_151086377220411320310100721166095293011192051993711437536008934281158238305227841341866444462460902589864218652548883 : Nat.Prime 151086377220411320310100721166095293011192051993711437536008934281158238305227841341866444462460902589864218652548883 :=
  certifyCurveNat 386 0 83029321731051952310113120209551980661657978426610123527650492628512544569961029002472026842988431295566384620405257 85346396946604998480305768852550993467116218105079653523057631450640359820629627304040367425200511127333057020321557 P_21583768174344474330014388738013613287313150284815919647997925423335743080896379869041533137178063279605444563552007 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_8914096256004267898295942548799622287660331067628974814624359785191484378330575958008412156658176391320055536212917219 : Nat.Prime 8914096256004267898295942548799622287660331067628974814624359785191484378330575958008412156658176391320055536212917219 :=
  certifyCurveNat 388 7141363296623760037978630807364914194095919326696525985891797223203179560168966910683390613861338363415899155922081156 2827143127331274052356369839671620592122599042443970563226044720882389411543278594332547738542723226037088479814939586 633556317782691670177097462202384640573109273893702142103215878242709500213904395792529240737954502725315453118625116 P_151086377220411320310100721166095293011192051993711437536008934281158238305227841341866444462460902589864218652548883 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_561588064128268877592644380574376204122600857260625413321333992175258709825707929453441068935670832299626782786475520177 : Nat.Prime 561588064128268877592644380574376204122600857260625413321333992175258709825707929453441068935670832299626782786475520177 :=
  certifyCurveNat 394 0 441438690386445859385758566936438529628416508074781483105997791630778200338181236859350685317223436247373535058577734855 347812249001979023737588429429351129042640251608404996831321749760473652789312621495965729642983074041573687969847962113 P_8914096256004267898295942548799622287660331067628974814624359785191484378330575958008412156658176391320055536212917219 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_11793349346693646429445531992061900286574618002473133679748009642159774268174235093039826149803569514056531316689723368493 : Nat.Prime 11793349346693646429445531992061900286574618002473133679748009642159774268174235093039826149803569514056531316689723368493 :=
  certifyCurveNat 400 0 7132925637282236683129791330724917644457759789581786450201156879651317351691154658415383740029960104842647443766170091571 6570315279026104177150142343972068701914505053716052991619392884336862079369580867396320110624413037526838964511960501480 P_561588064128268877592644380574376204122600857260625413321333992175258709825707929453441068935670832299626782786475520177 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_23218251885000037621291651963481876736713056398311617192697074527954661625245996667958576954303030873254056858318767279183521736684366853 : Nat.Prime 23218251885000037621291651963481876736713056398311617192697074527954661625245996667958576954303030873254056858318767279183521736684366853 :=
  certifyCurveNat 405 2348277955559424000 6528600459479205283489043880598028961806696705866142626823480958732893130568201982201561651528342727045393516068519976880238841228980498 4889094743416978526222616989424386054339187218244292901300581740334814778309343873704655655185961229332088875700746746792203216610791616 P_11793349346693646429445531992061900286574618002473133679748009642159774268174235093039826149803569514056531316689723368493 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_6477558304579896655799226238689600886227961854525707882460784038579340497210120937492305142249439604439090247503226507212771151340007344231004477 : Nat.Prime 6477558304579896655799226238689600886227961854525707882460784038579340497210120937492305142249439604439090247503226507212771151340007344231004477 :=
  certifyCurveNat 455 0 1120268818513414826202643701947380088968986720587686091730821017667743682390653726303895084176873997068778536519323207631195813631351967178408209 691620720722291655663041539872958746668296131287853437363287230305583044499944323028539464868716582800720744880127093191815773273877046012806290 P_23218251885000037621291651963481876736713056398311617192697074527954661625245996667958576954303030873254056858318767279183521736684366853 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_544114897584711319087135004049926474443148795780159462126705859240664601722957322766446354436972277299645930768938239635192146965260199983234627833 : Nat.Prime 544114897584711319087135004049926474443148795780159462126705859240664601722957322766446354436972277299645930768938239635192146965260199983234627833 :=
  certifyCurveNat 484 177737217920656950141077095152245359988119834492121036001474604039662580135150871752196929069824992734545002541001656493389403393375857408086194749 32094575589945398040605700261224919853852760905971714120630536988636793837274779059715240816391603657758212165218719874367067024062170621455063997 973921416041853091687459109776033234787062046005141387288375244449831198517831843529886380865187421681737011372859743006552773960802137547230028 P_6477558304579896655799226238689600886227961854525707882460784038579340497210120937492305142249439604439090247503226507212771151340007344231004477 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_40254640882864812304500855064881158241370203258957080587284649166816302722257498136362757390440422273411202665216871670575505182011910891178472327225563353 : Nat.Prime 40254640882864812304500855064881158241370203258957080587284649166816302722257498136362757390440422273411202665216871670575505182011910891178472327225563353 :=
  certifyCurveNat 490 38805105930137722979720478001224928958011638871188661099292137574496595006697802139499999797488605002542979195382747621683656135339462821111178796193884420 38543631680421698582304683438424369052342066059056752429532254656953354809818454801824897984890154470309446084171659172057604424023686191501298906645341820 39229845315057052503570934626409320079874010919241709865836486134143473523439018832162695827098348039465488445542726575386644888050874982844664024057009863 P_544114897584711319087135004049926474443148795780159462126705859240664601722957322766446354436972277299645930768938239635192146965260199983234627833 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_4093011375687928385497037941286986407666039526964238039953928557983548028193697955832320234788711479034885109596304295800547632124917232279689259196325353104891 : Nat.Prime 4093011375687928385497037941286986407666039526964238039953928557983548028193697955832320234788711479034885109596304295800547632124917232279689259196325353104891 :=
  certifyCurveNat 516 3738533371301825207972540431005564659579980442364595890416474396860286076644117648428632325228115558689025970014214737594858999587695111828189546093686560132408 2392152540495098113377000158292484057671150415916766367293671337700537795627694866112130039763324403187830550199368982199582490934787476482017370218537035117660 3556686022142110856003447622829533601119609945019566813588972448234077092022071553853243728477880357193064017162616959688973416404774872972562405223050940437321 P_40254640882864812304500855064881158241370203258957080587284649166816302722257498136362757390440422273411202665216871670575505182011910891178472327225563353 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_26344788058242807654034146707506199791629835204533450419726073848914640157764313815620470357458044008683664350395635324033157796783939237607795040455216336461316631803209 : Nat.Prime 26344788058242807654034146707506199791629835204533450419726073848914640157764313815620470357458044008683664350395635324033157796783939237607795040455216336461316631803209 :=
  certifyCurveNat 533 23878546867514151280028609788168875685853223570487671698528754360143712330397820177511335076077895163751603915865308042396690712222666246045181548406568783596323348743077 14958504425419076634153973390077285661706967906733172156490172484440787472735431308050989424303820816305646634962124760653754940901951268012630734681225484270233899362052 6024236687775037250411641911843355232427488670481658495634833543952146591228109605546358478901463841734509818638109341467942775073933432294783587366798817453573626416555 P_4093011375687928385497037941286986407666039526964238039953928557983548028193697955832320234788711479034885109596304295800547632124917232279689259196325353104891 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_1366135224169086800736364095527854666369957567846945786831513606605022184362465626165559845832903971573871899034120908932221856785407797575266062744806144870731863952244523313023 : Nat.Prime 1366135224169086800736364095527854666369957567846945786831513606605022184362465626165559845832903971573871899034120908932221856785407797575266062744806144870731863952244523313023 :=
  certifyCurveNat 565 587604984707530278209415361849692907021687730445577655206730228644054445515237314727642816309213168707897311233083357000830484133724338526941543437148258948411566277045404932565 987430277112555213366527981802882593211224177276196903830414480061155535879697224650396566007745830857977128817728229134635976499907665635887124060991354969033910625908296934612 239600888950061031615428496974619064375846100890991681509468021092454692499499450849967959014951255393954962529619437982818844657072984008092281008173966859620631791571990525299 P_26344788058242807654034146707506199791629835204533450419726073848914640157764313815620470357458044008683664350395635324033157796783939237607795040455216336461316631803209 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_511125832770622135627503262700791544875655924434256296685142500775203000057372889373582560701231056943407976334172166520333547678021932181945694967215895096784487171265320475973052411 : Nat.Prime 511125832770622135627503262700791544875655924434256296685142500775203000057372889373582560701231056943407976334172166520333547678021932181945694967215895096784487171265320475973052411 :=
  certifyCurveNat 591 479134339002218438359714779329108367955572892952597765865549941406289945350687274408879021958481904857953791605075788891663500263149078548642412635519008317753801502344583265975936726 77829362491714836878939869386355465000234742992636746890357607035892487691302197946735646380876745128249719511532791084256561868400605607769333014018597852698411450662195482605441136 65069282139693847353273207928807719782632420974538369012346316545069406280225315432518474751073006901845533655865336448339717018854073521158786781321072124819502119986389772035318512 P_1366135224169086800736364095527854666369957567846945786831513606605022184362465626165559845832903971573871899034120908932221856785407797575266062744806144870731863952244523313023 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_91907069367983878073588244176017430058726318740296927475845528491891577049316391356932000987370382249756125331154773086577927955588405140066795318778196571126676615582592193895446308116393 : Nat.Prime 91907069367983878073588244176017430058726318740296927475845528491891577049316391356932000987370382249756125331154773086577927955588405140066795318778196571126676615582592193895446308116393 :=
  certifyCurveNat 609 72409636425319872760858525299101354570768461536344537764364258426202118363684681143018539855257897272964349383087340343576305052199073326002153009912068951026061939872300820900898383795122 15011221130110337273844550873181170377882274181850273884855828145987587243719517341105059862346342684840166775607724534869749900224762704699046102762008357208887608516701957792682838740094 1480809083332245544963255222026612007473993332460416682931785278098657888266979314580978764386334942560959326199906180003601185599110030734906184679154834011974810954455748279229443230620 P_511125832770622135627503262700791544875655924434256296685142500775203000057372889373582560701231056943407976334172166520333547678021932181945694967215895096784487171265320475973052411 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_16590696534030977734331855485677962404481040153723440160229731421242299922634397702187937090236147413490339656134716853350817332613571583298947124867526831414577041466722470762618216506749653217 : Nat.Prime 16590696534030977734331855485677962404481040153723440160229731421242299922634397702187937090236147413490339656134716853350817332613571583298947124867526831414577041466722470762618216506749653217 :=
  certifyCurveNat 627 594324784440478571580169189628306258988466716434149098481085903160915071145456760358888617335354959776715842623343315236289868097905457250192844056175876596337100929450490754144195412876250135 15469540494061229109442732111902512778825923919468770998298888837890667609891109649491209937165990598098167616616638230678043403576488967245005888558513614633290702180725566866011394556509022916 15157133497441734780724284657530895933379692696828790116918980866448835458446642346743054998617175852611304640296143435625050088022959318472839638086277210604182825208330832657936408831059525564 P_91907069367983878073588244176017430058726318740296927475845528491891577049316391356932000987370382249756125331154773086577927955588405140066795318778196571126676615582592193895446308116393 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_20346938026390879167620557724806559956275593015815963421334777298077682261688034663604292151455578771852520204462574614219183345396122738543003427739180417665545618592555589068385249997031181314510609857177 : Nat.Prime 20346938026390879167620557724806559956275593015815963421334777298077682261688034663604292151455578771852520204462574614219183345396122738543003427739180417665545618592555589068385249997031181314510609857177 :=
  certifyCurveNat 644 1 15247529743762149824548118353481177271818452756816589552511264878884255316724458045571671239311789862999537604007229436937827970844122779039477138131917626418657263877457232065950057946067877033313902803473 675902596926699689096066961774035489419531678397901865908459258728684656488840598598014430046081273614480500298240078322637506508660462200764152193825138310547671833493507535528273756543177485859158485243 P_16590696534030977734331855485677962404481040153723440160229731421242299922634397702187937090236147413490339656134716853350817332613571583298947124867526831414577041466722470762618216506749653217 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_204140829218779690688737055652984216041313024727681561006251820631613386131516051779941863155553821817995508389246868281630496965735952415020800796141134248754577024580145141569626053734115415581249516834062791 : Nat.Prime 204140829218779690688737055652984216041313024727681561006251820631613386131516051779941863155553821817995508389246868281630496965735952415020800796141134248754577024580145141569626053734115415581249516834062791 :=
  certifyCurveNat 685 0 75922294891883732827066062089198527779979799355409888986741196399277033986049753748992225112949587539302217485628555629460057185204531311047454846226846939564212267109635365718586767722464713698785865476817723 158508707150949548655883521763498416422142744412691968265070226816358752563025211189996698512175361494965768117426920918855097509893632502595324109977462435683117124655048976836964705251459301596271690827232866 P_20346938026390879167620557724806559956275593015815963421334777298077682261688034663604292151455578771852520204462574614219183345396122738543003427739180417665545618592555589068385249997031181314510609857177 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_3656229821922815676312898638710368447075425947483961620218663176864824809646262019191897929872673437075321315328062126215622805313774813078809424967215058079024309835078344374061897402318235897923906646163847054539813 : Nat.Prime 3656229821922815676312898638710368447075425947483961620218663176864824809646262019191897929872673437075321315328062126215622805313774813078809424967215058079024309835078344374061897402318235897923906646163847054539813 :=
  certifyCurveNat 698 0 3236401134136170356534760219857210029597836404011953367967009425959145029209755354672620097731599625268900305853584281335915692982373477086807585163575459715763482352638165967755546778351872357175501295446191624595459 1779731649741616833594921137884609367245702892934138295712741725994944385329147747520634526722814812396413653716231745048470162613749732331947908004164281243227332191303768731072406764412420747687151702794977722238482 P_204140829218779690688737055652984216041313024727681561006251820631613386131516051779941863155553821817995508389246868281630496965735952415020800796141134248754577024580145141569626053734115415581249516834062791 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_2137359589795442548004654959300224038547989492068771360611443125413580075106572257601699683759736851361566246181280285653714803989351906178077326000832983486183536510266314645346679817144036961362224825330334378997310621996109 : Nat.Prime 2137359589795442548004654959300224038547989492068771360611443125413580075106572257601699683759736851361566246181280285653714803989351906178077326000832983486183536510266314645346679817144036961362224825330334378997310621996109 :=
  certifyCurveNat 722 2137359589795442548004654959300224038547989492068771360611443125413580075106572257601699683759736851361566246181280285653714803989351906178077326000832983486183536510266314645346679817144036961362224825330334378997307230901325 1942136167737594693915050654372591990246319227133992743405478880182331469948023301022050612509993983731912236291434827324301865867170262774606734084304516801090355116181573311471040235096173006823239202032408184968474506150166 816342862412263013150552118740636188254935237482526529670192547890227994818116838798868535278974556375507524517683813394999134865350753257826776638604020143120613171722012380738493769561653713345897654415073737382229442691964 P_3656229821922815676312898638710368447075425947483961620218663176864824809646262019191897929872673437075321315328062126215622805313774813078809424967215058079024309835078344374061897402318235897923906646163847054539813 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_21658755209385756224364501333980208475647733733446951317218953374753704835508008262371135234074958650251396690538493403874443104038642008430447854406255128209372419745736767076271502599122187618770931543317703900697464719451860499281261 : Nat.Prime 21658755209385756224364501333980208475647733733446951317218953374753704835508008262371135234074958650251396690538493403874443104038642008430447854406255128209372419745736767076271502599122187618770931543317703900697464719451860499281261 :=
  certifyCurveNat 751 0 8391543094676743613942945002255543653049552810018751175109869529668183651527808049535269748386073016096435938941878956189563629477399876141506294195475694928664070121038039819265413379587662102975430949572985200529171045112842132654896 11541760476507090759234362807098741384907712784014041364103365899369183311512274578966845399083485580704756385845589242772203127364017729044493178674368253680113212354193096469126707169608657771597680313068610453616317897952273445223461 P_2137359589795442548004654959300224038547989492068771360611443125413580075106572257601699683759736851361566246181280285653714803989351906178077326000832983486183536510266314645346679817144036961362224825330334378997310621996109 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_1250403255748258478345011391013345395716094963899359393445684616231280887563548333003210379333615512796313633738168301193617571607494157719537891209380093068015291920695689557019479374789555523190983475347423925824268261134406832910732562873 : Nat.Prime 1250403255748258478345011391013345395716094963899359393445684616231280887563548333003210379333615512796313633738168301193617571607494157719537891209380093068015291920695689557019479374789555523190983475347423925824268261134406832910732562873 :=
  certifyCurveNat 784 143211355597917571634438177788848096267190743899632704244106770570576052614554424039510472562790209076887039339697393131404875904773787745101880665413578646257401166377966563122792564385431350406065631000960457817868915514171878559807497801 701959941739708066176447022822561785533400845640227700115149060757479726477074271964978537912731131947428554347499329634740210717418245006879383605751462048844989798138317852755847719382987689287142707218765375753694384548068387821400988977 211118990690911979793512598533988159648203714094435329162869514233813195902974238848937371620667125325528264476105642929988152183359715002459688084410433013389835233521424830086115816676235985298732554305950450805084158659532163232895716285 P_21658755209385756224364501333980208475647733733446951317218953374753704835508008262371135234074958650251396690538493403874443104038642008430447854406255128209372419745736767076271502599122187618770931543317703900697464719451860499281261 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_266684785992410957961149164744208676973222514991770605659327611961622145969407326439751698570943286960457282601570006826312807805434184225195140068047050645701452231298575915769142016978050038331947275175126081434803034467885174567441414101962441297 : Nat.Prime 266684785992410957961149164744208676973222514991770605659327611961622145969407326439751698570943286960457282601570006826312807805434184225195140068047050645701452231298575915769142016978050038331947275175126081434803034467885174567441414101962441297 :=
  certifyCurveNat 800 0 250709048631479394359306872760103480270231874421558678959186120106861572674837476699060129589587203662849440844069033520972090632027633934821052201399535804780782413610307543209103610173163228479336814627415628242588325725259449637426552923464395459 176851657505707046462898136546646777717007741433987578737186865432359123918312735025365076110113536210911360500111152196106068613911938181412937783059835212551278853661927250693704079274875547493842618796996814031302996126873228083120515515080712802 P_1250403255748258478345011391013345395716094963899359393445684616231280887563548333003210379333615512796313633738168301193617571607494157719537891209380093068015291920695689557019479374789555523190983475347423925824268261134406832910732562873 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_40458918416733411837194285650315944253771456265418727162799441843002484956461086564755582499403560302660012651812770133611632978248431258216630361478858405356564397393901066631654984003000803786130504249596864498269225482277210404829779684999065397117823828827089 : Nat.Prime 40458918416733411837194285650315944253771456265418727162799441843002484956461086564755582499403560302660012651812770133611632978248431258216630361478858405356564397393901066631654984003000803786130504249596864498269225482277210404829779684999065397117823828827089 :=
  certifyCurveNat 828 11582587055523172157581787180985438908254743929469916438292057728183934534257805719565719203829059955254570128166079289167245806434331971490347543180596378168962090749551873037887164479373060088813388351014260199123543840857360193485146125277169099972641184814063 13536346188051427523936817070030731860823706766962172130585591502494961453297557506417893330664051139957374737275010228257245425498156353910648493169372925095628615028779088570146344411719240464183659603420676766230666704282247980282087740929410583248157821959047 36660582850157774711059267354371970677889672148544309513160200907048676309587684780109784731009662566016520557868780643315777507845693257801603364496987461966941171983590218976527347397319896108626581626246148470649394683487372316516410648572023022089007628782768 P_266684785992410957961149164744208676973222514991770605659327611961622145969407326439751698570943286960457282601570006826312807805434184225195140068047050645701452231298575915769142016978050038331947275175126081434803034467885174567441414101962441297 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_2415705835194776955626115699695127758917058162328277003567126021186620451243702902918752663126260299515021859948798559572332754525621761457838114738598692667654113010411734628023160781787422785354463085061529936870568908759068730833575107558458753768878805891466320579043476273 : Nat.Prime 2415705835194776955626115699695127758917058162328277003567126021186620451243702902918752663126260299515021859948798559572332754525621761457838114738598692667654113010411734628023160781787422785354463085061529936870568908759068730833575107558458753768878805891466320579043476273 :=
  certifyCurveNat 875 2415705835194776955626115699695127758917058162328277003567126021186620451243702902918752663126260299515021859948798559572332754525621761457838114738598692667654113010411734628023160781787422785354463085061529936870568908759068730833575107558458753768878805891466320578892948273 757887897257800324058424591212578577480499715919284850562170610387409565426661894385392580799223770290788382929225416499124076904822450467410337170124770849361074622541914258862586726243294305174323066025220269127419877120619131931257905395132141684308710840179262500220882748 998661511863919356408472535180905037868945161306265912179769781575890340707406825613772245542812719512835867508943336285649885039495208353782742043588966064923696524198034147174828111580669258292707850909835901782763317388940899871391645224048550819227548265989452395428525094 P_40458918416733411837194285650315944253771456265418727162799441843002484956461086564755582499403560302660012651812770133611632978248431258216630361478858405356564397393901066631654984003000803786130504249596864498269225482277210404829779684999065397117823828827089 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_90810508271494239198040043376484188048404208541661804605751002641397082641330077864282278816795885123184571092696234144362996844497208839618212957727020005916295294342822810807164677510790428824324631595438267914494428266400501589320049053777201659042455465696104016700137316898542819157 : Nat.Prime 90810508271494239198040043376484188048404208541661804605751002641397082641330077864282278816795885123184571092696234144362996844497208839618212957727020005916295294342822810807164677510790428824324631595438267914494428266400501589320049053777201659042455465696104016700137316898542819157 :=
  certifyCurveNat 921 88505771067533997429365660128429163950019113163275858427621986415664802536643571988407668232366780926999518205921074232132083087370124691915662244024903996285197425477861671464370544548675311524878838249341943743650195995493327372406835062969657420354145698454181521065840932913253438018 80921705328795835041616386069877983337335896939050265994904845031117651693962573828075639730148826373172966204371662000040740369197126979981539920275388290913095804094031805747202724962467790990206427477779946452539128994116799874187973702538707996878294118321630269999039347001324641551 49953474399317982423402258313178786071705740893290244688055294315205484635704888832244864201720511339725905441253111917359418814699673721127367935772840617787782327877079345926904883480734288819934539749353743827849611029274664509722673969076613682060222599563225836063644520618143781755 P_2415705835194776955626115699695127758917058162328277003567126021186620451243702902918752663126260299515021859948798559572332754525621761457838114738598692667654113010411734628023160781787422785354463085061529936870568908759068730833575107558458753768878805891466320579043476273 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_40169665091862390732296221027414274646459408031569932620135533014411433918061794622953808905494392600700202284569808388822394202175962341369758028955585887013234706899929233009839175170412513896934771585020409463825018736782019784196672451990010396200920148920148127806919355903024297393818779 : Nat.Prime 40169665091862390732296221027414274646459408031569932620135533014411433918061794622953808905494392600700202284569808388822394202175962341369758028955585887013234706899929233009839175170412513896934771585020409463825018736782019784196672451990010396200920148920148127806919355903024297393818779 :=
  certifyCurveNat 956 35433930726411539274336761826679228362109727058850469859469420063182534986381594243745392162201490461857192357174957082967335577757666011268081763526315069069477780584111957650311154516220783681898261424467783907995187416726519653448123069214535559538622913059441596246366679250901915753065528 16780656152855095656801506980435296253993937817845160329843519135396608551701685169881497227114039102355442290632845413163072026221887204929542039296433488237196862058600518125215693157964143120837533989190660432780539625807145052806663066980032340340667427243949551183465966866114408387882751 7273869742360443827775282734906008920973866620115297990230580152218238978945255562476385147225645297166505239768266836555194201953567133725154329856964646671433086803359400397165597296569953972700011936029321417749618418398455571592677996208039263215871751564430826124990604075460551941838110 P_90810508271494239198040043376484188048404208541661804605751002641397082641330077864282278816795885123184571092696234144362996844497208839618212957727020005916295294342822810807164677510790428824324631595438267914494428266400501589320049053777201659042455465696104016700137316898542819157 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_346583870412588707238251795024530361649651772496385378646529378848341851845037164006845463236605619358841345311268306778759617176374203081338272273837684699830188993941455770900289259997213279453945320885994131359435965824546438672388824163347878088293872224963305679811593338141740476187895825171 : Nat.Prime 346583870412588707238251795024530361649651772496385378646529378848341851845037164006845463236605619358841345311268306778759617176374203081338272273837684699830188993941455770900289259997213279453945320885994131359435965824546438672388824163347878088293872224963305679811593338141740476187895825171 :=
  certifyCurveNat 975 346583870412588707238251795024530361649651772496385378646529378848341851845037164006845463236605619358841345311268306778759617176374203081338272273837684699830188993941455770900289259997213279453945320885994131359435965824546438672388824163347878088293872224963305679811593338141740476184504730387 132951195990610201171282334562744384300038843181358534840906870832935505291079742204794892527788598114269752405929906458260182860902756138404206587264928959255773898691160018619973626961309280005143443918646112335894791506242577704740513823640684232151922471071565377550379961922704617336866911532 331410504460382693165740726523390336496997299821590277138721875151752179872218354769959593343796244912119424754716922139111184775699813066611723085373780378705371255282508626891575016159138072802586496081742341271004377603671435919488048136367084974900167715337115662297009686767595396333154320727 P_40169665091862390732296221027414274646459408031569932620135533014411433918061794622953808905494392600700202284569808388822394202175962341369758028955585887013234706899929233009839175170412513896934771585020409463825018736782019784196672451990010396200920148920148127806919355903024297393818779 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_704342340951420030736279001967464214261376461998419004223167110099154918871651645040207974747723318436147253774389344901950042495941593088826235208274206679285977428528239609944549065071658489088494656657661670820376770104985423299680462884834235325546223036281753990038998429785865630667631530120073099929 : Nat.Prime 704342340951420030736279001967464214261376461998419004223167110099154918871651645040207974747723318436147253774389344901950042495941593088826235208274206679285977428528239609944549065071658489088494656657661670820376770104985423299680462884834235325546223036281753990038998429785865630667631530120073099929 :=
  certifyCurveNat 988 94283541337459965201544895627350211681797736523059620763830765236101256782254873189173577333748534372213116132367649805114829821060336918086189164691484458998664890150159064920557434174033549530617237399514776922272980245973543313822764546558879502688533661148116972720082387877879980279932817136321957022 203094760473087014010889798505323531654932101693891950282388632461844457895013642090201812911442052569141324879928937737164961644310654255378653917549124869159564403891213159731336938631373765657758630956564258939761801382236009382417951584587663034595737823897621833437018698405710494689355085370999998333 107355282712742353880706277775085128947580821426035647217506519445733116975195576665231829730392346421672520267624200139796716363873024479576714638222026944980203382488678434394170479478269437521799004782555400724872562087596089407166932661085316328645502820533377511331989344750307913608703906397793016273 P_346583870412588707238251795024530361649651772496385378646529378848341851845037164006845463236605619358841345311268306778759617176374203081338272273837684699830188993941455770900289259997213279453945320885994131359435965824546438672388824163347878088293872224963305679811593338141740476187895825171 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_164111765441680867161553007458419161922900715645631627983997936653103096097094833294368458116219533195622310129432717362154359901554391189696512803527890181679452948873490836234787183589713143502688093203618847931048485924394435375477083072854727838923310172323654569776424257655300648345284759394173829858701 : Nat.Prime 164111765441680867161553007458419161922900715645631627983997936653103096097094833294368458116219533195622310129432717362154359901554391189696512803527890181679452948873490836234787183589713143502688093203618847931048485924394435375477083072854727838923310172323654569776424257655300648345284759394173829858701 :=
  certifyCurveNat 1019 164111765441680867161553007458419161922900715645631627983997936653103096097094833294368458116219533195622310129432717362154359901554391189696512803527890181679452948873490836234787183589713143502688093203618847931048485924394435375477083072854727838923310172323654569776424257655300648345284759391820970018189 72801897444934228363314952875206314978467155485764313980332641921842717798141785862587643896105376546023687441848452517890490826442090983548629971435602573018617728887772541216213745803053745193616227063141384709638460851169337126225282386653467720312411688714665715020561537116089564993872708307300049143409 54125413801359412380103480602366732780599402441001760336897398819083584106553714560471413073102108383688562866211936975162445677555521098937396253639719248653731576435134077171950613477148529557381287623861268867102208919638106716346196469271514030747400180828328943480208479419039330575437362520854149063411 P_704342340951420030736279001967464214261376461998419004223167110099154918871651645040207974747723318436147253774389344901950042495941593088826235208274206679285977428528239609944549065071658489088494656657661670820376770104985423299680462884834235325546223036281753990038998429785865630667631530120073099929 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_13009564039587474526618786677306174437581072350479878753681483057155667352223214522483486911705410940129824403254126218305074640570922009262859125117765777825707836503130101846516237141921811270797697836756719253393079805347602254865588803754195399970219078763897426003099784834052219094034760623594336864735675090101 : Nat.Prime 13009564039587474526618786677306174437581072350479878753681483057155667352223214522483486911705410940129824403254126218305074640570922009262859125117765777825707836503130101846516237141921811270797697836756719253393079805347602254865588803754195399970219078763897426003099784834052219094034760623594336864735675090101 :=
  certifyCurveNat 1026 10129393716257144373650256578653634548019154897671271312777323138421937813502485728138549372669278777679135443468890097966818398662700411693571588827251248870646121761690209808529614832027345294934074056681225956219222087436251407929707660910535899236685599937906437144688877082374751517758190247864144945930872798711 2398574545956449390230440616814843931994283283445192590198639640052388284501349700607639321195897596517172539502920505915955948739387369599127422502773331406342530217499027654958270796299759811058339772409030550815596572555878245485743190016994109024284240572664897506938854073637426150776605142508299738330896066678 5311176450127747549259028491159351993166764809677934448303142317854138524115189450298408408468286782608324937635421707568608381447398587454088992763386593684426046925356308514419872719328918463077042459707229279907135281703531038837592939937186326278084300050334969155797680157827838548890412586014924518820995482511 P_164111765441680867161553007458419161922900715645631627983997936653103096097094833294368458116219533195622310129432717362154359901554391189696512803527890181679452948873490836234787183589713143502688093203618847931048485924394435375477083072854727838923310172323654569776424257655300648345284759394173829858701 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_85442913742798656448474205260543761853701208876246699690553876274481276469196406019314796990007627431490647733252124763962238716877644480235679876035950299025901940041546941877878944874832100664827926394145882363963664004126410131920047986507865857003534009868499922749650239822361425009617766976508686332243036716815711921 : Nat.Prime 85442913742798656448474205260543761853701208876246699690553876274481276469196406019314796990007627431490647733252124763962238716877644480235679876035950299025901940041546941877878944874832100664827926394145882363963664004126410131920047986507865857003534009868499922749650239822361425009617766976508686332243036716815711921 :=
  certifyCurveNat 1053 31986155793505217923379703004761028727066010335374285531911506871963487994814062901406372649030620268160053663525424374424758581838571533840844170000941779787726780766402704748349017882902232503594191561856063796949905908821356949127768116516788586023690155871244808692103860418793476525336220060766762336972493609041789897 4043219709946938534945899561451425585386104304175207054717031445696409504088191817852932973297151037716878388692595655578214328271710554711822641393959688487740339713721627086597347507275053046560113198623778026493876046594514417366742001462148395741190032660631281260815553087120701105776679001946485917676909423059645541 61725643120781863981071576621216357967907082081819481942878377785103648793289476256216981155945828179991721126557150788823173876664392070606278918283378895789406126585999105986195899839290565434724755493367506274272946912674999769086414447310837198603019159806061407596613109516072775958968388943067944189799172154879295958 P_13009564039587474526618786677306174437581072350479878753681483057155667352223214522483486911705410940129824403254126218305074640570922009262859125117765777825707836503130101846516237141921811270797697836756719253393079805347602254865588803754195399970219078763897426003099784834052219094034760623594336864735675090101 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_1092207709425338488723262227579773290137106060736920679994183001705809062090431923325863002554786560648237211965502186132504317520542940360537790873300692861716407756025022579049098991622394766607388913352738240054527853246761141782021701639685878955298151362712859856879827156813996154009671741883226582252987063453264885033282259 : Nat.Prime 1092207709425338488723262227579773290137106060736920679994183001705809062090431923325863002554786560648237211965502186132504317520542940360537790873300692861716407756025022579049098991622394766607388913352738240054527853246761141782021701639685878955298151362712859856879827156813996154009671741883226582252987063453264885033282259 :=
  certifyCurveNat 1075 35825679544041673278960073167563451075675737165411260987078037637833475533289158661031136965997943913009322438119343093904169050772136077144704082967480910881205742427060987912483422926374095944750682502948816991513685540856847744489780255441450672658611399591160555617047398345298138545349113762150460728649464998752059814320650 350546035433099113757931782905238807839548663218430257506888432624941585301373650964998625879299161839318031477493903777900849647875875103383800740730481117890463036894417932839102396034963223398152773073553074508547329499589356190564481546293837181408992058350228978640468832751691332820935613371998412421533775509477915473529916 842787339527281260135029229202068697041832450818556067133879184252978652941212348676285106360868662047818921564377401845597780633285159327227333918497842001407476608984384014298077584855708041037229235407906691244674652476035261587964494723361045506549390533766466886485650465426179916580435709388242138751854319372590901491592729 P_85442913742798656448474205260543761853701208876246699690553876274481276469196406019314796990007627431490647733252124763962238716877644480235679876035950299025901940041546941877878944874832100664827926394145882363963664004126410131920047986507865857003534009868499922749650239822361425009617766976508686332243036716815711921 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_24892675758269258586290071471276823816734859591792476734887782928416859980991983581574868231987486337861864802092936934523201942868028249203669756972315627058999917479512431527209868597666185411763149842316304613452476247680096196133802563526237226601592536800854892781504246764449621984891590001984219330711279592793032543530595132219747886383 : Nat.Prime 24892675758269258586290071471276823816734859591792476734887782928416859980991983581574868231987486337861864802092936934523201942868028249203669756972315627058999917479512431527209868597666185411763149842316304613452476247680096196133802563526237226601592536800854892781504246764449621984891590001984219330711279592793032543530595132219747886383 :=
  certifyCurveNat 1099 24670494262129568299109093390266324404172927543724951339471008769197172975279255314208362460084283124965664377848403311888813359897533055727863032191066671980833147601251822004060010533756671154830434388080479253836101327418237012561956769837493030599997935746146052384747002787933547468809212461768325474140617896851403403307105754499219757069 779745510297412730615780984177114696684893223525264618061928093861363155427797021244837312070622523600496190094290330559985388613736793145459423035602129786271743895266406832720182821153687914856419293766486961577013153523662537458715376621595842194969127288763954588768076469673130046601864582852605753182055952791226957114117056223765391308 18421125027604888722158997593879194907998966760464745382988911317242355076421291349258484542766034344823466296723848081612040379471167161236913678764540502756129342197494090020667104224551119194115330895168440309501238137406947521047087162878510437598694926779314088401218505246381147086533995784921981743019909404005293138030995022752983209898 P_1092207709425338488723262227579773290137106060736920679994183001705809062090431923325863002554786560648237211965502186132504317520542940360537790873300692861716407756025022579049098991622394766607388913352738240054527853246761141782021701639685878955298151362712859856879827156813996154009671741883226582252987063453264885033282259 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_8784151354317558973051207847751610718425057142864930544390655400085096898413060711255858220300332536257597066260265315281555018782976153787466813469030872668799423603874008587311059152636060766993715088756832747444000362604925588408307041199662244806088705928985534413085796122571260410380461290690344967353701083087199934801632314390248386357575985301327 : Nat.Prime 8784151354317558973051207847751610718425057142864930544390655400085096898413060711255858220300332536257597066260265315281555018782976153787466813469030872668799423603874008587311059152636060766993715088756832747444000362604925588408307041199662244806088705928985534413085796122571260410380461290690344967353701083087199934801632314390248386357575985301327 :=
  certifyCurveNat 1143 8784151354317558973051207847751610718425057142864930544390655400085096898413060711255858220300332536257597066260265315281555018782976153787466813469030872668799423603874008587311059152636060766993715088756832747444000362604925588408307041199662244806088705928985534413085796122571260410380461290690344967353701083087199934801632314390248386355223125460815 922388729719887644616509922849609065857982179858648911981321424713833799298958811959789575659178532128689383356256436285735450553853950242169908621525600165247373382403396009766477895851244311169023547566996145080856669044678432435870752901876137100885233125859527389419295439211080544493514456876321936610434711688947651739223218562280624120635896752832 7162185803037567135678572521343924223500874414679487838763889525693719356561330535800886355949973557728316208935337696862343483246894821710633887708854546858462708227484891047825324939070185585531621361633695324730559521045758997087170549801310408451792580572792669458603546899814050540610521011391701780375359134173366063324468305370340860281434142156455 P_24892675758269258586290071471276823816734859591792476734887782928416859980991983581574868231987486337861864802092936934523201942868028249203669756972315627058999917479512431527209868597666185411763149842316304613452476247680096196133802563526237226601592536800854892781504246764449621984891590001984219330711279592793032543530595132219747886383 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_930882634299008110477063376867169553370169183124282427227586226165522171317911025601277859271715191755847854947678307229168717403502824804963068362149645005497119259988903007424882979779069705554662223140288378668876052595887676674138382677526286442543075524064661238448062719929107965468642336433859893551470525310894767669768978593328333171026182284885924864253 : Nat.Prime 930882634299008110477063376867169553370169183124282427227586226165522171317911025601277859271715191755847854947678307229168717403502824804963068362149645005497119259988903007424882979779069705554662223140288378668876052595887676674138382677526286442543075524064661238448062719929107965468642336433859893551470525310894767669768978593328333171026182284885924864253 :=
  certifyCurveNat 1182 0 279985435024095903849519493107166901649917070101562556662714219550715409211746217733752328732627601446308999967805271758895024419807066456746548562325411627865558155041848903726487389199071349365652188536175673558800252592854082682403956084835686546790660101558177905417131059188508319028866757960790866478076581722780244480510502003476338548362078946495213616989 644510568508211762869034706718283175061542997723309077511154547445060603863343961342553584441941347155062893504197099200316269285262259646051894320727390060854682713391740709497088905233953777887521329469980933412128922370951729706049260729153363497096538345075518792033282008482698053857472432079864321921330723608163177394929690290540937693246428560501232316130 P_8784151354317558973051207847751610718425057142864930544390655400085096898413060711255858220300332536257597066260265315281555018782976153787466813469030872668799423603874008587311059152636060766993715088756832747444000362604925588408307041199662244806088705928985534413085796122571260410380461290690344967353701083087199934801632314390248386357575985301327 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_17591577356524539123173137919638581993361205033196150398229357415491263151971814781581950986138264839714145409968438244319010906536051552169671851867660970374769841902759890125446824997680186445100118304957113986076356014909615872385804591258675993367277727968439240218864043324566721041462504837279834992801362027519724222189742912029428261213715987541312529876076571104003637 : Nat.Prime 17591577356524539123173137919638581993361205033196150398229357415491263151971814781581950986138264839714145409968438244319010906536051552169671851867660970374769841902759890125446824997680186445100118304957113986076356014909615872385804591258675993367277727968439240218864043324566721041462504837279834992801362027519724222189742912029428261213715987541312529876076571104003637 :=
  certifyCurveNat 1208 1 1048547752663813352414586533019892586086737683788470749231183929213287705160206149883629280892169056286576027184007321387095689847416311294359106587458814365033504848048559291681008465245790192698555218699197194272307052502857885512815408814559195819121483195750606007137254265903199596203011729545073719250858811779405822892486372645992898966404342839589838147357880979892307 347762779467012449600517990137721421983175373765343300389442180951573965966782425321395799522281065476909302927845767959045530956978599233250622327678271321375633570448462628501432840223717807337704217068170059798438234830042417505308036106879958602926289195821773402735021967244817236787533807682526375776572786139938389634937381260088349571027414622391536189328856088679128 P_930882634299008110477063376867169553370169183124282427227586226165522171317911025601277859271715191755847854947678307229168717403502824804963068362149645005497119259988903007424882979779069705554662223140288378668876052595887676674138382677526286442543075524064661238448062719929107965468642336433859893551470525310894767669768978593328333171026182284885924864253 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_243806912874125832020715224023371160143426962194165340821879336769803232419596668658749170138284081616520576052084756222613979218933286204882028757245769951393106920343236339695824930796699012447997706329339112691666389019705054154653418574256770816850972765603960618091741614297123939237698422861033965181863121753342476092496630107374638354152617133908457423108188881960073628497819 : Nat.Prime 243806912874125832020715224023371160143426962194165340821879336769803232419596668658749170138284081616520576052084756222613979218933286204882028757245769951393106920343236339695824930796699012447997706329339112691666389019705054154653418574256770816850972765603960618091741614297123939237698422861033965181863121753342476092496630107374638354152617133908457423108188881960073628497819 :=
  certifyCurveNat 1252 215298566449564372353426272946097647463522118328807073817162898960593070688360680716319988559726880094559981494083454544733235483622898420735563792435762631193725857889169609639862260551304024527331103183075318044119123833800632057894556407662606101878133132178385340826630408040074617367046233080919004191513813825317979330496594383819617921112097845007274965582821299301601699156383 53552194297493500930580192075972389605380878822092856867104284351065910089026527533122420689283815961975100894565360031342705193483677606658092657829987599805781990801489246334979769739620441720253111396667879943600896868652608190361071609914620177516179246237019759852007366400403771628552207836204248700218061227483303568435684711535373122742520327217661925741959959841540832738146 227701028253678693770771113645799473482323539528418807632153276551236343629539153619957956954672986824224436004501118355753734210105707580774446946905306823225346505273918896028640964114991776458719712959553014009649986548385873395510548493569162789443815485605016634412140907419847867530848965255596931949913361913736541806992124557362628457063228327009941948626528829416450459732433 P_17591577356524539123173137919638581993361205033196150398229357415491263151971814781581950986138264839714145409968438244319010906536051552169671851867660970374769841902759890125446824997680186445100118304957113986076356014909615872385804591258675993367277727968439240218864043324566721041462504837279834992801362027519724222189742912029428261213715987541312529876076571104003637 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_323460484242640584698206245147509095783101640787911833324977562375457398955645289244244330516154542039658133804678841924689258096000854700992144655656518062364865538831966260470632623957454634727242833477267235402111559973185961341687687536193196082463672559598611860836288901538698899969001972412771299513237354633613795015363927937580775630083368025060800986112431492422864273616190774589453 : Nat.Prime 323460484242640584698206245147509095783101640787911833324977562375457398955645289244244330516154542039658133804678841924689258096000854700992144655656518062364865538831966260470632623957454634727242833477267235402111559973185961341687687536193196082463672559598611860836288901538698899969001972412771299513237354633613795015363927937580775630083368025060800986112431492422864273616190774589453 :=
  certifyCurveNat 1276 126294720429640998198238104991760983080840007598079155168955342305698496740121924504364658176509846853432124616629649117581279142490342308601878855174022431272167198550307027373216982438392613026651264888285721797922744053843981735425428385058657821471015184355331715931525141584368934426850320280740512818282313090803975418822940286076077560020841303188320272742379263422538490443614957904628 145330850345305319167103925121525208397523612208621170946043870476348986585709943438711549773604218324990057663221041485778409317255351911591900596815526242247098558174175335233076406768152260215808634531434828636007332050111802692754728379808183504578129943019975597208037328854739392475050396025811553864194802586484317377377829533191410641141255882785136362798358512225110454859670341063970 120946824371277375639077538238204629227117099846341166982555219336771192712664824156902152163899567081847492951799647421074698568183881308723048568336152619714206842808376180003942961503168873071547505422115287434629743596973342813166767417589966429613583047358739990016769396214858032035636789663067598680276346453590030310101147709108318628576593280538839691996776943980968636153919968677945 P_243806912874125832020715224023371160143426962194165340821879336769803232419596668658749170138284081616520576052084756222613979218933286204882028757245769951393106920343236339695824930796699012447997706329339112691666389019705054154653418574256770816850972765603960618091741614297123939237698422861033965181863121753342476092496630107374638354152617133908457423108188881960073628497819 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_1111887328071970943885466512538433829027017312667427229258777246226575422475056790644858780041018334397773843500238402145071207473550538013292972450202889426427666168096413221211287879038151370509029032921928166769657794978566005338342919721995011338804785284737955296946502946389002413248078209346769336497226169960559379230480499736975879061245943937823612764437835904511370391489426178680710643631 : Nat.Prime 1111887328071970943885466512538433829027017312667427229258777246226575422475056790644858780041018334397773843500238402145071207473550538013292972450202889426427666168096413221211287879038151370509029032921928166769657794978566005338342919721995011338804785284737955296946502946389002413248078209346769336497226169960559379230480499736975879061245943937823612764437835904511370391489426178680710643631 :=
  certifyCurveNat 1306 694154203429699822642801615125556726160719642079904272385393357921986612873569048066678627852492888316405285048001557609774376833278551470642208810971119287434676268009356186260027414310646085167654274027906580371727643634028881999258988483411817440800459314196609686670792714740171839649265925751015455889550868292635169231102025917156443311805811329969685656999067953439775624077571561934724508974 118789652047801616138577715299353662726305127493139295242381238912700043060759462333153143380327580696660011329442296334410967111974326259133855501709536145175393245730241650509356022326288588171259518142329011801674252235692632249788706888111874113731806278570222428724308971743418762055951255100585508362082762381914278868986931167674701740854899470062381109371123640757500137317737882543248289903 1064872207194338323413361643851040654438517976177928488158448286063717580960728966761092815816816744754947128134657658608474106250654736630019676618580118048680733051857371570874783994769768908545479899371908072996891042836754435142546704751700764136693775984364773849180687549589390802211648733091076043656738673356844841524812392567126620629887116199681912137462095498636133259828061078242565299062 P_323460484242640584698206245147509095783101640787911833324977562375457398955645289244244330516154542039658133804678841924689258096000854700992144655656518062364865538831966260470632623957454634727242833477267235402111559973185961341687687536193196082463672559598611860836288901538698899969001972412771299513237354633613795015363927937580775630083368025060800986112431492422864273616190774589453 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem P_3953557069230085774229284410904234270390468222537032342274998040486942491911016485106526005715976503491357928698851633144698920124509351483453042840723287204694848246046763803912430433397095535235989716557980086049522802585882044593103848991585916456054890212091977752776455776879041629260921672162638173808605515703036370098834534048318864414854852727227562584351730620471882928447272881126262705575559656763 : Nat.Prime 3953557069230085774229284410904234270390468222537032342274998040486942491911016485106526005715976503491357928698851633144698920124509351483453042840723287204694848246046763803912430433397095535235989716557980086049522802585882044593103848991585916456054890212091977752776455776879041629260921672162638173808605515703036370098834534048318864414854852727227562584351730620471882928447272881126262705575559656763 :=
  certifyCurveNat 1328 3511237873866901920765261936914027435251151015005250629127144232148550481668488449574283087730528753956996894963822994844472222715712016131265172670710024966520432759764991902288852041458548801776211994399379966500906915521881982288050268515502688659155512829941946766292787172551141120093751767899065961167930300190228803650750934254766504623099189945226099324425037146384692325761005845928803431532735834512 1470090101664898047239492548963215055243520112870411576707921284266601715825663710155612052165258019374006308991335017359257854065669189708560586750018718446825364128550290924870744388057920686892729284309541090271918641828882145560888384871144824427773964260692735349211141335153183905544008837341216530235776463201486894742900083201040762804952033381648870593370669111392577589746431979094550905563234967900 3211052912010082088757180275728839706288395480976869262204231647915594771031939167121732583327173598740151086964826975133729835747982973078900228816079211662071061882760813973268003056451654177385693048367701496118514176301036414480774101259720620275562932999185873382011978903028661641137938827385290234119663751849187037113713253527554430191740802574403852119322484801222062835938931538499402398869874469470 P_1111887328071970943885466512538433829027017312667427229258777246226575422475056790644858780041018334397773843500238402145071207473550538013292972450202889426427666168096413221211287879038151370509029032921928166769657794978566005338342919721995011338804785284737955296946502946389002413248078209346769336497226169960559379230480499736975879061245943937823612764437835904511370391489426178680710643631 (by decide +kernel)

set_option maxHeartbeats 4000000 in
private theorem fib353 : Squarefree (Nat.fib 353) := by
  refine from_factors [736357, 35980201101257391549860360923563262525974949247991832187257385201689] (by decide) (by rw [Nat.fib_eq_fastFib]; decide +kernel) (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact P_736357
  · exact P_35980201101257391549860360923563262525974949247991832187257385201689

set_option maxHeartbeats 4000000 in
private theorem fib477 : Squarefree (Nat.fib 477) := by
  refine from_factors [2, 17, 317, 953, 55945741, 97639037, 229602768949, 1558450527658669, 108374637487602189019153916665068012733827793168549] (by decide) (by rw [Nat.fib_eq_fastFib]; decide +kernel) (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_17
  · exact P_317
  · exact P_953
  · exact P_55945741
  · exact P_97639037
  · exact P_229602768949
  · exact P_1558450527658669
  · exact P_108374637487602189019153916665068012733827793168549

set_option maxHeartbeats 4000000 in
private theorem fib557 : Squarefree (Nat.fib 557) := by
  refine from_factors [753249714226730309, 3936305209623645367566417846428600876161, 38424026796062313302715302133778417447831106326786049717713] (by decide) (by rw [Nat.fib_eq_fastFib]; decide +kernel) (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P_753249714226730309
  · exact P_3936305209623645367566417846428600876161
  · exact P_38424026796062313302715302133778417447831106326786049717713

set_option maxHeartbeats 4000000 in
private theorem fib679 : Squarefree (Nat.fib 679) := by
  refine from_factors [13, 193, 389, 3084989, 361040209, 28239740933183761240827618406950395621, 116413290472394402926216875991548249057292238942295926977194737909310659185853512301] (by decide) (by rw [Nat.fib_eq_fastFib]; decide +kernel) (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_13
  · exact P_193
  · exact P_389
  · exact P_3084989
  · exact P_361040209
  · exact P_28239740933183761240827618406950395621
  · exact P_116413290472394402926216875991548249057292238942295926977194737909310659185853512301

set_option maxHeartbeats 4000000 in
private theorem fib922 : Squarefree (Nat.fib 922) := by
  refine from_factors [26737, 21176476637, 2757586237369, 9208154892884357, 57907365333787128886141126177, 319312180414074540857597288368326881, 3265459874889974301958128640187194421, 2503557480021275090919649516098944327787405990259] (by decide) (by rw [Nat.fib_eq_fastFib]; decide +kernel) (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_26737
  · exact P_21176476637
  · exact P_2757586237369
  · exact P_9208154892884357
  · exact P_57907365333787128886141126177
  · exact P_319312180414074540857597288368326881
  · exact P_3265459874889974301958128640187194421
  · exact P_2503557480021275090919649516098944327787405990259

set_option maxHeartbeats 4000000 in
private theorem fib946 : Squarefree (Nat.fib 946) := by
  refine from_factors [89, 199, 6709, 31219, 144481, 2159719, 433494437, 400892271029643691, 136140803975431579096921434427867417119576043373923793863351, 8228019283366277070501055486275876886810133303013218656073515564031086075210462502794801] (by decide) (by rw [Nat.fib_eq_fastFib]; decide +kernel) (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_89
  · exact P_199
  · exact P_6709
  · exact P_31219
  · exact P_144481
  · exact P_2159719
  · exact P_433494437
  · exact P_400892271029643691
  · exact P_136140803975431579096921434427867417119576043373923793863351
  · exact P_8228019283366277070501055486275876886810133303013218656073515564031086075210462502794801

set_option maxHeartbeats 4000000 in
private theorem fib981 : Squarefree (Nat.fib 981) := by
  refine from_factors [2, 17, 653, 616069, 1746181, 827728777, 32529675488417, 24788343516808013, 196392108054438935117, 479241609989095708599374537599903429, 1589546141427272679433846364366380457, 1949451297172088990006815932944725165641955731022375894081] (by decide) (by rw [Nat.fib_eq_fastFib]; decide +kernel) (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_17
  · exact P_653
  · exact P_616069
  · exact P_1746181
  · exact P_827728777
  · exact P_32529675488417
  · exact P_24788343516808013
  · exact P_196392108054438935117
  · exact P_479241609989095708599374537599903429
  · exact P_1589546141427272679433846364366380457
  · exact P_1949451297172088990006815932944725165641955731022375894081

set_option maxHeartbeats 4000000 in
private theorem fib994 : Squarefree (Nat.fib 994) := by
  refine from_factors [13, 29, 6673, 9941, 173907259, 46165371073, 849570487921, 51073328790989, 688846502588399, 1370640253413013645946259484793, 49112877772690986784155213416124904587079758531091, 5996086812383398322557746546772499944741874012058987858857] (by decide) (by rw [Nat.fib_eq_fastFib]; decide +kernel) (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_13
  · exact P_29
  · exact P_6673
  · exact P_9941
  · exact P_173907259
  · exact P_46165371073
  · exact P_849570487921
  · exact P_51073328790989
  · exact P_688846502588399
  · exact P_1370640253413013645946259484793
  · exact P_49112877772690986784155213416124904587079758531091
  · exact P_5996086812383398322557746546772499944741874012058987858857

set_option maxHeartbeats 4000000 in
private theorem fib1042 : Squarefree (Nat.fib 1042) := by
  refine from_factors [9377, 26698303031240509089959, 90166509474958826619701, 4036141602565042506796807411189386353445847393842345956712607766030499464438698873, 285809665827656462061359689537471254854679455632852724704875653927701601046927851107589] (by decide) (by rw [Nat.fib_eq_fastFib]; decide +kernel) (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact P_9377
  · exact P_26698303031240509089959
  · exact P_90166509474958826619701
  · exact P_4036141602565042506796807411189386353445847393842345956712607766030499464438698873
  · exact P_285809665827656462061359689537471254854679455632852724704875653927701601046927851107589

set_option maxHeartbeats 4000000 in
private theorem fib1124 : Squarefree (Nat.fib 1124) := by
  refine from_factors [3, 1123, 7867, 174221, 119468273, 20567460049, 46415343154434259, 812465736288015001, 55678135331080359350346681814561, 1142059735200417842620494388293215303693455057, 131201440883614482281337343582542333331680164595088521457792131014467782167284048785804752561] (by decide) (by rw [Nat.fib_eq_fastFib]; decide +kernel) (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_3
  · exact P_1123
  · exact P_7867
  · exact P_174221
  · exact P_119468273
  · exact P_20567460049
  · exact P_46415343154434259
  · exact P_812465736288015001
  · exact P_55678135331080359350346681814561
  · exact P_1142059735200417842620494388293215303693455057
  · exact P_131201440883614482281337343582542333331680164595088521457792131014467782167284048785804752561

set_option maxHeartbeats 4000000 in
private theorem fib1228 : Squarefree (Nat.fib 1228) := by
  refine from_factors [3, 613, 1229, 9143689, 127761121, 5307027867738937, 216913841513988014390392583520681471857, 11739610117429203651282768407085324070169775523763828726810201, 543114184049568099466426395886054770774163944962181576895192466333569393190902830346308838313557313978577456387951745961] (by decide) (by rw [Nat.fib_eq_fastFib]; decide +kernel) (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_3
  · exact P_613
  · exact P_1229
  · exact P_9143689
  · exact P_127761121
  · exact P_5307027867738937
  · exact P_216913841513988014390392583520681471857
  · exact P_11739610117429203651282768407085324070169775523763828726810201
  · exact P_543114184049568099466426395886054770774163944962181576895192466333569393190902830346308838313557313978577456387951745961

set_option maxHeartbeats 4000000 in
private theorem fib1263 : Squarefree (Nat.fib 1263) := by
  refine from_factors [2, 11789, 70729, 644049169, 985576997, 45688564527041, 47726927083352285401, 12419612272955106811356207991726829826708946646468147276038541, 13947987363248722088645416541522772029244355071628251354604354611648346348698106146125930112640333544617781580049783990652101588039887821698277] (by decide) (by rw [Nat.fib_eq_fastFib]; decide +kernel) (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_11789
  · exact P_70729
  · exact P_644049169
  · exact P_985576997
  · exact P_45688564527041
  · exact P_47726927083352285401
  · exact P_12419612272955106811356207991726829826708946646468147276038541
  · exact P_13947987363248722088645416541522772029244355071628251354604354611648346348698106146125930112640333544617781580049783990652101588039887821698277

set_option maxHeartbeats 4000000 in
private theorem fib1310 : Squarefree (Nat.fib 1310) := by
  refine from_factors [5, 11, 1049, 2621, 149341, 2901110281, 414988698461, 5477332620091, 480405122406661, 1066340417491710595814572169, 197197788140611781209503311338276667637976401152221, 5685409429881978264051189958530450429753391663473961961, 31060079569208377514122294198026973414306830592884457560395953893681595228694521] (by decide) (by rw [Nat.fib_eq_fastFib]; decide +kernel) (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_5
  · exact P_11
  · exact P_1049
  · exact P_2621
  · exact P_149341
  · exact P_2901110281
  · exact P_414988698461
  · exact P_5477332620091
  · exact P_480405122406661
  · exact P_1066340417491710595814572169
  · exact P_197197788140611781209503311338276667637976401152221
  · exact P_5685409429881978264051189958530450429753391663473961961
  · exact P_31060079569208377514122294198026973414306830592884457560395953893681595228694521

set_option maxHeartbeats 4000000 in
private theorem fib1773 : Squarefree (Nat.fib 1773) := by
  refine from_factors [2, 17, 4729, 15761, 25795969, 227150265697, 22221540969737, 6445370525529421, 20238150224323729, 717185107125886549, 4155639346472501897, 6556208367360005292317, 15918569172424565344075680728122279296922081, 289119720205552467941526757798786019090981534080813186088744763255131499647293579586449, 3961025019054431769353307291160130063427592917863966066838687561481724562683338703416449751533600057387789053] (by decide) (by rw [Nat.fib_eq_fastFib]; decide +kernel) (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_2
  · exact P_17
  · exact P_4729
  · exact P_15761
  · exact P_25795969
  · exact P_227150265697
  · exact P_22221540969737
  · exact P_6445370525529421
  · exact P_20238150224323729
  · exact P_717185107125886549
  · exact P_4155639346472501897
  · exact P_6556208367360005292317
  · exact P_15918569172424565344075680728122279296922081
  · exact P_289119720205552467941526757798786019090981534080813186088744763255131499647293579586449
  · exact P_3961025019054431769353307291160130063427592917863966066838687561481724562683338703416449751533600057387789053

set_option maxHeartbeats 4000000 in
private theorem fib2278 : Squarefree (Nat.fib 2278) := by
  refine from_factors [269, 1597, 3571, 4021, 13669, 116849, 1429913, 2589302369, 4765282139, 24994118449, 462755993551123640919414829081, 2349537710382807411130476982283733091755542313749851541, 45651308702597830308001103527569159750327469669665245801062421, 116381466541726832746970579943087552701449937325359843564042924446795836824545724254237332940548799839456315671, 2112157348068066092634744913107558098271376260561597923369152716086700756520084618229799030139836189386836895456341506251655195403691108112679498318624798878662849] (by decide) (by rw [Nat.fib_eq_fastFib]; decide +kernel) (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_269
  · exact P_1597
  · exact P_3571
  · exact P_4021
  · exact P_13669
  · exact P_116849
  · exact P_1429913
  · exact P_2589302369
  · exact P_4765282139
  · exact P_24994118449
  · exact P_462755993551123640919414829081
  · exact P_2349537710382807411130476982283733091755542313749851541
  · exact P_45651308702597830308001103527569159750327469669665245801062421
  · exact P_116381466541726832746970579943087552701449937325359843564042924446795836824545724254237332940548799839456315671
  · exact P_2112157348068066092634744913107558098271376260561597923369152716086700756520084618229799030139836189386836895456341506251655195403691108112679498318624798878662849

set_option maxHeartbeats 4000000 in
private theorem fib2485 : Squarefree (Nat.fib 2485) := by
  refine from_factors [5, 13, 4261, 6673, 141961, 6719441, 75309701, 309273161, 46165371073, 9207609261398081, 49279722643391864192801, 1370640253413013645946259484793, 5996086812383398322557746546772499944741874012058987858857, 136595625451636548656087447636342783983622227881497866765117676891173373431464214593626289587760636154905001765046980716732837210756787542661116616647961537855363522007769265975832858487159783358347896319375463520320273218429600921527376442430410387650990011758533411675226312014707388167622790205931529227745637373564299432337503376538204952561] (by decide) (by rw [Nat.fib_eq_fastFib]; decide +kernel) (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_5
  · exact P_13
  · exact P_4261
  · exact P_6673
  · exact P_141961
  · exact P_6719441
  · exact P_75309701
  · exact P_309273161
  · exact P_46165371073
  · exact P_9207609261398081
  · exact P_49279722643391864192801
  · exact P_1370640253413013645946259484793
  · exact P_5996086812383398322557746546772499944741874012058987858857
  · exact P_136595625451636548656087447636342783983622227881497866765117676891173373431464214593626289587760636154905001765046980716732837210756787542661116616647961537855363522007769265975832858487159783358347896319375463520320273218429600921527376442430410387650990011758533411675226312014707388167622790205931529227745637373564299432337503376538204952561

set_option maxHeartbeats 4000000 in
private theorem fib3934 : Squarefree (Nat.fib 3934) := by
  refine from_factors [13, 29, 174221, 413071, 18847793, 119468273, 20567460049, 46415343154434259, 95159762808337220355550453, 55678135331080359350346681814561, 222086356675411948549378732319145734369, 1142059735200417842620494388293215303693455057, 4354941999738491571720686029786050621638816037529838730562896032180265444829630312331687078101274494875925281711205260352364745375955281289497006224485486411563584501147376316570191809661834607294062966744057085797509621225901318467359823588741754756659705073094983300382582572901, 1882516353097184606764502657045544504015697768775418964428378855537158505170534576617074550687627170813636457552586572289891326773036185154807540240133513872462209697050687164092787964424243909301185953554753585846206108479119446741213829383641417621553118153777516226709387884361423527455099853288994253171789236723714810926723851625309029155031] (by decide) (by rw [Nat.fib_eq_fastFib]; decide +kernel) (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_13
  · exact P_29
  · exact P_174221
  · exact P_413071
  · exact P_18847793
  · exact P_119468273
  · exact P_20567460049
  · exact P_46415343154434259
  · exact P_95159762808337220355550453
  · exact P_55678135331080359350346681814561
  · exact P_222086356675411948549378732319145734369
  · exact P_1142059735200417842620494388293215303693455057
  · exact P_4354941999738491571720686029786050621638816037529838730562896032180265444829630312331687078101274494875925281711205260352364745375955281289497006224485486411563584501147376316570191809661834607294062966744057085797509621225901318467359823588741754756659705073094983300382582572901
  · exact P_1882516353097184606764502657045544504015697768775418964428378855537158505170534576617074550687627170813636457552586572289891326773036185154807540240133513872462209697050687164092787964424243909301185953554753585846206108479119446741213829383641417621553118153777516226709387884361423527455099853288994253171789236723714810926723851625309029155031

set_option maxHeartbeats 4000000 in
private theorem fib5356 : Squarefree (Nat.fib 5356) := by
  refine from_factors [3, 233, 521, 619, 1031, 2677, 81163, 90481, 195493, 519121, 5644193, 512119709, 570144539641, 1675872893449, 17850942772001, 103349035454809, 262253195954621, 5257480026438961, 195323903642151649, 153063336737332635587, 40174947779324590791781, 489113355625943990255341, 10350913123801641458817881, 46235392144586222367191440726672730987, 4437546468077747584057332569975397873458962129, 5748088589991356719501705898183983594049160893, 95889908568024383019769730013855372288620107219, 4040682215961447311394152483515350054364047762166028991229, 1728525186000007230834503618331702204103611322587261621825551046116614831733147199485214518031733, 15736950796027218020624864158407520861801344636420611771094815607507391645602172387750512815953792960685764721796511348450616873489805853019, 3953557069230085774229284410904234270390468222537032342274998040486942491911016485106526005715976503491357928698851633144698920124509351483453042840723287204694848246046763803912430433397095535235989716557980086049522802585882044593103848991585916456054890212091977752776455776879041629260921672162638173808605515703036370098834534048318864414854852727227562584351730620471882928447272881126262705575559656763] (by decide) (by rw [Nat.fib_eq_fastFib]; decide +kernel) (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P_3
  · exact P_233
  · exact P_521
  · exact P_619
  · exact P_1031
  · exact P_2677
  · exact P_81163
  · exact P_90481
  · exact P_195493
  · exact P_519121
  · exact P_5644193
  · exact P_512119709
  · exact P_570144539641
  · exact P_1675872893449
  · exact P_17850942772001
  · exact P_103349035454809
  · exact P_262253195954621
  · exact P_5257480026438961
  · exact P_195323903642151649
  · exact P_153063336737332635587
  · exact P_40174947779324590791781
  · exact P_489113355625943990255341
  · exact P_10350913123801641458817881
  · exact P_46235392144586222367191440726672730987
  · exact P_4437546468077747584057332569975397873458962129
  · exact P_5748088589991356719501705898183983594049160893
  · exact P_95889908568024383019769730013855372288620107219
  · exact P_4040682215961447311394152483515350054364047762166028991229
  · exact P_1728525186000007230834503618331702204103611322587261621825551046116614831733147199485214518031733
  · exact P_15736950796027218020624864158407520861801344636420611771094815607507391645602172387750512815953792960685764721796511348450616873489805853019
  · exact P_3953557069230085774229284410904234270390468222537032342274998040486942491911016485106526005715976503491357928698851633144698920124509351483453042840723287204694848246046763803912430433397095535235989716557980086049522802585882044593103848991585916456054890212091977752776455776879041629260921672162638173808605515703036370098834534048318864414854852727227562584351730620471882928447272881126262705575559656763

end Cert065069

theorem OMA.solution : OMA.R_oeis_a065069_R1_H2_R1.H2 := by
  intro n hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Cert065069.fib353
  · exact Cert065069.fib477
  · exact Cert065069.fib557
  · exact Cert065069.fib679
  · exact Cert065069.fib922
  · exact Cert065069.fib946
  · exact Cert065069.fib981
  · exact Cert065069.fib994
  · exact Cert065069.fib1042
  · exact Cert065069.fib1124
  · exact Cert065069.fib1228
  · exact Cert065069.fib1263
  · exact Cert065069.fib1310
  · exact Cert065069.fib1773
  · exact Cert065069.fib2278
  · exact Cert065069.fib2485
  · exact Cert065069.fib3934
  · exact Cert065069.fib5356
