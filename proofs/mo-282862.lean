import OMAStatements.S_mo_282862
import Mathlib

-- Problem: mo-282862
-- Upstream: https://mathoverflow.net/questions/282862
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

-- Idea: Z[1/p] embeds into the p-adic numbers, and p-order at least m means norm at most p^(-m).
-- All statements about p-orders then follow from the norm being multiplicative and ultrametric.
open OMA.S_mo_282862 Padic

variable {p : ℕ} [Fact p.Prime] {I : Type} {T : (I → ZLocP p) → I → ZLocP p} {F G : I → ZLocP p} {a b m : ℤ} {x y : ZLocP p}

lemma A : (p : ℚ_[p]) ≠ 0 := NeZero.ne _

noncomputable def v : ZLocP p → ℚ_[p] :=
  Quot.lift (fun x => x.1 / p ^ x.2) fun _ _ e => by
    have := A (p := p)
    field_simp
    exact_mod_cast e.trans (mul_comm _ _)

lemma J : v x = v y ↔ x = y := by
  rcases x with ⟨x⟩
  rcases y with ⟨y⟩
  refine ⟨fun e => Quot.sound ?_, congrArg v⟩
  have := A (p := p)
  simp [v] at e
  field_simp at e
  exact .trans (by exact_mod_cast e) (mul_comm _ _)

@[simp] lemma C (k : ℕ) : v (mkZLoc p a k) = a / p ^ k := rfl

@[simp] lemma P : v (zlocAdd p x y) = v x + v y := by
  rcases x with ⟨x⟩
  rcases y with ⟨y⟩
  have := A (p := p)
  simp [zlocAdd, v, mkZLoc, field]
  ring

@[simp] lemma M : v (zlocSub p x y) = v x - v y := by
  rcases y with ⟨y⟩
  exact P.trans (by simp [zlocNeg, v, mkZLoc]; ring)

@[simp] lemma S : v (zlocMul p (intToZLoc p a) x) = a * v x := by
  rcases x with ⟨x⟩
  simp [zlocMul, v, mkZLoc, intToZLoc, mul_div_assoc]

lemma O : HasPOrderGe p m x ↔ ‖v x‖ ≤ p ^ (-m) := by
  have : HasPOrderGe p m x ↔ ∃ c : ℤ, v x = c * p ^ m := by
    rcases m <;> simp [HasPOrderGe, ← J, div_eq_mul_inv, zpow_negSucc]
  have q := A (p := p)
  rw [this]
  constructor
  · rintro ⟨c, h⟩
    simpa [h] using mul_le_of_le_one_left (by positivity) (norm_int_le_one c)
  · rcases x with ⟨a, k⟩
    change ‖(a / p ^ k : ℚ_[p])‖ ≤ _ → ∃ c : ℤ, (a / p ^ k : ℚ_[p]) = _
    have := (Fact.out : p.Prime).pos
    obtain ⟨n, e | e⟩ := (m + k).eq_nat_or_neg
    · obtain rfl : m = n - k := by omega
      intro h
      obtain ⟨c, rfl⟩ := (norm_int_le_pow_iff_dvd a n).1 (by
        rw [neg_sub, zpow_sub₀ (by positivity)] at h
        simpa [field] using h)
      exact ⟨c, by simp [zpow_sub₀ q]; grind⟩
    · obtain rfl : m = -n - k := by omega
      exact fun _ => ⟨a * p ^ n, by simp [zpow_sub₀ q, field]⟩

lemma D (t : IsPIntegralOp p T) (f : T F = smulSeries p a F) (g : T G = smulSeries p b G)
    (s : SeriesPOrderGe p 0 (addSeries p F G)) : deltaOp p T b (addSeries p F G) = smulSeries p (a - b) F ∧
    SeriesPOrderGe p 0 (smulSeries p (a - b) F) := by
  have e : deltaOp p T b (addSeries p F G) = smulSeries p (a - b) F := by
    ext
    simp [deltaOp, t.1, f, g, ← J, subSeries, smulSeries, addSeries]
    ring
  refine ⟨e, e ▸ fun n => O.2 ?_⟩
  simpa [deltaOp, subSeries, smulSeries] using (PadicInt.subring p).sub_mem (O.1 (t.2.2 _ s n)) ((PadicInt.subring p).mul_mem (norm_int_le_one b) (O.1 (s n)))

def Q (p) (b w : ℤ) (H : SiegelIdx → ZLocP p) (n : SiegelIdx) :=
  zlocAdd p (zlocMul p (intToZLoc p b) (H n)) (zlocMul p (intToZLoc p (w * n.1))
    (zlocAdd p (zlocMul p (intToZLoc p p) (H (1, 0, 0))) (H 0)))

theorem OMA.solution : type_of% @OMA.S_mo_282862.main := by
  refine ⟨fun p hp => ?_, ⟨by decide, Int.prime_three.2.2⟩, Unit, 3, 0, by simp, (), by decide⟩
  have q := hp.1
  have : Fact p.Prime := ⟨Nat.prime_iff_prime_int.2 ⟨by omega, by simp [Int.isUnit_iff]; omega, hp.2⟩⟩
  have r : 0 < (p : ℝ) := by positivity
  have u := A (p := p)
  refine (and_iff_left_of_imp fun E => ⟨?_, ?_⟩).2 ?_
  · intro I T F G a b w t f g e s
    obtain ⟨c, d⟩ := D t f g s
    rw [e] at c d
    refine ⟨c, c ▸ d, fun h => ?_⟩
    have := (norm_int_le_one w).antisymm (not_lt.1 (mt norm_intCast_lt_one_iff.1 h))
    rw [c]
    simp [SeriesPOrderGe, O, smulSeries, this, inv_mul_le_iff₀ r, r.ne'] at *
    exact d
  · intro I T F G a b k _ t f g s ⟨_, h⟩
    obtain ⟨n, h⟩ := not_forall.1 h
    have i := O.1 ((D t f g s).2 n)
    rw [O, neg_add, neg_neg, norm_le_pow_iff_norm_lt_pow_add_one] at h
    rw [← norm_int_le_pow_iff_dvd, zpow_neg, ← one_div, le_div_iff₀ (by positivity)]
    simp [smulSeries] at *
    exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans i
  · intro _ A B h _
    choose w h using h
    let F (n : SiegelIdx) := mkZLoc p n.1 1
    let G (n : SiegelIdx) := mkZLoc p (p - (p + 1) * n.1) 1
    have t i : IsPIntegralOp p (Q p (B i) (w i)) := by
      refine ⟨fun F G => ?_, fun c F => ?_, fun F h n => O.2 ?_⟩
      · ext
        simp [← J, Q, addSeries]
        ring
      · ext
        simp [← J, Q, smulSeries]
        ring
      · have k n := O.1 (h n)
        have l (a : ℤ) : (a : ℚ_[p]) ∈ PadicInt.subring p := norm_int_le_one a
        simp only [Q, P, S]
        exact add_mem (mul_mem (l _) (k _)) (mul_mem (l _) (add_mem (mul_mem (l _) (k _)) (k _)))
    have f i : Q p (B i) (w i) F = smulSeries p (A i) F := by
      ext
      simp [← J, Q, smulSeries, F, sub_eq_iff_eq_add.1 (h i)]
      grind
    have g i : Q p (B i) (w i) G = smulSeries p (B i) G := by
      ext
      simp [← J, Q, smulSeries, G]
      grind
    have s : SeriesPOrderGe p 0 (addSeries p F G) := fun n => ⟨1 - n.1, J.1 (by
      simp [F, G, addSeries]
      grind)⟩
    have z : ¬ SeriesPOrderGe p 0 F := fun h => by
      have := O.1 (h (1, 0, 0))
      simp [F] at this
      norm_cast at this
      omega
    refine ⟨_, F, G, t, fun i j H => ?_, fun i => ⟨f i, g i⟩, s, ⟨fun n => ⟨_, rfl⟩, z⟩, fun i k => ?_⟩
    · ext
      simp [← J, Q]
      ring
    · obtain ⟨c, d, e⟩ := E _ _ _ _ _ _ (w i) (t i) (f i) (g i) (by linarith [h i]) s
      exact ⟨d, fun l => z ((e fun j => k (by rw [h, sq]; exact mul_dvd_mul_left _ j)).2.1 l)⟩
