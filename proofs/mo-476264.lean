import OMAStatements.S_mo_476264

/-!
# A matrix calculation of quasiprojective cohomology

Credit: @Cameron-Lyons (Codex)

Clear denominators in the alternating Čech complex. A fraction is a numerator times a power of
the inverse v of the denominator u, and all comparisons follow from u^e * v^e = 1 by
linear_combination. Equality of fractions with different exponents is eventual equality of
cross-multiplied numerators, and a finite supremum serves all charts at once.
-/

open OMA.S_mo_476264 MvPolynomial

variable {k σ R : Type} [Field k] [CommRing R] [Algebra k R] {m q D e : ℕ}
    {π : MvPolynomial σ k →ₐ[k] R} {f : Fin m → R}

lemma ms {p : Face m q → R} : p ∈ stage π m D q e ↔ (q = 0 → p = 0) ∧ ∀ I, p I ∈ piece π (D*q*e) := by
  cases q <;> simp [stage]
  rintro rfl
  simp

lemma pm {x y : R} {a b} (r : ℕ) : x ∈ piece π a → y ∈ piece π b → x^r * y ∈ piece π (a*r+b) := by
  rintro ⟨u, h, rfl⟩ ⟨v, g, rfl⟩
  exact ⟨u^r*v, (h.pow r).mul g, by simp⟩

lemma am (h : ∀ i, f i ∈ piece π D) {p : Face m q → R} (g : p ∈ stage π m D q e) (r) :
    advance f r p ∈ stage π m D q (e+r) := by
  rw [ms] at *
  choose u a b using h
  refine ⟨fun h => by ext; simp [g.1 h, advance], fun I => ?_⟩
  rw [mul_add, add_comm]
  exact pm r ⟨∏ j, u (I j), by simpa [mul_comm] using IsHomogeneous.prod .univ (fun j => u (I j)) (fun _ => D) fun j _ => a (I j), by simp_all [den]⟩ (g.2 I)

lemma dd (I : Face m (q+1)) (j) : den f I = f (I j) * den f (deleteAt I j) :=
  Fin.prod_univ_succAbove (fun i => f (I i)) j

lemma ma (e r) (p : Face m q → R) : matrixD f (e+r) (advance f r p) = advance f r (matrixD f e p) := by
  ext I
  simp only [matrixD, advance, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dd I j]
  ring

lemma s2 (p : Face m q → R) : matrixD f e (matrixD f e p) = 0 := by
  ext I
  simp only [matrixD, Finset.mul_sum, ← Fintype.sum_prod_type']
  refine Finset.sum_involution (fun x _ => (x.1.succAbove x.2, x.2.predAbove x.1)) (fun ⟨i, j⟩ _ => ?_)
    (fun _ _ _ h => Fin.succAbove_ne _ _ (congrArg Prod.fst h)) (by simp) (by simp [Fin.succAbove_succAbove_predAbove, Fin.predAbove_predAbove_succAbove])
  have h := Fin.neg_one_pow_succAbove_add_predAbove (R := R) i j
  have g : deleteAt (deleteAt I (i.succAbove j)) (j.predAbove i) = deleteAt (deleteAt I i) j := by
    ext t : 1
    exact congrArg I (Fin.succAbove_succAbove_succAbove_predAbove i j t)
  have d i j : deleteAt I i j = I (i.succAbove j) := rfl
  simp only [g, d, Fin.succAbove_succAbove_predAbove, pow_add] at h ⊢
  linear_combination (f (I i))^e * f (I (i.succAbove j))^e * p (deleteAt (deleteAt I i) j) * h

noncomputable abbrev v (x : R) := IsLocalization.Away.invSelf (S := Localization.Away x) x
lemma uv (x : R) (e : ℕ) : (algebraMap R (Localization.Away x) x)^e * v x ^ e = 1 := by
  rw [← mul_pow, IsLocalization.Away.mul_invSelf, one_pow]

lemma ra (e r) (p : Face m q → R) : realize f (e+r) (advance f r p) = realize f e p := by
  ext I
  simp only [realize, frac, advance, map_mul, map_pow]
  linear_combination algebraMap R _ (p I) * v (den f I) ^ e * uv (den f I) r

lemma cr (e) (p : Face m q → R) : cechD f (realize f e p) = realize f e (matrixD f e p) := by
  ext I
  simp only [cechD, realize, frac, matrixD, map_sum, map_mul, map_pow, map_neg, map_one, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have a x : restrict f I j (algebraMap R _ x) = algebraMap R _ x := IsLocalization.Away.lift_eq _ _ _
  have b := congrArg (restrict f I j) (uv (den f (deleteAt I j)) 1)
  have c := congrArg (algebraMap R (Localization.Away (den f I)) · * v (den f I)) (dd (f := f) I j)
  have d := uv (den f I) 1
  simp only [map_mul, map_one, pow_one, a] at b c d
  rw [a, show restrict f I j (v _) = algebraMap R _ (f (I j)) * v (den f I) by
    linear_combination algebraMap R _ (f (I j)) * v (den f I) * b + restrict f I j (v _) * (c - d)]
  ring

lemma sr {p : Face m q → R} (h : p ∈ stage π m D q e) : regular π D f (realize f e p) := by
  rw [ms] at h
  exact ⟨fun g => by ext; simp [h.1 g, realize, frac], fun I => ⟨e, p I, h.2 I, rfl⟩⟩

lemma ev {P : Face m q → ℕ → Prop} (h : ∀ I, ∃ d, ∀ r, P I (d+r)) : ∃ e, ∀ I, P I e := by
  choose d h using h
  exact ⟨Finset.univ.sup d, fun I => Nat.add_sub_of_le (Finset.le_sup (f := d) (Finset.mem_univ I)) ▸ h I _⟩

lemma cs (h : ∀ i, f i ∈ piece π D) {z : Charts f q} (g : regular π D f z) :
    ∃ e p, p ∈ stage π m D q e ∧ realize f e p = z := by
  obtain _ | q := q
  · exact ⟨0, 0, zero_mem _, by rw [g.1 rfl]; ext; simp [realize, frac]⟩
  have ⟨e, h⟩ := ev (P := fun I e => ∃ p ∈ piece π (D*(q+1)*e), frac (den f I) e p = z I) fun I =>
    let ⟨d, p, a, b⟩ := g.2 I
    ⟨d, fun r => ⟨_, (ms.1 (am h (ms.2 ⟨by simp, fun _ => a⟩) r)).2 I, (congrFun (ra d r _) I).trans b⟩⟩
  choose p a b using h
  exact ⟨e, p, ms.2 ⟨by simp, a⟩, funext b⟩

lemma ce {d} {p a : Face m q → R} (h : realize f d p = realize f e a) :
    ∃ s, advance f (e+s) p = advance f (d+s) a := by
  have ⟨s, h⟩ := ev (P := fun I s => den f I ^ (e+s) * p I = den f I ^ (d+s) * a I) fun I => by
    have h := congrFun h I
    simp only [realize, frac] at h
    have ⟨s, h⟩ := IsLocalization.Away.exists_of_eq (S := Localization.Away (den f I)) (den f I) (a := den f I ^ e * p I) (b := den f I ^ d * a I) (by
      simp only [map_mul, map_pow]
      linear_combination algebraMap R _ (den f I) ^ (d+e) * h - algebraMap R _ (den f I) ^ e * algebraMap R _ (p I) * uv (den f I) d + algebraMap R _ (den f I) ^ d * algebraMap R _ (a I) * uv (den f I) e)
    exact ⟨s, fun r => by linear_combination den f I ^ r * h⟩
  exact ⟨s, funext h⟩

theorem OMA.solution : type_of% @OMA.S_mo_476264.main := by
  intro k σ R _ _ _ _ π m D f h q
  refine ⟨fun e r => ⟨?_, ⟨fun _ _ => ?_, fun _ _ => ?_⟩, ⟨fun _ _ => ?_, fun _ _ => ?_⟩, fun p g => ⟨ms.2 ⟨by simp, fun I => ?_⟩, am h g r, s2 p, ma e r p, sr g, cr e p, ra e r p⟩⟩, fun z a b => ?_, fun e p _ => ⟨fun ⟨y, a, b⟩ => ?_, fun ⟨r, a, b, c⟩ => ⟨_, sr b, by rw [cr, c, ra]⟩⟩⟩
  · unfold stage
    split
    exacts [Submodule.fg_bot, Submodule.fg_pi fun _ => (homogeneousSubmodule_fg σ k _).map _]
  · ext; simp [matrixD, mul_add, Finset.sum_add_distrib]
  · ext; simp [matrixD, Finset.smul_sum]
  · ext; simp [advance, mul_add]
  · ext; simp [advance]
  · rw [show D*(q+1)*e = D*e+D*q*e by ring]
    exact Submodule.sum_mem _ fun j _ => by
      simpa [Algebra.smul_def, mul_assoc] using Submodule.smul_mem _ ((-1 : k)^j.1) (pm e (h (I j)) ((ms.1 g).2 (deleteAt I j)))
  · obtain ⟨e, p, c, rfl⟩ := cs h a
    have ⟨s, d⟩ := ce (e := 0) (a := 0) ((cr e p).symm.trans (b.trans (by ext; simp [realize, frac])))
    exact ⟨_, _, am h c (0+s), by rw [ma, d]; ext; simp [advance], ra ..⟩
  · obtain ⟨d, c, g, rfl⟩ := cs h a
    have ⟨s, i⟩ := ce ((cr d c).symm.trans b)
    refine ⟨d+s, advance f (e+s) c, ?_⟩
    rw [add_left_comm, ma, i]
    exact ⟨am h g _, rfl⟩
