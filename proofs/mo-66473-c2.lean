import OMAStatements.S_mo_66473_c2

open OMA.S_mo_66473_c2 groupCohomology

namespace CohomologyComputation

/-- 对每个可解的右端，解集平移到同一个核上。 -/
private theorem countSolutions {B Z H : Type} [AddCommGroup B] [AddCommGroup Z]
    [AddCommGroup H] (d : B →+ Z) (q : Z →+ H) (hq : Function.Surjective q)
    (exactness : d.range = q.ker) (n : ℕ) :
    Nat.card {x : Z × B // d x.2 = n • x.1} =
      Nat.card {x : H // n • x = 0} * Nat.card B := by
  let T := {z : Z // n • q z = 0}
  have good (x : Z × B) (hx : d x.2 = n • x.1) : n • q x.1 = 0 := by
    rw [← map_nsmul, ← hx]
    exact (show d x.2 ∈ q.ker by rw [← exactness]; exact ⟨_, rfl⟩)
  have lift (z : T) : ∃ b, d b = n • z.val := by
    change n • z.val ∈ d.range
    rw [exactness, AddMonoidHom.mem_ker, map_nsmul]
    exact z.property
  choose s hs using lift
  let e : {x : Z × B // d x.2 = n • x.1} ≃ T × d.ker :=
    { toFun := fun ⟨x, hx⟩ =>
        let z : T := ⟨x.1, good x hx⟩
        (z, ⟨x.2 - s z, by rw [AddMonoidHom.mem_ker, map_sub, hx, hs]; exact sub_self _⟩)
      invFun := fun ⟨z, b⟩ =>
        ⟨(z.val, b.val + s z), by
          change d (b.val + s z) = n • z.val
          rw [map_add, show d b.val = 0 from b.property, zero_add, hs]⟩
      left_inv := by rintro ⟨⟨z, b⟩, h⟩; exact Subtype.ext (Prod.ext rfl (sub_add_cancel _ _))
      right_inv := by rintro ⟨z, b⟩; exact Prod.ext rfl (Subtype.ext (add_sub_cancel_right _ _)) }
  choose r hr using hq
  let e' : T ≃ {x : H // n • x = 0} × q.ker :=
    { toFun := fun z =>
        (⟨q z.val, z.property⟩, ⟨z.val - r (q z.val), by
          rw [AddMonoidHom.mem_ker, map_sub, hr, sub_self]⟩)
      invFun := fun ⟨x, z⟩ => ⟨z.val + r x.val, by
        rw [map_add, show q z.val = 0 from z.property, zero_add, hr]
        exact x.property⟩
      left_inv := fun _ => Subtype.ext (sub_add_cancel _ _)
      right_inv := by
        rintro ⟨x, z⟩
        have h : q (z.val + r x.val) = x.val := by
          rw [map_add, show q z.val = 0 from z.property, zero_add, hr]
        refine Prod.ext (Subtype.ext h) (Subtype.ext ?_)
        change z.val + r x.val - r (q (z.val + r x.val)) = z.val
        rw [h, add_sub_cancel_right] }
  have cb : Nat.card B = Nat.card q.ker * Nat.card d.ker := by
    rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup d.ker,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivRange d).toEquiv, exactness]
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_congr e', Nat.card_prod, mul_assoc, ← cb]

section Cohomology

variable {G : Type} [Group G] (V : Rep.{0} ℤ G)

private noncomputable def delta : (G → V) →+ cocycles₂ V where
  toFun b := ⟨d₁₂ V b, d₁₂_apply_mem_cocycles₂ b⟩
  map_zero' := Subtype.ext (map_zero (d₁₂ V).hom)
  map_add' b c := Subtype.ext (map_add (d₁₂ V).hom b c)

private theorem exactDelta :
    (delta V).range = (H2π V).hom.toAddMonoidHom.ker := by
  ext z
  change (∃ b, delta V b = z) ↔ H2π V z = 0
  rw [H2π_eq_zero_iff]
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨b, rfl⟩
  · rintro ⟨b, hb⟩
    exact ⟨b, Subtype.ext hb⟩

private theorem onto : Function.Surjective (H2π V).hom.toAddMonoidHom :=
  (ModuleCat.epi_iff_surjective (H2π V)).mp inferInstance

/-- 沿最后一个变量求和。左乘 h 置换求和指标，因此 |G| c 是余边界。 -/
private theorem killedByGroup [Fintype G] (x : H2 V) : Fintype.card G • x = 0 := by
  obtain ⟨z, rfl⟩ := onto V x
  change Fintype.card G • (H2π V).hom z = 0
  rw [← map_nsmul]
  apply (H2π_eq_zero_iff _).mpr
  refine ⟨fun g => ∑ j : G, z (g, j), ?_⟩
  funext ⟨g, h⟩
  change V.ρ g (∑ j, z (h, j)) - (∑ j, z (g * h, j)) + (∑ j, z (g, j)) =
    Fintype.card G • z (g, h)
  have he := (mem_cocycles₂_iff (A := V) z.val).mp z.property
  have hs := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
    (fun j _ => he g h j)
  change (∑ j, (z (g * h, j) + z (g, h))) = ∑ j, (V.ρ g (z (h, j)) + z (g, h * j)) at hs
  have perm : ∑ j, z (g, h * j) = ∑ j, z (g, j) :=
    Fintype.sum_equiv (Equiv.mulLeft h) _ _ (fun _ => rfl)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, perm, Finset.sum_const,
    Finset.card_univ] at hs
  rw [map_sum (V.ρ g), ← add_sub_right_comm, ← hs, add_sub_cancel_left]

private theorem killedByCoefficients [Fintype V] (x : H2 V) : Fintype.card V • x = 0 := by
  obtain ⟨z, rfl⟩ := onto V x
  rw [← map_nsmul]
  have hz : Fintype.card V • z = 0 := by
    apply Subtype.ext
    funext gh
    exact card_nsmul_eq_zero
  rw [hz, map_zero]

end Cohomology

private theorem rawCount {G : Type} [Group G] (V : Rep.{0} ℤ G) (n : ℕ) :
    Nat.card {x : (G × G → V) × (G → V) //
      (∀ g h j : G, x.1 (g * h, j) + x.1 (g, h) =
        V.ρ g (x.1 (h, j)) + x.1 (g, h * j)) ∧
      (∀ g h : G, V.ρ g (x.2 h) - x.2 (g * h) + x.2 g = n • x.1 (g, h))} =
    Nat.card {x : H2 V // n • x = 0} * Nat.card (G → V) := by
  rw [← countSolutions (delta V) _ (onto V) (exactDelta V) n]
  apply Nat.card_congr
  refine
    { toFun := fun ⟨⟨c, b⟩, hc, hb⟩ =>
        ⟨(⟨c, (mem_cocycles₂_iff (A := V) c).mpr hc⟩, b),
          Subtype.ext (funext fun t => hb t.1 t.2)⟩
      invFun := fun ⟨⟨c, b⟩, h⟩ =>
        ⟨(c.val, b), (mem_cocycles₂_iff (A := V) c.val).mp c.property,
          fun g j => congrArg (fun z : cocycles₂ V => z (g, j)) h⟩
      left_inv := by rintro ⟨⟨c, b⟩, hc, hb⟩; rfl
      right_inv := fun _ => rfl }

private theorem countCorrect (G A : Type) [CommGroup G] [AddCommGroup A]
    [DistribMulAction G A] [Fintype G] [Fintype A] [DecidableEq G] [DecidableEq A]
    (n : ℕ) : torsionCount G A n =
      Nat.card {x : H2 (Rep.ofDistribMulAction ℤ G A) // n • x = 0} := by
  unfold torsionCount
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card (α := G → A)]
  have h := rawCount (Rep.ofDistribMulAction ℤ G A) n
  exact (congrArg (· / Nat.card (G → A)) h).trans
    (Nat.mul_div_cancel _ (Nat.card_pos (α := G → A)))

section ElementaryDivisors

private theorem cyclicCount {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (r k : ℕ) :
    Nat.card {x : ZMod (q ^ r) // p ^ k • x = 0} =
      p ^ (if q = p then min r k else 0) := by
  let : NeZero (q ^ r) := ⟨pow_ne_zero _ hq.ne_zero⟩
  change Nat.card (nsmulAddMonoidHom (α := ZMod (q ^ r)) (p ^ k)).ker = _
  rw [IsAddCyclic.card_nsmulAddMonoidHom_ker, Nat.card_eq_fintype_card, ZMod.card]
  by_cases h : q = p
  · subst q
    rw [if_pos rfl]
    rcases le_total r k with hl | hl
    · rw [min_eq_left hl, Nat.gcd_eq_left (pow_dvd_pow _ hl)]
    · rw [min_eq_right hl, Nat.gcd_eq_right (pow_dvd_pow _ hl)]
  · rw [if_neg h, pow_zero]
    exact (Nat.coprime_pow_primes r k hq hp h).gcd_eq_one

private theorem logCount {H ι : Type} [AddCommGroup H] [Fintype ι]
    (q r : ι → ℕ) (hq : ∀ i, (q i).Prime) (e : H ≃+ ((i : ι) → ZMod (q i ^ r i)))
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    Nat.log p (Nat.card {x : H // p ^ k • x = 0}) =
      ∑ i, if q i = p then min (r i) k else 0 := by
  let a := Equiv.subtypeEquiv e.toEquiv
    (p := fun x => p ^ k • x = 0) (q := fun x => p ^ k • x = 0)
    (fun x => by change _ ↔ p ^ k • e x = 0; rw [← map_nsmul, map_eq_zero_iff _ e.injective])
  let b : {x : (i : ι) → ZMod (q i ^ r i) // p ^ k • x = 0} ≃
      ((i : ι) → {x : ZMod (q i ^ r i) // p ^ k • x = 0}) :=
    { toFun := fun x i => ⟨x.val i, congrFun x.property i⟩
      invFun := fun x => ⟨fun i => (x i).val, funext fun i => (x i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr (a.trans b), Nat.card_pi]
  simp_rw [fun i => cyclicCount (hq i) hp (r i) k]
  rw [Finset.prod_pow_eq_pow_sum, Nat.log_pow hp.one_lt]


/-- 有限交换群结构定理，去掉阶为一的因子。 -/
private theorem primary (H : Type) [AddCommGroup H] [Finite H] :
    ∃ (ι : Type) (_ : Fintype ι) (q r : ι → ℕ), (∀ i, (q i).Prime) ∧
      (∀ i, 0 < r i) ∧ Nonempty (H ≃+ ((i : ι) → ZMod (q i ^ r i))) := by
  classical
  obtain ⟨ι, hι, q, hq, r, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite H
  let I := {i : ι // 0 < r i}
  let P := fun i => ZMod (q i ^ r i)
  let f : ((i : ι) → P i) →+ ((i : I) → P i.val) :=
    { toFun := fun x i => x i.val
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      funext i
      by_cases hi : 0 < r i
      · exact congrFun h ⟨i, hi⟩
      · have hr : r i = 0 := by omega
        have : Subsingleton (P i) := by unfold P; rw [hr, pow_zero]; infer_instance
        exact Subsingleton.elim _ _
    · intro y
      refine ⟨fun i => if hi : 0 < r i then y ⟨i, hi⟩ else 0, ?_⟩
      funext i
      exact dif_pos i.property
  exact ⟨I, inferInstance, fun i => q i.val, fun i => r i.val, fun i => hq i.val,
    fun i => i.property, ⟨(e.trans (DirectSum.addEquivProd _)).trans (AddEquiv.ofBijective f hf)⟩⟩

private theorem orderDivides {H ι : Type} [AddCommGroup H] {q r : ι → ℕ}
    (e : H ≃+ ((i : ι) → ZMod (q i ^ r i))) {n : ℕ} (h : ∀ x : H, n • x = 0)
    (i : ι) : q i ^ r i ∣ n := by
  have hx := congrArg e (h (e.symm (fun _ => 1)))
  rw [map_nsmul, e.apply_symm_apply, map_zero] at hx
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  simpa only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul, mul_one] using congrFun hx i

private theorem inBlocks {N p k : ℕ} (hn : N ≠ 0) (hp : p.Prime) (hk : 0 < k)
    (hd : p ^ k ∣ N) : (p, k) ∈ blocks N := by
  have h : p ∣ N := dvd_trans (dvd_pow_self p hk.ne') hd
  exact Finset.mem_biUnion.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp, h, hn⟩,
    Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr
      ⟨hk, (hp.pow_dvd_iff_le_factorization hn).mp hd⟩, rfl⟩⟩

private theorem blockSpec {N : ℕ} (b : ↥(blocks N)) :
    b.val.1.Prime ∧ 0 < b.val.2 := by
  obtain ⟨p, hp, h⟩ := Finset.mem_biUnion.mp b.property
  obtain ⟨k, hk, he⟩ := Finset.mem_image.mp h
  rw [← he]
  exact ⟨(Nat.mem_primeFactors.mp hp).1, (Finset.mem_Icc.mp hk).1⟩

/-- min(r,k) 的负二阶差分恰在 k = r 时为一。 -/
private theorem secondDifference {N : ℕ} {ι : Type} [Fintype ι]
    (f : ι → ↥(blocks N)) (b : ↥(blocks N)) :
    let L := fun k => ∑ i, if (f i).val.1 = b.val.1 then min (f i).val.2 k else 0
    2 * L b.val.2 - (L (b.val.2 - 1) + L (b.val.2 + 1)) =
      Fintype.card {i // f i = b} := by
  intro L
  have hb := (blockSpec b).2
  have h : 2 * L b.val.2 = L (b.val.2 - 1) + L (b.val.2 + 1) +
      Fintype.card {i // f i = b} := by
    unfold L
    rw [Fintype.card_subtype, Finset.card_filter, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hi : f i = b ↔ (f i).val.1 = b.val.1 ∧ (f i).val.2 = b.val.2 :=
      Subtype.ext_iff.trans Prod.ext_iff
    simp only [hi]
    split_ifs <;> omega
  rw [h, Nat.add_sub_cancel_left]

private theorem regroup {N : ℕ} {ι : Type} [Fintype ι]
    (f : ι → ↥(blocks N)) (m : ↥(blocks N) → ℕ)
    (hm : ∀ b, Fintype.card {i // f i = b} = m b) :
    Nonempty (((i : ι) → ZMod ((f i).val.1 ^ (f i).val.2)) ≃+
      ((b : ↥(blocks N)) → Fin (m b) → ZMod (b.val.1 ^ b.val.2))) := by
  let P := fun b : ↥(blocks N) => ZMod (b.val.1 ^ b.val.2)
  let flatten : ((i : ι) → P (f i)) ≃+
      ((b : ↥(blocks N)) → (i : {i // f i = b}) → P (f i.val)) :=
    { toEquiv := Equiv.piCongrFiberwise (f := f) (γ₁ := fun i => P (f i))
        (fun _ => Equiv.refl _)
      map_add' := fun _ _ => rfl }
  have reindex (b : ↥(blocks N)) (i : {i // f i = b}) : P (f i.val) ≃+ P b := by
    rw [i.property]
  exact ⟨flatten.trans (AddEquiv.piCongrRight fun b =>
    (AddEquiv.piCongrRight (reindex b)).trans
      (AddEquiv.arrowCongr (Fintype.equivFinOfCardEq (hm b)) (AddEquiv.refl (P b))))⟩

end ElementaryDivisors

end CohomologyComputation

open CohomologyComputation

theorem OMA.solution : type_of% @OMA.S_mo_66473_c2.main := by
  intro G A _ _ _ _ _ _ _ _hact
  let V := Rep.ofDistribMulAction ℤ G A
  let : Fintype V := ‹Fintype A›
  have : Finite (cocycles₂ V) := by
    exact Finite.of_injective (fun z : cocycles₂ V => z.val) Subtype.val_injective
  have : Finite (H2 V) := Finite.of_surjective _ (onto V)
  obtain ⟨ι, hι, q, r, hq, hr, ⟨e⟩⟩ := primary (H2 V)
  let N := Nat.gcd (Fintype.card G) (Fintype.card A)
  have hn : N ≠ 0 := (Nat.gcd_pos_of_pos_left _ (Fintype.card_pos (α := G))).ne'
  have divides (i : ι) : q i ^ r i ∣ N :=
    Nat.dvd_gcd (orderDivides e (killedByGroup V) i)
      (orderDivides e (killedByCoefficients V) i)
  let f : ι → ↥(blocks N) := fun i =>
    ⟨(q i, r i), inBlocks hn (hq i) (hr i) (divides i)⟩
  let m := fun b : ↥(blocks N) => multiplicity G A b.val.1 b.val.2
  have hm (b : ↥(blocks N)) : Fintype.card {i // f i = b} = m b := by
    have h (k : ℕ) : Nat.log b.val.1 (torsionCount G A (b.val.1 ^ k)) =
        ∑ i, if q i = b.val.1 then min (r i) k else 0 := by
      rw [countCorrect]
      exact logCount q r hq e (blockSpec b).1 k
    simp only [m, OMA.S_mo_66473_c2.multiplicity, h]
    exact (secondDifference f b).symm
  obtain ⟨iso⟩ := regroup f m hm
  exact ⟨e.trans iso⟩
