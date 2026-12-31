import OMAStatements.S_mo_249475_c2

/-! # Proof of `mo-249475-c2`

Self-contained proof of:
1. Exact Koszul triple-tensor product and supercommutator formulas on `(A ⊗ A) ⊗ A`,
   plus graded skew-symmetry and graded Jacobi identity.
2. Exact reductions of `[r_{12}, r_{13}]`, `[r_{12}, r_{23}]`, `[r_{13}, r_{23}]`
   for any associative superalgebra and any parity-preserving Lie-superalgebra realization.
3. Exact reduction to ordinary ungraded CYBE and flip when `S.odd = ⊥`.
4. Explicit separation witnesses `r1, r2, r3, r4` in `gl(1|1) ⊗_ℤ gl(1|1)` verified
   via a linear equivalence with `Fin 4 → Fin 4 → Fin 4 → ℤ`.
-/

open scoped TensorProduct Matrix
open OMA.S_mo_249475_c2

section Helpers

private theorem ksign_comm (p q : Bool) : ksign p q = ksign q p := by
  cases p <;> cases q <;> rfl

private theorem ksign_false_left (q : Bool) : ksign false q = 1 := by cases q <;> rfl
private theorem ksign_false_right (p : Bool) : ksign p false = 1 := by cases p <;> rfl
private theorem ksign_true_true : ksign true true = -1 := rfl

private theorem ksign_mul_self (p q : Bool) : ksign p q * ksign p q = 1 := by
  cases p <;> cases q <;> decide

private theorem ksign_xor_left (p q r : Bool) : ksign (xor p q) r = ksign p r * ksign q r := by
  cases p <;> cases q <;> cases r <;> decide

private theorem ksign_xor_right (p q r : Bool) : ksign p (xor q r) = ksign p q * ksign p r := by
  cases p <;> cases q <;> cases r <;> decide

private theorem zsmul_eq_neg_or_self {K M : Type} [CommRing K] [AddCommGroup M] [Module K M]
    (p q : Bool) (m : M) :
    ksign p q • m = if p && q then -m else m := by
  cases p <;> cases q <;> simp [ksign]

private theorem lift3_tmul {K A M : Type} [CommRing K] [AddCommGroup A] [Module K A]
    [AddCommGroup M] [Module K M]
    (f : A → A → A → M) (ha1 hs1 ha2 hs2 ha3 hs3) (a b c : A) :
    lift3 (K := K) f ha1 hs1 ha2 hs2 ha3 hs3 (tmul3 a b c) = f a b c := rfl

private theorem lift2_tmul {K A M : Type} [CommRing K] [AddCommGroup A] [Module K A]
    [AddCommGroup M] [Module K M]
    (f : A → A → M) (ha1 hs1 ha2 hs2) (a b : A) :
    lift2 (K := K) f ha1 hs1 ha2 hs2 (a ⊗ₜ[K] b) = f a b := rfl

private theorem tmul3_induction {K A : Type} [CommRing K] [AddCommGroup A] [Module K A]
    {P : ((A ⊗[K] A) ⊗[K] A) → Prop}
    (h0 : P 0)
    (ht : ∀ a b c : A, P (tmul3 a b c))
    (ha : ∀ X Y, P X → P Y → P (X + Y)) :
    ∀ X, P X := by
  intro X
  induction X using TensorProduct.induction_on with
  | zero => exact h0
  | tmul ab c =>
    induction ab using TensorProduct.induction_on with
    | zero => simpa only [TensorProduct.zero_tmul] using h0
    | tmul a b => exact ht a b c
    | add x y hx hy => simpa only [TensorProduct.add_tmul] using ha _ _ hx hy
  | add x y hx hy => exact ha x y hx hy

private theorem proj_mem {K A : Type} [CommRing K] [Ring A] [Algebra K A]
    (S : SuperAlg K A) (p : Bool) (x : A) : S.proj p x ∈ S.part p := by
  cases p
  · change (Submodule.projectionOnto S.even S.odd S.isCompl x : A) ∈ S.even
    exact Submodule.coe_mem _
  · change (Submodule.projectionOnto S.odd S.even S.isCompl.symm x : A) ∈ S.odd
    exact Submodule.coe_mem _

private theorem proj_self {K A : Type} [CommRing K] [Ring A] [Algebra K A]
    (S : SuperAlg K A) {p : Bool} {x : A} (hx : x ∈ S.part p) : S.proj p x = x := by
  cases p
  · change (Submodule.projectionOnto S.even S.odd S.isCompl x : A) = x
    exact congr_arg Subtype.val (Submodule.projectionOnto_apply_left S.isCompl ⟨x, hx⟩)
  · change (Submodule.projectionOnto S.odd S.even S.isCompl.symm x : A) = x
    exact congr_arg Subtype.val (Submodule.projectionOnto_apply_left S.isCompl.symm ⟨x, hx⟩)

private theorem proj_ne {K A : Type} [CommRing K] [Ring A] [Algebra K A]
    (S : SuperAlg K A) {p q : Bool} (hpq : p ≠ q) {x : A} (hx : x ∈ S.part q) :
    S.proj p x = 0 := by
  cases p <;> cases q
  · exact absurd rfl hpq
  · change (Submodule.projectionOnto S.even S.odd S.isCompl x : A) = 0
    exact congr_arg Subtype.val (Submodule.projectionOnto_apply_right S.isCompl ⟨x, hx⟩)
  · change (Submodule.projectionOnto S.odd S.even S.isCompl.symm x : A) = 0
    exact congr_arg Subtype.val (Submodule.projectionOnto_apply_right S.isCompl.symm ⟨x, hx⟩)
  · exact absurd rfl hpq

private theorem proj_add {K A : Type} [CommRing K] [Ring A] [Algebra K A]
    (S : SuperAlg K A) (x : A) : S.proj false x + S.proj true x = x := by
  change (Submodule.projectionOnto S.even S.odd S.isCompl x : A) +
      (Submodule.projectionOnto S.odd S.even S.isCompl.symm x : A) = x
  have hmem := Submodule.mem_sup.mp (show x ∈ S.even ⊔ S.odd by
    rw [S.isCompl.sup_eq_top]; trivial)
  obtain ⟨u, hu, v, hv, rfl⟩ := hmem
  simp only [map_add, Submodule.coe_add]
  have h1 : (Submodule.projectionOnto S.even S.odd S.isCompl u : A) = u :=
    congr_arg Subtype.val (Submodule.projectionOnto_apply_left S.isCompl ⟨u, hu⟩)
  have h2 : (Submodule.projectionOnto S.even S.odd S.isCompl v : A) = 0 :=
    congr_arg Subtype.val (Submodule.projectionOnto_apply_right S.isCompl ⟨v, hv⟩)
  have h3 : (Submodule.projectionOnto S.odd S.even S.isCompl.symm u : A) = 0 :=
    congr_arg Subtype.val (Submodule.projectionOnto_apply_right S.isCompl.symm ⟨u, hu⟩)
  have h4 : (Submodule.projectionOnto S.odd S.even S.isCompl.symm v : A) = v :=
    congr_arg Subtype.val (Submodule.projectionOnto_apply_left S.isCompl.symm ⟨v, hv⟩)
  rw [h1, h2, h3, h4, add_zero, zero_add]

private theorem sbr_homog {K A : Type} [CommRing K] [Ring A] [Algebra K A]
    (S : SuperAlg K A) {pa pb : Bool} {a b : A} (ha : a ∈ S.part pa) (hb : b ∈ S.part pb) :
    S.sbr a b = a * b - ksign pa pb • (b * a) := by
  cases pa <;> cases pb
  · simp only [SuperAlg.sbr, LinearMap.mk₂_apply, proj_self S ha, proj_self S hb,
      proj_ne S (by decide : true ≠ false) ha, proj_ne S (by decide : true ≠ false) hb,
      zero_mul, mul_zero, sub_zero, add_zero, zero_add, ksign_false_left, one_smul]
  · simp only [SuperAlg.sbr, LinearMap.mk₂_apply, proj_self S ha, proj_self S hb,
      proj_ne S (by decide : true ≠ false) ha, proj_ne S (by decide : false ≠ true) hb,
      zero_mul, mul_zero, sub_zero, add_zero, zero_add, ksign_false_left, one_smul]
  · simp only [SuperAlg.sbr, LinearMap.mk₂_apply, proj_self S ha, proj_self S hb,
      proj_ne S (by decide : false ≠ true) ha, proj_ne S (by decide : true ≠ false) hb,
      zero_mul, mul_zero, sub_zero, add_zero, zero_add, ksign_false_right, one_smul]
  · simp only [SuperAlg.sbr, LinearMap.mk₂_apply, proj_self S ha, proj_self S hb,
      proj_ne S (by decide : false ≠ true) ha, proj_ne S (by decide : false ≠ true) hb,
      zero_mul, mul_zero, sub_zero, add_zero, zero_add, ksign_true_true, neg_one_smul,
      sub_neg_eq_add]

private theorem proj3_tmul3 {K A : Type} [CommRing K] [Ring A] [Algebra K A]
    (S : SuperAlg K A) (p : Bool) {pa pb pc : Bool} {a b c : A}
    (ha : a ∈ S.part pa) (hb : b ∈ S.part pb) (hc : c ∈ S.part pc) :
    S.proj3 p (tmul3 a b c) = if p = xor (xor pa pb) pc then tmul3 a b c else 0 := by
  change ∑ q1 : Bool, ∑ q2 : Bool,
    tmul3 (S.proj q1 a) (S.proj q2 b) (S.proj (xor p (xor q1 q2)) c) = _
  rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  have hp1 : ∀ q : Bool, S.proj q a = if q = pa then a else 0 := fun q => by
    by_cases h : q = pa
    · subst h; rw [if_pos rfl, proj_self S ha]
    · rw [if_neg h, proj_ne S h ha]
  have hp2 : ∀ q : Bool, S.proj q b = if q = pb then b else 0 := fun q => by
    by_cases h : q = pb
    · subst h; rw [if_pos rfl, proj_self S hb]
    · rw [if_neg h, proj_ne S h hb]
  have hp3 : ∀ q : Bool, S.proj q c = if q = pc then c else 0 := fun q => by
    by_cases h : q = pc
    · subst h; rw [if_pos rfl, proj_self S hc]
    · rw [if_neg h, proj_ne S h hc]
  simp only [hp1, hp2, hp3]
  cases pa <;> cases pb <;> cases pc <;> cases p <;>
    simp [tmul3]

private theorem mul3_tmul3_homog {K A : Type} [CommRing K] [Ring A] [Algebra K A]
    (S : SuperAlg K A) {pa pb pc pd pe pf : Bool} {a b c d e f : A}
    (ha : a ∈ S.part pa) (hb : b ∈ S.part pb) (hc : c ∈ S.part pc)
    (hd : d ∈ S.part pd) (he : e ∈ S.part pe) (hf : f ∈ S.part pf) :
    S.mul3 (tmul3 a b c) (tmul3 d e f) =
      (ksign pb pd * ksign pc pd * ksign pc pe) • tmul3 (a * d) (b * e) (c * f) := by
  change ∑ q1 : Bool, ∑ q2 : Bool, ∑ q3 : Bool, ∑ q4 : Bool, ∑ q5 : Bool, ∑ q6 : Bool,
    (ksign q2 q4 * ksign q3 q4 * ksign q3 q5) •
      tmul3 (S.proj q1 a * S.proj q4 d) (S.proj q2 b * S.proj q5 e)
        (S.proj q3 c * S.proj q6 f) = _
  have hzero : ∀ (q1 q2 q3 q4 q5 q6 : Bool),
      (q1, q2, q3, q4, q5, q6) ≠ (pa, pb, pc, pd, pe, pf) →
      (ksign q2 q4 * ksign q3 q4 * ksign q3 q5) •
        tmul3 (K := K) (S.proj q1 a * S.proj q4 d) (S.proj q2 b * S.proj q5 e)
          (S.proj q3 c * S.proj q6 f) = 0 := by
    intro q1 q2 q3 q4 q5 q6 hne
    by_cases h1 : q1 = pa; swap
    · simp [proj_ne S h1 ha, tmul3]
    by_cases h2 : q2 = pb; swap
    · simp [proj_ne S h2 hb, tmul3]
    by_cases h3 : q3 = pc; swap
    · simp [proj_ne S h3 hc, tmul3]
    by_cases h4 : q4 = pd; swap
    · simp [proj_ne S h4 hd, tmul3]
    by_cases h5 : q5 = pe; swap
    · simp [proj_ne S h5 he, tmul3]
    by_cases h6 : q6 = pf; swap
    · simp [proj_ne S h6 hf, tmul3]
    exact absurd (by simp [h1, h2, h3, h4, h5, h6]) hne
  have hpick : ∀ (q : Bool) (g : Bool → ((A ⊗[K] A) ⊗[K] A)),
      (∀ q', q' ≠ q → g q' = 0) → ∑ q' : Bool, g q' = g q := by
    intro q g hg
    rw [Finset.sum_eq_single q (fun b _ hb => hg b hb) (fun h => absurd (Finset.mem_univ q) h)]
  rw [hpick pa _ (fun q1 h1 => Finset.sum_eq_zero fun q2 _ => Finset.sum_eq_zero fun q3 _ =>
        Finset.sum_eq_zero fun q4 _ => Finset.sum_eq_zero fun q5 _ => Finset.sum_eq_zero fun q6 _ =>
          hzero q1 q2 q3 q4 q5 q6 (by intro h; exact h1 (congrArg Prod.fst h))),
      hpick pb _ (fun q2 h2 => Finset.sum_eq_zero fun q3 _ => Finset.sum_eq_zero fun q4 _ =>
        Finset.sum_eq_zero fun q5 _ => Finset.sum_eq_zero fun q6 _ =>
          hzero pa q2 q3 q4 q5 q6 (by intro h; exact h2 (congrArg (fun t => t.2.1) h))),
      hpick pc _ (fun q3 h3 => Finset.sum_eq_zero fun q4 _ => Finset.sum_eq_zero fun q5 _ =>
        Finset.sum_eq_zero fun q6 _ =>
          hzero pa pb q3 q4 q5 q6 (by intro h; exact h3 (congrArg (fun t => t.2.2.1) h))),
      hpick pd _ (fun q4 h4 => Finset.sum_eq_zero fun q5 _ => Finset.sum_eq_zero fun q6 _ =>
        hzero pa pb pc q4 q5 q6 (by intro h; exact h4 (congrArg (fun t => t.2.2.2.1) h))),
      hpick pe _ (fun q5 h5 => Finset.sum_eq_zero fun q6 _ =>
        hzero pa pb pc pd q5 q6 (by intro h; exact h5 (congrArg (fun t => t.2.2.2.2.1) h))),
      hpick pf _ (fun q6 h6 =>
        hzero pa pb pc pd pe q6 (by intro h; exact h6 (congrArg (fun t => t.2.2.2.2.2) h)))]
  rw [proj_self S ha, proj_self S hb, proj_self S hc,
      proj_self S hd, proj_self S he, proj_self S hf]

private theorem sbr3_homog {K A : Type} [CommRing K] [Ring A] [Algebra K A]
    (S : SuperAlg K A) {p q : Bool} {X Y : (A ⊗[K] A) ⊗[K] A}
    (hX : S.proj3 p X = X) (hY : S.proj3 q Y = Y) :
    S.sbr3 X Y = S.mul3 X Y - ksign p q • S.mul3 Y X := by
  have hproj3_idem : ∀ (r s : Bool) (Z : (A ⊗[K] A) ⊗[K] A),
      S.proj3 r (S.proj3 s Z) = if r = s then S.proj3 r Z else 0 := by
    intro r s Z
    induction Z using tmul3_induction with
    | h0 => simp only [map_zero, ite_self]
    | ha _ _ hx hy =>
        simp only [map_add, hx, hy]
        by_cases hrs : r = s <;> simp [hrs]
    | ht a b c =>
      rw [← proj_add S a, ← proj_add S b, ← proj_add S c]
      simp only [tmul3, TensorProduct.add_tmul, TensorProduct.tmul_add, map_add]
      have aux : ∀ pa pb pc : Bool,
          S.proj3 r (S.proj3 s (tmul3 (S.proj pa a) (S.proj pb b) (S.proj pc c))) =
            if r = s then S.proj3 r (tmul3 (S.proj pa a) (S.proj pb b) (S.proj pc c)) else 0 := by
        intro pa pb pc
        rw [proj3_tmul3 S s (proj_mem S pa a) (proj_mem S pb b) (proj_mem S pc c)]
        by_cases hs : s = xor (xor pa pb) pc
        · rw [if_pos hs, proj3_tmul3 S r (proj_mem S pa a) (proj_mem S pb b) (proj_mem S pc c)]
          cases pa <;> cases pb <;> cases pc <;> cases r <;> cases s <;> simp_all
        · rw [if_neg hs, map_zero]
          by_cases hrs : r = s
          · rw [if_pos hrs, hrs, proj3_tmul3 S s (proj_mem S pa a) (proj_mem S pb b) (proj_mem S pc c),
              if_neg hs]
          · rw [if_neg hrs]
      simp only [tmul3] at aux
      rw [aux, aux, aux, aux, aux, aux, aux, aux]
      by_cases hrs : r = s
      · subst hrs; simp
      · simp [hrs]
  have hXne : ∀ r, r ≠ p → S.proj3 r X = 0 := fun r hr => by
    rw [← hX, hproj3_idem r p X, if_neg hr]
  have hYne : ∀ r, r ≠ q → S.proj3 r Y = 0 := fun r hr => by
    rw [← hY, hproj3_idem r q Y, if_neg hr]
  cases p <;> cases q
  · simp only [SuperAlg.sbr3, LinearMap.mk₂_apply, hX, hY,
      hXne true (by decide), hYne true (by decide),
      map_zero, LinearMap.zero_apply, sub_zero, add_zero, zero_add, ksign_false_left, one_smul]
  · simp only [SuperAlg.sbr3, LinearMap.mk₂_apply, hX, hY,
      hXne true (by decide), hYne false (by decide),
      map_zero, LinearMap.zero_apply, sub_zero, add_zero, zero_add, ksign_false_left, one_smul]
  · simp only [SuperAlg.sbr3, LinearMap.mk₂_apply, hX, hY,
      hXne false (by decide), hYne true (by decide),
      map_zero, LinearMap.zero_apply, sub_zero, add_zero, zero_add, ksign_false_right, one_smul]
  · simp only [SuperAlg.sbr3, LinearMap.mk₂_apply, hX, hY,
      hXne false (by decide), hYne false (by decide),
      map_zero, LinearMap.zero_apply, sub_zero, add_zero, zero_add, ksign_true_true, neg_one_smul,
      sub_neg_eq_add]

private theorem proj3_mul3 {K A : Type} [CommRing K] [Ring A] [Algebra K A]
    (S : SuperAlg K A) {p q : Bool} {X Y : (A ⊗[K] A) ⊗[K] A}
    (hX : S.proj3 p X = X) (hY : S.proj3 q Y = Y) :
    S.proj3 (xor p q) (S.mul3 X Y) = S.mul3 X Y := by
  suffices hgen : ∀ (U V : (A ⊗[K] A) ⊗[K] A),
      S.proj3 (xor p q) (S.mul3 (S.proj3 p U) (S.proj3 q V)) = S.mul3 (S.proj3 p U) (S.proj3 q V) by
    simpa only [hX, hY] using hgen X Y
  intro U V
  induction U using tmul3_induction with
  | h0 => simp only [map_zero, LinearMap.zero_apply]
  | ha _ _ h1 h2 =>
      simp only [map_add, LinearMap.add_apply]; rw [h1, h2]
  | ht a b c =>
    induction V using tmul3_induction with
    | h0 => simp only [map_zero]
    | ha _ _ h1 h2 =>
        simp only [map_add]; rw [h1, h2]
    | ht d e f =>
      rw [← proj_add S a, ← proj_add S b, ← proj_add S c,
          ← proj_add S d, ← proj_add S e, ← proj_add S f]
      have aux : ∀ pa pb pc pd pe pf : Bool,
          S.proj3 (xor p q)
            (S.mul3 (S.proj3 p (tmul3 (S.proj pa a) (S.proj pb b) (S.proj pc c)))
                    (S.proj3 q (tmul3 (S.proj pd d) (S.proj pe e) (S.proj pf f)))) =
            S.mul3 (S.proj3 p (tmul3 (S.proj pa a) (S.proj pb b) (S.proj pc c)))
                   (S.proj3 q (tmul3 (S.proj pd d) (S.proj pe e) (S.proj pf f))) := by
        intro pa pb pc pd pe pf
        rw [proj3_tmul3 S p (proj_mem S pa a) (proj_mem S pb b) (proj_mem S pc c),
            proj3_tmul3 S q (proj_mem S pd d) (proj_mem S pe e) (proj_mem S pf f)]
        by_cases hp : p = xor (xor pa pb) pc
        · by_cases hq : q = xor (xor pd pe) pf
          · rw [if_pos hp, if_pos hq,
                mul3_tmul3_homog S (proj_mem S pa a) (proj_mem S pb b) (proj_mem S pc c)
                  (proj_mem S pd d) (proj_mem S pe e) (proj_mem S pf f),
                map_zsmul,
                proj3_tmul3 S (xor p q)
                  (S.mul_mem pa pd (proj_mem S pa a) (proj_mem S pd d))
                  (S.mul_mem pb pe (proj_mem S pb b) (proj_mem S pe e))
                  (S.mul_mem pc pf (proj_mem S pc c) (proj_mem S pf f))]
            have heq : xor p q = xor (xor (xor pa pd) (xor pb pe)) (xor pc pf) := by
              rw [hp, hq]; cases pa <;> cases pb <;> cases pc <;> cases pd <;> cases pe <;> cases pf <;> rfl
            rw [if_pos heq]
          · rw [if_neg hq, map_zero, map_zero]
        · rw [if_neg hp, map_zero, LinearMap.zero_apply, map_zero]
      simp only [tmul3, TensorProduct.add_tmul, TensorProduct.tmul_add, map_add,
        LinearMap.add_apply]
      simp only [tmul3] at aux
      simp only [aux]

private theorem mul3_assoc {K A : Type} [CommRing K] [Ring A] [Algebra K A]
    (S : SuperAlg K A) (X Y Z : (A ⊗[K] A) ⊗[K] A) :
    S.mul3 (S.mul3 X Y) Z = S.mul3 X (S.mul3 Y Z) := by
  induction X using tmul3_induction with
  | h0 => simp only [map_zero, LinearMap.zero_apply]
  | ha _ _ h1 h2 => simp only [map_add, LinearMap.add_apply, h1, h2]
  | ht a b c =>
    induction Y using tmul3_induction with
    | h0 => simp only [map_zero, LinearMap.zero_apply]
    | ha _ _ h1 h2 => simp only [map_add, LinearMap.add_apply, h1, h2]
    | ht d e f =>
      induction Z using tmul3_induction with
      | h0 => simp only [map_zero]
      | ha _ _ h1 h2 => simp only [map_add, h1, h2]
      | ht g h i =>
        rw [← proj_add S a, ← proj_add S b, ← proj_add S c,
            ← proj_add S d, ← proj_add S e, ← proj_add S f,
            ← proj_add S g, ← proj_add S h, ← proj_add S i]
        have aux : ∀ pa pb pc pd pe pf pg ph pi : Bool,
            S.mul3 (S.mul3 (tmul3 (S.proj pa a) (S.proj pb b) (S.proj pc c))
                           (tmul3 (S.proj pd d) (S.proj pe e) (S.proj pf f)))
                   (tmul3 (S.proj pg g) (S.proj ph h) (S.proj pi i)) =
            S.mul3 (tmul3 (S.proj pa a) (S.proj pb b) (S.proj pc c))
                   (S.mul3 (tmul3 (S.proj pd d) (S.proj pe e) (S.proj pf f))
                           (tmul3 (S.proj pg g) (S.proj ph h) (S.proj pi i))) := by
          intro pa pb pc pd pe pf pg ph pi
          have hmul3_zl : ∀ (z : ℤ) (U V : (A ⊗[K] A) ⊗[K] A),
              S.mul3 (z • U) V = z • S.mul3 U V := fun z U V => by
            have := map_zsmul S.mul3 z U
            exact congrArg (fun g => g V) this
          rw [mul3_tmul3_homog S (proj_mem S pa a) (proj_mem S pb b) (proj_mem S pc c)
                (proj_mem S pd d) (proj_mem S pe e) (proj_mem S pf f),
              hmul3_zl,
              mul3_tmul3_homog S
                (S.mul_mem pa pd (proj_mem S pa a) (proj_mem S pd d))
                (S.mul_mem pb pe (proj_mem S pb b) (proj_mem S pe e))
                (S.mul_mem pc pf (proj_mem S pc c) (proj_mem S pf f))
                (proj_mem S pg g) (proj_mem S ph h) (proj_mem S pi i),
              mul3_tmul3_homog S (proj_mem S pd d) (proj_mem S pe e) (proj_mem S pf f)
                (proj_mem S pg g) (proj_mem S ph h) (proj_mem S pi i),
              map_zsmul,
              mul3_tmul3_homog S (proj_mem S pa a) (proj_mem S pb b) (proj_mem S pc c)
                (S.mul_mem pd pg (proj_mem S pd d) (proj_mem S pg g))
                (S.mul_mem pe ph (proj_mem S pe e) (proj_mem S ph h))
                (S.mul_mem pf pi (proj_mem S pf f) (proj_mem S pi i)),
              smul_smul, smul_smul,
              mul_assoc (S.proj pa a), mul_assoc (S.proj pb b), mul_assoc (S.proj pc c)]
          congr 1
          simp only [ksign_xor_left, ksign_xor_right]
          ring
        simp only [tmul3, TensorProduct.add_tmul, TensorProduct.tmul_add, map_add,
          LinearMap.add_apply]
        simp only [tmul3] at aux
        simp only [aux]

private theorem sbr3_tmul3_homog {K A : Type} [CommRing K] [Ring A] [Algebra K A]
    (S : SuperAlg K A) {pa pb pc pd pe pf : Bool} {a b c d e f : A}
    (ha : a ∈ S.part pa) (hb : b ∈ S.part pb) (hc : c ∈ S.part pc)
    (hd : d ∈ S.part pd) (he : e ∈ S.part pe) (hf : f ∈ S.part pf) :
    S.sbr3 (tmul3 a b c) (tmul3 d e f) =
      (ksign pb pd * ksign pc pd * ksign pc pe) •
        (tmul3 (a * d) (b * e) (c * f) -
          (ksign pa pd * ksign pb pe * ksign pc pf) • tmul3 (d * a) (e * b) (f * c)) := by
  have h1 : S.proj3 (xor (xor pa pb) pc) (tmul3 a b c) = tmul3 a b c := by
    rw [proj3_tmul3 S _ ha hb hc, if_pos rfl]
  have h2 : S.proj3 (xor (xor pd pe) pf) (tmul3 d e f) = tmul3 d e f := by
    rw [proj3_tmul3 S _ hd he hf, if_pos rfl]
  rw [sbr3_homog S h1 h2, mul3_tmul3_homog S ha hb hc hd he hf,
      mul3_tmul3_homog S hd he hf ha hb hc, smul_smul, zsmul_sub, smul_smul]
  congr 1; congr 1
  cases pa <;> cases pb <;> cases pc <;> cases pd <;> cases pe <;> cases pf <;> decide

private theorem sbr3_skew_jacobi {K A : Type} [CommRing K] [Ring A] [Algebra K A]
    (S : SuperAlg K A) :
    (∀ (p q : Bool) {X Y : (A ⊗[K] A) ⊗[K] A},
      S.proj3 p X = X → S.proj3 q Y = Y →
      S.proj3 (xor p q) (S.sbr3 X Y) = S.sbr3 X Y ∧
      S.sbr3 X Y = -(ksign p q • S.sbr3 Y X)) ∧
    (∀ (p q r : Bool) {X Y Z : (A ⊗[K] A) ⊗[K] A},
      S.proj3 p X = X → S.proj3 q Y = Y → S.proj3 r Z = Z →
      S.sbr3 X (S.sbr3 Y Z) = S.sbr3 (S.sbr3 X Y) Z + ksign p q • S.sbr3 Y (S.sbr3 X Z)) := by
  have hproj : ∀ (p q : Bool) {X Y : (A ⊗[K] A) ⊗[K] A},
      S.proj3 p X = X → S.proj3 q Y = Y →
      S.proj3 (xor p q) (S.sbr3 X Y) = S.sbr3 X Y := by
    intro p q X Y hX hY
    rw [sbr3_homog S hX hY, map_sub, map_zsmul, proj3_mul3 S hX hY,
        show xor p q = xor q p by cases p <;> cases q <;> rfl, proj3_mul3 S hY hX]
  constructor
  · intro p q X Y hX hY
    refine ⟨hproj p q hX hY, ?_⟩
    rw [sbr3_homog S hX hY, sbr3_homog S hY hX, zsmul_sub, smul_smul,
        ksign_comm q p, ksign_mul_self, one_smul, neg_sub]
  · intro p q r X Y Z hX hY hZ
    have hYZ := hproj q r hY hZ
    have hXY := hproj p q hX hY
    have hXZ := hproj p r hX hZ
    rw [sbr3_homog S hX hYZ, sbr3_homog S hY hZ,
        sbr3_homog S hXY hZ, sbr3_homog S hX hY,
        sbr3_homog S hY hXZ, sbr3_homog S hX hZ]
    simp only [map_sub, map_zsmul, LinearMap.sub_apply,
      zsmul_sub, smul_smul, ksign_xor_left, ksign_xor_right]
    have hsm_app : ∀ (z : ℤ) (g : ((A ⊗[K] A) ⊗[K] A) →ₗ[K] ((A ⊗[K] A) ⊗[K] A)) (W),
        (z • g) W = z • g W := fun _ _ _ => rfl
    simp only [hsm_app]
    rw [mul3_assoc S X Y Z, mul3_assoc S Y Z X, mul3_assoc S Z Y X,
        mul3_assoc S Y X Z, mul3_assoc S X Z Y, mul3_assoc S Z X Y]
    cases p <;> cases q <;> cases r <;>
      simp only [ksign_false_left, ksign_false_right, ksign_true_true,
        one_mul, mul_one, neg_mul, mul_neg, neg_neg,
        one_smul, neg_one_smul] <;>
      abel

private theorem sbr3_cybe_terms {K A : Type} [CommRing K] [Ring A] [Algebra K A]
    (S : SuperAlg K A) {pa pb pd pe : Bool} {a b d e : A}
    (ha : a ∈ S.part pa) (hb : b ∈ S.part pb) (hd : d ∈ S.part pd) (he : e ∈ S.part pe) :
    S.sbr3 (embed12 (a ⊗ₜ[K] b)) (embed13 (d ⊗ₜ[K] e)) =
      ksign pb pd • tmul3 (S.sbr a d) b e ∧
    S.sbr3 (embed12 (a ⊗ₜ[K] b)) (embed23 (d ⊗ₜ[K] e)) =
      tmul3 a (S.sbr b d) e ∧
    S.sbr3 (embed13 (a ⊗ₜ[K] b)) (embed23 (d ⊗ₜ[K] e)) =
      ksign pb pd • tmul3 a d (S.sbr b e) := by
  have h1 : (1 : A) ∈ S.part false := S.one_mem
  have hz3l : ∀ (z : ℤ) (x y w : A), (z • x) ⊗ₜ[K] y ⊗ₜ[K] w = z • ((x ⊗ₜ[K] y) ⊗ₜ[K] w) :=
    fun z x y w => by
      change (TensorProduct.mk K (A ⊗[K] A) A).flip w ((TensorProduct.mk K A A).flip y (z • x)) = _
      rw [map_zsmul, map_zsmul]; rfl
  have hz3m : ∀ (z : ℤ) (x y w : A), x ⊗ₜ[K] (z • y) ⊗ₜ[K] w = z • ((x ⊗ₜ[K] y) ⊗ₜ[K] w) :=
    fun z x y w => by
      change (TensorProduct.mk K (A ⊗[K] A) A).flip w (TensorProduct.mk K A A x (z • y)) = _
      rw [map_zsmul, map_zsmul]; rfl
  have hz3r : ∀ (z : ℤ) (x y w : A), x ⊗ₜ[K] y ⊗ₜ[K] (z • w) = z • ((x ⊗ₜ[K] y) ⊗ₜ[K] w) :=
    fun z x y w => by
      change TensorProduct.mk K (A ⊗[K] A) A (x ⊗ₜ[K] y) (z • w) = _
      rw [map_zsmul]; rfl
  refine ⟨?_, ?_, ?_⟩
  · change S.sbr3 (tmul3 a b 1) (tmul3 d 1 e) = _
    rw [sbr3_tmul3_homog S ha hb h1 hd h1 he, sbr_homog S ha hd]
    simp only [ksign_false_left, ksign_false_right, mul_one, one_mul, tmul3,
      TensorProduct.sub_tmul, hz3l]
  · change S.sbr3 (tmul3 a b 1) (tmul3 1 d e) = _
    rw [sbr3_tmul3_homog S ha hb h1 h1 hd he, sbr_homog S hb hd]
    simp only [ksign_false_left, ksign_false_right, mul_one, one_mul, one_smul, tmul3,
      TensorProduct.tmul_sub, TensorProduct.sub_tmul, hz3m]
  · change S.sbr3 (tmul3 a 1 b) (tmul3 1 d e) = _
    rw [sbr3_tmul3_homog S ha h1 hb h1 hd he, sbr_homog S hb he]
    simp only [ksign_false_left, ksign_false_right, mul_one, one_mul, tmul3,
      TensorProduct.tmul_sub, hz3r]

private theorem even_reduction {K A : Type} [CommRing K] [Ring A] [Algebra K A]
    (S : SuperAlg K A) (hodd : S.odd = ⊥) (r : A ⊗[K] A) :
    S.superFlip r = ordFlip r ∧ S.superCYBE r = bracketCYBE (ordBr (K := K)) r := by
  have heven : ∀ x : A, x ∈ S.part false := fun x => by
    have hmem : x ∈ S.even ⊔ S.odd := by rw [S.isCompl.sup_eq_top]; trivial
    rw [hodd, sup_bot_eq] at hmem; exact hmem
  have hproj_f : ∀ x : A, S.proj false x = x := fun x => proj_self S (heven x)
  have hproj_t : ∀ x : A, S.proj true x = 0 := fun x =>
    proj_ne S (by decide : true ≠ false) (heven x)
  have hsbr_eq : ∀ x y : A, S.sbr x y = ordBr (K := K) x y := fun x y => by
    rw [sbr_homog S (heven x) (heven y), ksign_false_left, one_smul]; rfl
  constructor
  · induction r using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b =>
      change ∑ pa : Bool, ∑ pb : Bool, ksign pa pb • (S.proj pb b ⊗ₜ[K] S.proj pa a) = b ⊗ₜ[K] a
      simp [Fintype.sum_bool, hproj_f, hproj_t, ksign]
  · -- Compare the three bilinear terms directly on pure tensors!
    unfold SuperAlg.superCYBE bracketCYBE
    dsimp only
    have hsum : ∀ (f1 f2 : (A ⊗[K] A) →ₗ[K] (A ⊗[K] A) →ₗ[K] (A ⊗[K] A) ⊗[K] A),
        (∀ a b d e : A, f1 (a ⊗ₜ[K] b) (d ⊗ₜ[K] e) = f2 (a ⊗ₜ[K] b) (d ⊗ₜ[K] e)) →
        f1 r r = f2 r r := by
      intro f1 f2 h
      have hgen : ∀ x y : A ⊗[K] A, f1 x y = f2 x y := fun x y => by
        induction x using TensorProduct.induction_on with
        | zero => simp only [map_zero, LinearMap.zero_apply]
        | add x1 x2 hx1 hx2 => simp only [map_add, LinearMap.add_apply]; rw [hx1, hx2]
        | tmul a b =>
          induction y using TensorProduct.induction_on with
          | zero => simp only [map_zero]
          | add y1 y2 hy1 hy2 => simp only [map_add]; rw [hy1, hy2]
          | tmul d e => exact h a b d e
      exact hgen r r
    let s1213 : (A ⊗[K] A) →ₗ[K] (A ⊗[K] A) →ₗ[K] (A ⊗[K] A) ⊗[K] A :=
      LinearMap.mk₂ K (fun x y => S.sbr3 (embed12 x) (embed13 y))
        (fun _ _ _ => by simp only [map_add, LinearMap.add_apply])
        (fun _ _ _ => by simp only [map_smul, LinearMap.smul_apply])
        (fun _ _ _ => by simp only [map_add])
        (fun _ _ _ => by simp only [map_smul])
    let s1223 : (A ⊗[K] A) →ₗ[K] (A ⊗[K] A) →ₗ[K] (A ⊗[K] A) ⊗[K] A :=
      LinearMap.mk₂ K (fun x y => S.sbr3 (embed12 x) (embed23 y))
        (fun _ _ _ => by simp only [map_add, LinearMap.add_apply])
        (fun _ _ _ => by simp only [map_smul, LinearMap.smul_apply])
        (fun _ _ _ => by simp only [map_add])
        (fun _ _ _ => by simp only [map_smul])
    let s1323 : (A ⊗[K] A) →ₗ[K] (A ⊗[K] A) →ₗ[K] (A ⊗[K] A) ⊗[K] A :=
      LinearMap.mk₂ K (fun x y => S.sbr3 (embed13 x) (embed23 y))
        (fun _ _ _ => by simp only [map_add, LinearMap.add_apply])
        (fun _ _ _ => by simp only [map_smul, LinearMap.smul_apply])
        (fun _ _ _ => by simp only [map_add])
        (fun _ _ _ => by simp only [map_smul])
    change s1213 r r + s1223 r r + s1323 r r = _
    congr 1
    · congr 1
      · refine hsum s1213 _ fun a b d e => ?_
        change S.sbr3 (embed12 (a ⊗ₜ[K] b)) (embed13 (d ⊗ₜ[K] e)) =
          tmul3 (ordBr (K := K) a d) b e
        rw [(sbr3_cybe_terms S (heven a) (heven b) (heven d) (heven e)).1,
            ksign_false_left, one_smul, hsbr_eq]
      · refine hsum s1223 _ fun a b d e => ?_
        change S.sbr3 (embed12 (a ⊗ₜ[K] b)) (embed23 (d ⊗ₜ[K] e)) =
          tmul3 a (ordBr (K := K) b d) e
        rw [(sbr3_cybe_terms S (heven a) (heven b) (heven d) (heven e)).2.1, hsbr_eq]
    · refine hsum s1323 _ fun a b d e => ?_
      change S.sbr3 (embed13 (a ⊗ₜ[K] b)) (embed23 (d ⊗ₜ[K] e)) =
        tmul3 a d (ordBr (K := K) b e)
      rw [(sbr3_cybe_terms S (heven a) (heven b) (heven d) (heven e)).2.2,
          ksign_false_left, one_smul, hsbr_eq]

/-! ### Part 4: `gl(1|1) = M_{1|1}(ℤ)` separation witnesses -/

private abbrev M2 := Matrix (Fin 2) (Fin 2) ℤ

private def glI : M2 := !![1, 0; 0, 1]
private def glH : M2 := !![1, 0; 0, 0]
private def glE : M2 := !![0, 1; 0, 0]
private def glF : M2 := !![0, 0; 1, 0]

private def glBasis : Fin 4 → M2 := ![glI, glH, glE, glF]

private def glDeg : Fin 4 → Bool := ![false, false, true, true]

private def glCoord : M2 →ₗ[ℤ] (Fin 4 → ℤ) where
  toFun M := ![M 1 1, M 0 0 - M 1 1, M 0 1, M 1 0]
  map_add' A B := by ext i; fin_cases i <;> (simp; try ring)
  map_smul' r A := by ext i; fin_cases i <;> (simp; try ring)

private theorem glBasis_mem (i : Fin 4) : glBasis i ∈ gl11.part (glDeg i) := by
  fin_cases i <;> exact ⟨rfl, rfl⟩

private theorem eval3_lin {K : Type} [CommRing K] {M : Type} [AddCommGroup M] [Module K M]
    (f : M → Fin 4 → K)
    (hadd : ∀ x y i, f (x + y) i = f x i + f y i)
    (hsmul : ∀ (r : K) x i, f (r • x) i = r * f x i)
    (i j k : Fin 4) :
    ∃ φ : ((M ⊗[K] M) ⊗[K] M) →ₗ[K] K,
      ∀ a b c, φ (tmul3 (K := K) a b c) = f a i * f b j * f c k :=
  ⟨lift3 (K := K) (fun x y z => f x i * f y j * f z k)
    (fun _ _ _ _ => by simp only [hadd]; ring)
    (fun _ _ _ _ => by simp only [hsmul, smul_eq_mul]; ring)
    (fun _ _ _ _ => by simp only [hadd]; ring)
    (fun _ _ _ _ => by simp only [hsmul, smul_eq_mul]; ring)
    (fun _ _ _ _ => by simp only [hadd]; ring)
    (fun _ _ _ _ => by simp only [hsmul, smul_eq_mul]; ring), fun _ _ _ => rfl⟩

private theorem tmul3_dup_ne_zero {K : Type} [CommRing K] {M : Type} [AddCommGroup M] [Module K M]
    (f : M → Fin 4 → K)
    (hadd : ∀ x y i, f (x + y) i = f x i + f y i)
    (hsmul : ∀ (r : K) x i, f (r • x) i = r * f x i)
    (a b c : M) (i j k : Fin 4)
    (hne : f a i * f b j * f c k + f a i * f b j * f c k ≠ 0) :
    tmul3 (K := K) a b c + tmul3 (K := K) a b c ≠ 0 := by
  intro heq
  obtain ⟨φ, hφ⟩ := eval3_lin f hadd hsmul i j k
  apply hne
  have h0 := congr_arg φ heq
  rw [map_add, map_zero, hφ] at h0
  exact h0

private theorem tmul3_w3_ne_zero {K : Type} [CommRing K] {M : Type} [AddCommGroup M] [Module K M]
    (f : M → Fin 4 → K)
    (hadd : ∀ x y i, f (x + y) i = f x i + f y i)
    (hsmul : ∀ (r : K) x i, f (r • x) i = r * f x i)
    (a1 b1 c1 a2 b2 c2 : M) (i j k : Fin 4)
    (hne : (f a1 i * f b1 j * f c1 k + f a1 i * f b1 j * f c1 k) -
      (f a2 i * f b2 j * f c2 k + f a2 i * f b2 j * f c2 k) ≠ 0) :
    (tmul3 (K := K) a1 b1 c1 + tmul3 (K := K) a1 b1 c1) -
      (tmul3 (K := K) a2 b2 c2 + tmul3 (K := K) a2 b2 c2) ≠ 0 := by
  intro heq
  obtain ⟨φ, hφ⟩ := eval3_lin f hadd hsmul i j k
  apply hne
  have h0 := congr_arg φ heq
  rw [map_sub, map_add, map_add, map_zero, hφ, hφ] at h0
  exact h0

private theorem tmul3_w4_ne_zero {K : Type} [CommRing K] {M : Type} [AddCommGroup M] [Module K M]
    (f : M → Fin 4 → K)
    (hadd : ∀ x y i, f (x + y) i = f x i + f y i)
    (hsmul : ∀ (r : K) x i, f (r • x) i = r * f x i)
    (a1 b1 c1 a2 b2 c2 a3 b3 c3 a4 b4 c4 : M) (i j k : Fin 4)
    (hne : (f a1 i * f b1 j * f c1 k + f a1 i * f b1 j * f c1 k) +
      (f a2 i * f b2 j * f c2 k + f a2 i * f b2 j * f c2 k) +
      (f a3 i * f b3 j * f c3 k + f a3 i * f b3 j * f c3 k) +
      (f a4 i * f b4 j * f c4 k + f a4 i * f b4 j * f c4 k) ≠ 0) :
    (tmul3 (K := K) a1 b1 c1 + tmul3 (K := K) a1 b1 c1) +
      (tmul3 (K := K) a2 b2 c2 + tmul3 (K := K) a2 b2 c2) +
      (tmul3 (K := K) a3 b3 c3 + tmul3 (K := K) a3 b3 c3) +
      (tmul3 (K := K) a4 b4 c4 + tmul3 (K := K) a4 b4 c4) ≠ 0 := by
  intro heq
  obtain ⟨φ, hφ⟩ := eval3_lin f hadd hsmul i j k
  apply hne
  have h0 := congr_arg φ heq
  rw [map_add, map_add, map_add, map_add, map_add, map_add, map_add, map_zero,
      hφ, hφ, hφ, hφ] at h0
  exact h0

private theorem glCoord_add (x y : M2) (i : Fin 4) :
    glCoord (x + y) i = glCoord x i + glCoord y i := by
  fin_cases i <;> (simp [glCoord]; try ring)

private theorem glCoord_smul (r : ℤ) (x : M2) (i : Fin 4) :
    glCoord (r • x) i = r * glCoord x i := by
  exact congr_fun (glCoord.map_smul r x) i

private theorem glI_mem : glI ∈ gl11.part false := glBasis_mem 0
private theorem glH_mem : glH ∈ gl11.part false := glBasis_mem 1
private theorem glE_mem : glE ∈ gl11.part true := glBasis_mem 2
private theorem glF_mem : glF ∈ gl11.part true := glBasis_mem 3

private theorem gl11_sbr_vals :
    gl11.sbr glE glE = 0 ∧ gl11.sbr glF glF = 0 ∧ gl11.sbr glH glH = 0 ∧
    gl11.sbr glH glI = 0 ∧ gl11.sbr glI glH = 0 ∧ gl11.sbr glI glI = 0 ∧
    gl11.sbr glI glE = 0 ∧ gl11.sbr glE glI = 0 ∧
    gl11.sbr glI glF = 0 ∧ gl11.sbr glF glI = 0 ∧
    gl11.sbr glH glE = glE ∧ gl11.sbr glE glH = -glE ∧
    gl11.sbr glH glF = -glF ∧ gl11.sbr glF glH = glF ∧
    gl11.sbr glE glF = glI ∧ gl11.sbr glF glE = glI := by
  have hI := glI_mem; have hH := glH_mem; have hE := glE_mem; have hF := glF_mem
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (first
      | rw [sbr_homog gl11 hE hE] | rw [sbr_homog gl11 hF hF]
      | rw [sbr_homog gl11 hH hH] | rw [sbr_homog gl11 hH hI]
      | rw [sbr_homog gl11 hI hH] | rw [sbr_homog gl11 hI hI]
      | rw [sbr_homog gl11 hI hE] | rw [sbr_homog gl11 hE hI]
      | rw [sbr_homog gl11 hI hF] | rw [sbr_homog gl11 hF hI]
      | rw [sbr_homog gl11 hH hE] | rw [sbr_homog gl11 hE hH]
      | rw [sbr_homog gl11 hH hF] | rw [sbr_homog gl11 hF hH]
      | rw [sbr_homog gl11 hE hF] | rw [sbr_homog gl11 hF hE]) <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [ksign, glI, glH, glE, glF, Matrix.mul_apply, Fin.sum_univ_two])

private theorem gl11_ord_vals :
    ordBr (K := ℤ) glE glE = 0 ∧ ordBr (K := ℤ) glF glF = 0 ∧ ordBr (K := ℤ) glH glH = 0 ∧
    ordBr (K := ℤ) glH glI = 0 ∧ ordBr (K := ℤ) glI glH = 0 ∧ ordBr (K := ℤ) glI glI = 0 ∧
    ordBr (K := ℤ) glI glE = 0 ∧ ordBr (K := ℤ) glE glI = 0 ∧
    ordBr (K := ℤ) glI glF = 0 ∧ ordBr (K := ℤ) glF glI = 0 ∧
    ordBr (K := ℤ) glH glE = glE ∧ ordBr (K := ℤ) glE glH = -glE ∧
    ordBr (K := ℤ) glH glF = -glF ∧ ordBr (K := ℤ) glF glH = glF ∧
    ordBr (K := ℤ) glE glF = 2 • glH - glI ∧ ordBr (K := ℤ) glF glE = glI - 2 • glH := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [ordBr, LinearMap.mk₂_apply, glI, glH, glE, glF, Matrix.mul_apply, Fin.sum_univ_two])

private theorem bcybe_sub (br : M2 →ₗ[ℤ] M2 →ₗ[ℤ] M2) (a b c d : M2) :
    bracketCYBE br (a ⊗ₜ[ℤ] b - c ⊗ₜ[ℤ] d) =
      (tmul3 (K := ℤ) (br a a) b b - tmul3 (K := ℤ) (br a c) b d -
        tmul3 (K := ℤ) (br c a) d b + tmul3 (K := ℤ) (br c c) d d) +
      (tmul3 (K := ℤ) a (br b a) b - tmul3 (K := ℤ) a (br b c) d -
        tmul3 (K := ℤ) c (br d a) b + tmul3 (K := ℤ) c (br d c) d) +
      (tmul3 (K := ℤ) a a (br b b) - tmul3 (K := ℤ) a c (br b d) -
        tmul3 (K := ℤ) c a (br d b) + tmul3 (K := ℤ) c c (br d d)) := by
  unfold bracketCYBE; dsimp only
  simp only [map_sub, LinearMap.sub_apply]
  repeat erw [lift2_tmul]
  abel

private theorem bcybe_add (br : M2 →ₗ[ℤ] M2 →ₗ[ℤ] M2) (a b c d : M2) :
    bracketCYBE br (a ⊗ₜ[ℤ] b + c ⊗ₜ[ℤ] d) =
      (tmul3 (K := ℤ) (br a a) b b + tmul3 (K := ℤ) (br a c) b d +
        tmul3 (K := ℤ) (br c a) d b + tmul3 (K := ℤ) (br c c) d d) +
      (tmul3 (K := ℤ) a (br b a) b + tmul3 (K := ℤ) a (br b c) d +
        tmul3 (K := ℤ) c (br d a) b + tmul3 (K := ℤ) c (br d c) d) +
      (tmul3 (K := ℤ) a a (br b b) + tmul3 (K := ℤ) a c (br b d) +
        tmul3 (K := ℤ) c a (br d b) + tmul3 (K := ℤ) c c (br d d)) := by
  unfold bracketCYBE; dsimp only
  simp only [map_add, LinearMap.add_apply]
  repeat erw [lift2_tmul]
  abel

private theorem bcybe_3 (br : M2 →ₗ[ℤ] M2 →ₗ[ℤ] M2) (a b c d e f : M2) :
    bracketCYBE br (a ⊗ₜ[ℤ] b - c ⊗ₜ[ℤ] d + e ⊗ₜ[ℤ] f) =
      (tmul3 (K := ℤ) (br a a) b b - tmul3 (K := ℤ) (br a c) b d + tmul3 (K := ℤ) (br a e) b f -
        tmul3 (K := ℤ) (br c a) d b + tmul3 (K := ℤ) (br c c) d d - tmul3 (K := ℤ) (br c e) d f +
        tmul3 (K := ℤ) (br e a) f b - tmul3 (K := ℤ) (br e c) f d + tmul3 (K := ℤ) (br e e) f f) +
      (tmul3 (K := ℤ) a (br b a) b - tmul3 (K := ℤ) a (br b c) d + tmul3 (K := ℤ) a (br b e) f -
        tmul3 (K := ℤ) c (br d a) b + tmul3 (K := ℤ) c (br d c) d - tmul3 (K := ℤ) c (br d e) f +
        tmul3 (K := ℤ) e (br f a) b - tmul3 (K := ℤ) e (br f c) d + tmul3 (K := ℤ) e (br f e) f) +
      (tmul3 (K := ℤ) a a (br b b) - tmul3 (K := ℤ) a c (br b d) + tmul3 (K := ℤ) a e (br b f) -
        tmul3 (K := ℤ) c a (br d b) + tmul3 (K := ℤ) c c (br d d) - tmul3 (K := ℤ) c e (br d f) +
        tmul3 (K := ℤ) e a (br f b) - tmul3 (K := ℤ) e c (br f d) + tmul3 (K := ℤ) e e (br f f)) := by
  unfold bracketCYBE; dsimp only
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  repeat erw [lift2_tmul]
  abel

private theorem c3_add_any {K : Type} [CommRing K] {M : Type} [AddCommGroup M] [Module K M]
    (f : ((M ⊗[K] M) ⊗[K] M) →ₗ[K] (Fin 4 → Fin 4 → Fin 4 → K))
    (X Y : (M ⊗[K] M) ⊗[K] M) (i j k : Fin 4) :
    f (X + Y) i j k = f X i j k + f Y i j k :=
  congr_fun (congr_fun (congr_fun (map_add f X Y) i) j) k

private theorem c3_sub_any {K : Type} [CommRing K] {M : Type} [AddCommGroup M] [Module K M]
    (f : ((M ⊗[K] M) ⊗[K] M) →ₗ[K] (Fin 4 → Fin 4 → Fin 4 → K))
    (X Y : (M ⊗[K] M) ⊗[K] M) (i j k : Fin 4) :
    f (X - Y) i j k = f X i j k - f Y i j k :=
  congr_fun (congr_fun (congr_fun (map_sub f X Y) i) j) k

private theorem c3_zero_any {K : Type} [CommRing K] {M : Type} [AddCommGroup M] [Module K M]
    (f : ((M ⊗[K] M) ⊗[K] M) →ₗ[K] (Fin 4 → Fin 4 → Fin 4 → K))
    (i j k : Fin 4) :
    f 0 i j k = 0 :=
  congr_fun (congr_fun (congr_fun (map_zero f) i) j) k

private theorem gl11_w1 :
    let r1 := glE ⊗ₜ[ℤ] glF - glH ⊗ₜ[ℤ] glI
    gl11.superCYBE r1 = 0 ∧ bracketCYBE (ordBr (K := ℤ)) r1 ≠ 0 := by
  have hs_EF_EF := sbr3_cybe_terms gl11 glE_mem glF_mem glE_mem glF_mem
  have hs_EF_HI := sbr3_cybe_terms gl11 glE_mem glF_mem glH_mem glI_mem
  have hs_HI_EF := sbr3_cybe_terms gl11 glH_mem glI_mem glE_mem glF_mem
  have hs_HI_HI := sbr3_cybe_terms gl11 glH_mem glI_mem glH_mem glI_mem
  constructor
  · simp only [SuperAlg.superCYBE, map_sub, LinearMap.sub_apply,
      hs_EF_EF.1, hs_EF_EF.2.1, hs_EF_EF.2.2,
      hs_EF_HI.1, hs_EF_HI.2.1, hs_EF_HI.2.2,
      hs_HI_EF.1, hs_HI_EF.2.1, hs_HI_EF.2.2,
      hs_HI_HI.1, hs_HI_HI.2.1, hs_HI_HI.2.2,
      gl11_sbr_vals, ksign_false_left, ksign_false_right, ksign_true_true,
      tmul3, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
      TensorProduct.neg_tmul, TensorProduct.tmul_neg, zsmul_zero, one_smul, neg_one_smul]
    abel
  · intro h
    have hval : bracketCYBE (ordBr (K := ℤ)) (glE ⊗ₜ[ℤ] glF - glH ⊗ₜ[ℤ] glI) =
        -(tmul3 glE glH glF + tmul3 glE glH glF) := by
      rw [bcybe_sub]
      simp only [gl11_ord_vals, tmul3, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
        TensorProduct.neg_tmul, TensorProduct.tmul_neg, TensorProduct.sub_tmul, TensorProduct.tmul_sub,
        two_smul, TensorProduct.add_tmul, TensorProduct.tmul_add]
      abel
    rw [hval] at h
    have h0 : tmul3 (K := ℤ) glE glH glF + tmul3 (K := ℤ) glE glH glF = 0 := neg_eq_zero.mp h
    exact tmul3_dup_ne_zero (K := ℤ) (fun M => glCoord M) glCoord_add glCoord_smul
      glE glH glF 2 1 3 (by simp [glCoord, glE, glH, glF]) h0

private theorem gl11_w2 :
    let r2 := glE ⊗ₜ[ℤ] glF - glH ⊗ₜ[ℤ] glI + glH ⊗ₜ[ℤ] glH
    bracketCYBE (ordBr (K := ℤ)) r2 = 0 ∧ gl11.superCYBE r2 ≠ 0 := by
  have hs_EF_EF := sbr3_cybe_terms gl11 glE_mem glF_mem glE_mem glF_mem
  have hs_EF_HI := sbr3_cybe_terms gl11 glE_mem glF_mem glH_mem glI_mem
  have hs_HI_EF := sbr3_cybe_terms gl11 glH_mem glI_mem glE_mem glF_mem
  have hs_HI_HI := sbr3_cybe_terms gl11 glH_mem glI_mem glH_mem glI_mem
  have hs_EF_HH := sbr3_cybe_terms gl11 glE_mem glF_mem glH_mem glH_mem
  have hs_HH_EF := sbr3_cybe_terms gl11 glH_mem glH_mem glE_mem glF_mem
  have hs_HI_HH := sbr3_cybe_terms gl11 glH_mem glI_mem glH_mem glH_mem
  have hs_HH_HI := sbr3_cybe_terms gl11 glH_mem glH_mem glH_mem glI_mem
  have hs_HH_HH := sbr3_cybe_terms gl11 glH_mem glH_mem glH_mem glH_mem
  constructor
  · rw [bcybe_3]
    simp only [gl11_ord_vals, tmul3, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
      TensorProduct.neg_tmul, TensorProduct.tmul_neg, TensorProduct.sub_tmul, TensorProduct.tmul_sub,
      two_smul, TensorProduct.add_tmul, TensorProduct.tmul_add]
    abel
  · intro h
    have hval : gl11.superCYBE (glE ⊗ₜ[ℤ] glF - glH ⊗ₜ[ℤ] glI + glH ⊗ₜ[ℤ] glH) =
        2 • tmul3 glE glH glF := by
      simp only [SuperAlg.superCYBE, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
        hs_EF_EF.1, hs_EF_EF.2.1, hs_EF_EF.2.2,
        hs_EF_HI.1, hs_EF_HI.2.1, hs_EF_HI.2.2,
        hs_HI_EF.1, hs_HI_EF.2.1, hs_HI_EF.2.2,
        hs_HI_HI.1, hs_HI_HI.2.1, hs_HI_HI.2.2,
        hs_EF_HH.1, hs_EF_HH.2.1, hs_EF_HH.2.2,
        hs_HH_EF.1, hs_HH_EF.2.1, hs_HH_EF.2.2,
        hs_HI_HH.1, hs_HI_HH.2.1, hs_HI_HH.2.2,
        hs_HH_HI.1, hs_HH_HI.2.1, hs_HH_HI.2.2,
        hs_HH_HH.1, hs_HH_HH.2.1, hs_HH_HH.2.2,
        gl11_sbr_vals, ksign_false_left, ksign_false_right, ksign_true_true,
        tmul3, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
        TensorProduct.neg_tmul, TensorProduct.tmul_neg, zsmul_zero, one_smul, neg_one_smul,
        two_smul]
      abel
    rw [hval, two_smul] at h
    exact tmul3_dup_ne_zero (K := ℤ) (fun M => glCoord M) glCoord_add glCoord_smul
      glE glH glF 2 1 3 (by simp [glCoord, glE, glH, glF]) h

private theorem gl11_w3 :
    let r3 := glH ⊗ₜ[ℤ] glE + glE ⊗ₜ[ℤ] glH
    gl11.superCYBE r3 = 0 ∧ bracketCYBE gl11.sbr r3 ≠ 0 := by
  have hs_HE_HE := sbr3_cybe_terms gl11 glH_mem glE_mem glH_mem glE_mem
  have hs_HE_EH := sbr3_cybe_terms gl11 glH_mem glE_mem glE_mem glH_mem
  have hs_EH_HE := sbr3_cybe_terms gl11 glE_mem glH_mem glH_mem glE_mem
  have hs_EH_EH := sbr3_cybe_terms gl11 glE_mem glH_mem glE_mem glH_mem
  constructor
  · simp only [SuperAlg.superCYBE, map_add, LinearMap.add_apply,
      hs_HE_HE.1, hs_HE_HE.2.1, hs_HE_HE.2.2,
      hs_HE_EH.1, hs_HE_EH.2.1, hs_HE_EH.2.2,
      hs_EH_HE.1, hs_EH_HE.2.1, hs_EH_HE.2.2,
      hs_EH_EH.1, hs_EH_EH.2.1, hs_EH_EH.2.2,
      gl11_sbr_vals, ksign_false_left, ksign_false_right, ksign_true_true,
      tmul3, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
      TensorProduct.neg_tmul, TensorProduct.tmul_neg, zsmul_zero, one_smul, neg_one_smul]
    abel
  · intro h
    have hval : bracketCYBE gl11.sbr (glH ⊗ₜ[ℤ] glE + glE ⊗ₜ[ℤ] glH) =
        (tmul3 glE glE glH + tmul3 glE glE glH) - (tmul3 glH glE glE + tmul3 glH glE glE) := by
      rw [bcybe_add]
      simp only [gl11_sbr_vals, tmul3, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
        TensorProduct.neg_tmul, TensorProduct.tmul_neg]
      abel
    rw [hval] at h
    exact tmul3_w3_ne_zero (K := ℤ) (fun M => glCoord M) glCoord_add glCoord_smul
      glE glE glH glH glE glE 2 2 1 (by simp [glCoord, glE, glH]) h

private theorem gl11_w4 :
    let r4 := glE ⊗ₜ[ℤ] glF - glF ⊗ₜ[ℤ] glE
    gl11.superFlip r4 = r4 ∧ ordFlip r4 = -r4 ∧ gl11.superCYBE r4 ≠ bracketCYBE gl11.sbr r4 := by
  have hs_EF_EF := sbr3_cybe_terms gl11 glE_mem glF_mem glE_mem glF_mem
  have hs_EF_FE := sbr3_cybe_terms gl11 glE_mem glF_mem glF_mem glE_mem
  have hs_FE_EF := sbr3_cybe_terms gl11 glF_mem glE_mem glE_mem glF_mem
  have hs_FE_FE := sbr3_cybe_terms gl11 glF_mem glE_mem glF_mem glE_mem
  refine ⟨?_, ?_, ?_⟩
  · simp only [SuperAlg.superFlip, lift2, map_sub, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
      Fintype.sum_bool, proj_self gl11 glE_mem, proj_self gl11 glF_mem,
      proj_ne gl11 (by decide : false ≠ true) glE_mem, proj_ne gl11 (by decide : false ≠ true) glF_mem,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, zsmul_zero, add_zero, zero_add,
      ksign_false_left, ksign_false_right, ksign_true_true, one_smul, neg_one_smul]
    abel
  · rw [map_sub]
    change glF ⊗ₜ[ℤ] glE - glE ⊗ₜ[ℤ] glF = -(glE ⊗ₜ[ℤ] glF - glF ⊗ₜ[ℤ] glE)
    abel
  · intro h
    have hs_val : gl11.superCYBE (glE ⊗ₜ[ℤ] glF - glF ⊗ₜ[ℤ] glE) =
        tmul3 glI glF glE + tmul3 glI glE glF + tmul3 glE glI glF +
          tmul3 glF glI glE + tmul3 glE glF glI + tmul3 glF glE glI := by
      simp only [SuperAlg.superCYBE, map_sub, LinearMap.sub_apply,
        hs_EF_EF.1, hs_EF_EF.2.1, hs_EF_EF.2.2,
        hs_EF_FE.1, hs_EF_FE.2.1, hs_EF_FE.2.2,
        hs_FE_EF.1, hs_FE_EF.2.1, hs_FE_EF.2.2,
        hs_FE_FE.1, hs_FE_FE.2.1, hs_FE_FE.2.2,
        gl11_sbr_vals, ksign_false_left, ksign_false_right, ksign_true_true,
        tmul3, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
        zsmul_zero, one_smul, neg_one_smul]
      abel
    have hb_val : bracketCYBE gl11.sbr (glE ⊗ₜ[ℤ] glF - glF ⊗ₜ[ℤ] glE) =
        -(tmul3 glI glF glE + tmul3 glI glE glF) + (tmul3 glE glI glF + tmul3 glF glI glE) -
          (tmul3 glE glF glI + tmul3 glF glE glI) := by
      rw [bcybe_sub]
      simp only [gl11_sbr_vals, tmul3, TensorProduct.zero_tmul, TensorProduct.tmul_zero]
      abel
    have hsub := sub_eq_zero.mpr h
    rw [hs_val, hb_val] at hsub
    have hval : (tmul3 (K := ℤ) glI glF glE + tmul3 glI glE glF + tmul3 glE glI glF +
          tmul3 glF glI glE + tmul3 glE glF glI + tmul3 glF glE glI) -
        (-(tmul3 glI glF glE + tmul3 glI glE glF) + (tmul3 glE glI glF + tmul3 glF glI glE) -
          (tmul3 glE glF glI + tmul3 glF glE glI)) =
        (tmul3 glI glF glE + tmul3 glI glF glE) + (tmul3 glI glE glF + tmul3 glI glE glF) +
          (tmul3 glE glF glI + tmul3 glE glF glI) + (tmul3 glF glE glI + tmul3 glF glE glI) := by
      abel
    rw [hval] at hsub
    exact tmul3_w4_ne_zero (K := ℤ) (fun M => glCoord M) glCoord_add glCoord_smul
      glI glF glE glI glE glF glE glF glI glF glE glI 0 3 2 (by simp [glCoord, glI, glE, glF]) hsub

private theorem gl11_witnesses :
    let r1 := glE ⊗ₜ[ℤ] glF - glH ⊗ₜ[ℤ] glI
    let r2 := glE ⊗ₜ[ℤ] glF - glH ⊗ₜ[ℤ] glI + glH ⊗ₜ[ℤ] glH
    let r3 := glH ⊗ₜ[ℤ] glE + glE ⊗ₜ[ℤ] glH
    let r4 := glE ⊗ₜ[ℤ] glF - glF ⊗ₜ[ℤ] glE
    (gl11.superCYBE r1 = 0 ∧ bracketCYBE (ordBr (K := ℤ)) r1 ≠ 0) ∧
    (bracketCYBE (ordBr (K := ℤ)) r2 = 0 ∧ gl11.superCYBE r2 ≠ 0) ∧
    (gl11.superCYBE r3 = 0 ∧ bracketCYBE gl11.sbr r3 ≠ 0) ∧
    (gl11.superFlip r4 = r4 ∧ ordFlip r4 = -r4 ∧ gl11.superCYBE r4 ≠ bracketCYBE gl11.sbr r4) :=
  ⟨gl11_w1, gl11_w2, gl11_w3, gl11_w4⟩

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_249475_c2.main := by
  refine ⟨?_, ?_, gl11_witnesses⟩
  · intro K A _ _ _ S
    exact ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ ha hb hc hd he hf =>
        ⟨mul3_tmul3_homog S ha hb hc hd he hf, sbr3_tmul3_homog S ha hb hc hd he hf⟩,
      (sbr3_skew_jacobi S).1, (sbr3_skew_jacobi S).2,
      fun _ _ _ _ _ _ _ _ ha hb hd he => sbr3_cybe_terms S ha hb hd he,
      fun hodd r => even_reduction S hodd r⟩
  · intro K g U _ _ _ _ _ L S ι hι_mem hι_br pa pb pd pe a b d e ha hb hd he
    have ht := sbr3_cybe_terms S (hι_mem pa ha) (hι_mem pb hb) (hι_mem pd hd) (hι_mem pe he)
    rwa [hι_br a d, hι_br b d, hι_br b e] at ht
