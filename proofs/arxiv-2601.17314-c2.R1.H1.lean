import OMAReductions.R_arxiv_2601_17314_c2_R1

/-! Folkman-Bjorner EL-shelling and Hopf trace proof that (-1)^r mu_w(0, 1) is an honest W-character. -/

-- Credit: @Qwert-ly
-- Reduction arxiv-2601.17314-c2.R1 of Equivariant inverse Z-polynomials of matroids
-- Credit: @para1lel

/- We implement the Hopf trace argument on the dual of the Orlik-Solomon
presentation. A cochain and its coboundary must both vanish on dependent
words. Closure gives the flat grading. Each nontrivial principal ideal
has a contraction, so the graded traces satisfy Mobius inversion directly. -/

namespace OMA.WordTrace
noncomputable section

open Classical S_arxiv_2601_17314_c2

private lemma isBasis_perm_image {n : ℕ} (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (π : Equiv.Perm (Fin n)) (hπ : ∀ I : Set (Fin n), M.Indep I ↔ M.Indep (π '' I))
    {I X : Set (Fin n)} (hI : M.IsBasis I X) :
    M.IsBasis (π '' I) (π '' X) := by
  have hind : M.Indep (π '' I) := (hπ I).mp hI.indep
  have hsub : π '' I ⊆ π '' X := Set.image_mono hI.subset
  obtain ⟨J, hJ, hIJ⟩ := hind.subset_isBasis_of_subset hsub (by simp [hE])
  have hJpre_ind : M.Indep (π.symm '' J) := by
    refine (hπ (π.symm '' J)).mpr ?_
    have : π '' (π.symm '' J) = J := by
      ext x
      simp
    rw [this]
    exact hJ.indep
  have hJpre_sub : π.symm '' J ⊆ X := by
    rintro x ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hzy⟩ := hJ.subset hy
    rw [← hzy, Equiv.symm_apply_apply]
    exact hz
  have hI_sub : I ⊆ π.symm '' J := by
    intro x hx
    exact ⟨π x, hIJ ⟨x, hx, rfl⟩, Equiv.symm_apply_apply π x⟩
  have heq : I = π.symm '' J := hI.eq_of_subset_indep hJpre_ind hI_sub hJpre_sub
  have hJeq : π '' I = J := by
    rw [heq]
    ext x
    simp
  rw [hJeq]
  exact hJ

private lemma eRk_perm_image {n : ℕ} (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (π : Equiv.Perm (Fin n)) (hπ : ∀ I : Set (Fin n), M.Indep I ↔ M.Indep (π '' I))
    (X : Set (Fin n)) :
    M.eRk (π '' X) = M.eRk X := by
  obtain ⟨I, hI⟩ := M.exists_isBasis X (by simp [hE])
  have hI' := isBasis_perm_image M hE π hπ hI
  rw [← hI'.encard_eq_eRk, ← hI.encard_eq_eRk, π.injective.encard_image]

private lemma closure_perm_image {n : ℕ} (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (π : Equiv.Perm (Fin n)) (hπ : ∀ I : Set (Fin n), M.Indep I ↔ M.Indep (π '' I))
    (X : Set (Fin n)) :
    M.closure (π '' X) = π '' M.closure X := by
  obtain ⟨I, hI⟩ := M.exists_isBasis X (by simp [hE])
  have hI' := isBasis_perm_image M hE π hπ hI
  ext y
  rw [← hI'.closure_eq_closure, ← hI.closure_eq_closure]
  have hmem : y ∈ π '' M.closure I ↔ π.symm y ∈ M.closure I := by
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
    · intro h
      exact ⟨π.symm y, h, by simp⟩
  rw [hmem, hI'.indep.mem_closure_iff, hI.indep.mem_closure_iff,
      Matroid.dep_iff, Matroid.dep_iff, hE]
  simp only [Set.subset_univ, and_true]
  have hins : insert y (π '' I) = π '' insert (π.symm y) I := by
    ext z
    simp [eq_comm]
  rw [hins, ← hπ (insert (π.symm y) I)]
  have hmemI : y ∈ π '' I ↔ π.symm y ∈ I := by
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
    · intro h
      exact ⟨π.symm y, h, by simp⟩
  rw [hmemI]

private lemma topFlat_mem_fixedFlats {n : ℕ} (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (π : Equiv.Perm (Fin n)) :
    (Finset.univ : GroundSubset n) ∈ fixedFlats M π := by
  rw [fixedFlats, Finset.mem_filter]
  refine ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_, ?_⟩
  · rw [Finset.coe_univ, ← hE]
    exact M.ground_isFlat
  · ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact ⟨π.symm x, by simp⟩

private lemma fixedFlats_isFlat {n : ℕ} (M : Matroid (Fin n)) (π : Equiv.Perm (Fin n))
    {F : GroundSubset n} (hF : F ∈ fixedFlats M π) :
    M.IsFlat (F : Set (Fin n)) := by
  rw [fixedFlats, Finset.mem_filter] at hF
  exact hF.2.1

private lemma fixedFlats_image_eq {n : ℕ} (M : Matroid (Fin n)) (π : Equiv.Perm (Fin n))
    {F : GroundSubset n} (hF : F ∈ fixedFlats M π) :
    F.image π = F := by
  rw [fixedFlats, Finset.mem_filter] at hF
  exact hF.2.2

variable {n : ℕ} (M : Matroid (Fin n))

private abbrev Word (n : ℕ) := List (Fin n)
private abbrev Cochains (n : ℕ) := Word n → ℂ

private def letters (l : Word n) : Set (Fin n) := {x | x ∈ l}

private lemma letters_nil : letters ([] : Word n) = ∅ := by
  ext x
  simp [letters]

private lemma letters_cons (x : Fin n) (l : Word n) :
    letters (x :: l) = insert x (letters l) := by
  ext y
  simp [letters]

private lemma letters_map (π : Equiv.Perm (Fin n)) (l : Word n) :
    letters (l.map π) = π '' letters l := by
  ext x
  simp only [letters, Set.mem_ofPred_eq, List.mem_map, Set.mem_image]

private def flatOf (l : Word n) : GroundSubset n := (M.closure (letters l)).toFinset

private lemma coe_flatOf (l : Word n) :
    (flatOf M l : Set (Fin n)) = M.closure (letters l) := by
  simp [flatOf]

private lemma flatOf_le (hE : M.E = Set.univ) {B : GroundSubset n}
    (hB : M.IsFlat (B : Set (Fin n))) (l : Word n) :
    flatOf M l ⊆ B ↔ letters l ⊆ (B : Set (Fin n)) := by
  rw [← Finset.coe_subset, coe_flatOf]
  exact ⟨fun h => (M.subset_closure _ (by simp [hE])).trans h,
    fun h => (M.closure_subset_closure h).trans hB.closure.subset⟩

private def wt (x : Fin n) : ℂ := if M.eRk {x} = 0 then 0 else 1

private def coord (l : Word n) : Cochains n →ₗ[ℂ] ℂ :=
  LinearMap.proj (R := ℂ) (φ := fun _ : Word n => ℂ) l

private def face : Word n → Cochains n →ₗ[ℂ] ℂ
  | [] => 0
  | x :: l => wt M x • coord l -
      (face l).comp (LinearMap.funLeft ℂ ℂ (List.cons x))

private def d : Module.End ℂ (Cochains n) := LinearMap.pi (face M)

private lemma d_nil (f : Cochains n) : d M f [] = 0 := rfl

private lemma d_cons (f : Cochains n) (x : Fin n) (l : Word n) :
    d M f (x :: l) = wt M x * f l - d M (fun t => f (x :: t)) l := rfl

private lemma d_sq (f : Cochains n) (l : Word n) : d M (d M f) l = 0 := by
  induction l generalizing f with
  | nil => exact d_nil M _
  | cons x l ih =>
    have he : (fun t => d M f (x :: t)) = wt M x • f - d M (fun t => f (x :: t)) := by
      funext t
      exact d_cons M f x t
    rw [d_cons, he, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ih,
      sub_zero, sub_self]

private lemma d_local (l : Word n) (f g : Cochains n)
    (h : ∀ t : Word n, letters t ⊆ letters l → t.length + 1 = l.length → f t = g t) :
    d M f l = d M g l := by
  induction l generalizing f g with
  | nil => rw [d_nil, d_nil]
  | cons x l ih =>
    rw [d_cons, d_cons, h l (by rw [letters_cons]; exact Set.subset_insert _ _) rfl]
    congr 1
    apply ih
    intro t ht hl
    apply h
    · rw [letters_cons, letters_cons]
      exact Set.insert_subset_insert ht
    · exact congrArg Nat.succ hl

private def Bad (l : Word n) : Prop := M.eRk (letters l) < l.length

private lemma bad_cons {l : Word n} (h : Bad M l) (x : Fin n) : Bad M (x :: l) := by
  unfold Bad
  change M.eRk (letters (x :: l)) < (↑l.length.succ : ℕ∞)
  rw [letters_cons, Nat.cast_succ]
  exact lt_of_le_of_lt (M.eRk_insert_le_add_one _ _)
    ((ENat.add_lt_add_iff_right ENat.one_ne_top).mpr h)

private lemma rank_le (l : Word n) : M.eRk (letters l) ≤ l.length := by
  induction l with
  | nil => simp [letters_nil, M.eRk_empty]
  | cons x l ih =>
    change M.eRk (letters (x :: l)) ≤ (↑l.length.succ : ℕ∞)
    rw [letters_cons, Nat.cast_succ]
    exact (M.eRk_insert_le_add_one _ _).trans (add_le_add ih le_rfl)

private def space : Submodule ℂ (Cochains n) where
  carrier := {f | ∀ l, Bad M l → f l = 0 ∧ d M f l = 0}
  zero_mem' := by
    intro l _
    simp
  add_mem' := by
    intro f g hf hg l hl
    constructor
    · rw [Pi.add_apply, (hf l hl).1, (hg l hl).1, add_zero]
    · rw [map_add, Pi.add_apply, (hf l hl).2, (hg l hl).2, add_zero]
  smul_mem' := by
    intro c f hf l hl
    constructor
    · rw [Pi.smul_apply, (hf l hl).1, smul_zero]
    · rw [map_smul, Pi.smul_apply, (hf l hl).2, smul_zero]

private abbrev V := ↥(space M)

private lemma vanish (f : V M) (l : Word n) (h : Bad M l) :
    f.val l = 0 ∧ d M f.val l = 0 := f.property l h

private lemma finiteV : FiniteDimensional ℂ (V M) := by
  have hfin : M.eRank ≠ ⊤ := M.eRank_ne_top_iff.mpr inferInstance
  let I := {l : Word n | l.length ≤ M.eRank.toNat}
  have : Finite ↥I := List.finite_length_le (Fin n) M.eRank.toNat
  let res : V M →ₗ[ℂ] (↥I → ℂ) :=
    (LinearMap.funLeft ℂ ℂ (fun i : ↥I => i.val)).comp (space M).subtype
  apply FiniteDimensional.of_injective res
  intro f g h
  apply Subtype.ext
  funext l
  by_cases hl : l.length ≤ M.eRank.toNat
  · exact congrFun h ⟨l, hl⟩
  have hb : Bad M l := by
    have hlt := ENat.natCast_lt_natCast.mpr (lt_of_not_ge hl)
    rw [ENat.natCast_toNat hfin] at hlt
    exact lt_of_le_of_lt (M.eRk_le_eRank _) hlt
  exact (vanish M f l hb).1.trans (vanish M g l hb).1.symm

private def diff : Module.End ℂ (V M) :=
  (d M).restrict (p := space M) (q := space M) fun f hf l hl =>
    ⟨(hf l hl).2, d_sq M f l⟩

private def cone (x : Fin n) : Module.End ℂ (V M) :=
  (LinearMap.funLeft ℂ ℂ (List.cons x)).restrict (p := space M) (q := space M) (by
    intro f hf l hl
    have h := hf (x :: l) (bad_cons M hl x)
    refine ⟨h.1, ?_⟩
    have he := h.2
    rw [d_cons, (hf l hl).1, mul_zero, zero_sub, neg_eq_zero] at he
    exact he)

/- On a dependent word, every deletion supporting a nonzero value
has the same closure as the word. This makes every flat mask linear
on the space of cochains satisfying both vanishing conditions. -/

private def mask (a : GroundSubset n → ℂ) : Module.End ℂ (V M) :=
  let L : Module.End ℂ (Cochains n) :=
    LinearMap.pi fun l => a (flatOf M l) • coord l
  L.restrict (p := space M) (q := space M) (by
    intro f hf l hl
    constructor
    · change a (flatOf M l) * f l = 0
      rw [(hf l hl).1, mul_zero]
    · have he : d M (L f) l = d M (a (flatOf M l) • f) l := by
        apply d_local
        intro t ht htlen
        change a (flatOf M t) * f t = a (flatOf M l) * f t
        by_cases hb : Bad M t
        · rw [(hf t hb).1, mul_zero, mul_zero]
        have hr : M.eRk (letters l) ≤ M.eRk (letters t) := by
          unfold Bad at hl hb
          rw [← htlen, Nat.cast_add, Nat.cast_one, ENat.lt_natCast_add_one_iff] at hl
          exact hl.trans (le_of_not_gt hb)
        have hfin := M.isRkFinite_of_finite (Set.toFinite (letters t))
        have hc : flatOf M t = flatOf M l := by
          apply Finset.coe_injective
          rw [coe_flatOf, coe_flatOf]
          exact hfin.closure_eq_closure_of_subset_of_eRk_ge_eRk ht hr
        rw [hc]
      rw [he, map_smul, Pi.smul_apply, (hf l hl).2, smul_zero])

private def piece (C : GroundSubset n) : Module.End ℂ (V M) :=
  mask M fun F => if F = C then 1 else 0

private lemma piece_apply (C : GroundSubset n) (f : V M) (l : Word n) :
    (piece M C f).val l = if flatOf M l = C then f.val l else 0 := by
  change (if flatOf M l = C then (1 : ℂ) else 0) * f.val l = _
  simp only [ite_mul, one_mul, zero_mul]

private lemma piece_sq (C : GroundSubset n) : piece M C * piece M C = piece M C := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext l
  rw [Module.End.mul_apply, piece_apply, piece_apply]
  by_cases h : flatOf M l = C <;> simp [h]

private def below (B : GroundSubset n) : Module.End ℂ (V M) :=
  mask M fun F => if F ⊆ B then 1 else 0

private lemma below_apply (B : GroundSubset n) (f : V M) (l : Word n) :
    (below M B f).val l = if flatOf M l ⊆ B then f.val l else 0 := by
  change (if flatOf M l ⊆ B then (1 : ℂ) else 0) * f.val l = _
  simp only [ite_mul, one_mul, zero_mul]

private lemma contract (hE : M.E = Set.univ) {B : GroundSubset n}
    (hB : M.IsFlat (B : Set (Fin n))) {x : Fin n} (hx : x ∈ B) (hw : wt M x = 1) :
    (below M B * diff M) * cone M x + cone M x * (below M B * diff M) = below M B := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext l
  change (below M B (diff M (cone M x f))).val l +
    (below M B (diff M f)).val (x :: l) = _
  simp only [below_apply, flatOf_le M hE hB, letters_cons, Set.insert_subset_iff,
    and_iff_right (show x ∈ (B : Set (Fin n)) from hx)]
  by_cases hl : letters l ⊆ (B : Set (Fin n))
  · simp only [if_pos hl]
    change d M (fun t => f.val (x :: t)) l + d M f.val (x :: l) = f.val l
    rw [d_cons M f.val, hw, one_mul, add_comm, sub_add_cancel]
  · simp only [if_neg hl, add_zero]

variable (hE : M.E = Set.univ) (π : Equiv.Perm (Fin n))
  (hπ : ∀ I : Set (Fin n), M.Indep I ↔ M.Indep (π '' I))

include hE hπ in
private lemma d_map (f : Cochains n) (l : Word n) :
    d M (fun t => f (t.map π)) l = d M f (l.map π) := by
  induction l generalizing f with
  | nil => rw [d_nil, List.map_nil, d_nil]
  | cons x l ih =>
    have hx : wt M (π x) = wt M x := by
      have he := eRk_perm_image M hE π hπ {x}
      rw [Set.image_singleton] at he
      unfold wt
      rw [he]
    rw [List.map_cons, d_cons, d_cons, hx]
    exact congrArg (fun z => wt M x * f (l.map π) - z) (ih (fun t => f (π x :: t)))

private def pull (hE' : M.E = Set.univ) (p : Equiv.Perm (Fin n))
    (hp : ∀ I : Set (Fin n), M.Indep I ↔ M.Indep (p '' I)) : Module.End ℂ (V M) :=
  (LinearMap.funLeft ℂ ℂ (List.map p)).restrict (p := space M) (q := space M) (by
    intro f hf l hl
    have hb : Bad M (l.map p) := by
      unfold Bad
      rw [letters_map, eRk_perm_image M hE' p hp, List.length_map]
      exact hl
    refine ⟨(hf _ hb).1, ?_⟩
    exact (d_map M hE' p hp f l).trans (hf _ hb).2)

include hπ in
private lemma symm_indep (I : Set (Fin n)) : M.Indep I ↔ M.Indep (π.symm '' I) := by
  rw [hπ (π.symm '' I)]
  have he : π '' (π.symm '' I) = I := by
    ext x
    simp
  rw [he]

private def act (hE' : M.E = Set.univ) (p : Equiv.Perm (Fin n))
    (hp : ∀ I : Set (Fin n), M.Indep I ↔ M.Indep (p '' I)) : Module.End ℂ (V M) :=
  pull M hE' p.symm (symm_indep M p hp)

private lemma act_apply :
    ∀ (f : V M) (l : Word n), (act M hE π hπ f).val l = f.val (l.map π.symm) :=
  fun _ _ => rfl

include hE hπ in
private lemma flat_move (l : Word n) :
    (flatOf M (l.map π.symm)).image π = flatOf M l := by
  apply Finset.coe_injective
  rw [Finset.coe_image, coe_flatOf, coe_flatOf, ← closure_perm_image M hE π hπ, letters_map]
  have he : π '' (π.symm '' letters l) = letters l := by
    ext x
    simp
  rw [he]

include hE hπ in
private lemma move_le {B : GroundSubset n} (hB : B.image π = B) (l : Word n) :
    flatOf M (l.map π.symm) ⊆ B ↔ flatOf M l ⊆ B := by
  rw [← Finset.image_subset_image_iff π.injective, flat_move M hE π hπ, hB]

private def sign (C : GroundSubset n) : ℂ := (-1 : ℂ) ^ (M.eRk (C : Set (Fin n))).toNat

private def signed (B : GroundSubset n) (T : Module.End ℂ (V M)) : Module.End ℂ (V M) :=
  ∑ C ∈ B.powerset, sign M C • (piece M C * T)

private lemma signed_apply (B : GroundSubset n) (T : Module.End ℂ (V M))
    (f : V M) (l : Word n) :
    (signed M B T f).val l =
      if flatOf M l ⊆ B then (-1 : ℂ) ^ l.length * (T f).val l else 0 := by
  let ev : V M →ₗ[ℂ] ℂ := (coord l).comp (space M).subtype
  change ev (signed M B T f) = _
  unfold signed
  rw [LinearMap.sum_apply, map_sum]
  have he (C : GroundSubset n) :
      ev ((sign M C • (piece M C * T)) f) =
        if flatOf M l = C then sign M C * (T f).val l else 0 := by
    change sign M C * (piece M C (T f)).val l = _
    rw [piece_apply, mul_ite, mul_zero]
  simp only [he, Finset.sum_ite_eq, Finset.mem_powerset]
  by_cases hb : Bad M l
  · simp [(vanish M (T f) l hb).1]
  have hr : M.eRk (letters l) = l.length := le_antisymm (rank_le M l) (le_of_not_gt hb)
  rw [sign, coe_flatOf, M.eRk_closure_eq, hr, ENat.toNat_natCast]

private lemma below_signed (B : GroundSubset n) (T : Module.End ℂ (V M)) :
    below M B * signed M B T = signed M B T := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext l
  rw [Module.End.mul_apply, below_apply, signed_apply]
  by_cases h : flatOf M l ⊆ B <;> simp [h]

private lemma anti {B : GroundSubset n} (hB : B.image π = B) :
    signed M B (act M hE π hπ) * (below M B * diff M) =
      -((below M B * diff M) * signed M B (act M hE π hπ)) := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext l
  change (signed M B (act M hE π hπ) (below M B (diff M f))).val l =
    -(below M B (diff M (signed M B (act M hE π hπ) f))).val l
  rw [signed_apply, act_apply, below_apply, below_apply]
  simp only [move_le M hE π hπ hB]
  by_cases hl : flatOf M l ⊆ B
  · simp only [if_pos hl]
    have he : d M (signed M B (act M hE π hπ) f).val l =
        d M ((-((-1 : ℂ) ^ l.length)) • (act M hE π hπ f).val) l := by
      apply d_local
      intro t ht htlen
      have htB : flatOf M t ⊆ B := by
        refine Finset.Subset.trans ?_ hl
        rw [← Finset.coe_subset, coe_flatOf, coe_flatOf]
        exact M.closure_subset_closure ht
      rw [signed_apply, if_pos htB, Pi.smul_apply, smul_eq_mul, ← htlen, pow_succ,
        mul_neg_one, neg_neg]
    change (-1 : ℂ) ^ l.length * d M f.val (l.map π.symm) =
      -d M (signed M B (act M hE π hπ) f).val l
    rw [he, map_smul, Pi.smul_apply, smul_eq_mul, neg_mul, neg_neg]
    exact congrArg (fun z => (-1 : ℂ) ^ l.length * z)
      (d_map M hE π.symm (symm_indep M π hπ) f.val l).symm
  · simp only [if_neg hl, neg_zero]

private lemma hopf {U : Type} [AddCommGroup U] [Module ℂ U]
    (D H S P : Module.End ℂ U) (hc : D * H + H * D = P)
    (hs : P * S = S) (ha : S * D = -(D * S)) :
    LinearMap.trace ℂ U S = 0 := by
  have he : S = D * (H * S) - (H * S) * D := by
    rw [mul_assoc H S, ha, mul_neg, sub_neg_eq_add, ← mul_assoc, ← mul_assoc, ← add_mul, hc, hs]
  calc
    _ = LinearMap.trace ℂ U (D * (H * S) - (H * S) * D) := congrArg (LinearMap.trace ℂ U) he
    _ = 0 := by rw [map_sub, LinearMap.trace_mul_comm ℂ D, sub_self]

private lemma trace_zero {A B : GroundSubset n} (hA : (A : Set (Fin n)) = M.closure ∅)
    (hB : B ∈ fixedFlats M π) (hne : A ≠ B) :
    LinearMap.trace ℂ (V M) (signed M B (act M hE π hπ)) = 0 := by
  have hf := fixedFlats_isFlat M π hB
  have hx : ¬ B ⊆ A := by
    intro h
    apply hne
    refine Finset.Subset.antisymm ?_ h
    rw [← Finset.coe_subset, hA]
    exact (M.closure_subset_closure (Set.empty_subset _)).trans hf.closure.subset
  obtain ⟨x, hxB, hxA⟩ := Finset.not_subset.mp hx
  have hw : wt M x = 1 := by
    have hx' : x ∈ M.E \ M.closure ∅ := ⟨by simp [hE], by rw [← hA]; exact hxA⟩
    have hr := Matroid.eRk_insert_eq_add_one hx'
    rw [insert_empty_eq, M.eRk_empty, zero_add] at hr
    simp [wt, hr]
  exact hopf _ _ _ _ (contract M hE hf hxB hw) (below_signed M B _)
    (anti M hE π hπ (fixedFlats_image_eq M π hB))

/- The degree zero component is generated by evaluation at the empty word. -/

private def unitWord : Cochains n := fun l => if l = [] then 1 else 0

private lemma unit_mem : unitWord ∈ space M := by
  intro l hl
  cases l with
  | nil =>
    unfold Bad at hl
    simp [letters_nil, M.eRk_empty] at hl
  | cons x t =>
    have he : (fun s : Word n => unitWord (x :: s)) = 0 := by
      funext s
      simp [unitWord]
    refine ⟨by simp [unitWord], ?_⟩
    rw [d_cons, he, map_zero, Pi.zero_apply, sub_zero]
    cases t with
    | nil =>
      unfold Bad at hl
      change M.eRk (letters [x]) < (↑(1 : ℕ) : ℕ∞) at hl
      rw [letters_cons, letters_nil, insert_empty_eq, Nat.cast_one] at hl
      have hr : M.eRk {x} = 0 := Order.lt_one_iff.mp hl
      simp [wt, hr]
    | cons y s => simp [unitWord]

private lemma trace_bottom {A : GroundSubset n} (hA : (A : Set (Fin n)) = M.closure ∅) :
    LinearMap.trace ℂ (V M) (signed M A (act M hE π hπ)) = 1 := by
  have : FiniteDimensional ℂ (V M) := finiteV M
  let ev : V M →ₗ[ℂ] ℂ := (coord []).comp (space M).subtype
  let u : V M := ⟨unitWord, unit_mem M⟩
  have he : signed M A (act M hE π hπ) = ev.smulRight u := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext l
    rw [signed_apply, LinearMap.smulRight_apply]
    change _ = f.val [] * unitWord l
    cases l with
    | nil =>
      have ha : flatOf M [] = A := by
        apply Finset.coe_injective
        rw [coe_flatOf, letters_nil, hA]
      rw [act_apply, ha]
      simp [unitWord]
    | cons x t =>
      have hz : unitWord (x :: t) = 0 := by simp [unitWord]
      rw [hz, mul_zero]
      split
      · rename_i hs
        have hr := M.eRk_mono (Finset.coe_subset.mpr hs)
        rw [coe_flatOf, hA, M.eRk_closure_eq, M.eRk_closure_eq, M.eRk_empty] at hr
        have hb : Bad M (x :: t) := lt_of_le_of_lt hr (by simp)
        rw [(vanish M _ _ hb).1, mul_zero]
      · rfl
  rw [he, LinearMap.trace_smulRight]
  change unitWord ([] : Word n) = 1
  simp [unitWord]

private def value (T : Module.End ℂ (V M)) (C : GroundSubset n) : ℂ :=
  sign M C * LinearMap.trace ℂ (V M) (piece M C * T)

private lemma trace_missing {C : GroundSubset n} (hc : C ∉ fixedFlats M π) :
    value M (act M hE π hπ) C = 0 := by
  have he : (piece M C * act M hE π hπ) * piece M C = 0 := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext l
    change (piece M C (act M hE π hπ (piece M C f))).val l = 0
    rw [piece_apply, act_apply, piece_apply]
    by_cases hl : flatOf M l = C
    · have hn : flatOf M (l.map π.symm) ≠ C := by
        intro ht
        apply hc
        rw [fixedFlats, Finset.mem_filter]
        refine ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_, ?_⟩
        · rw [← hl, coe_flatOf]
          exact M.isFlat_closure _
        · exact (congrArg (fun F : GroundSubset n => F.image π) ht.symm).trans
            ((flat_move M hE π hπ l).trans hl)
      rw [if_pos hl, if_neg hn]
    · rw [if_neg hl]
  have ht := LinearMap.trace_mul_comm ℂ (piece M C * act M hE π hπ) (piece M C)
  rw [he, map_zero, ← mul_assoc, piece_sq] at ht
  rw [value, ← ht, mul_zero]

private lemma mem_interval {L : Finset (GroundSubset n)} {A B C : GroundSubset n} :
    C ∈ fixedInterval L A B ↔ C ∈ L ∧ A ⊆ C ∧ C ⊆ B := by
  simp [fixedInterval]

private lemma fixed_sum {A : GroundSubset n} (hA : (A : Set (Fin n)) = M.closure ∅)
    (B : GroundSubset n) :
    (∑ C ∈ fixedInterval (fixedFlats M π) A B, value M (act M hE π hπ) C) =
      LinearMap.trace ℂ (V M) (signed M B (act M hE π hπ)) := by
  unfold signed
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]
  change _ = ∑ C ∈ B.powerset, value M (act M hE π hπ) C
  apply Finset.sum_subset
  · intro C hC
    exact Finset.mem_powerset.mpr (mem_interval.mp hC).2.2
  intro C hC hn
  apply trace_missing
  intro hf
  apply hn
  refine mem_interval.mpr ⟨hf, ?_, Finset.mem_powerset.mp hC⟩
  rw [← Finset.coe_subset, hA]
  exact (M.closure_subset_closure (Set.empty_subset _)).trans
    (fixedFlats_isFlat M π hf).closure.subset

private lemma unique_row (L : Finset (GroundSubset n)) (A : GroundSubset n)
    (f g : GroundSubset n → ℂ)
    (h : ∀ B ∈ L, A ⊆ B →
      (∑ C ∈ fixedInterval L A B, f C) = ∑ C ∈ fixedInterval L A B, g C)
    (B : GroundSubset n) (hB : B ∈ L) (hle : A ⊆ B) : f B = g B := by
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    have hb : B ∈ fixedInterval L A B := mem_interval.mpr ⟨hB, hle, Finset.Subset.rfl⟩
    have he := h B hB hle
    rw [← Finset.add_sum_erase _ f hb, ← Finset.add_sum_erase _ g hb] at he
    have hs : (∑ C ∈ (fixedInterval L A B).erase B, f C) =
        ∑ C ∈ (fixedInterval L A B).erase B, g C := by
      apply Finset.sum_congr rfl
      intro C hc
      obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hc
      obtain ⟨hcL, hac, hcb⟩ := mem_interval.mp hm
      exact ih C ⟨hcb, fun hbc => hne (Finset.Subset.antisymm hcb hbc)⟩ hcL hac
    rw [hs] at he
    exact add_right_cancel he

private lemma top_trace {A : GroundSubset n} (hA : (A : Set (Fin n)) = M.closure ∅)
    (μ : GroundSubset n → GroundSubset n → ℂ)
    (hμ : ∀ X Y, X ∈ fixedFlats M π → Y ∈ fixedFlats M π → X ⊆ Y →
      (∑ C ∈ fixedInterval (fixedFlats M π) X Y, μ X C) = if X = Y then 1 else 0) :
    LinearMap.trace ℂ (V M) (piece M Finset.univ * act M hE π hπ) =
      (-1 : ℂ) ^ M.eRank.toNat * μ A Finset.univ := by
  have ha : A ∈ fixedFlats M π := by
    rw [fixedFlats, Finset.mem_filter]
    refine ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_, ?_⟩
    · rw [hA]
      exact M.isFlat_closure _
    · apply Finset.coe_injective
      rw [Finset.coe_image, hA, ← closure_perm_image M hE π hπ, Set.image_empty]
  have he : μ A Finset.univ = value M (act M hE π hπ) Finset.univ := by
    refine unique_row (fixedFlats M π) A (μ A) (value M (act M hE π hπ)) ?_ Finset.univ
      (topFlat_mem_fixedFlats M hE π) (Finset.subset_univ _)
    intro B hb hl
    rw [hμ A B ha hb hl, fixed_sum M hE π hπ hA]
    split
    · rename_i heq
      subst B
      exact (trace_bottom M hE π hπ hA).symm
    · rename_i hne
      exact (trace_zero M hE π hπ hA hb hne).symm
  rw [he, value, sign, Finset.coe_univ, ← hE, M.eRk_ground, ← mul_assoc, ← mul_pow,
    neg_mul_neg, one_mul, one_pow, one_mul]

private lemma honest_projector {W U : Type} [Group W] [AddCommGroup U] [Module ℂ U]
    [FiniteDimensional ℂ U] (P : Module.End ℂ U)
    (T : W →* Module.End ℂ U) (ht : ∀ w, P * (T w * P) = T w * P) :
    IsHonestCharacter (fun w => LinearMap.trace ℂ U (P * T w)) := by
  let S := LinearMap.range P
  let R : W →* Module.End ℂ (↥S) :=
    { toFun := fun w => (T w).restrict (p := S) (q := S) (by
        rintro y ⟨x, rfl⟩
        exact ⟨T w (P x), DFunLike.congr_fun (ht w) x⟩)
      map_one' := by
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        change T 1 x.val = x.val
        rw [map_one, Module.End.one_apply]
      map_mul' := by
        intro a b
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        change T (a * b) x.val = T a (T b x.val)
        rw [map_mul, Module.End.mul_apply] }
  let b := Module.finBasis ℂ (↥S)
  let F : W →* Matrix (Fin (Module.finrank ℂ (↥S))) (Fin (Module.finrank ℂ (↥S))) ℂ :=
    { toFun := fun w => LinearMap.toMatrix b b (R w)
      map_one' := by rw [map_one, LinearMap.toMatrix_one]
      map_mul' := by intro x y; rw [map_mul, LinearMap.toMatrix_mul] }
  refine ⟨_, F.toHomUnits, ?_⟩
  intro w
  change Matrix.trace (LinearMap.toMatrix b b (R w)) = LinearMap.trace ℂ U (P * T w)
  rw [← LinearMap.trace_eq_matrix_trace]
  have he : R w = (P.rangeRestrict.comp (T w)).comp S.subtype := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change T w x.val = P (T w x.val)
    obtain ⟨y, hy⟩ := x.property
    rw [← hy]
    exact (DFunLike.congr_fun (ht w) y).symm
  rw [he]
  exact LinearMap.trace_comp_comm' S.subtype (P.rangeRestrict.comp (T w))

private lemma stable :
    piece M Finset.univ * (act M hE π hπ * piece M Finset.univ) =
      act M hE π hπ * piece M Finset.univ := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext l
  change (piece M Finset.univ (act M hE π hπ (piece M Finset.univ f))).val l =
    (act M hE π hπ (piece M Finset.univ f)).val l
  rw [piece_apply, act_apply, piece_apply]
  by_cases hl : flatOf M l = Finset.univ
  · rw [if_pos hl]
  have hn : flatOf M (l.map π.symm) ≠ Finset.univ := by
    intro hm
    apply hl
    rw [← flat_move M hE π hπ l, hm, Finset.image_univ_equiv]
  rw [if_neg hl, if_neg hn]

private theorem proveH1 : R_arxiv_2601_17314_c2_R1.H1 := by
  intro W _ _ k N hN _ σ hσ μ hμ A hA
  have : FiniteDimensional ℂ (V N) := finiteV N
  let T : W →* Module.End ℂ (V N) :=
    { toFun := fun w => act N hN (σ w) (hσ w)
      map_one' := by
        apply LinearMap.ext
        intro f
        apply Subtype.ext
        funext l
        change f.val (l.map (σ 1).symm) = f.val l
        rw [map_one]
        change f.val (l.map id) = f.val l
        rw [List.map_id]
      map_mul' := by
        intro a b
        apply LinearMap.ext
        intro f
        apply Subtype.ext
        funext l
        change f.val (l.map (σ (a * b)).symm) =
          f.val ((l.map (σ a).symm).map (σ b).symm)
        rw [map_mul]
        change f.val (l.map ((σ b).symm ∘ (σ a).symm)) = _
        rw [List.map_map] }
  obtain ⟨m, ρ, hρ⟩ := honest_projector (piece N Finset.univ) T
    (fun w => stable N hN (σ w) (hσ w))
  refine ⟨m, ρ, fun w => (hρ w).trans ?_⟩
  exact top_trace N hN (σ w) (hσ w) hA (μ w) (hμ w)

end
end OMA.WordTrace

theorem OMA.solution : OMA.R_arxiv_2601_17314_c2_R1.H1 := by
  exact OMA.WordTrace.proveH1
