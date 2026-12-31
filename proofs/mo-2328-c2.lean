import OMAStatements.S_mo_2328_c2

open OMA.S_mo_2328_c2

namespace MO2328C2

section Helpers

variable {R : Type} [Ring R]

/-- A finite filtration of `M` whose successive quotients satisfy predicate `P`. -/
private def HasChain (M : Type) [AddCommGroup M] [Module R M]
    (P : ∀ (Q : Type) [AddCommGroup Q] [Module R Q], Prop) : Prop :=
  ∃ (n : ℕ) (F : Fin (n + 1) → Submodule R M),
    F 0 = ⊥ ∧ F (Fin.last n) = ⊤ ∧
    ∀ i : Fin n, F i.castSucc ≤ F i.succ ∧
      P (F i.succ ⧸ (F i.castSucc).comap (F i.succ).subtype)

private lemma hasChain_of_subsingleton {M : Type} [AddCommGroup M] [Module R M] [Subsingleton M]
    (P : ∀ (Q : Type) [AddCommGroup Q] [Module R Q], Prop) : HasChain (R := R) M P :=
  ⟨0, fun _ => ⊥, rfl, Subsingleton.elim _ _, fun i => i.elim0⟩

private lemma hasChain_congr {M N : Type} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]
    {P : ∀ (Q : Type) [AddCommGroup Q] [Module R Q], Prop}
    (hP : ∀ {A B : Type} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B],
      (A ≃ₗ[R] B) → P A → P B)
    (e : M ≃ₗ[R] N) (hM : HasChain (R := R) M P) : HasChain (R := R) N P := by
  rcases hM with ⟨n, F, h0, htop, hstep⟩
  refine ⟨n, fun i => (F i).map e.toLinearMap, ?_, ?_, ?_⟩
  · simp [h0]
  · dsimp only; rw [htop, Submodule.map_top, LinearEquiv.range]
  · intro i
    have hle := (hstep i).1
    refine ⟨Submodule.map_mono hle, ?_⟩
    let φ : F i.succ →ₗ[R] (F i.succ).map e.toLinearMap :=
      (e.toLinearMap.domRestrict (F i.succ)).codRestrict ((F i.succ).map e.toLinearMap)
        fun x => ⟨x.val, x.property, rfl⟩
    have hφ_surj : Function.Surjective φ := by
      rintro ⟨y, hy⟩
      rcases hy with ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
    have hφ_inj : Function.Injective φ := by
      intro x y hxy
      exact Subtype.ext (e.injective (congrArg Subtype.val hxy))
    let eSub : F i.succ ≃ₗ[R] (F i.succ).map e.toLinearMap :=
      LinearEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
    have hmap : ((F i.castSucc).comap (F i.succ).subtype).map eSub.toLinearMap =
        ((F i.castSucc).map e.toLinearMap).comap ((F i.succ).map e.toLinearMap).subtype := by
      ext ⟨y, hy⟩
      constructor
      · rintro ⟨⟨x, hx⟩, hxm, heq⟩
        have hyx : e x = y := congrArg Subtype.val heq
        exact ⟨x, hxm, hyx⟩
      · rintro ⟨x, hxm, hyx⟩
        have hx : x ∈ F i.succ := hle hxm
        exact ⟨⟨x, hx⟩, hxm, Subtype.ext hyx⟩
    refine hP ?_ (hstep i).2
    let qMap : F i.succ →ₗ[R]
        ((F i.succ).map e.toLinearMap ⧸
          ((F i.castSucc).map e.toLinearMap).comap ((F i.succ).map e.toLinearMap).subtype) :=
      (Submodule.mkQ _).comp eSub.toLinearMap
    have hker : LinearMap.ker qMap = (F i.castSucc).comap (F i.succ).subtype := by
      ext x
      simp only [qMap, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply]
      constructor
      · rintro ⟨x', hx', heq⟩
        show x.val ∈ F i.castSucc
        have heq' : x' = x.val := e.injective heq
        exact heq' ▸ hx'
      · intro hx
        exact ⟨x.val, hx, rfl⟩
    have hsurj : Function.Surjective qMap := (Submodule.mkQ_surjective _).comp eSub.surjective
    exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (qMap.quotKerEquivOfSurjective hsurj)

private noncomputable def quot_iso_of_sub_eq {M : Type} [AddCommGroup M] [Module R M]
    {T : Submodule R M} {A B : Submodule R (M ⧸ T)} (hle : A ≤ B) :
    ((B.comap T.mkQ) ⧸ (A.comap T.mkQ).comap (B.comap T.mkQ).subtype) ≃ₗ[R]
      (B ⧸ A.comap B.subtype) := by
  let f : B.comap T.mkQ →ₗ[R] (B ⧸ A.comap B.subtype) :=
    (Submodule.mkQ _).comp
      ((T.mkQ.domRestrict (B.comap T.mkQ)).codRestrict B fun x => x.property)
  have hsurj : Function.Surjective f := by
    intro q
    obtain ⟨⟨b, hb⟩, rfl⟩ := Submodule.mkQ_surjective _ q
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective T b
    exact ⟨⟨x, hb⟩, rfl⟩
  have hker : LinearMap.ker f = (A.comap T.mkQ).comap (B.comap T.mkQ).subtype := by
    ext x
    simp only [f, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply]
    rfl
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (f.quotKerEquivOfSurjective hsurj)

private lemma hasChain_prepend {M : Type} [AddCommGroup M] [Module R M]
    {P : ∀ (Q : Type) [AddCommGroup Q] [Module R Q], Prop}
    (hP : ∀ {A B : Type} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B],
      (A ≃ₗ[R] B) → P A → P B)
    (T : Submodule R M) (hT : P T) (hQ : HasChain (R := R) (M ⧸ T) P) :
    HasChain (R := R) M P := by
  rcases hQ with ⟨n, F, h0, htop, hstep⟩
  let G : Fin (n + 2) → Submodule R M :=
    Fin.cases ⊥ (fun i => (F i).comap T.mkQ)
  refine ⟨n + 1, G, rfl, ?_, ?_⟩
  · change (F (Fin.last n)).comap T.mkQ = ⊤
    simp [htop]
  · intro i
    refine Fin.cases ?_ ?_ i
    · refine ⟨bot_le, ?_⟩
      change P ((F 0).comap T.mkQ ⧸ (⊥ : Submodule R M).comap ((F 0).comap T.mkQ).subtype)
      have hF0 : (F 0).comap T.mkQ = T := by
        rw [h0]; ext x; simp
      have hbot : (⊥ : Submodule R M).comap ((F 0).comap T.mkQ).subtype = ⊥ := by
        ext x; simp only [Submodule.mem_comap, Submodule.subtype_apply, Submodule.mem_bot,
          ZeroMemClass.coe_eq_zero]
      exact hP ((LinearEquiv.ofEq T _ hF0.symm).trans (Submodule.quotEquivOfEqBot _ hbot).symm) hT
    · intro j
      have hle := (hstep j).1
      refine ⟨Submodule.comap_mono hle, ?_⟩
      exact hP (quot_iso_of_sub_eq hle).symm (hstep j).2

private lemma isCompl_iff_injective_surjective_ker {M : Type} [AddCommGroup M] [Module R M]
    {N L : Submodule R M} : IsCompl N L ↔ N ⊓ L = ⊥ ∧ N ⊔ L = ⊤ :=
  ⟨fun h => ⟨h.inf_eq_bot, h.sup_eq_top⟩, fun ⟨h1, h2⟩ => ⟨disjoint_iff.mpr h1, codisjoint_iff.mpr h2⟩⟩

private lemma ext_split_of_noChain (hsplit : NonIsoSimpleExtSplit R)
    {S : Type} [AddCommGroup S] [Module R S] [IsSimpleModule R S] :
    ∀ (m : ℕ) (K : Type) [AddCommGroup K] [Module R K]
      (F : Fin (m + 1) → Submodule R K),
      F 0 = ⊥ → F (Fin.last m) = ⊤ →
      (∀ i : Fin m, F i.castSucc ≤ F i.succ ∧
        ∃ (_ : IsSimpleModule R (F i.succ ⧸ (F i.castSucc).comap (F i.succ).subtype)),
          ¬ Nonempty ((F i.succ ⧸ (F i.castSucc).comap (F i.succ).subtype) ≃ₗ[R] S)) →
      ∀ (M' : Type) [AddCommGroup M'] [Module R M']
        (p : M' →ₗ[R] K), Function.Surjective p → Nonempty (LinearMap.ker p ≃ₗ[R] S) →
        ∃ L : Submodule R M', IsCompl (LinearMap.ker p) L := by
  intro m
  induction m with
  | zero =>
    intro K _ _ F h0 htop _ M' _ _ p _ _
    have hK : Subsingleton K :=
      ⟨fun a b => by
        have ha : a ∈ (⊥ : Submodule R K) := (h0.symm.trans htop).symm ▸ trivial
        have hb : b ∈ (⊥ : Submodule R K) := (h0.symm.trans htop).symm ▸ trivial
        rw [Submodule.mem_bot] at ha hb
        exact ha.trans hb.symm⟩
    have hker : LinearMap.ker p = ⊤ := by
      ext x; simp [Subsingleton.elim (p x) 0]
    exact ⟨⊥, by rw [hker]; exact isCompl_top_bot⟩
  | succ k ih =>
    intro K _ _ F h0 htop hstep M' _ _ p hpsurj ⟨eS⟩
    have hF1_step := hstep 0
    have hF1_le : F 0 ≤ F 1 := hF1_step.1
    rcases hF1_step.2 with ⟨hT0_simple, hT0_notiso⟩
    let T : Submodule R K := F 1
    have hbot0 : (F 0).comap T.subtype = ⊥ := by
      rw [h0]; ext x; simp only [Submodule.mem_comap, Submodule.subtype_apply, Submodule.mem_bot,
        ZeroMemClass.coe_eq_zero]
    let eT : T ≃ₗ[R] (T ⧸ (F 0).comap T.subtype) := (Submodule.quotEquivOfEqBot _ hbot0).symm
    have hT_simple : IsSimpleModule R T := @IsSimpleModule.congr _ _ _ _ _ _ _ _ eT hT0_simple
    have hT_notiso : ¬ Nonempty (T ≃ₗ[R] S) := fun ⟨e⟩ => hT0_notiso ⟨eT.symm.trans e⟩
    have hS_notiso_T : ¬ Nonempty (S ≃ₗ[R] T) := fun ⟨e⟩ => hT_notiso ⟨e.symm⟩
    -- Pull back T to E = p⁻¹(T)
    let E : Submodule R M' := T.comap p
    let i : S →ₗ[R] E :=
      ((LinearMap.ker p).subtype.comp eS.symm.toLinearMap).codRestrict E fun s => by
        show p (eS.symm s).val ∈ T
        have : p (eS.symm s).val = 0 := (eS.symm s).property
        rw [this]; exact T.zero_mem
    let pE : E →ₗ[R] T := (p.domRestrict E).codRestrict T fun x => x.property
    have hi_inj : Function.Injective i := by
      intro s₁ s₂ h
      have : (eS.symm s₁).val = (eS.symm s₂).val := congrArg (fun x : E => x.val) h
      exact eS.symm.injective (Subtype.ext this)
    have hpE_surj : Function.Surjective pE := by
      rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := hpsurj y
      exact ⟨⟨x, hy⟩, rfl⟩
    have hkerE : LinearMap.ker pE = LinearMap.range i := by
      ext ⟨x, hx⟩
      constructor
      · intro hpx
        have h0x : p x = 0 := congrArg Subtype.val hpx
        refine ⟨eS ⟨x, h0x⟩, Subtype.ext ?_⟩
        simp [i]
      · rintro ⟨s, hs⟩
        have hxs : x = (eS.symm s).val := (congrArg Subtype.val hs).symm
        exact Subtype.ext (by show p x = 0; rw [hxs]; exact (eS.symm s).property)
    obtain ⟨s, hs⟩ := hsplit S E T inferInstance hT_simple hS_notiso_T i pE hi_inj hpE_surj hkerE
    -- Lift image of s to T' ≤ M'
    let T' : Submodule R M' := (LinearMap.range s).map E.subtype
    have hinf_ker_T' : LinearMap.ker p ⊓ T' = ⊥ := by
      ext x
      constructor
      · rintro ⟨hxk, ⟨⟨y, hy⟩, ⟨t, ht⟩, rfl⟩⟩
        have hpt : p (s t).val = t.val := congrArg Subtype.val (LinearMap.congr_fun hs t)
        have hys : (s t).val = y := congrArg Subtype.val ht
        have ht0 : t = 0 := Subtype.ext (by rw [← hpt, hys]; exact hxk)
        subst ht0
        simp only [map_zero] at ht
        have : y = 0 := (congrArg Subtype.val ht).symm
        simp [this]
      · intro hx; simp at hx; subst hx; exact ⟨zero_mem _, zero_mem _⟩
    have hsup_ker_T' : LinearMap.ker p ⊔ T' = E := by
      apply le_antisymm
      · refine sup_le (fun x hx => ?_) (by rintro _ ⟨y, _, rfl⟩; exact y.property)
        show p x ∈ T; simp [LinearMap.mem_ker.mp hx]
      · intro x hx
        let y : E := ⟨x, hx⟩
        let t : T := pE y
        have hdiff : x - (s t).val ∈ LinearMap.ker p := by
          show p (x - (s t).val) = 0
          rw [map_sub]
          have hpt : p (s t).val = t.val := congrArg Subtype.val (LinearMap.congr_fun hs t)
          rw [hpt]; change p x - p x = 0; exact sub_self _
        have hs_mem : (s t).val ∈ T' := ⟨s t, ⟨t, rfl⟩, rfl⟩
        rw [show x = (x - (s t).val) + (s t).val by abel]
        exact Submodule.add_mem_sup hdiff hs_mem
    -- Pass to M' / T' → K / T
    let qMap : M' ⧸ T' →ₗ[R] K ⧸ T :=
      Submodule.mapQ T' T p fun x hx => by
        rcases hx with ⟨y, _, rfl⟩
        exact y.property
    have hq_surj : Function.Surjective qMap := by
      intro z
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective T z
      obtain ⟨x, rfl⟩ := hpsurj y
      exact ⟨Submodule.Quotient.mk x, rfl⟩
    have hker_q_iso : Nonempty (LinearMap.ker qMap ≃ₗ[R] S) := by
      let φ : LinearMap.ker p →ₗ[R] LinearMap.ker qMap :=
        ((Submodule.mkQ T').domRestrict (LinearMap.ker p)).codRestrict (LinearMap.ker qMap)
          fun x => by
            show qMap (Submodule.Quotient.mk x.val) = 0
            change Submodule.Quotient.mk (p x.val) = 0
            have hx0 : p x.val = 0 := x.property
            rw [hx0]; rfl
      have hφ_inj : Function.Injective φ := by
        intro x y hxy
        have hmem : x.val - y.val ∈ T' := (Submodule.Quotient.eq T').mp (congrArg Subtype.val hxy)
        have hk : x.val - y.val ∈ LinearMap.ker p := sub_mem x.property y.property
        have : x.val - y.val ∈ LinearMap.ker p ⊓ T' := ⟨hk, hmem⟩
        rw [hinf_ker_T'] at this
        exact Subtype.ext (sub_eq_zero.mp (Submodule.mem_bot R |>.mp this))
      have hφ_surj : Function.Surjective φ := by
        rintro ⟨z, hz⟩
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective T' z
        have hpx : p x ∈ T := (Submodule.Quotient.mk_eq_zero T).mp hz
        have hxE : x ∈ E := hpx
        rw [← hsup_ker_T'] at hxE
        rcases Submodule.mem_sup.mp hxE with ⟨a, ha, b, hb, rfl⟩
        refine ⟨⟨a, ha⟩, Subtype.ext ?_⟩
        change Submodule.Quotient.mk a = Submodule.Quotient.mk (a + b)
        exact (Submodule.Quotient.eq T').mpr (by simpa using neg_mem hb)
      exact ⟨(LinearEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩).symm.trans eS⟩
    -- Build chain on K / T of length k
    let G : Fin (k + 1) → Submodule R (K ⧸ T) := fun i => (F i.succ).map T.mkQ
    have hG0 : G 0 = ⊥ := by
      change (F 1).map T.mkQ = ⊥
      ext z; simp [T, Submodule.Quotient.mk_eq_zero]
    have hGtop : G (Fin.last k) = ⊤ := by
      change (F (Fin.last (k + 1))).map T.mkQ = ⊤
      rw [htop, Submodule.map_top]; exact LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective T)
    have hGstep : ∀ i : Fin k, G i.castSucc ≤ G i.succ ∧
        ∃ (_ : IsSimpleModule R (G i.succ ⧸ (G i.castSucc).comap (G i.succ).subtype)),
          ¬ Nonempty ((G i.succ ⧸ (G i.castSucc).comap (G i.succ).subtype) ≃ₗ[R] S) := by
      intro i
      have hFi_le : F i.succ.castSucc ≤ F i.succ.succ := (hstep i.succ).1
      rcases (hstep i.succ).2 with ⟨hsimp, hnotiso⟩
      have hT_le_i : T ≤ F i.succ.castSucc := by
        have hmono : ∀ j : Fin (k + 1), T ≤ F j.succ := by
          intro j; induction j using Fin.induction with
          | zero => exact le_rfl
          | succ j ihj => exact le_trans ihj (hstep j.succ).1
        have heq_idx : i.castSucc.succ = i.succ.castSucc := by ext; simp
        exact heq_idx ▸ hmono i.castSucc
      have hT_le_i1 : T ≤ F i.succ.succ := le_trans hT_le_i hFi_le
      have hcomap_i : (G i.castSucc).comap T.mkQ = F i.succ.castSucc := by
        ext x; simp only [G, Submodule.mem_comap, Submodule.mem_map, Submodule.mkQ_apply]
        constructor
        · rintro ⟨y, hy, hyx⟩
          have : x - y ∈ T := (Submodule.Quotient.eq T).mp hyx.symm
          have : x = y + (x - y) := by abel
          rw [this]; exact add_mem hy (hT_le_i ‹_›)
        · intro hx; exact ⟨x, hx, rfl⟩
      have hcomap_i1 : (G i.succ).comap T.mkQ = F i.succ.succ := by
        ext x; simp only [G, Submodule.mem_comap, Submodule.mem_map, Submodule.mkQ_apply]
        constructor
        · rintro ⟨y, hy, hyx⟩
          have : x - y ∈ T := (Submodule.Quotient.eq T).mp hyx.symm
          have : x = y + (x - y) := by abel
          rw [this]; exact add_mem hy (hT_le_i1 ‹_›)
        · intro hx; exact ⟨x, hx, rfl⟩
      have hGle : G i.castSucc ≤ G i.succ := Submodule.map_mono hFi_le
      refine ⟨hGle, ?_⟩
      let eIso : (F i.succ.succ ⧸ (F i.succ.castSucc).comap (F i.succ.succ).subtype) ≃ₗ[R]
          (G i.succ ⧸ (G i.castSucc).comap (G i.succ).subtype) :=
        let eEq := LinearEquiv.ofEq (F i.succ.succ) ((G i.succ).comap T.mkQ) hcomap_i1.symm
        let f : F i.succ.succ →ₗ[R] (G i.succ ⧸ (G i.castSucc).comap (G i.succ).subtype) :=
          (Submodule.mkQ _).comp
            ((T.mkQ.domRestrict (F i.succ.succ)).codRestrict (G i.succ) fun x => ⟨x.val, x.property, rfl⟩)
        have hfsurj : Function.Surjective f := by
          intro q
          obtain ⟨⟨b, hb⟩, rfl⟩ := Submodule.mkQ_surjective _ q
          rcases hb with ⟨x, hx, rfl⟩
          exact ⟨⟨x, hx⟩, rfl⟩
        have hfker : LinearMap.ker f = (F i.succ.castSucc).comap (F i.succ.succ).subtype := by
          ext ⟨x, hx⟩
          simp only [f, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
            Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply]
          have : (T.mkQ x ∈ G i.castSucc) ↔ x ∈ F i.succ.castSucc := by
            change x ∈ (G i.castSucc).comap T.mkQ ↔ x ∈ F i.succ.castSucc
            rw [hcomap_i]
          exact this
        (Submodule.quotEquivOfEq _ _ hfker.symm).trans (f.quotKerEquivOfSurjective hfsurj)
      exact ⟨IsSimpleModule.congr eIso.symm, fun ⟨e⟩ => hnotiso ⟨eIso.trans e⟩⟩
    obtain ⟨Lbar, hLbar⟩ := ih (K ⧸ T) G hG0 hGtop hGstep (M' ⧸ T') qMap hq_surj hker_q_iso
    let L : Submodule R M' := Lbar.comap T'.mkQ
    refine ⟨L, isCompl_iff_injective_surjective_ker.mpr ⟨?_, ?_⟩⟩
    · ext x
      constructor
      · rintro ⟨hxk, hxL⟩
        have hq0 : Submodule.Quotient.mk (p := T') x ∈ LinearMap.ker qMap := by
          change Submodule.Quotient.mk (p x) = 0
          have : p x = 0 := hxk
          rw [this]; rfl
        have hboth : Submodule.Quotient.mk (p := T') x ∈ LinearMap.ker qMap ⊓ Lbar := ⟨hq0, hxL⟩
        rw [hLbar.inf_eq_bot] at hboth
        have hxT' : x ∈ T' := (Submodule.Quotient.mk_eq_zero T').mp hboth
        have : x ∈ LinearMap.ker p ⊓ T' := ⟨hxk, hxT'⟩
        rwa [hinf_ker_T'] at this
      · intro hx; simp at hx; subst hx; exact ⟨zero_mem _, zero_mem _⟩
    · apply eq_top_iff.mpr
      intro x _
      have htop_bar : Submodule.Quotient.mk (p := T') x ∈ LinearMap.ker qMap ⊔ Lbar := by
        rw [hLbar.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp htop_bar with ⟨a, ha, b, hb, hab⟩
      obtain ⟨xa, rfl⟩ := Submodule.mkQ_surjective T' a
      obtain ⟨xb, rfl⟩ := Submodule.mkQ_surjective T' b
      have hpxa : p xa ∈ T := (Submodule.Quotient.mk_eq_zero T).mp ha
      have hxaE : xa ∈ E := hpxa
      rw [← hsup_ker_T'] at hxaE
      rcases Submodule.mem_sup.mp hxaE with ⟨u, hu, v, hv, rfl⟩
      have hdiff_T' : x - (u + v + xb) ∈ T' := (Submodule.Quotient.eq T').mp hab.symm
      have hxb_L : xb ∈ L := hb
      have hv_L : v ∈ L := by
        show Submodule.Quotient.mk (p := T') v ∈ Lbar
        rw [(Submodule.Quotient.mk_eq_zero T').mpr hv]; exact Lbar.zero_mem
      have hd_L : x - (u + v + xb) ∈ L := by
        show Submodule.Quotient.mk (p := T') (x - (u + v + xb)) ∈ Lbar
        rw [(Submodule.Quotient.mk_eq_zero T').mpr hdiff_T']; exact Lbar.zero_mem
      rw [show x = u + (v + xb + (x - (u + v + xb))) by abel]
      exact Submodule.add_mem_sup hu (add_mem (add_mem hv_L hxb_L) hd_L)

private lemma exists_simple_le {M : Type} [AddCommGroup M] [Module R M]
    (hfin : IsFiniteLength R M) [Nontrivial M] :
    ∃ T : Submodule R M, IsSimpleModule R T := by
  have ⟨_, hArt⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp hfin
  haveI := hArt
  obtain ⟨T, hT⟩ := (wellFounded_lt : WellFounded ((· < ·) : Submodule R M → Submodule R M → Prop)).has_min
    {N : Submodule R M | N ≠ ⊥} ⟨⊤, top_ne_bot⟩
  refine ⟨T, isSimpleModule_iff_isAtom.mpr ⟨hT.1, fun N hNT => ?_⟩⟩
  by_contra hN
  exact hT.2 N hN hNT

private lemma exists_coatom_of_nontrivial {M : Type} [AddCommGroup M] [Module R M]
    (hfin : IsFiniteLength R M) [Nontrivial M] :
    ∃ N : Submodule R M, IsCoatom N := by
  have ⟨hNoeth, _⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp hfin
  haveI := hNoeth
  obtain ⟨N, hN⟩ := (wellFounded_gt : WellFounded ((· > ·) : Submodule R M → Submodule R M → Prop)).has_min
    {N : Submodule R M | N ≠ ⊤} ⟨⊥, bot_ne_top⟩
  refine ⟨N, hN.1, fun L hNL => ?_⟩
  by_contra hL
  exact hN.2 L hL hNL

private lemma length_quot_simple_lt {M : Type} [AddCommGroup M] [Module R M]
    (hfin : IsFiniteLength R M) (T : Submodule R M) [IsSimpleModule R T] :
    (Module.length R (M ⧸ T)).toNat < (Module.length R M).toNat := by
  have ⟨hNoeth, hArt⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp hfin
  haveI := hNoeth; haveI := hArt
  have hlt := Submodule.length_quotient_lt T (by
    intro h; exact (IsSimpleModule.nontrivial R T).exists_pair_ne |> fun ⟨a, b, hab⟩ => by
      have ha : a.val = 0 := by rw [← Submodule.mem_bot R, ← h]; exact a.property
      have hb : b.val = 0 := by rw [← Submodule.mem_bot R, ← h]; exact b.property
      exact hab (Subtype.ext (ha.trans hb.symm)))
  have htop : Module.length R M ≠ ⊤ := Module.length_ne_top_iff.mpr hfin
  cases hm : Module.length R M with
  | top => exact (htop hm).elim
  | coe n =>
    cases hq : Module.length R (M ⧸ T) with
    | top => rw [hm, hq] at hlt; simp at hlt
    | coe k => rw [hm, hq] at hlt; exact_mod_cast hlt

private lemma decomp_of_nonIsoSplit (hsplit : NonIsoSimpleExtSplit R)
    {S : Type} [AddCommGroup S] [Module R S] [IsSimpleModule R S] :
    ∀ (n : ℕ) (M : Type) [AddCommGroup M] [Module R M],
      IsFiniteLength R M → (Module.length R M).toNat = n →
      ∃ H K : Submodule R M, IsCompl H K ∧
        HasChain (R := R) H (fun Q _ _ => Nonempty (Q ≃ₗ[R] S)) ∧
        HasChain (R := R) K (fun Q _ _ =>
          ∃ (_ : IsSimpleModule R Q), ¬ Nonempty (Q ≃ₗ[R] S)) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro M _ _ hfin hn
    by_cases hnt : Nontrivial M
    · haveI := hnt
      obtain ⟨T, hT⟩ := exists_simple_le hfin
      haveI := hT
      have hlt : (Module.length R (M ⧸ T)).toNat < n := hn ▸ length_quot_simple_lt hfin T
      have hfinQ : IsFiniteLength R (M ⧸ T) := Module.length_ne_top_iff.mp (by
        have ⟨hNoeth, hArt⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp hfin
        haveI := hNoeth; haveI := hArt
        exact ne_top_of_lt (Submodule.length_quotient_lt T (by
          intro h; have := (IsSimpleModule.nontrivial R T).exists_pair_ne
          rcases this with ⟨a, b, hab⟩
          exact hab (Subtype.ext (by
            have ha : a.val = 0 := by
              have : a.val ∈ (⊥ : Submodule R M) := h ▸ a.property
              simpa using this
            have hb : b.val = 0 := by
              have : b.val ∈ (⊥ : Submodule R M) := h ▸ b.property
              simpa using this
            exact ha.trans hb.symm)))))
      obtain ⟨Hbar, Kbar, hcompl_bar, hHchain, hKchain⟩ :=
        ih _ hlt (M ⧸ T) hfinQ rfl
      by_cases hTS : Nonempty (T ≃ₗ[R] S)
      · rcases hTS with ⟨eTS⟩
        let M' : Submodule R M := Kbar.comap T.mkQ
        let p : M' →ₗ[R] Kbar := (T.mkQ.domRestrict M').codRestrict Kbar fun x => x.property
        have hpsurj : Function.Surjective p := by
          rintro ⟨y, hy⟩
          obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective T y
          exact ⟨⟨x, hy⟩, rfl⟩
        have hkerp : Nonempty (LinearMap.ker p ≃ₗ[R] S) := by
          have hker_eq : LinearMap.ker p = T.comap M'.subtype := by
            ext x; rw [LinearMap.mem_ker, Subtype.ext_iff]
            change T.mkQ x.val = 0 ↔ x.val ∈ T
            exact Submodule.Quotient.mk_eq_zero T
          have hT_le : T ≤ M' := fun x hx => by
            show T.mkQ x ∈ Kbar
            rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero T).mpr hx]; exact Kbar.zero_mem
          let e1 : LinearMap.ker p ≃ₗ[R] T :=
            LinearEquiv.ofBijective
              ((M'.subtype.domRestrict (LinearMap.ker p)).codRestrict T fun x =>
                (SetLike.ext_iff.mp hker_eq x.val).mp x.property)
              ⟨fun x y h => Subtype.ext (Subtype.ext (congrArg (fun t : T => t.val) h)),
               fun ⟨t, ht⟩ => ⟨⟨⟨t, hT_le ht⟩,
                 (SetLike.ext_iff.mp hker_eq ⟨t, hT_le ht⟩).mpr ht⟩, rfl⟩⟩
          exact ⟨e1.trans eTS⟩
        rcases hKchain with ⟨m, F, h0, htop, hstep⟩
        obtain ⟨L', hL'⟩ := ext_split_of_noChain hsplit m Kbar F h0 htop hstep M' p hpsurj hkerp
        let H : Submodule R M := Hbar.comap T.mkQ
        let K : Submodule R M := L'.map M'.subtype
        have hT_le_H : T ≤ H := fun x hx => by
          show T.mkQ x ∈ Hbar
          rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero T).mpr hx]; exact Hbar.zero_mem
        have hT_le_M' : T ≤ M' := fun x hx => by
          show T.mkQ x ∈ Kbar
          rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero T).mpr hx]; exact Kbar.zero_mem
        have hHK_compl : IsCompl H K := isCompl_iff_injective_surjective_ker.mpr ⟨by
          ext x; constructor
          · rintro ⟨hxH, ⟨y, hyL', rfl⟩⟩
            have hyK : T.mkQ y.val ∈ Kbar := y.property
            have hboth : T.mkQ y.val ∈ Hbar ⊓ Kbar := ⟨hxH, hyK⟩
            rw [hcompl_bar.inf_eq_bot] at hboth
            have hyker : y ∈ LinearMap.ker p := Subtype.ext hboth
            have : y ∈ LinearMap.ker p ⊓ L' := ⟨hyker, hyL'⟩
            rw [hL'.inf_eq_bot] at this
            simp at this; exact congrArg Subtype.val this
          · intro hx; simp at hx; subst hx; exact ⟨zero_mem _, zero_mem _⟩, by
          apply eq_top_iff.mpr; intro x _
          have hbar : T.mkQ x ∈ Hbar ⊔ Kbar := by rw [hcompl_bar.sup_eq_top]; trivial
          rcases Submodule.mem_sup.mp hbar with ⟨a, ha, b, hb, hab⟩
          obtain ⟨xa, rfl⟩ := Submodule.mkQ_surjective T a
          obtain ⟨xb, rfl⟩ := Submodule.mkQ_surjective T b
          have hxbM' : xb ∈ M' := hb
          have hsup_y : (⟨xb, hxbM'⟩ : M') ∈ LinearMap.ker p ⊔ L' := by
            rw [hL'.sup_eq_top]; trivial
          rcases Submodule.mem_sup.mp hsup_y with ⟨u, hu, v, hv, huv⟩
          have huT : u.val ∈ T := (Submodule.Quotient.mk_eq_zero T).mp (congrArg Subtype.val hu)
          have hdiffT : x - (xa + u.val + v.val) ∈ T := (Submodule.Quotient.eq T).mp (by
            have : T.mkQ (u.val + v.val) = T.mkQ xb := congrArg (T.mkQ ∘ Subtype.val) huv
            change T.mkQ x = T.mkQ (xa + u.val + v.val)
            rw [add_assoc, map_add, this, ← hab])
          rw [show x = (xa + u.val + (x - (xa + u.val + v.val))) + v.val by abel]
          exact Submodule.add_mem_sup
            (add_mem (add_mem ha (hT_le_H huT)) (hT_le_H hdiffT)) ⟨v, hv, rfl⟩⟩
        have hH_chain' : HasChain (R := R) H (fun Q _ _ => Nonempty (Q ≃ₗ[R] S)) := by
          let TH : Submodule R H := T.comap H.subtype
          let eTH : TH ≃ₗ[R] S :=
            (LinearEquiv.ofBijective ((H.subtype.domRestrict TH).codRestrict T fun x => x.property)
              ⟨fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun t : T => t.val) h)),
               fun ⟨t, ht⟩ => ⟨⟨⟨t, hT_le_H ht⟩, ht⟩, rfl⟩⟩).trans eTS
          let eQ : (H ⧸ TH) ≃ₗ[R] Hbar := by
            let f : H →ₗ[R] Hbar := (T.mkQ.domRestrict H).codRestrict Hbar fun x => x.property
            have hfs : Function.Surjective f := fun ⟨y, hy⟩ =>
              let ⟨x, hx⟩ := Submodule.mkQ_surjective T y
              ⟨⟨x, show T.mkQ x ∈ Hbar by rw [Submodule.mkQ_apply] at hx; rw [Submodule.mkQ_apply, hx]; exact hy⟩, Subtype.ext hx⟩
            have hfk : LinearMap.ker f = TH := by
              ext x; rw [LinearMap.mem_ker, Subtype.ext_iff]
              change T.mkQ x.val = 0 ↔ x.val ∈ T
              exact Submodule.Quotient.mk_eq_zero T
            exact (Submodule.quotEquivOfEq _ _ hfk.symm).trans (f.quotKerEquivOfSurjective hfs)
          exact hasChain_prepend (fun e ⟨f⟩ => ⟨e.symm.trans f⟩) TH ⟨eTH⟩
            (hasChain_congr (fun e ⟨f⟩ => ⟨e.symm.trans f⟩) eQ.symm hHchain)
        have hK_chain' : HasChain (R := R) K (fun Q _ _ =>
            ∃ (_ : IsSimpleModule R Q), ¬ Nonempty (Q ≃ₗ[R] S)) := by
          let eK : K ≃ₗ[R] Kbar := by
            let f : K →ₗ[R] Kbar := (T.mkQ.domRestrict K).codRestrict Kbar fun ⟨x, hx⟩ => by
              rcases hx with ⟨y, _, rfl⟩; exact y.property
            have hfi : Function.Injective f := by
              intro ⟨x, hx⟩ ⟨y, hy⟩ hxy
              have hxyK : x - y ∈ K := sub_mem hx hy
              have hxyH : x - y ∈ H := by
                show T.mkQ (x - y) ∈ Hbar
                have h0xy : T.mkQ x = T.mkQ y := congrArg Subtype.val hxy
                rw [map_sub, h0xy, sub_self]; exact Hbar.zero_mem
              have : x - y ∈ H ⊓ K := ⟨hxyH, hxyK⟩
              rw [hHK_compl.inf_eq_bot] at this
              exact Subtype.ext (sub_eq_zero.mp this)
            have hfs : Function.Surjective f := by
              rintro ⟨b, hb⟩
              obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective T b
              have hxM' : x ∈ M' := hb
              have hsup_y : (⟨x, hxM'⟩ : M') ∈ LinearMap.ker p ⊔ L' := by
                rw [hL'.sup_eq_top]; trivial
              rcases Submodule.mem_sup.mp hsup_y with ⟨u, hu, v, hv, huv⟩
              refine ⟨⟨v.val, ⟨v, hv, rfl⟩⟩, Subtype.ext ?_⟩
              have hu0 : T.mkQ u.val = 0 := congrArg Subtype.val hu
              have : T.mkQ (u.val + v.val) = T.mkQ x := congrArg (T.mkQ ∘ Subtype.val) huv
              rw [map_add, hu0, zero_add] at this; exact this
            exact LinearEquiv.ofBijective f ⟨hfi, hfs⟩
          exact hasChain_congr
            (fun e ⟨hs, hni⟩ => ⟨IsSimpleModule.congr e.symm, fun ⟨g⟩ => hni ⟨e.trans g⟩⟩)
            eK.symm ⟨m, F, h0, htop, hstep⟩
        exact ⟨H, K, hHK_compl, hH_chain', hK_chain'⟩
      · -- Case T ≇ S: flip roles, apply ext_split_of_noChain to (T, Hbar)!
        let M' : Submodule R M := Hbar.comap T.mkQ
        let p : M' →ₗ[R] Hbar := (T.mkQ.domRestrict M').codRestrict Hbar fun x => x.property
        have hpsurj : Function.Surjective p := by
          rintro ⟨y, hy⟩
          obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective T y
          exact ⟨⟨x, hy⟩, rfl⟩
        have hkerp : Nonempty (LinearMap.ker p ≃ₗ[R] T) := by
          have hker_eq : LinearMap.ker p = T.comap M'.subtype := by
            ext x; rw [LinearMap.mem_ker, Subtype.ext_iff]
            change T.mkQ x.val = 0 ↔ x.val ∈ T
            exact Submodule.Quotient.mk_eq_zero T
          have hT_le : T ≤ M' := fun x hx => by
            show T.mkQ x ∈ Hbar
            rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero T).mpr hx]; exact Hbar.zero_mem
          exact ⟨LinearEquiv.ofBijective
            ((M'.subtype.domRestrict (LinearMap.ker p)).codRestrict T fun x =>
              (SetLike.ext_iff.mp hker_eq x.val).mp x.property)
            ⟨fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun t : T => t.val) h)),
             fun ⟨t, ht⟩ => ⟨⟨⟨t, hT_le ht⟩,
               (SetLike.ext_iff.mp hker_eq ⟨t, hT_le ht⟩).mpr ht⟩, rfl⟩⟩⟩
        rcases hHchain with ⟨m, F, h0, htop, hstep⟩
        obtain ⟨L', hL'⟩ := ext_split_of_noChain hsplit m Hbar F h0 htop
          (fun i =>
            let ⟨hle, ⟨e⟩⟩ := hstep i
            ⟨hle, IsSimpleModule.congr e, fun ⟨e'⟩ => hTS ⟨e'.symm.trans e⟩⟩)
          M' p hpsurj hkerp
        let H : Submodule R M := L'.map M'.subtype
        let K : Submodule R M := Kbar.comap T.mkQ
        have hT_le_K : T ≤ K := fun x hx => by
          show T.mkQ x ∈ Kbar
          rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero T).mpr hx]; exact Kbar.zero_mem
        have hHK_compl : IsCompl H K := isCompl_iff_injective_surjective_ker.mpr ⟨by
          ext x; constructor
          · rintro ⟨⟨y, hyL', rfl⟩, hxK⟩
            have hyH : T.mkQ y.val ∈ Hbar := y.property
            have hboth : T.mkQ y.val ∈ Hbar ⊓ Kbar := ⟨hyH, hxK⟩
            rw [hcompl_bar.inf_eq_bot] at hboth
            have hyker : y ∈ LinearMap.ker p := Subtype.ext hboth
            have : y ∈ LinearMap.ker p ⊓ L' := ⟨hyker, hyL'⟩
            rw [hL'.inf_eq_bot] at this
            simp at this; exact congrArg Subtype.val this
          · intro hx; simp at hx; subst hx; exact ⟨zero_mem _, zero_mem _⟩, by
          apply eq_top_iff.mpr; intro x _
          have hbar : T.mkQ x ∈ Hbar ⊔ Kbar := by rw [hcompl_bar.sup_eq_top]; trivial
          rcases Submodule.mem_sup.mp hbar with ⟨a, ha, b, hb, hab⟩
          obtain ⟨xa, rfl⟩ := Submodule.mkQ_surjective T a
          obtain ⟨xb, rfl⟩ := Submodule.mkQ_surjective T b
          have hxaM' : xa ∈ M' := ha
          have hsup_y : (⟨xa, hxaM'⟩ : M') ∈ LinearMap.ker p ⊔ L' := by
            rw [hL'.sup_eq_top]; trivial
          rcases Submodule.mem_sup.mp hsup_y with ⟨u, hu, v, hv, huv⟩
          have huT : u.val ∈ T := (Submodule.Quotient.mk_eq_zero T).mp (congrArg Subtype.val hu)
          have hdiffT : x - (v.val + (u.val + xb)) ∈ T := (Submodule.Quotient.eq T).mp (by
            have : T.mkQ (u.val + v.val) = T.mkQ xa := congrArg (T.mkQ ∘ Subtype.val) huv
            change T.mkQ x = T.mkQ ((u.val + v.val) + xb)
            rw [map_add, this, ← hab]) |> fun h => by
              convert h using 1; abel
          rw [show x = v.val + (u.val + xb + (x - (v.val + (u.val + xb)))) by abel]
          exact Submodule.add_mem_sup ⟨v, hv, rfl⟩
            (add_mem (add_mem (hT_le_K huT) hb) (hT_le_K hdiffT))⟩
        have hH_chain' : HasChain (R := R) H (fun Q _ _ => Nonempty (Q ≃ₗ[R] S)) := by
          let eH : H ≃ₗ[R] Hbar := by
            let f : H →ₗ[R] Hbar := (T.mkQ.domRestrict H).codRestrict Hbar fun ⟨x, hx⟩ => by
              rcases hx with ⟨y, _, rfl⟩; exact y.property
            have hfi : Function.Injective f := by
              intro ⟨x, hx⟩ ⟨y, hy⟩ hxy
              have hxyH : x - y ∈ H := sub_mem hx hy
              have hxyK : x - y ∈ K := by
                show T.mkQ (x - y) ∈ Kbar
                have h0xy : T.mkQ x = T.mkQ y := congrArg Subtype.val hxy
                rw [map_sub, h0xy, sub_self]; exact Kbar.zero_mem
              have : x - y ∈ H ⊓ K := ⟨hxyH, hxyK⟩
              rw [hHK_compl.inf_eq_bot] at this
              exact Subtype.ext (sub_eq_zero.mp this)
            have hfs : Function.Surjective f := by
              rintro ⟨a, ha⟩
              obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective T a
              have hsup_y : (⟨x, ha⟩ : M') ∈ LinearMap.ker p ⊔ L' := by
                rw [hL'.sup_eq_top]; trivial
              rcases Submodule.mem_sup.mp hsup_y with ⟨u, hu, v, hv, huv⟩
              refine ⟨⟨v.val, ⟨v, hv, rfl⟩⟩, Subtype.ext ?_⟩
              have hu0 : T.mkQ u.val = 0 := congrArg Subtype.val hu
              have : T.mkQ (u.val + v.val) = T.mkQ x := congrArg (T.mkQ ∘ Subtype.val) huv
              rw [map_add, hu0, zero_add] at this; exact this
            exact LinearEquiv.ofBijective f ⟨hfi, hfs⟩
          exact hasChain_congr (fun e ⟨f⟩ => ⟨e.symm.trans f⟩) eH.symm ⟨m, F, h0, htop, hstep⟩
        have hK_chain' : HasChain (R := R) K (fun Q _ _ =>
            ∃ (_ : IsSimpleModule R Q), ¬ Nonempty (Q ≃ₗ[R] S)) := by
          let TK : Submodule R K := T.comap K.subtype
          let eTK : TK ≃ₗ[R] T :=
            LinearEquiv.ofBijective ((K.subtype.domRestrict TK).codRestrict T fun x => x.property)
              ⟨fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun t : T => t.val) h)),
               fun ⟨t, ht⟩ => ⟨⟨⟨t, hT_le_K ht⟩, ht⟩, rfl⟩⟩
          let eQ : (K ⧸ TK) ≃ₗ[R] Kbar := by
            let f : K →ₗ[R] Kbar := (T.mkQ.domRestrict K).codRestrict Kbar fun x => x.property
            have hfs : Function.Surjective f := fun ⟨y, hy⟩ =>
              let ⟨x, hx⟩ := Submodule.mkQ_surjective T y
              ⟨⟨x, show T.mkQ x ∈ Kbar by rw [Submodule.mkQ_apply] at hx; rw [Submodule.mkQ_apply, hx]; exact hy⟩, Subtype.ext hx⟩
            have hfk : LinearMap.ker f = TK := by
              ext x; rw [LinearMap.mem_ker, Subtype.ext_iff]
              change T.mkQ x.val = 0 ↔ x.val ∈ T
              exact Submodule.Quotient.mk_eq_zero T
            exact (Submodule.quotEquivOfEq _ _ hfk.symm).trans (f.quotKerEquivOfSurjective hfs)
          exact hasChain_prepend
            (fun e ⟨hs, hni⟩ => ⟨IsSimpleModule.congr e.symm, fun ⟨g⟩ => hni ⟨e.trans g⟩⟩)
            TK ⟨IsSimpleModule.congr eTK, fun ⟨g⟩ => hTS ⟨eTK.symm.trans g⟩⟩
            (hasChain_congr
              (fun e ⟨hs, hni⟩ => ⟨IsSimpleModule.congr e.symm, fun ⟨g⟩ => hni ⟨e.trans g⟩⟩)
              eQ.symm hKchain)
        exact ⟨H, K, hHK_compl, hH_chain', hK_chain'⟩
    · haveI : Subsingleton M := not_nontrivial_iff_subsingleton.mp hnt
      exact ⟨⊥, ⊥, ⟨disjoint_iff.mpr (Subsingleton.elim _ _), codisjoint_iff.mpr (Subsingleton.elim _ _)⟩,
        hasChain_of_subsingleton _, hasChain_of_subsingleton _⟩

private lemma not_noChain_of_simple_le {M : Type} [AddCommGroup M] [Module R M]
    {S : Type} [AddCommGroup S] [Module R S] [IsSimpleModule R S]
    (T : Submodule R M) [IsSimpleModule R T] (eTS : T ≃ₗ[R] S)
    (hno : HasChain (R := R) M (fun Q _ _ =>
      ∃ (_ : IsSimpleModule R Q), ¬ Nonempty (Q ≃ₗ[R] S))) : False := by
  classical
  rcases hno with ⟨m, F, h0, htop, hstep⟩
  have hex : ∃ i : ℕ, ∃ hi : i < m + 1, T ≤ F ⟨i, hi⟩ := ⟨m, Nat.lt_succ_self m, by
    change T ≤ F (Fin.last m); rw [htop]; exact le_top⟩
  let i := Nat.find hex
  have hi_spec : ∃ hi : i < m + 1, T ≤ F ⟨i, hi⟩ := Nat.find_spec hex
  rcases hi_spec with ⟨hi_lt, hle_i⟩
  have hi_pos : 0 < i := by
    by_contra hiz
    have hi0 : i = 0 := by omega
    have hTbot : T ≤ ⊥ := by
      have : F ⟨i, hi_lt⟩ = ⊥ := by rw [show (⟨i, hi_lt⟩ : Fin (m + 1)) = 0 from Fin.ext hi0, h0]
      exact this ▸ hle_i
    obtain ⟨a, b, hab⟩ := (IsSimpleModule.nontrivial R T).exists_pair_ne
    have ha : a.val = 0 := by simpa using hTbot a.property
    have hb : b.val = 0 := by simpa using hTbot b.property
    exact hab (Subtype.ext (ha.trans hb.symm))
  let j : Fin m := ⟨i - 1, by omega⟩
  have hjs : j.succ = ⟨i, hi_lt⟩ := Fin.ext (by dsimp [j]; omega)
  have hnot_le_j : ¬ T ≤ F j.castSucc := fun hle =>
    Nat.find_min hex (show i - 1 < i by omega) ⟨by omega, hle⟩
  rcases hstep j with ⟨_, hQsimp, hQnotiso⟩
  let φ : T →ₗ[R] (F j.succ ⧸ (F j.castSucc).comap (F j.succ).subtype) :=
    (Submodule.mkQ _).comp (Submodule.inclusion (hjs ▸ hle_i))
  have hφ_ne : φ ≠ 0 := by
    intro hz
    apply hnot_le_j
    intro t ht
    have : φ ⟨t, ht⟩ = 0 := LinearMap.congr_fun hz ⟨t, ht⟩
    simpa [φ, Submodule.Quotient.mk_eq_zero] using this
  have hbij := LinearMap.bijective_of_ne_zero hφ_ne
  exact hQnotiso ⟨(LinearEquiv.ofBijective φ hbij).symm.trans eTS⟩

private lemma coatom_iso_of_allChain {M : Type} [AddCommGroup M] [Module R M]
    {S : Type} [AddCommGroup S] [Module R S] [IsSimpleModule R S]
    (N : Submodule R M) (hN : IsCoatom N)
    (hall : HasChain (R := R) M (fun Q _ _ => Nonempty (Q ≃ₗ[R] S))) :
    Nonempty ((M ⧸ N) ≃ₗ[R] S) := by
  classical
  rcases hall with ⟨m, F, h0, htop, hstep⟩
  have hex : ∃ i : ℕ, ∃ hi : i < m + 1, ¬ F ⟨i, hi⟩ ≤ N := ⟨m, Nat.lt_succ_self m, by
    change ¬ F (Fin.last m) ≤ N; rw [htop]; intro h; exact hN.1 (top_unique h)⟩
  let i := Nat.find hex
  rcases Nat.find_spec hex with ⟨hi_lt, hnot_i⟩
  have hi_pos : 0 < i := by
    by_contra hiz
    have hi0 : i = 0 := by omega
    exact hnot_i (by
      rw [show (⟨i, hi_lt⟩ : Fin (m + 1)) = 0 from Fin.ext hi0, h0]; exact bot_le)
  let j : Fin m := ⟨i - 1, by omega⟩
  have hjs : j.succ = ⟨i, hi_lt⟩ := Fin.ext (by dsimp [j]; omega)
  have hle_j : F j.castSucc ≤ N := by
    by_contra hnot
    exact Nat.find_min hex (show i - 1 < i by omega) ⟨by omega, hnot⟩
  rcases hstep j with ⟨_, ⟨eQS⟩⟩
  haveI : IsSimpleModule R (M ⧸ N) := isSimpleModule_iff_isCoatom.mpr hN
  haveI : IsSimpleModule R (F j.succ ⧸ (F j.castSucc).comap (F j.succ).subtype) :=
    IsSimpleModule.congr eQS
  let φ : (F j.succ ⧸ (F j.castSucc).comap (F j.succ).subtype) →ₗ[R] (M ⧸ N) :=
    Submodule.liftQ _ (N.mkQ.comp (F j.succ).subtype) fun x hx => by
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, Submodule.subtype_apply]
      exact hle_j hx
  have hφ_ne : φ ≠ 0 := by
    intro hz
    apply hnot_i
    intro x hx
    have hx' : x ∈ F j.succ := hjs.symm ▸ hx
    have : φ (Submodule.Quotient.mk ⟨x, hx'⟩) = 0 := LinearMap.congr_fun hz _
    simpa [φ, Submodule.Quotient.mk_eq_zero] using this
  have hbij := LinearMap.bijective_of_ne_zero hφ_ne
  exact ⟨(LinearEquiv.ofBijective φ hbij).symm.trans eQS⟩

private lemma csl_of_nonIsoSplit (hsplit : NonIsoSimpleExtSplit R) : FiniteLengthCSL R := by
  intro M _ _ hfin ⟨hnt, hdiv⟩
  haveI := hnt
  obtain ⟨S, hS⟩ := exists_simple_le hfin
  haveI := hS
  obtain ⟨H, K, hcompl, hHchain, hKchain⟩ :=
    decomp_of_nonIsoSplit hsplit (S := S) (Module.length R M).toNat M hfin rfl
  have hH_ne : H ≠ ⊥ := by
    intro hHbot
    have hKtop : K = ⊤ := by simpa [hHbot] using hcompl.sup_eq_top
    have hMno : HasChain (R := R) M (fun Q _ _ =>
        ∃ (_ : IsSimpleModule R Q), ¬ Nonempty (Q ≃ₗ[R] S)) :=
      hasChain_congr (fun e ⟨hs, hni⟩ => ⟨IsSimpleModule.congr e.symm, fun ⟨g⟩ => hni ⟨e.trans g⟩⟩)
        (LinearEquiv.ofTop K hKtop) hKchain
    exact not_noChain_of_simple_le S (LinearEquiv.refl R S) hMno
  have hK_bot : K = ⊥ := by
    by_contra hKne
    let proj : M →ₗ[R] M := H.subtype.comp (Submodule.linearProjOfIsCompl H K hcompl)
    have hproj_ne : proj ≠ 0 := by
      intro hz
      apply hH_ne
      ext x; constructor
      · intro hx
        have hpx : proj x = x := by
          change (Submodule.linearProjOfIsCompl H K hcompl x).val = x
          exact congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_left hcompl ⟨x, hx⟩)
        have hx0 : x = 0 := hpx.symm.trans (LinearMap.congr_fun hz x)
        rw [hx0]; exact Submodule.zero_mem _
      · intro hx; simp at hx; subst hx; exact H.zero_mem
    have hbij := hdiv proj hproj_ne
    obtain ⟨k, hkK, hk0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKne
    have : proj k = 0 := by
      change (Submodule.linearProjOfIsCompl H K hcompl k).val = 0
      exact congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_right hcompl ⟨k, hkK⟩)
    exact hk0 (hbij.1 (by simpa using this))
  have hHtop : H = ⊤ := by simpa [hK_bot] using hcompl.sup_eq_top
  have hMall : HasChain (R := R) M (fun Q _ _ => Nonempty (Q ≃ₗ[R] S)) :=
    hasChain_congr (fun e ⟨f⟩ => ⟨e.symm.trans f⟩) (LinearEquiv.ofTop H hHtop) hHchain
  obtain ⟨N, hN⟩ := exists_coatom_of_nontrivial hfin
  obtain ⟨eQS⟩ := coatom_iso_of_allChain N hN hMall
  let φ : M →ₗ[R] M := S.subtype.comp (eQS.toLinearMap.comp N.mkQ)
  have hφ_ne : φ ≠ 0 := by
    intro hz
    have hsurj : Function.Surjective (eQS.toLinearMap.comp N.mkQ) :=
      eQS.surjective.comp (Submodule.mkQ_surjective N)
    obtain ⟨s₁, s₂, hs12⟩ := (IsSimpleModule.nontrivial R S).exists_pair_ne
    obtain ⟨x, hx⟩ := hsurj s₁
    obtain ⟨y, hy⟩ := hsurj s₂
    have h2 : φ x = 0 := LinearMap.congr_fun hz x
    have h3 : φ y = 0 := LinearMap.congr_fun hz y
    have hxs : (eQS (N.mkQ x)).val = s₁.val := congrArg Subtype.val hx
    have hys : (eQS (N.mkQ y)).val = s₂.val := congrArg Subtype.val hy
    exact hs12 (Subtype.ext (by rw [← hxs, ← hys]; exact h2.trans h3.symm))
  have hφ_inj := (hdiv φ hφ_ne).1
  have hN_bot : N = ⊥ := by
    ext x; constructor
    · intro hx
      have : φ x = 0 := by
        change (eQS (N.mkQ x)).val = 0
        rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).mpr hx, map_zero]; rfl
      exact hφ_inj (by simpa using this)
    · intro hx; simp at hx; subst hx; exact N.zero_mem
  haveI : IsSimpleModule R (M ⧸ N) := isSimpleModule_iff_isCoatom.mpr hN
  let eM : M ≃ₗ[R] M ⧸ N := LinearEquiv.ofBijective N.mkQ
    ⟨by intro x y hxy; exact sub_eq_zero.mp (by
          have : x - y ∈ N := (Submodule.Quotient.eq N).mp hxy
          rwa [hN_bot] at this),
     Submodule.mkQ_surjective N⟩
  exact IsSimpleModule.congr eM

private lemma nonIsoSplit_of_csl (hcsl : FiniteLengthCSL R) : NonIsoSimpleExtSplit R := by
  intro S₁ E S₂ _ _ _ _ _ _ hS₁ hS₂ hnotiso i p hi_inj hp_surj hker
  haveI := hS₁; haveI := hS₂
  haveI : IsSimpleModule R (LinearMap.ker p) := by
    rw [hker]
    exact IsSimpleModule.congr (LinearEquiv.ofInjective i hi_inj).symm
  haveI : IsSimpleModule R (E ⧸ LinearMap.ker p) :=
    IsSimpleModule.congr (p.quotKerEquivOfSurjective hp_surj)
  have hlen_ker : Module.length R (LinearMap.ker p) = 1 := Module.length_eq_one R _
  have hlen_quot : Module.length R (E ⧸ LinearMap.ker p) = 1 := Module.length_eq_one R _
  have hlen_E : Module.length R E = 2 := by
    have := Module.length_eq_add_of_exact (LinearMap.ker p).subtype (LinearMap.ker p).mkQ
      (Submodule.subtype_injective _) (Submodule.mkQ_surjective _)
      (show Function.Exact (LinearMap.ker p).subtype (LinearMap.ker p).mkQ from
        fun x => by simp [Submodule.Quotient.mk_eq_zero, LinearMap.mem_range])
    rw [this, hlen_ker, hlen_quot]; norm_num
  have hfin_E : IsFiniteLength R E := Module.length_ne_top_iff.mp (by rw [hlen_E]; simp)
  have hnt_E : Nontrivial E := by
    obtain ⟨a, b, hab⟩ := (IsSimpleModule.nontrivial R S₁).exists_pair_ne
    exact ⟨⟨i a, i b, fun h => hab (hi_inj h)⟩⟩
  have hnot_simple_E : ¬ IsSimpleModule R E := by
    intro hs
    have h1 : Module.length R E = 1 := Module.length_eq_one R E
    rw [hlen_E] at h1; norm_num at h1
  have hnot_div : ¬ EndIsDivisionRing R E := fun h => hnot_simple_E (hcsl E hfin_E h)
  simp only [EndIsDivisionRing, hnt_E, true_and, not_forall] at hnot_div
  obtain ⟨f, hf_ne, hnot_bij⟩ := hnot_div
  have hker_f_ne_bot : LinearMap.ker f ≠ ⊥ := by
    intro hkb
    have hfi : Function.Injective f := LinearMap.ker_eq_bot.mp hkb
    have hlen_im : Module.length R (LinearMap.range f) = 2 := by
      rw [← hlen_E]; exact (LinearEquiv.ofInjective f hfi).symm.length_eq
    have hrange_top : LinearMap.range f = ⊤ := by
      by_contra hnt_top
      have heq := Module.length_eq_add_of_exact (LinearMap.range f).subtype (LinearMap.range f).mkQ
        (Submodule.subtype_injective _) (Submodule.mkQ_surjective _)
        (show Function.Exact (LinearMap.range f).subtype (LinearMap.range f).mkQ from
          fun x => by simp [Submodule.Quotient.mk_eq_zero, LinearMap.mem_range])
      rw [hlen_im, hlen_E] at heq
      have hq0 : Module.length R (E ⧸ LinearMap.range f) = 0 := by
        cases hq : Module.length R (E ⧸ LinearMap.range f) with
        | top => simp [hq] at heq
        | coe n =>
          rw [hq] at heq
          have hn : (2 : ℕ) = 2 + n := by exact_mod_cast heq
          exact_mod_cast (by omega : n = 0)
      haveI : Subsingleton (E ⧸ LinearMap.range f) := Module.length_eq_zero_iff.mp hq0
      apply hnt_top; ext x; simp [Subsingleton.elim (Submodule.Quotient.mk (p := LinearMap.range f) x) 0 |> fun h =>
        (Submodule.Quotient.mk_eq_zero _).mp h]
    exact hnot_bij ⟨hfi, LinearMap.range_eq_top.mp hrange_top⟩
  have hker_f_ne_top : LinearMap.ker f ≠ ⊤ := fun ht => hf_ne (by
    ext x; have : x ∈ LinearMap.ker f := ht ▸ trivial; exact this)
  have hcompl_of_simple : ∀ (L : Submodule R E), IsSimpleModule R L → L ≠ LinearMap.ker p →
      IsCompl (LinearMap.ker p) L := fun L hL hne => by
    have hinf : LinearMap.ker p ⊓ L = ⊥ := by
      by_contra hni
      have hKP_atom : IsAtom (LinearMap.ker p) := isSimpleModule_iff_isAtom.mp inferInstance
      have hL_atom : IsAtom L := isSimpleModule_iff_isAtom.mp hL
      have h1 : LinearMap.ker p ⊓ L = LinearMap.ker p :=
        (hKP_atom.le_iff.mp inf_le_left).resolve_left hni
      have h2 : LinearMap.ker p ⊓ L = L :=
        (hL_atom.le_iff.mp inf_le_right).resolve_left hni
      exact hne (h2.symm.trans h1)
    have hsup : LinearMap.ker p ⊔ L = ⊤ := by
      haveI : IsSimpleModule R (E ⧸ LinearMap.ker p) :=
        IsSimpleModule.congr (p.quotKerEquivOfSurjective hp_surj)
      have hco : IsCoatom (LinearMap.ker p) := isSimpleModule_iff_isCoatom.mp inferInstance
      have hlt : LinearMap.ker p < LinearMap.ker p ⊔ L := by
        refine lt_of_le_of_ne le_sup_left ?_
        intro heq
        have hle : L ≤ LinearMap.ker p := le_sup_right.trans heq.symm.le
        have : LinearMap.ker p ⊓ L = L := inf_of_le_right hle
        rw [hinf] at this
        obtain ⟨a, b, hab⟩ := (IsSimpleModule.nontrivial R L).exists_pair_ne
        exact hab (Subtype.ext (by
          have ha : a.val = 0 := by simpa [← this] using a.property
          have hb : b.val = 0 := by simpa [← this] using b.property
          exact ha.trans hb.symm))
      exact hco.2 _ hlt
    exact isCompl_iff_injective_surjective_ker.mpr ⟨hinf, hsup⟩
  have hlen_ker_f : Module.length R (LinearMap.ker f) = 1 := by
    have h1 : Module.length R (LinearMap.ker f) ≠ 0 := fun hz =>
      hker_f_ne_bot ((Submodule.eq_bot_iff _).mpr fun x hx => by
        haveI := Module.length_eq_zero_iff.mp hz
        exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : LinearMap.ker f) 0))
    have h2 : Module.length R (LinearMap.range f) ≠ 0 := fun hz => hf_ne (by
      haveI := Module.length_eq_zero_iff.mp hz
      ext x; exact congrArg Subtype.val (Subsingleton.elim (⟨f x, ⟨x, rfl⟩⟩ : LinearMap.range f) 0))
    have hsum : Module.length R E = Module.length R (LinearMap.ker f) + Module.length R (LinearMap.range f) := by
      have hex := Module.length_eq_add_of_exact (LinearMap.ker f).subtype (LinearMap.ker f).mkQ
        (Submodule.subtype_injective _) (Submodule.mkQ_surjective _)
        (show Function.Exact (LinearMap.ker f).subtype (LinearMap.ker f).mkQ from
          fun x => by simp [Submodule.Quotient.mk_eq_zero, LinearMap.mem_range])
      rw [hex, f.quotKerEquivRange.length_eq]
    rw [hlen_E] at hsum
    cases hk : Module.length R (LinearMap.ker f) with
    | top => simp [hk] at hsum
    | coe a =>
      cases hr : Module.length R (LinearMap.range f) with
      | top => simp [hr] at hsum
      | coe b =>
        rw [hk, hr] at hsum
        rw [hk] at h1
        rw [hr] at h2
        have hab : (2 : ℕ) = a + b := by exact_mod_cast hsum
        have ha0 : a ≠ 0 := by intro h; exact h1 (by simp [h])
        have hb0 : b ≠ 0 := by intro h; exact h2 (by simp [h])
        exact_mod_cast (by omega : a = 1)
  have hker_f_simple : IsSimpleModule R (LinearMap.ker f) := Module.length_eq_one_iff.mp hlen_ker_f
  have hsplit_of_compl : ∀ L : Submodule R E, IsCompl (LinearMap.ker p) L →
      ∃ s : S₂ →ₗ[R] E, p.comp s = LinearMap.id := fun L hcompl => by
    let pL : L →ₗ[R] S₂ := p.domRestrict L
    have hpL_bij : Function.Bijective pL := ⟨by
      intro x y hxy
      have hmem : x.val - y.val ∈ LinearMap.ker p := by
        show p (x.val - y.val) = 0
        have hp_eq : p x.val = p y.val := hxy
        rw [map_sub, hp_eq, sub_self]
      have : x.val - y.val ∈ LinearMap.ker p ⊓ L := ⟨hmem, sub_mem x.property y.property⟩
      rw [hcompl.inf_eq_bot] at this
      exact Subtype.ext (sub_eq_zero.mp this), by
      intro y
      obtain ⟨x, rfl⟩ := hp_surj y
      have : x ∈ LinearMap.ker p ⊔ L := by rw [hcompl.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp this with ⟨a, ha, b, hb, rfl⟩
      refine ⟨⟨b, hb⟩, ?_⟩
      change p b = p (a + b); rw [map_add, LinearMap.mem_ker.mp ha, zero_add]⟩
    let eL := LinearEquiv.ofBijective pL hpL_bij
    exact ⟨L.subtype.comp eL.symm.toLinearMap, by
      ext y; exact congrArg id (eL.apply_symm_apply y)⟩
  by_cases heq : LinearMap.ker f = LinearMap.ker p
  · have hlen_im : Module.length R (LinearMap.range f) = 1 := by
      have hex := Module.length_eq_add_of_exact (LinearMap.ker f).subtype (LinearMap.ker f).mkQ
        (Submodule.subtype_injective _) (Submodule.mkQ_surjective _)
        (show Function.Exact (LinearMap.ker f).subtype (LinearMap.ker f).mkQ from
          fun x => by simp [Submodule.Quotient.mk_eq_zero, LinearMap.mem_range])
      rw [hlen_E, hlen_ker_f, f.quotKerEquivRange.length_eq] at hex
      cases hr : Module.length R (LinearMap.range f) with
      | top => simp [hr] at hex
      | coe b =>
        rw [hr] at hex
        have hb : (2 : ℕ) = 1 + b := by exact_mod_cast hex
        exact_mod_cast (by omega : b = 1)
    have hrange_simple : IsSimpleModule R (LinearMap.range f) := Module.length_eq_one_iff.mp hlen_im
    have hrange_ne : LinearMap.range f ≠ LinearMap.ker p := by
      intro hreq
      have e1 : S₂ ≃ₗ[R] LinearMap.range f :=
        (p.quotKerEquivOfSurjective hp_surj).symm.trans
          ((Submodule.quotEquivOfEq _ _ heq.symm).trans f.quotKerEquivRange)
      have e2 : LinearMap.range f ≃ₗ[R] S₁ :=
        (LinearEquiv.ofEq _ _ (hreq.trans hker)).trans (LinearEquiv.ofInjective i hi_inj).symm
      exact hnotiso ⟨(e1.trans e2).symm⟩
    exact hsplit_of_compl (LinearMap.range f) (hcompl_of_simple _ hrange_simple hrange_ne)
  · exact hsplit_of_compl (LinearMap.ker f) (hcompl_of_simple _ hker_f_simple heq)

end Helpers

section Commutative

private lemma nonIsoSplit_comm (R : Type) [CommRing R] : NonIsoSimpleExtSplit R := by
  intro S₁ E S₂ _ _ _ _ _ _ hS₁ hS₂ hnotiso i p hi_inj hp_surj hker
  haveI := hS₁; haveI := hS₂
  have hm₁ : (Module.annihilator R S₁).IsMaximal := IsSimpleModule.annihilator_isMaximal
  have hm₂ : (Module.annihilator R S₂).IsMaximal := IsSimpleModule.annihilator_isMaximal
  have hne : Module.annihilator R S₁ ≠ Module.annihilator R S₂ := by
    intro heq
    have eOf : ∀ (S : Type) [AddCommGroup S] [Module R S] [IsSimpleModule R S],
        Nonempty ((R ⧸ Module.annihilator R S) ≃ₗ[R] S) := by
      intro S _ _ _
      obtain ⟨s₁, s₂, hs12⟩ := (IsSimpleModule.nontrivial R S).exists_pair_ne
      have hs0 : s₁ ≠ 0 ∨ s₂ ≠ 0 := by
        by_contra h; push Not at h; exact hs12 (h.1.trans h.2.symm)
      obtain ⟨x, hx⟩ : ∃ x : S, x ≠ 0 := by
        rcases hs0 with h | h; exact ⟨s₁, h⟩; exact ⟨s₂, h⟩
      let φ : R →ₗ[R] S := LinearMap.toSpanSingleton R S x
      have hsurj : Function.Surjective φ :=
        (isSimpleModule_iff_toSpanSingleton_surjective.mp inferInstance).2 x hx
      have hkerφ : LinearMap.ker φ = Module.annihilator R S := by
        ext r; constructor
        · intro hr
          rw [Module.mem_annihilator]; intro y
          obtain ⟨t, rfl⟩ := hsurj y
          change r • (t • x) = 0
          rw [← mul_smul, mul_comm, mul_smul]
          have : r • x = 0 := hr
          rw [this, smul_zero]
        · intro hr; exact Module.mem_annihilator.mp hr x
      exact ⟨(Submodule.quotEquivOfEq _ _ hkerφ.symm).trans (φ.quotKerEquivOfSurjective hsurj)⟩
    obtain ⟨e₁⟩ := eOf S₁
    obtain ⟨e₂⟩ := eOf S₂
    exact hnotiso ⟨e₁.symm.trans ((Submodule.quotEquivOfEq _ _ heq).trans e₂)⟩
  have hsup : Module.annihilator R S₁ ⊔ Module.annihilator R S₂ = ⊤ :=
    hm₁.coprime_of_ne hm₂ hne
  have h1 : (1 : R) ∈ Module.annihilator R S₁ ⊔ Module.annihilator R S₂ := by rw [hsup]; trivial
  rcases Submodule.mem_sup.mp h1 with ⟨r, hr, t, ht, hrt⟩
  let qMap : E ⧸ LinearMap.ker p →ₗ[R] E :=
    Submodule.liftQ (LinearMap.ker p) (LinearMap.lsmul R E r) fun x hx => by
      rw [hker] at hx
      rcases hx with ⟨y, rfl⟩
      show r • i y = 0
      rw [← map_smul, Module.mem_annihilator.mp hr y, map_zero]
  refine ⟨qMap.comp (p.quotKerEquivOfSurjective hp_surj).symm.toLinearMap, ?_⟩
  ext y
  obtain ⟨x, rfl⟩ := hp_surj y
  have hsymm : (p.quotKerEquivOfSurjective hp_surj).symm (p x) = Submodule.Quotient.mk x :=
    (p.quotKerEquivOfSurjective hp_surj).injective (by simp)
  change p (qMap ((p.quotKerEquivOfSurjective hp_surj).symm (p x))) = p x
  rw [hsymm]
  change p (r • x) = p x
  rw [map_smul]
  have htx : t • p x = 0 := Module.mem_annihilator.mp ht (p x)
  have : r • p x + t • p x = p x := by rw [← add_smul, hrt, one_smul]
  rwa [htx, add_zero] at this

private lemma krull_dim_zero_of_csl (R : Type) [CommRing R]
    (hcsl : ∀ (M : Type) [AddCommGroup M] [Module R M],
      EndIsDivisionRing R M → IsSimpleModule R M) :
    ∀ P : Ideal R, P.IsPrime → P.IsMaximal := by
  intro P hP
  haveI := hP
  let K := FractionRing (R ⧸ P)
  have hntK : Nontrivial K := inferInstance
  have hdiv : EndIsDivisionRing R K := by
    refine ⟨hntK, fun f hf => ?_⟩
    have hmul : ∀ (x : K), f x = f 1 * x := by
      intro x
      rcases IsLocalization.surj (nonZeroDivisors (R ⧸ P)) x with ⟨⟨a, b⟩, h⟩
      have hb_unit : IsUnit (algebraMap (R ⧸ P) K b.val) := IsLocalization.map_units K b
      have hxeq : x = algebraMap (R ⧸ P) K a / algebraMap (R ⧸ P) K b.val :=
        eq_div_of_mul_eq hb_unit.ne_zero h
      obtain ⟨ra, hra⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨rb, hrb⟩ := Ideal.Quotient.mk_surjective b.val
      have hrb0 : algebraMap (R ⧸ P) K (Ideal.Quotient.mk P rb) ≠ 0 := by
        rw [hrb]; exact hb_unit.ne_zero
      rw [hxeq, ← hra, ← hrb]
      have hsm : ∀ (r : R) (y : K), r • y = algebraMap (R ⧸ P) K (Ideal.Quotient.mk P r) * y :=
        fun _ _ => by rw [Algebra.smul_def]; rfl
      have h1 : f (algebraMap (R ⧸ P) K (Ideal.Quotient.mk P ra)) =
          algebraMap (R ⧸ P) K (Ideal.Quotient.mk P ra) * f 1 := by
        have := f.map_smul ra 1
        simpa [hsm, mul_one] using this
      have h2 : algebraMap (R ⧸ P) K (Ideal.Quotient.mk P rb) *
          f (algebraMap (R ⧸ P) K (Ideal.Quotient.mk P ra) /
            algebraMap (R ⧸ P) K (Ideal.Quotient.mk P rb)) =
          f (algebraMap (R ⧸ P) K (Ideal.Quotient.mk P ra)) := by
        rw [← hsm, ← map_smul, hsm, mul_div_cancel₀ _ hrb0]
      apply mul_left_cancel₀ hrb0
      rw [h2, h1, mul_left_comm, mul_div_cancel₀ _ hrb0, mul_comm]
    have hf1 : f 1 ≠ 0 := fun h0 => hf (by ext x; rw [hmul x, h0, zero_mul]; rfl)
    refine ⟨fun x y hxy => mul_left_cancel₀ hf1 (by rw [← hmul x, ← hmul y, hxy]),
            fun y => ⟨(f 1)⁻¹ * y, by rw [hmul, ← mul_assoc, mul_inv_cancel₀ hf1, one_mul]⟩⟩
  haveI : IsSimpleModule R K := hcsl K hdiv
  let img : Submodule R K := LinearMap.range (Algebra.linearMap R K)
  have hne : img ≠ ⊥ := by
    intro hb
    have h1 : (1 : K) ∈ img := ⟨1, show algebraMap R K 1 = 1 from map_one _⟩
    rw [hb] at h1
    exact one_ne_zero (Submodule.mem_bot R |>.mp h1)
  have hK_atom : IsAtom (⊤ : Submodule R K) :=
    isSimpleModule_iff_isAtom.mp (IsSimpleModule.congr (LinearEquiv.ofTop (⊤ : Submodule R K) rfl))
  have htop : img = ⊤ := (hK_atom.le_iff.mp le_top).resolve_left hne
  have hsurj : Function.Surjective (Ideal.Quotient.mk P : R → R ⧸ P) := Ideal.Quotient.mk_surjective
  have hfield : IsField (R ⧸ P) := by
    refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {a} ha => ?_⟩
    obtain ⟨r, rfl⟩ := hsurj a
    have h1 : (algebraMap (R ⧸ P) K (Ideal.Quotient.mk P r))⁻¹ ∈ img := by rw [htop]; trivial
    rcases h1 with ⟨s, hs⟩
    have ha0 : algebraMap (R ⧸ P) K (Ideal.Quotient.mk P r) ≠ 0 := by
      simpa [map_zero] using (IsFractionRing.injective (R ⧸ P) K).ne ha
    refine ⟨Ideal.Quotient.mk P s, IsFractionRing.injective (R ⧸ P) K ?_⟩
    rw [map_mul, map_one]
    change algebraMap (R ⧸ P) K (Ideal.Quotient.mk P r) * (Algebra.linearMap R K) s = 1
    rw [hs, mul_inv_cancel₀ ha0]
  letI : Field (R ⧸ P) := hfield.toField
  exact Ideal.Quotient.maximal_of_isField P hfield

end Commutative

end MO2328C2

theorem OMA.solution : type_of% @OMA.S_mo_2328_c2.main := by
  refine ⟨fun R _ => ⟨MO2328C2.nonIsoSplit_of_csl, MO2328C2.csl_of_nonIsoSplit⟩,
          fun R _ => MO2328C2.csl_of_nonIsoSplit (MO2328C2.nonIsoSplit_comm R),
          MO2328C2.krull_dim_zero_of_csl, ?_⟩
  constructor
  · intro f
    refine ⟨f 1, fun x => ?_, fun q hq => by simpa using (hq 1).symm⟩
    have hmul : ∀ (n : ℤ), f (n : ℚ) = f 1 * (n : ℚ) := fun n => by
      have := map_zsmul f n (1 : ℚ)
      simpa [mul_comm] using this
    have hx : (x.den : ℤ) • x = (x.num : ℚ) := by
      have hden : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.pos.ne'
      calc (x.den : ℤ) • x = (x.den : ℚ) * x := by rw [zsmul_eq_mul]; push_cast; rfl
        _ = (x.den : ℚ) * ((x.num : ℚ) / (x.den : ℚ)) := by rw [Rat.num_div_den]
        _ = (x.num : ℚ) := mul_div_cancel₀ _ hden
    have hf := congrArg f hx
    rw [map_zsmul] at hf
    have hdenQ : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.pos.ne'
    have hdenZ : (x.den : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr x.pos.ne'
    have : (x.den : ℚ) * f x = (x.den : ℚ) * (f 1 * x) := by
      calc (x.den : ℚ) * f x = (x.den : ℤ) • f x := by simp [zsmul_eq_mul]
        _ = f (x.num : ℚ) := hf
        _ = f 1 * (x.num : ℚ) := hmul x.num
        _ = f 1 * ((x.den : ℚ) * x) := by
          congr 1; simpa [zsmul_eq_mul] using hx.symm
        _ = (x.den : ℚ) * (f 1 * x) := by ring
    exact mul_left_cancel₀ hdenQ this
  · refine ⟨LinearMap.range (Int.castAddHom ℚ).toIntLinearMap, ?_, ?_⟩
    · intro hb
      have h1 : (1 : ℚ) ∈ LinearMap.range (Int.castAddHom ℚ).toIntLinearMap := ⟨1, by simp⟩
      rw [hb] at h1
      norm_num at h1
    · intro ht
      have h12 : (1 / 2 : ℚ) ∈ LinearMap.range (Int.castAddHom ℚ).toIntLinearMap := ht ▸ trivial
      rcases h12 with ⟨z, hz⟩
      have : (2 * z : ℤ) = 1 := by
        have : (2 * z : ℚ) = 1 := by
          have hz' : (z : ℚ) = 1 / 2 := hz
          linarith
        exact_mod_cast this
      omega
