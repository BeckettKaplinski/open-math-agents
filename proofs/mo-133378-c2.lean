import OMAStatements.S_mo_133378_c2

open CategoryTheory CategoryTheory.Abelian
open OMA.S_mo_133378_c2
open Polynomial

namespace MonogenicExt

variable {R A : Type} [CommRing R] [CommRing A]

/- 在原像上定义商模间的映射。由 π 的满射性，只需用 R 中的标量检验 A-线性。 -/
private theorem descend {π : R →+* A} (hπ : Function.Surjective π)
    {F X Y : Type} [AddCommGroup F] [Module R F] [AddCommGroup X] [Module A X]
    [AddCommGroup Y] [Module A Y] (u : F →ₛₗ[π] X) (v : F →ₛₗ[π] Y)
    (hu : Function.Surjective u) (hv : ∀ x, u x = 0 → v x = 0) :
    ∃ g : X →ₗ[A] Y, ∀ x, g (u x) = v x := by
  choose s hs using hu
  have h : ∀ x, v (s (u x)) = v x := by
    intro x
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply hv
    rw [map_sub, hs, sub_self]
  refine ⟨{ toFun := fun x => v (s x)
            map_add' := ?_
            map_smul' := ?_ }, h⟩
  · intro x y
    simpa only [map_add u, hs, map_add v] using h (s x + s y)
  · intro a x
    obtain ⟨r, rfl⟩ := hπ a
    simpa only [map_smulₛₗ, hs, RingHom.id_apply] using h (r • s x)

/- 固定有限自由模的一组基，逐坐标模去 f。 -/
private theorem reduceFree {π : R →+* A} (hπ : Function.Surjective π) {f : R}
    (hker : ∀ r, π r = 0 ↔ f ∣ r)
    {F : Type} [AddCommGroup F] [Module R F] {n : ℕ} (e : F ≃ₗ[R] (Fin n → R)) :
    ∃ u : F →ₛₗ[π] (Fin n → A), Function.Surjective u ∧
      ∀ x, u x = 0 ↔ ∃ y, x = f • y := by
  let u : F →ₛₗ[π] (Fin n → A) :=
    { toFun := fun x i => π (e x i)
      map_add' := by intro x y; ext i; simp
      map_smul' := by intro r x; ext i; simp }
  refine ⟨u, ?_, ?_⟩
  · intro z
    choose y hy using fun i => hπ (z i)
    refine ⟨e.symm y, ?_⟩
    funext i
    change π (e (e.symm y) i) = z i
    rw [e.apply_symm_apply, hy]
  · intro x
    constructor
    · intro hx
      have hd : ∀ i, f ∣ e x i := fun i => (hker _).mp (congrFun hx i)
      choose y hy using hd
      refine ⟨e.symm y, e.injective ?_⟩
      rw [map_smul, e.apply_symm_apply]
      exact funext hy
    · rintro ⟨y, rfl⟩
      rw [map_smulₛₗ, (hker f).mpr (dvd_refl f), zero_smul]

/- 给定满射 Aⁿ → M，令 F = Rⁿ，K = ker(F → M)。构造第二个短正合列
    0 → M → K/fK → ker(Aⁿ → M) → 0.
其中 M → K/fK 把 x 的类送到 f x 的类。K 是主理想整环上的有限自由模。 -/
private theorem secondSequence [IsDomain R] [IsPrincipalIdealRing R]
    {π : R →+* A} (hπ : Function.Surjective π) {f : R} (hf : f ≠ 0)
    (hker : ∀ r, π r = 0 ↔ f ∣ r) {n : ℕ} {M : Type} [AddCommGroup M] [Module A M]
    (p : (Fin n → A) →ₗ[A] M) (hp : Function.Surjective p) :
    ∃ (m : ℕ) (i : M →ₗ[A] (Fin m → A)) (d : (Fin m → A) →ₗ[A] LinearMap.ker p),
      Function.Injective i ∧ Function.Exact i d ∧ Function.Surjective d := by
  obtain ⟨u, hu, hzero⟩ := reduceFree hπ hker (LinearEquiv.refl R (Fin n → R))
  let q : (Fin n → R) →ₛₗ[π] M := p.comp u
  have hq : Function.Surjective q := hp.comp hu
  let K := LinearMap.ker q
  have : Module.Free R K := Module.free_of_finite_type_torsion_free'
  obtain ⟨v, hv, hvzero⟩ := reduceFree hπ hker (Module.finBasis R K).equivFun
  let t : (Fin n → R) →ₗ[R] K :=
    { toFun := fun x => ⟨f • x, by
        change q (f • x) = 0
        rw [map_smulₛₗ, (hker f).mpr (dvd_refl f), zero_smul]⟩
      map_add' := by intro x y; exact Subtype.ext (smul_add f x y)
      map_smul' := by intro r x; exact Subtype.ext (smul_comm f r x) }
  let w : K →ₛₗ[π] LinearMap.ker p :=
    (u.comp K.subtype).codRestrict (LinearMap.ker p) (fun x => x.property)
  obtain ⟨i, hi⟩ := descend hπ q (v.comp t) hq (by
    intro x hx
    exact (hvzero (t x)).mpr ⟨⟨x, hx⟩, rfl⟩)
  obtain ⟨d, hd⟩ := descend hπ v w hv (by
    intro y hy
    obtain ⟨z, rfl⟩ := (hvzero y).mp hy
    rw [map_smulₛₗ, (hker f).mpr (dvd_refl f), zero_smul])
  change ∀ x, i (q x) = v (t x) at hi
  refine ⟨_, i, d, ?_, ?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    obtain ⟨x, rfl⟩ := hq y
    rw [hi] at hy
    obtain ⟨z, hz⟩ := (hvzero _).mp hy
    have hx : f • x = f • z.val := congrArg Subtype.val hz
    have he : x = z.val := funext fun j => mul_left_cancel₀ hf (congrFun hx j)
    rw [he]
    exact z.property
  · intro y
    obtain ⟨z, rfl⟩ := hv y
    rw [hd]
    constructor
    · intro hz
      have hu0 : u z.val = 0 := congrArg Subtype.val hz
      obtain ⟨x, hx⟩ := (hzero _).mp hu0
      refine ⟨q x, ?_⟩
      rw [hi, show t x = z from Subtype.ext hx.symm]
    · rintro ⟨a, ha⟩
      obtain ⟨x, rfl⟩ := hq a
      rw [hi] at ha
      rw [← hd, ← ha, hd]
      exact Subtype.ext ((hzero _).mpr ⟨x, rfl⟩)
  · intro y
    obtain ⟨x, hx⟩ := hu y.val
    let z : K := ⟨x, show p (u x) = 0 by rw [hx]; exact y.property⟩
    refine ⟨v z, ?_⟩
    rw [hd]
    exact Subtype.ext hx

/- 拼接两个短正合列。中间项都是自由模，故两个连接同态从零次起就是满射。 -/
private theorem periodic (M N : ModuleCat.{0} A) {n m : ℕ}
    (p : (Fin n → A) →ₗ[A] M) (hp : Function.Surjective p)
    (i : M →ₗ[A] (Fin m → A)) (d : (Fin m → A) →ₗ[A] LinearMap.ker p)
    (hi : Function.Injective i) (he : Function.Exact i d) (hd : Function.Surjective d) :
    ∃ δ : Ext M M 2, ∀ j, Function.Surjective (δ.precomp N (add_comm 2 j)) := by
  have h₁ := LinearMap.shortExact_shortComplexKer hp
  have hdi : d.comp i = 0 := LinearMap.ext fun x => (he (i x)).mpr ⟨x, rfl⟩
  let S := ModuleCat.shortComplexOfCompEqZero i d hdi
  have h₂ : S.ShortExact := ModuleCat.shortComplex_shortExact S he hi hd
  let L := ModuleCat.of A (LinearMap.ker p)
  let α : Ext M L 1 := h₁.extClass
  let β : Ext L M 1 := h₂.extClass
  have ha : ∀ j, Function.Surjective (α.precomp N (add_comm 1 j)) :=
    fun j => precomp_extClass_surjective_of_projective_X₂ N h₁ j
  have hb : ∀ j, Function.Surjective (β.precomp N (add_comm 1 j)) :=
    fun j => precomp_extClass_surjective_of_projective_X₂ N h₂ j
  refine ⟨α.comp β rfl, ?_⟩
  intro j x
  obtain ⟨y, hy⟩ := ha (j + 1) x
  obtain ⟨z, hz⟩ := hb j y
  refine ⟨z, ?_⟩
  exact (Ext.comp_assoc α β z rfl (add_comm 1 j) (add_comm 2 j)).trans
    ((congrArg (α.precomp N (add_comm 1 (j + 1))) hz).trans hy)

/- 零次自扩张包含恒等映射的所有标量倍，故封闭的分次加法子群逐次都是 A-子模。 -/
private theorem generate [IsNoetherianRing A] (M N : ModuleCat.{0} A)
    [Module.Finite A M] [Module.Finite A N] (δ : Ext M M 2)
    (hδ : ∀ j, Function.Surjective (δ.precomp N (add_comm 2 j))) :
    GeneratedInDegreesZeroAndOne M N := by
  obtain ⟨s₀, hs₀⟩ := Module.Finite.fg_top (R := A) (M := Ext M N 0)
  obtain ⟨s₁, hs₁⟩ := Module.Finite.fg_top (R := A) (M := Ext M N 1)
  refine ⟨s₀, s₁, ?_⟩
  intro U h₀ h₁ hcomp
  have full (n : ℕ) (s : Finset (Ext M N n)) (hs : Submodule.span A (s : Set (Ext M N n)) = ⊤)
      (h : ∀ x ∈ s, x ∈ U n) : U n = ⊤ := by
    let V : Submodule A (Ext M N n) :=
      { (U n).toAddSubmonoid with
        smul_mem' := by
          intro r x hx
          change r • x ∈ U n
          simpa only [Ext.mk₀_smul, Ext.smul_comp, Ext.mk₀_id_comp] using
            hcomp 0 n n (zero_add n) (Ext.mk₀ (r • 𝟙 M)) x hx }
    have hle : ⊤ ≤ V := by
      rw [← hs]
      exact Submodule.span_le.mpr (fun x hx => h x hx)
    exact top_unique fun x _ => hle (Submodule.mem_top)
  refine Nat.twoStepInduction (full 0 s₀ hs₀ h₀) (full 1 s₁ hs₁ h₁) ?_
  intro j hj _
  refine top_unique fun x _ => ?_
  obtain ⟨y, rfl⟩ := hδ j x
  exact hcomp 2 j (j + 2) (add_comm 2 j) δ y (by rw [hj]; trivial)

end MonogenicExt

open MonogenicExt

theorem OMA.solution : type_of% @OMA.S_mo_133378_c2.main := by
  intro k _ A _ _ _ _ a ha M N hM hN
  have : IsNoetherianRing A := IsNoetherianRing.of_finite k A
  let π : k[X] →+* A := (aeval a).toRingHom
  have hπ : Function.Surjective π := by
    rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.range_eq_top] at ha
    exact ha
  have hf : minpoly k a ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral a)
  have hker : ∀ r, π r = 0 ↔ minpoly k a ∣ r := fun _ => minpoly.dvd_iff.symm
  obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' A M
  obtain ⟨m, i, d, hi, he, hd⟩ := secondSequence hπ hf hker p hp
  obtain ⟨δ, hδ⟩ := periodic M N p hp i d hi he hd
  exact generate M N δ hδ
