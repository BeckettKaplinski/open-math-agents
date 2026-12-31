import OMAReductions.R_oeis_a085495_R1_H2_R2
import Mathlib

/-!
# Low-dimensional rational comparison for OEIS A085495

This proves H1 of the reduction in lefttosolve2/open-math-agents PR 403065.
The comparison and imprimitivity lemmas in that reduction are used as stated.
The primitive case below uses rational lattices, prime-power trace estimates,
Sylow normalizers and explicit comparison groups. No classification of finite
simple groups or table of maximal rational matrix groups is needed.

The argument for abelian normal subgroups builds on the same contributor's
proof of H2, PR 405581. The cyclotomic calculations use classical Minkowski
bounds and Jacobi sums, with the needed estimates proved here or in Mathlib.
-/

/- H2Proof -/
section
private theorem from_blocks {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (G : Subgroup (V ≃ₗ[ℚ] V)) (ι : Type) [Finite ι] [Nontrivial ι]
    (P : ι → Submodule ℚ V) (hn : ∀ i, P i ≠ ⊥) (hi : iSupIndep P)
    (hs : (⨆ i, P i) = ⊤)
    (ht : ∀ i j, ∃ g : G, (P i).map g.val.toLinearMap = P j)
    (hg : ∀ (g : G) (i : ι), ∃ j, (P i).map g.val.toLinearMap = P j) :
    ∃ (t u : ℕ), 2 ≤ t ∧ 0 < u ∧
      ∃ e : V ≃ₗ[ℚ] (Fin t → Fin u → ℚ), ∀ g ∈ G, ∃ σ : Equiv.Perm (Fin t),
        ∀ i, ∃ a : (Fin u → ℚ) ≃ₗ[ℚ] (Fin u → ℚ), ∀ x : V, e (g x) i = a (e x (σ i)) := by
  classical
  let := Fintype.ofFinite ι
  let i₀ : ι := Classical.arbitrary ι
  let u := Module.finrank ℚ (P i₀)
  let : Nontrivial (P i₀) := Submodule.nontrivial_iff_ne_bot.mpr (hn i₀)
  have hu : 0 < u := Module.finrank_pos
  choose r hr using fun i => ht i i₀
  let b : ∀ i, (P i) ≃ₗ[ℚ] (Fin u → ℚ) := fun i =>
    ((r i).val.ofSubmodules (P i) (P i₀) (hr i)).trans (Module.finBasis ℚ (P i₀)).equivFun
  have hd := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hi hs
  let d : V ≃ₗ[ℚ] (∀ i, P i) :=
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap P) hd).symm.trans
      (DirectSum.linearEquivFunOnFintype ℚ ι (fun i => ↥(P i)))
  have own {i : ι} {x : V} (hx : x ∈ P i) : d x i = ⟨x, hx⟩ :=
    hd.ofBijective_coeLinearMap_of_mem hx
  have other {i j : ι} (h : i ≠ j) {x : V} (hx : x ∈ P i) : d x j = 0 :=
    hd.ofBijective_coeLinearMap_of_mem_ne h hx
  let f : V ≃ₗ[ℚ] (ι → Fin u → ℚ) := d.trans (LinearEquiv.piCongrRight b)
  let q := Fintype.equivFin ι
  let e := f.trans (LinearEquiv.funCongrLeft ℚ (Fin u → ℚ) q.symm)
  refine ⟨_, u, Fintype.one_lt_card, hu, e, ?_⟩
  intro g h
  choose p hp using hg ⟨g,h⟩
  have pinj : Function.Injective p := by
    intro i j hij
    apply hi.injective hn
    apply Submodule.map_injective_of_injective (f := g.toLinearMap) g.injective
    exact (hp i).trans ((congrArg P hij).trans (hp j).symm)
  let τ : Equiv.Perm ι := Equiv.ofBijective p (Finite.injective_iff_bijective.mp pinj)
  have hm (i : ι) : (P i).map g.toLinearMap = P (τ i) := hp i
  have maps (i : ι) (x : V) (hx : x ∈ P i) : g x ∈ P (τ i) := by
    rw [← hm i]
    exact ⟨x,hx,rfl⟩
  have coord (i : ι) :
      ∃ a : (Fin u → ℚ) ≃ₗ[ℚ] (Fin u → ℚ), ∀ x, f (g x) (τ i) = a (f x i) := by
    let L := g.ofSubmodules (P i) (P (τ i)) (hm i)
    let a := ((b i).symm.trans L).trans (b (τ i))
    refine ⟨a, fun x => ?_⟩
    have hx : x ∈ ⨆ j, P j := by rw [hs]; exact Submodule.mem_top
    refine Submodule.iSup_induction P (motive := fun z => f (g z) (τ i) = a (f z i)) hx ?_ ?_ ?_
    · intro j y hy
      change b (τ i) (d (g y) (τ i)) = a (b i (d y i))
      by_cases hji : j = i
      · subst j
        rw [own (maps i y hy), own hy]
        simp only [a, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
        rfl
      · rw [other (τ.injective.ne hji) (maps j y hy), other hji hy]
        simp
    · simp
    · intro y z hy hz
      simp only [map_add, Pi.add_apply, hy, hz]
  refine ⟨q.symm.trans (τ.symm.trans q), fun i => ?_⟩
  obtain ⟨a,ha⟩ := coord (τ.symm (q.symm i))
  refine ⟨a, fun x => ?_⟩
  change f (g x) (q.symm i) = a (f x (q.symm (q (τ.symm (q.symm i)))))
  rw [q.symm_apply_apply]
  simpa only [Equiv.apply_symm_apply] using ha x

noncomputable section
open Module
namespace CyclotomicGap
variable {V : Type} [AddCommGroup V] [Module ℚ V]
variable (R : Subalgebra ℚ (Module.End ℚ V))

def piece (v : V) : Submodule ℚ V where
  carrier := {x | ∀ f ∈ R, f v = 0 → f x = 0}
  add_mem' := by
    intro x y hx hy f hf hv
    rw [map_add, hx f hf hv, hy f hf hv, add_zero]
  zero_mem' := by intro f _ _; exact map_zero f
  smul_mem' := by
    intro c x hx f hf hv
    rw [map_smul, hx f hf hv, smul_zero]

theorem mem_piece (x : V) : x ∈ piece R x := by intro f _ hf; exact hf

theorem stable (comm : ∀ f ∈ R, ∀ g ∈ R, f*g=g*f)
    {f : Module.End ℚ V} (hf : f ∈ R) (v x : V) (hx : x ∈ piece R v) :
    f x ∈ piece R v := by
  intro g hg hv
  calc
    _ = (g*f) x := rfl
    _ = (f*g) x := by rw [comm g hg f hf]
    _ = 0 := by rw [Module.End.mul_apply, hx g hg hv, map_zero]

variable (G : Subgroup (V ≃ₗ[ℚ] V))

theorem permutes (conj : ∀ (g : G) f, f ∈ R → g.val.conj f ∈ R)
    (g : G) (v : V) :
    (piece R v).map g.val.toLinearMap = piece R (g.val v) := by
  have aux (k : G) (x y : V) (hx : x ∈ piece R y) :
      k.val x ∈ piece R (k.val y) := by
    intro f hf hy
    have uf : (k⁻¹).val.conj f ∈ R := conj k⁻¹ _ hf
    have a := hx _ uf
    change k.val.symm (f (k.val y)) = 0 → k.val.symm (f (k.val x)) = 0 at a
    simpa using a (by rw [hy, map_zero])
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact aux g y v hy
  · intro h
    refine ⟨g.val.symm x, ?_, g.val.apply_symm_apply x⟩
    have a := aux g⁻¹ x _ h
    change g.val.symm x ∈ piece R (g.val.symm (g.val v)) at a
    rwa [g.val.symm_apply_apply] at a

theorem smallest [FiniteDimensional ℚ V] [Nontrivial V] :
    ∃ v : V, v ≠ 0 ∧ ∀ x ∈ piece R v, x ≠ 0 → piece R x = piece R v := by
  let S : Set ℕ := {d | ∃ v : V, v ≠ 0 ∧ finrank ℚ (piece R v) = d}
  obtain ⟨w,hw⟩ := exists_ne (0 : V)
  have hS : S.Nonempty := ⟨_,w,hw,rfl⟩
  obtain ⟨v,hv,h⟩ := Nat.sInf_mem hS
  refine ⟨v,hv,?_⟩
  intro x hx nx
  apply Submodule.eq_of_le_of_finrank_le
  · intro y hy f hf hf0
    exact hy f hf (hx f hf hf0)
  · rw [h]
    exact Nat.sInf_le (s := S) ⟨x,nx,rfl⟩

theorem separate (comm : ∀ f ∈ R, ∀ g ∈ R, f*g=g*f)
    {ι : Type} [Finite ι] (P : ι → Submodule ℚ V)
    (inj : Function.Injective P)
    (gen : ∀ i, ∃ v, P i = piece R v)
    (minim : ∀ i, ∀ x ∈ P i, x ≠ 0 → piece R x = P i) :
    iSupIndep P := by
  classical
  let := Fintype.ofFinite ι
  have inv (f : Module.End ℚ V) (hf : f ∈ R) (j : ι) : P j ≤ (P j).comap f := by
    obtain ⟨v,hv⟩ := gen j
    rw [hv]
    intro x hx
    exact stable R comm hf v x hx
  rw [iSupIndep_def]
  intro i
  have aux (s : Finset ι) (hi : i ∉ s) : Disjoint (P i) (⨆ j ∈ s, P j) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.iSup_insert, Submodule.disjoint_def]
      intro x hx hy
      by_contra nx
      have hn : x ∉ P j := fun h => hi (Finset.mem_insert.mpr
        (.inl (inj ((minim i x hx nx).symm.trans (minim j x h nx)))))
      obtain ⟨v,hv⟩ := gen j
      rw [hv] at hn
      change ¬ ∀ f ∈ R, f v = 0 → f x = 0 at hn
      push Not at hn
      obtain ⟨f,hf,hv0,hx0⟩ := hn
      have keep : (⨆ k ∈ s, P k) ≤ (⨆ k ∈ s, P k).comap f := by
        refine iSup_le fun k => iSup_le fun hk => (inv f hf k).trans ?_
        exact Submodule.comap_mono (le_iSup₂_of_le k hk le_rfl)
      apply hx0
      apply Submodule.disjoint_def.mp (ih (fun h => hi (Finset.mem_insert_of_mem h))) (f x)
        (inv f hf i hx)
      obtain ⟨y,hy,z,hz,e⟩ := Submodule.mem_sup.mp hy
      rw [hv] at hy
      rw [← e, map_add, hy f hf hv0, zero_add]
      exact keep hz
  refine (aux (Finset.univ.erase i) (Finset.notMem_erase _ _)).mono_right ?_
  exact iSup_le fun j => iSup_le fun hj =>
    le_iSup₂_of_le j (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩) le_rfl

theorem primitive_bound [FiniteDimensional ℚ V] [Finite G] [Nontrivial V]
    (comm : ∀ f ∈ R, ∀ g ∈ R, f*g=g*f)
    (conj : ∀ (g : G) f, f ∈ R → g.val.conj f ∈ R)
    (irr : ∀ U : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ U, g x ∈ U) → U = ⊥ ∨ U = ⊤)
    (prim : ¬ ∃ (t u : ℕ), 2 ≤ t ∧ 0 < u ∧
      ∃ e : V ≃ₗ[ℚ] (Fin t → Fin u → ℚ), ∀ g ∈ G, ∃ σ : Equiv.Perm (Fin t),
        ∀ i, ∃ a : (Fin u → ℚ) ≃ₗ[ℚ] (Fin u → ℚ), ∀ x : V, e (g x) i = a (e x (σ i))) :
    NoZeroDivisors R ∧ finrank ℚ R ≤ finrank ℚ V := by
  classical
  obtain ⟨v,hv,hmin⟩ := smallest R
  let orbit : G → Submodule ℚ V := fun g => piece R (g.val v)
  let ι := ↥(Set.range orbit)
  let P : ι → Submodule ℚ V := Subtype.val
  have repr (i : ι) : ∃ g : G, P i = piece R (g.val v) := by
    obtain ⟨g,hg⟩ := i.property
    exact ⟨g,hg.symm⟩
  have hn (i : ι) : P i ≠ ⊥ := by
    obtain ⟨g,hg⟩ := repr i
    intro h
    have a := mem_piece R (g.val v)
    rw [← hg,h,Submodule.mem_bot] at a
    exact hv ((map_eq_zero_iff g.val g.val.injective).mp a)
  have gen (i : ι) : ∃ x, P i = piece R x := by
    obtain ⟨g,hg⟩ := repr i
    exact ⟨_,hg⟩
  have minim (i : ι) : ∀ x ∈ P i, x ≠ 0 → piece R x = P i := by
    obtain ⟨g,hg⟩ := repr i
    rw [hg, ← permutes R G conj]
    rintro _ ⟨x,hx,rfl⟩ h
    have nx : x ≠ 0 := fun e => h (by rw [e,map_zero])
    change piece R (g.val x) = _
    rw [← permutes R G conj, hmin x hx nx]
  have hi : iSupIndep P := separate R comm P Subtype.val_injective gen minim
  have ht (i j : ι) : ∃ g : G, (P i).map g.val.toLinearMap = P j := by
    obtain ⟨a,ha⟩ := repr i
    obtain ⟨b,hb⟩ := repr j
    refine ⟨b * a⁻¹, ?_⟩
    rw [ha,hb,permutes R G conj]
    change piece R (b.val (a.val.symm (a.val v))) = _
    rw [a.val.symm_apply_apply]
  have hg (g : G) (i : ι) : ∃ j, (P i).map g.val.toLinearMap = P j := by
    obtain ⟨a,ha⟩ := repr i
    refine ⟨⟨orbit (g*a), g*a, rfl⟩, ?_⟩
    rw [ha,permutes R G conj]
    rfl
  let i₀ : ι := ⟨orbit 1,1,rfl⟩
  have hs : (⨆ i, P i) = ⊤ := by
    have inv (g : G) : (⨆ i, P i).map g.val.toLinearMap ≤ ⨆ i, P i := by
      rw [Submodule.map_iSup]
      refine iSup_le fun i => ?_
      obtain ⟨j,hj⟩ := hg g i
      rw [hj]; exact le_iSup P j
    refine (irr _ (fun g h x hx => inv ⟨g,h⟩ (Submodule.mem_map_of_mem hx))).resolve_left ?_
    intro h
    exact hn i₀ (bot_unique (h ▸ le_iSup P i₀))
  have htop : piece R v = ⊤ := by
    rcases subsingleton_or_nontrivial ι with h|h
    · suffices (⨆ i, P i) ≤ P i₀ by
        rw [hs] at this
        exact top_unique this
      exact iSup_le fun i => le_of_eq (congrArg P (Subsingleton.elim i i₀))
    · exact (prim (from_blocks G ι P hn hi hs ht hg)).elim
  have kill (x : V) (nx : x ≠ 0) (f : R) (hf : f.val x = 0) : f = 0 := by
    have hx : piece R x = ⊤ :=
      (hmin x (by rw [htop]; exact Submodule.mem_top) nx).trans htop
    apply Subtype.ext
    apply LinearMap.ext
    intro y
    have hy : y ∈ piece R x := by rw [hx]; exact Submodule.mem_top
    exact hy _ f.property hf
  let ev : R →ₗ[ℚ] V := (LinearMap.applyₗ v).comp R.val.toLinearMap
  constructor
  · constructor
    intro f g hfg
    by_cases h : g.val v = 0
    · exact Or.inr (kill v hv g h)
    · left
      apply kill _ h f
      change ((f*g : R).val) v = 0
      rw [hfg]
      rfl
  · apply LinearMap.finrank_le_finrank_of_injective (f := ev)
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact kill v hv

end CyclotomicGap
end
open Module
namespace CyclotomicGap

theorem cyc_dvd {A B V : Type} [Group A] [Finite A] [CommRing B] [IsDomain B]
    [Algebra ℚ B] [FiniteDimensional ℚ B] [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] [Module B V] [IsScalarTower ℚ B V]
    (f : A →* B) (hf : Function.Injective f) :
    IsCyclic A ∧ (Nat.card A).totient ∣ finrank ℚ V := by
  have : CharZero B := ⟨by
    intro m n h
    apply Nat.cast_injective (R := ℚ)
    apply (algebraMap ℚ B).injective
    simpa using h⟩
  have cyc : IsCyclic A := isCyclic_of_injective_ringHom f hf
  refine ⟨cyc, ?_⟩
  obtain ⟨x,hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := A)
  have hpos : 0 < Nat.card A := Nat.card_pos
  have prim : IsPrimitiveRoot (f x) (Nat.card A) := by
    rw [← hx, ← orderOf_injective f hf]
    exact IsPrimitiveRoot.orderOf _
  have : NeZero ((Nat.card A : ℕ) : B) := ⟨Nat.cast_ne_zero.mpr hpos.ne'⟩
  have he : (Polynomial.aeval (f x)) (Polynomial.cyclotomic (Nat.card A) ℚ) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
    exact Polynomial.isRoot_cyclotomic_iff.mpr prim
  have hd := minpoly.eq_of_irreducible_of_monic (Polynomial.cyclotomic.irreducible_rat hpos) he
    (Polynomial.cyclotomic.monic _ _)
  let : Field B := Field.ofIsUnitOrEqZero fun b => by
    by_cases h : b = 0
    · exact .inr h
    · exact .inl ((Algebra.IsIntegral.isIntegral (R := ℚ) b).isUnit h)
  let K := IntermediateField.adjoin ℚ ({f x} : Set B)
  have hK : finrank ℚ K = (minpoly ℚ (f x)).natDegree :=
    IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := ℚ) (f x))
  have eq : (Nat.card A).totient = finrank ℚ K := calc
    _ = (Polynomial.cyclotomic (Nat.card A) ℚ).natDegree :=
      (Polynomial.natDegree_cyclotomic (Nat.card A) ℚ).symm
    _ = _ := (congrArg Polynomial.natDegree hd).trans hK.symm
  rw [eq]
  exact dvd_trans (show finrank ℚ K ∣ finrank ℚ B from
    ⟨_, (Module.finrank_mul_finrank ℚ K B).symm⟩)
    ⟨_, (Module.finrank_mul_finrank ℚ B V).symm⟩

open scoped IsMulCommutative in
theorem normal_abelian {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (hdim : 0 < finrank ℚ V)
    (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G]
    (irr : ∀ U : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ U, g x ∈ U) → U = ⊥ ∨ U = ⊤)
    (prim : ¬ ∃ (t u : ℕ), 2 ≤ t ∧ 0 < u ∧
      ∃ e : V ≃ₗ[ℚ] (Fin t → Fin u → ℚ), ∀ g ∈ G, ∃ σ : Equiv.Perm (Fin t),
        ∀ i, ∃ a : (Fin u → ℚ) ≃ₗ[ℚ] (Fin u → ℚ), ∀ x : V, e (g x) i = a (e x (σ i)))
    (A : Subgroup G) (normal : A.Normal) (ab : ∀ x y : A, x*y = y*x) :
    IsCyclic A ∧ (Nat.card A).totient ∣ finrank ℚ V := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos hdim
  let ev : A → Module.End ℚ V := fun a => a.val.val.toLinearMap
  let R := Algebra.adjoin ℚ (Set.range ev)
  have inR (a : A) : ev a ∈ R := Algebra.subset_adjoin (Set.mem_range_self a)
  have comm0 : ∀ f ∈ Set.range ev, ∀ g ∈ Set.range ev, f * g = g * f := by
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
    exact congrArg ev (ab a b)
  have : IsMulCommutative R := Algebra.isMulCommutative_adjoin ℚ comm0
  have comm : ∀ f ∈ R, ∀ g ∈ R, f * g = g * f := by
    intro f hf g hg
    exact congrArg (fun x : R => x.val) (mul_comm (⟨f,hf⟩ : R) ⟨g,hg⟩)
  have conj : ∀ (g : G) f, f ∈ R → g.val.conj f ∈ R := by
    intro g
    have inc : R ≤ R.comap (LinearEquiv.conjAlgEquiv ℚ g.val).toAlgHom := by
      apply Algebra.adjoin_le
      rintro _ ⟨a,rfl⟩
      exact inR ⟨g * a.val * g⁻¹, normal.conj_mem _ a.property g⟩
    exact fun f hf => inc hf
  obtain ⟨nz,_⟩ := CyclotomicGap.primitive_bound R G comm conj irr prim
  have : IsDomain R := NoZeroDivisors.to_isDomain R
  let f : A →* R :=
    { toFun := fun a => ⟨ev a, inR a⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have inj : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    exact congrArg (fun r : R => r.val x) hab
  exact cyc_dvd (V := V) f inj

end CyclotomicGap
end

/- AbelianOrder -/
section
namespace Short
open Module OMA.R_oeis_a085495_R1_H2_R2

open scoped IsMulCommutative in
theorem abelian_irreducible {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (hdim : 0 < finrank ℚ V) (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G]
    (ab : ∀ x y : G, x*y=y*x)
    (irr : ∀ P : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ P, g x ∈ P) → P = ⊥ ∨ P = ⊤) :
    IsCyclic G ∧ (Nat.card G).totient ∣ finrank ℚ V := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos hdim
  let ev : G → Module.End ℚ V := fun g => g.val.toLinearMap
  let R := Algebra.adjoin ℚ (Set.range ev)
  have inR (a : G) : ev a ∈ R := Algebra.subset_adjoin (Set.mem_range_self a)
  have comm0 : ∀ f ∈ Set.range ev, ∀ g ∈ Set.range ev, f * g = g * f := by
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
    exact congrArg ev (ab a b)
  have : IsMulCommutative R := Algebra.isMulCommutative_adjoin ℚ comm0
  have nz : NoZeroDivisors R := by
    constructor
    intro x y h
    have inv : ∀ g ∈ G, ∀ v ∈ x.val.ker, g v ∈ x.val.ker := by
      intro g hg v hv
      let r : R := ⟨ev ⟨g,hg⟩,inR _⟩
      change (x*r : R).val v = 0
      rw [mul_comm x r]
      change r.val (x.val v) = 0
      rw [LinearMap.mem_ker.mp hv,map_zero]
    rcases irr _ inv with ker | ker
    · right
      apply Subtype.ext
      apply LinearMap.ext
      intro v
      have hy : y.val v ∈ x.val.ker := by
        change (x*y : R).val v = 0
        rw [h]; rfl
      rw [ker] at hy
      exact hy
    · exact Or.inl (Subtype.ext (LinearMap.ker_eq_top.mp ker))
  have : IsDomain R := NoZeroDivisors.to_isDomain R
  let f : G →* R :=
    { toFun := fun a => ⟨ev a, inR a⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have inj : Function.Injective f := by
    intro a b hab
    exact Subtype.ext (LinearEquiv.ext fun v => congrArg (fun r : R => r.val v) hab)
  exact CyclotomicGap.cyc_dvd (V := V) f inj

end Short
end

/- RankTwo -/
section
namespace LowRank
open Matrix
open OMA.R_oeis_a085495_R1_H2_R2

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℚ

private abbrev GL2 := GL (Fin 2) ℚ

theorem extendByInvolution {A : Type} [Group A] (H : Subgroup A) [Finite H]
    (r : A) (rr : r*r = 1) (conj : ∀ g ∈ H, r*g = g⁻¹*r) :
    ∃ K : Subgroup A, Finite K ∧ H ≤ K ∧ r ∈ K := by
  let K : Subgroup A :=
    { carrier := {x | x ∈ H ∨ ∃ h ∈ H, x = h*r}
      one_mem' := Or.inl H.one_mem
      mul_mem' := by
        rintro a b (ha|⟨x,hx,rfl⟩) (hb|⟨y,hy,rfl⟩)
        · exact Or.inl (H.mul_mem ha hb)
        · exact Or.inr ⟨a*y,H.mul_mem ha hy,(mul_assoc _ _ _).symm⟩
        · exact Or.inr ⟨x*b⁻¹,H.mul_mem hx (H.inv_mem hb),by rw [mul_assoc,conj b hb,mul_assoc]⟩
        · left
          rw [← mul_assoc,mul_assoc x r y,conj y hy,← mul_assoc,mul_assoc,rr,mul_one]
          exact H.mul_mem hx (H.inv_mem hy)
      inv_mem' := by
        rintro a (ha|⟨x,hx,rfl⟩)
        · exact Or.inl (H.inv_mem ha)
        · right
          have ri : r⁻¹ = r := inv_eq_of_mul_eq_one_right rr
          exact ⟨x,hx,by rw [_root_.mul_inv_rev,ri,conj x⁻¹ (H.inv_mem hx),inv_inv]⟩ }
  have hf : (K : Set A).Finite := by
    have h := Set.finite_coe_iff.mp (inferInstance : Finite H)
    exact (h.union (h.image (fun x => x*r))).subset (by
      rintro x (hx|⟨a,ha,rfl⟩)
      · exact Or.inl hx
      · exact Or.inr ⟨a,ha,rfl⟩)
  exact ⟨K,hf.to_subtype,fun _ hx => Or.inl hx,Or.inr ⟨1,H.one_mem,(one_mul r).symm⟩⟩

theorem gram (H : Subgroup GL2) [Finite H] :
    ∃ Q : Mat, 0 < Q 0 0 ∧ Q 1 0 = Q 0 1 ∧
      ∀ g ∈ H, g.valᵀ * Q * g.val = Q := by
  classical
  let _ := Fintype.ofFinite H
  let F (g : H) := g.val.valᵀ * g.val.val
  refine ⟨∑ g, F g, ?_, ?_, ?_⟩
  · rw [Matrix.sum_apply]
    apply Finset.sum_pos'
    · intro i _
      simp only [F,Matrix.mul_apply,Fin.sum_univ_two,Matrix.transpose_apply]
      exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    · refine ⟨1,Finset.mem_univ _,?_⟩
      change 0 < ((1 : Mat)ᵀ * (1 : Mat)) 0 0
      simp
  · rw [Matrix.sum_apply,Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    simp only [F,Matrix.mul_apply,Fin.sum_univ_two,Matrix.transpose_apply]
    ring
  · intro g hg
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulRight (⟨g,hg⟩ : H)) F)
    apply Finset.sum_congr rfl
    intro i _
    change _ = (i.val.val * g.val)ᵀ * (i.val.val * g.val)
    simp only [F, Matrix.transpose_mul, Matrix.mul_assoc]

private def reflM (s : ℚ) : Mat := !![1,s;0,-1]

private lemma square (s : ℚ) : reflM s * reflM s = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reflM,Matrix.mul_apply,Fin.sum_univ_two]

private lemma reflect (Q A : Mat) (hp : 0 < Q 0 0) (hs : Q 1 0 = Q 0 1)
    (h : Aᵀ * Q * A = Q) (hd : A.det = 1) :
    reflM (2 * Q 0 1 / Q 0 0) * A = A.adjugate * reflM (2 * Q 0 1 / Q 0 0) := by
  have ht : Aᵀ * Q = Q * A.adjugate := by
    calc
      _ = Aᵀ * Q * A * A.adjugate := by
        rw [Matrix.mul_assoc (Aᵀ * Q),Matrix.mul_adjugate,hd,one_smul,Matrix.mul_one]
      _ = _ := by rw [h]
  have hj := congrArg (fun M : Mat => M 0 0) ht
  simp [Matrix.mul_apply,Fin.sum_univ_two,Matrix.transpose_apply,hs,
    Matrix.adjugate_fin_two] at hj
  have he : A 0 0 + (2 * Q 0 1 / Q 0 0) * A 1 0 = A 1 1 := by
    field_simp
    linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reflM, Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two] <;>
    rw [← he] <;> ring

theorem gl2_extend (H : Subgroup GL2) [Finite H]
    (det : ∀ g ∈ H, GeneralLinearGroup.det g = 1) :
    ∃ K : Subgroup GL2, Finite K ∧ H < K := by
  obtain ⟨Q,hp,hs,h⟩ := gram H
  let s := 2 * Q 0 1 / Q 0 0
  let r : GL2 := ⟨reflM s,reflM s,square s,square s⟩
  have hr : r * r = 1 := Units.ext (square s)
  have hc (g) (hg : g ∈ H) : r*g = g⁻¹*r := by
    have hd : g.val.det = 1 := congrArg Units.val (det g hg)
    have hinv : (g⁻¹).val = g.val.adjugate := Units.inv_eq_of_mul_eq_one_right (by
      rw [Matrix.mul_adjugate,hd,one_smul])
    apply Units.ext
    change reflM s * g.val = (g⁻¹).val * reflM s
    rw [hinv]
    exact reflect Q g.val hp hs (h g hg) hd
  obtain ⟨K,fK,le,mem⟩ := extendByInvolution H r hr hc
  refine ⟨K,fK,le,fun kle => ?_⟩
  have bad : (reflM s).det = 1 := congrArg Units.val (det r (kle mem))
  norm_num [reflM,Matrix.det_fin_two] at bad

theorem rankTwo {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (dim : Module.finrank ℚ V = 2)
    (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G] (det : ∀ g ∈ G, LinearEquiv.det g = 1)
    (maximal : ∀ K : Subgroup (V ≃ₗ[ℚ] V), Finite K → G ≤ K → G = K) : False := by
  obtain ⟨E,hE⟩ := coordinates dim
  let H := G.comap E.toMonoidHom
  have hf : Finite H := Finite.of_injective (fun x : H => (⟨E x.val,x.property⟩ : G))
    (by intro x y eq; exact Subtype.ext (E.injective (congrArg Subtype.val eq)))
  have hd (g) (hg : g ∈ H) : GeneralLinearGroup.det g = 1 := by
    rw [← hE]; exact det _ hg
  obtain ⟨K,hK,hlt⟩ := gl2_extend H hd
  let iso := K.equivMapOfInjective E.toMonoidHom E.injective
  have hGK : G ≤ K.map E.toMonoidHom := by
    have he : H.map E.toMonoidHom = G := Subgroup.map_comap_eq_self_of_surjective E.surjective G
    rw [← he]
    exact Subgroup.map_mono hlt.le
  have eq := maximal _ (Finite.of_equiv _ iso.toEquiv) hGK
  apply hlt.not_ge
  intro g hg
  change E g ∈ G
  rw [eq]
  exact ⟨g,hg,rfl⟩

end LowRank
end

/- Primitive -/
section
namespace LowRank
open Matrix
open OMA.R_oeis_a085495_R1_H2_R2

def HasBlocks {V : Type} [AddCommGroup V] [Module ℚ V]
    (G : Subgroup (V ≃ₗ[ℚ] V)) : Prop :=
  ∃ (t u : ℕ), 2 ≤ t ∧ 0 < u ∧
    ∃ e : V ≃ₗ[ℚ] (Fin t → Fin u → ℚ), ∀ g ∈ G, ∃ σ : Equiv.Perm (Fin t),
      ∀ i, ∃ a : (Fin u → ℚ) ≃ₗ[ℚ] (Fin u → ℚ), ∀ x : V, e (g x) i = a (e x (σ i))

def Doubles (d : ℕ) : Prop :=
  ∀ V : Type, ∀ [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V],
    Module.finrank ℚ V = d → 1 ≤ d →
    ∀ G : Subgroup (V ≃ₗ[ℚ] V), Finite G → (∀ g ∈ G, LinearEquiv.det g = 1) →
    ∃ K : Subgroup (V ≃ₗ[ℚ] V), Finite K ∧ 2 * Nat.card G ≤ Nat.card K

theorem block_gap {d : ℕ} (ih : ∀ u, u < d → Doubles u)
    {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (hd : Module.finrank ℚ V = d) (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G]
    (det : ∀ g ∈ G, LinearEquiv.det g = 1)
    (hmax : ∀ K : Subgroup (V ≃ₗ[ℚ] V), Finite K → G ≤ K → G = K)
    (ir : ∀ U : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ U, g x ∈ U) → U = ⊥ ∨ U = ⊤)
    (im : HasBlocks G) :
    ∃ K : Subgroup (V ≃ₗ[ℚ] V), Finite K ∧ 4 * Nat.card G ≤ Nat.card K := by
  obtain ⟨t,u,ht,hu,e,move⟩ := im
  have ueq : Module.finrank ℚ (Fin u → ℚ) = u := by simp
  have htu : d = t*u := by
    rw [← hd,e.finrank_eq,Module.finrank_pi_fintype]
    simp
  have hu' : 1 ≤ Module.finrank ℚ (Fin u → ℚ) := by omega
  have inst : Nontrivial (Fin u → ℚ) := Module.finrank_pos_iff.mp hu'
  have hlt : u < d := by nlinarith
  let j : Fin t := ⟨0,by omega⟩
  exact imprimitive ht hu' G det hmax e j move (transitive_blocks G ir e j move)
    (ih u hlt (Fin u → ℚ) ueq hu)

theorem proper_double {G : Type*} [Group G] {H K : Subgroup G}
    [Finite K] (h : H < K) : 2 * Nat.card H ≤ Nat.card K := by
  have lt : Nat.card H < Nat.card K := by
    change Nat.card ↥(H : Set G) < Nat.card ↥(K : Set G)
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    exact Set.ncard_lt_ncard (show (H : Set G) ⊂ (K : Set G) from h) (Set.toFinite _)
  obtain ⟨j, hj⟩ := Subgroup.card_dvd_of_le h.le
  have two : 2 ≤ j := by
    by_contra! lesser
    interval_cases j <;> simp_all
  rw [hj, Nat.mul_comm]
  exact Nat.mul_le_mul_left _ two

end LowRank
end

/- Blocks -/
section
namespace LowRank
open Matrix
open OMA.R_oeis_a085495_R1_H2_R2

theorem odd_not_maximal {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (odd : Odd (Module.finrank ℚ V))
    (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G] (det : ∀ g ∈ G, LinearEquiv.det g = 1)
    (maximal : ∀ K : Subgroup (V ≃ₗ[ℚ] V), Finite K → G ≤ K → G = K) : False := by
  let n := Module.finrank ℚ V
  obtain ⟨E,hE⟩ := coordinates (V := V) (n := n) rfl
  let sc := Units.map (Int.castRingHom (Matrix (Fin n) (Fin n) ℚ)).toMonoidHom
  have comm (g : G) (u : ℤˣ) : Commute (G.subtype g) (E (sc u)) := by
    have h := (OMA.R_oeis_a085495_R1.sc_comm (E.symm g.val) u).map E.toMonoidHom
    change Commute (E (E.symm g.val)) (E (sc u)) at h
    rw [E.apply_symm_apply] at h
    exact h
  let f := G.subtype.noncommCoprod (E.toMonoidHom.comp sc) comm
  have eq : G = f.range := by
    apply maximal _ (Set.finite_range _).to_subtype
    intro g hg
    exact ⟨(⟨g,hg⟩,1),by simp [f, MonoidHom.noncommCoprod_apply]⟩
  have m : E (sc (-1)) ∈ G := by
    rw [eq]
    exact ⟨(1,-1),by simp [f,MonoidHom.noncommCoprod_apply]⟩
  have bad := det _ m
  rw [hE,show GeneralLinearGroup.det (sc (-1)) = -1 from
    OMA.R_oeis_a085495_R1.det_sc_neg odd] at bad
  exact absurd bad (by decide)

end LowRank
end

/- Conjugation -/
section
namespace Short

theorem aut_index {G : Type} [Group G] (A : Subgroup G) [A.Normal] [Finite A] [IsCyclic A] :
    (MulAut.conjNormal (H := A)).ker.index ≤ (Nat.card A).totient := by
  rw [Subgroup.index_ker, ← IsCyclic.card_mulAut A]
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

end Short
end

/- LatticeAction -/
section
namespace FreeJordan
open Module Matrix
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
variable {n : ℕ}

private theorem stable_lattice (hn : finrank ℚ V = n)
    (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G] :
    ∃ L : Submodule ℤ V, Module.Finite ℤ L ∧ Module.Free ℤ L ∧ finrank ℤ L = n ∧
      ∀ g : G, ∀ x ∈ L, g.val x ∈ L := by
  classical
  let b := Module.finBasisOfFinrankEq ℚ V hn
  let v : G × Fin n → V := fun gi => gi.1.val (b gi.2)
  let L := Submodule.span ℤ (Set.range v)
  have stable (g : G) : L ≤ L.comap (g.val.toLinearMap.restrictScalars ℤ) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨k,i⟩,rfl⟩
    exact Submodule.subset_span (s := Set.range v) ⟨(g*k,i),rfl⟩
  have mem (i : Fin n) : b i ∈ L :=
    Submodule.subset_span ⟨(1,i),rfl⟩
  have : Module.Finite ℤ L := Module.Finite.span_of_finite ℤ (Set.finite_range v)
  have : Module.IsTorsionFree ℤ V := Module.IsTorsionFree.trans ℚ
  have : Module.Free ℤ L := Module.free_of_finite_type_torsion_free'
  refine ⟨L,inferInstance,inferInstance,le_antisymm ?_ ?_,fun g _ hx => stable g hx⟩
  · let c := Module.finBasis ℤ L
    have li : LinearIndependent ℚ (L.subtype ∘ c) :=
      (LinearIndependent.iff_fractionRing ℤ ℚ).mp
        (c.linearIndependent.map' L.subtype L.ker_subtype)
    simpa [hn] using li.fintype_card_le_finrank
  · let w : Fin n → L := fun i => ⟨b i,mem i⟩
    have li : LinearIndependent ℤ w := LinearIndependent.of_comp L.subtype
      ((LinearIndependent.iff_fractionRing ℤ ℚ).mpr b.linearIndependent)
    simpa using li.fintype_card_le_finrank

theorem integral_action (hn : finrank ℚ V = n)
    (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G] :
    ∃ f : G →* GL (Fin n) ℤ, Function.Injective f ∧
      ((∀ g ∈ G, LinearEquiv.det g = 1) → ∀ x : G, GeneralLinearGroup.det (f x) = 1) := by
  classical
  obtain ⟨L,fin,free,rank,stable⟩ := stable_lattice hn G
  let b := Module.finBasisOfFinrankEq ℤ L rank
  have li : LinearIndependent ℚ (L.subtype ∘ b) :=
    (LinearIndependent.iff_fractionRing ℤ ℚ).mp
      (b.linearIndependent.map' L.subtype L.ker_subtype)
  have sz : Fintype.card (Fin n) = finrank ℚ V := by simp [hn]
  let B := basisOfLinearIndependentOfCardEqFinrank' _ li sz
  have same (i : Fin n) : B i = (b i).val :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' _ li sz) i
  have coords (i : Fin n) (x : L) :
      algebraMap ℤ ℚ (b.repr x i) = B.repr x.val i := by
    have h : (Algebra.linearMap ℤ ℚ).comp (b.coord i) =
        ((B.coord i).restrictScalars ℤ).comp L.subtype := by
      apply b.ext
      intro j
      change algebraMap ℤ ℚ (b.repr (b j) i) = B.repr (b j).val i
      rw [← same,b.repr_self_apply,B.repr_self_apply]
      split <;> simp
    exact DFunLike.congr_fun h x
  let r : G →* Module.End ℤ L :=
    { toFun := fun g => (g.val.toLinearMap.restrictScalars ℤ).restrict (stable g)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let M : G →* Matrix (Fin n) (Fin n) ℤ :=
    { toFun := fun g => LinearMap.toMatrix b b (r g)
      map_one' := by rw [map_one,LinearMap.toMatrix_one]
      map_mul' := by intro g h; rw [map_mul,LinearMap.toMatrix_mul] }
  have matrices (g : G) :
      (algebraMap ℤ ℚ).mapMatrix (M g) = LinearMap.toMatrix B B g.val.toLinearMap := by
    ext i j
    change algebraMap ℤ ℚ ((LinearMap.toMatrix b b (r g)) i j) = _
    rw [LinearMap.toMatrix_apply,LinearMap.toMatrix_apply,coords,same]
    rfl
  refine ⟨M.toHomUnits,?_,?_⟩
  · intro g h eq
    have e : M g = M h := congrArg Units.val eq
    apply Subtype.ext
    apply LinearEquiv.toLinearMap_injective
    apply (LinearMap.toMatrix B B).injective
    rw [← matrices,← matrices,e]
  · intro det g
    apply Units.ext
    change (M g).det = 1
    apply IsFractionRing.injective ℤ ℚ
    rw [RingHom.map_det,matrices,LinearMap.det_toMatrix,← LinearEquiv.coe_det,
      det g.val g.property,map_one]
    rfl

end FreeJordan
end

/- OddReduction -/
section
namespace FreeJordan
open Matrix

private theorem second_order {R : Type} [Ring R] (x : R) (a : ℕ) :
    ∃ y : R, (1+x)^a = 1 + a • x + a.choose 2 • (x*x) + (x*x*x)*y := by
  induction a with
  | zero => exact ⟨0,by simp⟩
  | succ a ih =>
    obtain ⟨y,hy⟩ := ih
    refine ⟨y + a.choose 2 • (1 : R) + y*x,?_⟩
    rw [pow_succ,hy,Nat.choose_succ_succ,Nat.choose_one_right]
    simp only [add_mul,mul_add,mul_one,one_mul,smul_mul_assoc,mul_smul_comm,
      mul_assoc,Nat.succ_eq_add_one,add_smul,one_smul]
    abel

variable {n p : ℕ}

private theorem relation (pp : p.Prime) (hp : 3 ≤ p)
    (X B : Matrix (Fin n) (Fin n) ℤ) (base : X = p • B)
    {q : ℕ} (hq : q.Prime) (power : (1+X)^q = 1) :
    ∃ r : ℕ, Nat.Coprime p r ∧ ∃ Y : Matrix (Fin n) (Fin n) ℤ, r • X = X*X*Y := by
  obtain ⟨Y,e⟩ := second_order X q
  have h : q • X + q.choose 2 • (X*X) + X*X*X*Y = 0 := by
    apply add_left_cancel (a := (1 : Matrix (Fin n) (Fin n) ℤ))
    rw [← add_assoc,← add_assoc,← e,power,add_zero]
  by_cases eq : p = q
  · subst q
    obtain ⟨a,ha⟩ := pp.dvd_choose_self (by decide : 2 ≠ 0) (by omega)
    have cubic : X*X*X*Y = p • (X*X*B*Y) := by
      rw [← smul_mul_assoc,← mul_smul_comm,← base]
    rw [ha,mul_smul,cubic,← smul_add,← smul_add] at h
    have small : X + a • (X*X) + X*X*B*Y = 0 := by
      ext i j
      have t := congrArg (fun m : Matrix (Fin n) (Fin n) ℤ => m i j) h
      rw [Matrix.smul_apply,nsmul_eq_mul,Matrix.zero_apply] at t
      exact (mul_eq_zero.mp t).resolve_left (by exact_mod_cast pp.ne_zero)
    refine ⟨1,Nat.coprime_one_right _, -(a • 1 + B*Y),?_⟩
    rw [one_smul,mul_neg,mul_add,mul_smul_comm,mul_one,← mul_assoc]
    rw [add_assoc] at small
    exact eq_neg_of_add_eq_zero_left small
  refine ⟨q,(Nat.coprime_primes pp hq).mpr eq, -(q.choose 2 • 1 + X*Y),?_⟩
  rw [mul_neg,mul_add,mul_smul_comm,mul_one,← mul_assoc]
  rw [add_assoc] at h
  exact eq_neg_of_add_eq_zero_left h

private theorem all_powers (X B Y : Matrix (Fin n) (Fin n) ℤ) (base : X = p • B)
    {r : ℕ} (hr : Nat.Coprime p r) (rel : r • X = X*X*Y) (k : ℕ) :
    ∃ T : Matrix (Fin n) (Fin n) ℤ, X = p^k • T := by
  induction k with
  | zero => exact ⟨X,by simp⟩
  | succ k ih =>
    obtain ⟨T,hT⟩ := ih
    have e : r • X = p^(k+1) • (T*B*Y) := by
      rw [pow_succ,mul_smul,← smul_mul_assoc,← smul_mul_assoc,
        ← mul_smul_comm p,← base,← smul_mul_assoc,← hT]
      exact rel
    have d (i j : Fin n) : ((p^(k+1) : ℕ) : ℤ) ∣ X i j := by
      have t := congrArg (fun m : Matrix (Fin n) (Fin n) ℤ => m i j) e
      rw [Matrix.smul_apply,Matrix.smul_apply,nsmul_eq_mul,nsmul_eq_mul] at t
      have a : ((p^(k+1) : ℕ) : ℤ) ∣ (r : ℤ) * X i j := ⟨_,t⟩
      rw [Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_natCast] at a
      exact Int.natCast_dvd.mpr ((hr.pow_left _).dvd_of_dvd_mul_left a)
    choose U hu using d
    refine ⟨Matrix.of U,?_⟩
    ext i j
    rw [Matrix.smul_apply,nsmul_eq_mul]
    exact hu i j

theorem odd_prime_kernel [Fact p.Prime] (hp : 3 ≤ p) (A : GL (Fin n) ℤ)
    (red : GeneralLinearGroup.map (Int.castRingHom (ZMod p)) A = 1)
    {q : ℕ} (hq : q.Prime) (ha : A^q = 1) : A = 1 := by
  let X := A.val - 1
  have hx : 1+X = A.val := add_sub_cancel _ _
  have power : (1+X)^q = 1 := by
    rw [hx,← Units.val_pow_eq_pow_val,ha]
    rfl
  have d (i j : Fin n) : (p : ℤ) ∣ X i j := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    have h := congrArg (fun a : GL (Fin n) (ZMod p) => a.val i j) red
    change (A.val i j : ZMod p) = (1 : Matrix (Fin n) (Fin n) (ZMod p)) i j at h
    change (((A.val - 1) i j : ℤ) : ZMod p) = 0
    rw [Matrix.sub_apply,Int.cast_sub,h,Matrix.one_apply,Matrix.one_apply]
    split <;> simp
  choose B hB using d
  have base : X = p • Matrix.of B := by
    ext i j
    rw [Matrix.smul_apply,nsmul_eq_mul]
    exact hB i j
  obtain ⟨r,hr,Y,hY⟩ := relation (Fact.out : p.Prime) hp X _ base hq power
  have zero : X = 0 := by
    ext i j
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (X i j).natAbs (show 1 < p by omega)
    obtain ⟨T,hT⟩ := all_powers X _ Y base hr hY k
    have t := congrArg (fun m : Matrix (Fin n) (Fin n) ℤ => m i j) hT
    rw [Matrix.smul_apply,nsmul_eq_mul] at t
    exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      (show ((p^k : ℕ) : ℤ) ∣ X i j from ⟨_,t⟩) (by simpa)
  exact Units.ext (sub_eq_zero.mp zero)

theorem odd_reduction [Fact p.Prime] (hp : 3 ≤ p)
    {G : Type} [Group G] [Finite G] (f : G →* GL (Fin n) ℤ) (inj : Function.Injective f) :
    Function.Injective ((GeneralLinearGroup.map (Int.castRingHom (ZMod p))).comp f) := by
  let F := (GeneralLinearGroup.map (Int.castRingHom (ZMod p))).comp f
  apply (MonoidHom.ker_eq_bot_iff F).mp
  by_contra ne
  have big : 1 < Nat.card F.ker :=
    Finite.one_lt_card_iff_nontrivial.mpr (F.ker.nontrivial_iff_ne_bot.mpr ne)
  obtain ⟨q,hq,dv⟩ := Nat.exists_prime_and_dvd big.ne'
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' q dv
  have e : x^q = 1 := hx ▸ pow_orderOf_eq_one x
  have he : f x.val ^ q = 1 := by
    rw [← map_pow,← Subgroup.coe_pow,e,Subgroup.coe_one,map_one]
  have one : x = 1 := by
    apply Subtype.ext
    apply inj
    rw [Subgroup.coe_one,map_one]
    exact odd_prime_kernel hp _ (MonoidHom.mem_ker.mp x.property) hq he
  rw [one, orderOf_one] at hx
  exact hq.ne_one hx.symm

end FreeJordan
end

/- GLOrder -/
section
namespace FreeJordan
open Matrix

def glOrder (q : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => glOrder q n * q^n * (q^(n+1)-1)

theorem gl_prod (q n : ℕ) :
    glOrder q n = ∏ i ∈ Finset.range n, (q^n - q^i) := by
  induction n with
  | zero => simp [glOrder]
  | succ n ih =>
    rw [glOrder,ih,Finset.prod_range_succ']
    simp only [pow_succ, pow_zero, ← Nat.mul_sub_right_distrib, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_range]

theorem gl_card (q n : ℕ) [Fact q.Prime] :
    Nat.card (GL (Fin n) (ZMod q)) = glOrder q n := by
  rw [Matrix.card_GL_field, ZMod.card, gl_prod,Finset.prod_range]

theorem gl_pos {q : ℕ} (n : ℕ) [Fact q.Prime] : 0 < glOrder q n := by
  rw [← gl_card]
  exact Nat.card_pos

end FreeJordan
end

/- RationalOrder -/
section
namespace FreeJordan
open Module Matrix
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
variable {n : ℕ}

theorem rational_order (hn : finrank ℚ V = n)
    (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G] (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) :
    Nat.card G ∣ glOrder p n := by
  obtain ⟨f,inj,_⟩ := integral_action hn G
  rw [← gl_card]
  exact Subgroup.card_dvd_of_injective _ (odd_reduction hp f inj)

end FreeJordan
end

/- Valuations -/
section
namespace FreeJordan

theorem valuation_step {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hp : ¬ p ∣ q) (n : ℕ) :
    padicValNat p (glOrder q (n+1)) = padicValNat p (glOrder q n) + padicValNat p (q^(n+1)-1) := by
  have h : 1 < q := (Fact.out : q.Prime).one_lt
  have hh : q^(n+1)-1 ≠ 0 := Nat.sub_ne_zero_of_lt (one_lt_pow₀ h (by omega))
  rw [glOrder, padicValNat.mul (mul_ne_zero (gl_pos n).ne' (by positivity)) hh,
    padicValNat.mul (gl_pos n).ne' (by positivity),padicValNat.pow,
    padicValNat.eq_zero_of_not_dvd hp,mul_zero,add_zero]

private theorem mod_rem {p q e : ℕ} (h : q^e ≡ 1 [MOD p]) (n : ℕ) :
    q^n ≡ q^(n%e) [MOD p] := by
  have z := (h.pow (n/e)).mul_left (q^(n%e))
  rwa [one_pow,mul_one,← pow_mul,← pow_add,Nat.mod_add_div] at z

private theorem floor_succ {e n : ℕ} (he : 0 < e) :
    (e ∣ n+1 → (n+1)/e = n/e+1) ∧ (¬ e ∣ n+1 → (n+1)/e = n/e) := by
  have a := Nat.mod_lt n he
  have eq : n+1 = n%e+1 + e*(n/e) := by have := Nat.mod_add_div n e; omega
  have d : (n+1)/e = (n%e+1)/e + n/e := by
    conv => lhs; rw [eq,Nat.add_mul_div_left _ _ he]
  have md : (n+1)%e = (n%e+1)%e := by
    conv => lhs; rw [eq,Nat.add_mul_mod_self_left]
  simp only [Nat.dvd_iff_mod_eq_zero,md,d]
  by_cases h : n%e+1 = e
  · rw [h,Nat.div_self he,Nat.mod_self]; omega
  · rw [Nat.div_eq_of_lt (show n%e+1 < e by omega),Nat.mod_eq_of_lt (show n%e+1 < e by omega)]
    omega

theorem gl_odd {p q e : ℕ} [Fact p.Prime] [Fact q.Prime]
    (op : Odd p) (cop : ¬ p ∣ q) (he : 0 < e) (start : p ∣ q^e-1) (last : ¬ p^2 ∣ q^e-1)
    (primitive : ∀ j, 0 < j → j < e → ¬ q^j ≡ 1 [MOD p]) (n : ℕ) :
    padicValNat p (glOrder q n) = n/e + padicValNat p (n/e).factorial := by
  have hq := (Fact.out : q.Prime).one_lt
  have top := Nat.one_lt_pow he.ne' hq
  have prime := (Nat.modEq_iff_dvd' top.le).mpr start
  have step : padicValNat p (q^e-1) = 1 := by
    have nz := Nat.sub_ne_zero_of_lt top
    have lo := (padicValNat_dvd_iff_le (p := p) (n := 1) nz).mp (by simpa using start)
    have hi := mt (padicValNat_dvd_iff_le nz).mpr last
    omega
  induction n with
  | zero => simp [glOrder]
  | succ n ih =>
    rw [valuation_step cop,ih]
    by_cases dv : e ∣ n+1
    · have eq := (floor_succ (n:=n) he).1 dv
      have mul : e*(n/e+1) = n+1 := by rw [← eq,Nat.mul_div_cancel' dv]
      have r := padicValNat.pow_sub_pow op top start (fun h => cop
        ((Fact.out : p.Prime).dvd_of_dvd_pow h)) (Nat.succ_ne_zero (n/e))
      rw [← pow_mul,mul,one_pow,step] at r
      rw [eq,Nat.factorial_succ,padicValNat.mul (Nat.succ_ne_zero (n/e)) (Nat.factorial_ne_zero _),r]
      simp only [Nat.succ_eq_add_one] at *
      omega
    · have nd : ¬ p ∣ q^(n+1)-1 := by
        intro h
        have congr := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ q (by omega))).mpr h
        rw [Nat.dvd_iff_mod_eq_zero] at dv
        exact primitive _ (Nat.pos_of_ne_zero dv) (Nat.mod_lt _ he)
          ((mod_rem prime.symm (n+1)).symm.trans congr.symm)
      rw [padicValNat.eq_zero_of_not_dvd nd, (floor_succ (n:=n) he).2 dv,add_zero]

end FreeJordan
end

/- MinkowskiOdd -/
section
namespace FreeJordan
open Module

private theorem root_prime (p : ℕ) (hp : p.Prime) (odd : p ≠ 2) :
    ∃ q : ℕ, q.Prime ∧ p < q ∧ ∀ j : ℕ, q^j ≡ 1 [MOD p^2] → p*(p-1) ∣ j := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have := ZMod.isCyclic_units_of_prime_pow p hp odd 2
  obtain ⟨a,ha⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=(ZMod (p^2))ˣ)
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime_pow hp (by decide),show 2-1 = 1 by decide,pow_one] at ha
  obtain ⟨q,large,prime,eq⟩ := Nat.forall_exists_prime_gt_and_modEq p
    (pow_ne_zero 2 hp.ne_zero) (ZMod.val_coe_unit_coprime a)
  refine ⟨q,prime,large,fun j hj => ?_⟩
  rw [← ha,orderOf_dvd_iff_pow_eq_one]
  apply Units.ext
  rw [Units.val_pow_eq_pow_val]
  have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((eq.pow j).symm.trans hj)
  rw [Nat.cast_pow,ZMod.natCast_zmod_val,Nat.cast_one] at h
  exact h

theorem sharp_reduction {p : ℕ} (hp : p.Prime) (odd : p ≠ 2) :
    ∃ q : ℕ, q.Prime ∧ 3 ≤ q ∧ ∀ n : ℕ,
    padicValNat p (glOrder q n) = n/(p-1) + padicValNat p (n/(p-1)).factorial := by
  obtain ⟨q,hq,lt,full⟩ := root_prime p hp odd
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have pp := hp.one_lt
  have pq := hq.one_lt
  have op := hp.odd_of_ne_two odd
  have co : ¬ p ∣ q := fun dv => ((Nat.dvd_prime hq).mp dv).elim hp.ne_one lt.ne
  have e := Nat.ModEq.pow_card_sub_one_eq_one hp (hp.coprime_iff_not_dvd.mpr co).symm
  refine ⟨q,hq,by omega,gl_odd op co (by omega : 0 < p-1)
    ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hq.pos)).mp e.symm) ?_ ?_⟩
  · intro dv
    have big := Nat.le_of_dvd (by omega : 0 < p-1)
      (full _ ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hq.pos)).mpr dv).symm)
    have h := Nat.mul_lt_mul_of_pos_right pp (show 0 < p-1 by omega)
    rw [one_mul] at h
    exact h.not_ge big
  intro j pos small he
  have high := Nat.one_lt_pow pos.ne' pq
  have d := (Nat.modEq_iff_dvd' high.le).mp he.symm
  have h := padicValNat.pow_sub_pow op high d (fun t => co (hp.dvd_of_dvd_pow t)) hp.ne_zero
  rw [one_pow,padicValNat.self pp] at h
  have a := (padicValNat_dvd_iff_le (p:=p) (n:=1) (Nat.sub_ne_zero_of_lt high)).mp
    (by simpa using d)
  have b : p^2 ∣ (q^j)^p-1 :=
    (padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt (Nat.one_lt_pow hp.ne_zero high))).mpr (by omega)
  rw [← pow_mul] at b
  have dj := full (j*p) ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hq.pos)).mpr b).symm
  rw [Nat.mul_comm p] at dj
  exact small.not_ge (Nat.le_of_dvd pos (Nat.dvd_of_mul_dvd_mul_right hp.pos dj))

theorem minkowski_odd {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    {n : ℕ} (hn : finrank ℚ V = n) (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G]
    {p : ℕ} (hp : p.Prime) (odd : p ≠ 2) :
    (Nat.card G).factorization p ≤ n/(p-1) + padicValNat p (n/(p-1)).factorial := by
  obtain ⟨q,hq,large,eq⟩ := sharp_reduction hp odd
  have : Fact q.Prime := ⟨hq⟩
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.factorization_def _ hp, ← eq]
  exact (padicValNat_dvd_iff_le (gl_pos n).ne').mp
    (pow_padicValNat_dvd.trans (rational_order hn G q large))

end FreeJordan
end

/- TwoSplit -/
section
namespace FreeJordan
open Module OMA.R_oeis_a085495_R1_H2_R2

def TwoBoundSplit (m : ℕ) : Prop :=
  ∀ V : Type, ∀ [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V],
    finrank ℚ V = m → 1 ≤ m → ∀ G : Subgroup (V ≃ₗ[ℚ] V), Finite G → IsPGroup 2 G →
      Nat.card G ≤ 2^(m + padicValNat 2 m.factorial)

private theorem two_split_arithmetic (r s : ℕ) :
    2^(r + padicValNat 2 r.factorial) * 2^(s + padicValNat 2 s.factorial) ≤
      2^(r+s + padicValNat 2 (r+s).factorial) := by
  have h : padicValNat 2 r.factorial + padicValNat 2 s.factorial ≤
      padicValNat 2 (r+s).factorial := by
    apply (padicValNat_dvd_iff_le (Nat.factorial_ne_zero (r+s))).mp
    rw [pow_add]
    exact (mul_dvd_mul pow_padicValNat_dvd pow_padicValNat_dvd).trans
      (Nat.factorial_mul_factorial_dvd_factorial_add r s)
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem two_split {n : ℕ} (ih : ∀ m : ℕ, m < n → TwoBoundSplit m)
    {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (hn : finrank ℚ V = n) (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G] (pg : IsPGroup 2 G)
    (red : ¬ ∀ P : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ P, g x ∈ P) → P = ⊥ ∨ P = ⊤) :
    Nat.card G ≤ 2^(n + padicValNat 2 n.factorial) := by
  push Not at red
  obtain ⟨P,hP,ne,nt⟩ := red
  obtain ⟨Q,hq,hQ⟩ := invariant_complement G P hP
  obtain ⟨f,hf⟩ := restrict_group G P hP
  obtain ⟨g,hg⟩ := restrict_group G Q hQ
  have fa : Finite f.range := (Set.finite_range f).to_subtype
  have fb : Finite g.range := (Set.finite_range g).to_subtype
  let F : G → f.range × g.range := fun x => (f.rangeRestrict x,g.rangeRestrict x)
  have inj : Function.Injective F := by
    intro x y h
    have ex : f x = f y := congrArg (fun a : f.range × g.range => a.1.val) h
    have ey : g x = g y := congrArg (fun a : f.range × g.range => a.2.val) h
    apply Subtype.ext
    ext v
    obtain ⟨⟨p,q⟩,rfl⟩ := (P.prodEquivOfIsCompl Q hq).surjective v
    change x.val (p.val + q.val) = y.val (p.val + q.val)
    rw [map_add,map_add,← hf,← hf y,← hg,← hg y,ex,ey]
  have pl := Submodule.one_le_finrank_iff.mpr ne
  have pu := Submodule.finrank_lt nt
  have hd := (Submodule.finrank_add_eq_of_isCompl hq).trans hn
  have a := ih (finrank ℚ P) (by omega) P rfl pl f.range fa
    (pg.of_surjective f.rangeRestrict f.rangeRestrict_surjective)
  have b := ih (finrank ℚ Q) (by omega) Q rfl (by omega) g.range fb
    (pg.of_surjective g.rangeRestrict g.rangeRestrict_surjective)
  have c := Nat.card_le_card_of_injective F inj
  rw [Nat.card_prod] at c
  exact (c.trans (Nat.mul_le_mul a b)).trans (by rw [← hd]; exact two_split_arithmetic _ _)

end FreeJordan
end

/- TwoBlocks -/
section
namespace FreeJordan
open Module OMA.R_oeis_a085495_R1_H2_R2

def TwoBound (m : ℕ) : Prop :=
  ∀ V : Type, ∀ [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V],
    finrank ℚ V = m → 1 ≤ m → ∀ G : Subgroup (V ≃ₗ[ℚ] V), Finite G →
      IsPGroup 2 G → Nat.card G ≤ 2^(m + padicValNat 2 m.factorial)

theorem block_factorial_dvd (t u : ℕ) (hu : 0 < u) :
    t.factorial * u.factorial^t ∣ (t*u).factorial := by
  induction t with
  | zero => simp
  | succ t ih =>
    have dc : (t+1) ∣ (t*u+u).choose u := by
      rw [← Nat.succ_mul, Nat.choose_mul_right hu.ne']
      exact Nat.dvd_mul_right _ _
    rw [Nat.succ_mul, ← Nat.add_choose_mul_factorial_mul_factorial (t*u) u,
      Nat.factorial_succ t, pow_succ]
    have h := Nat.mul_dvd_mul (Nat.mul_dvd_mul dc ih) (dvd_refl u.factorial)
    rwa [← mul_assoc (t+1) t.factorial, mul_assoc ((t+1)*t.factorial)] at h

theorem two_card_iff {n : ℕ} {X : Type} [Group X] [Finite X] (pg : IsPGroup 2 X) :
    Nat.card X ≤ 2^(n + padicValNat 2 n.factorial) ↔ Nat.card X ∣ 2^n * n.factorial := by
  obtain ⟨k,hk⟩ := IsPGroup.iff_card.mp pg
  have hp := Nat.factorial_pos n
  rw [hk, Nat.pow_le_pow_iff_right (by decide : 1 < 2), padicValNat_dvd_iff_le (by positivity),
    padicValNat.mul (by positivity) hp.ne', padicValNat.prime_pow]

variable {V U : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup U] [Module ℚ U]

theorem rational_lifts {t : ℕ} (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G]
    (e : V ≃ₗ[ℚ] (Fin t → U)) (j : Fin t)
    (move : ∀ g ∈ G, ∃ σ : Equiv.Perm (Fin t), ∀ i, ∃ a : U ≃ₗ[ℚ] U,
      ∀ x : V, e (g x) i = a (e x (σ i)))
    (tr : ∀ i, ∃ g ∈ G, ∃ a : U ≃ₗ[ℚ] U, ∀ x : V, e (g x) j = a (e x i)) :
    ∃ (d : V ≃ₗ[ℚ] (Fin t → U)) (A : Subgroup (U ≃ₗ[ℚ] U)), Finite A ∧
      (∀ a : A, ∃ g : G, ∀ x, e (g.val x) j = a.val (e x j)) ∧
      ∀ g ∈ G, ∃ σ : Equiv.Perm (Fin t), ∀ i, ∃ a ∈ A, ∀ x : V, d (g x) i = a (d x (σ i)) := by
  classical
  let A : Subgroup (U ≃ₗ[ℚ] U) :=
    { carrier := {a | ∃ g ∈ G, ∀ x : V, e (g x) j = a (e x j)}
      one_mem' := ⟨1,G.one_mem,fun _ => rfl⟩
      mul_mem' := by
        rintro a b ⟨g,hg,h⟩ ⟨k,hk,h'⟩
        exact ⟨g*k,G.mul_mem hg hk,fun x => by rw [LinearEquiv.mul_apply,h,h',LinearEquiv.mul_apply]⟩
      inv_mem' := by
        rintro a ⟨g,hg,h⟩
        refine ⟨g⁻¹,G.inv_mem hg,fun x => ?_⟩
        change e (g.symm x) j = a.symm (e x j)
        rw [LinearEquiv.eq_symm_apply,← h,LinearEquiv.apply_symm_apply] }
  have ex (a : A) : ∃ g : G, ∀ x, e (g.val x) j = a.val (e x j) := by
      obtain ⟨g,hg,h⟩ := a.property
      exact ⟨⟨g,hg⟩,h⟩
  have fa : Finite A := by
    choose g hg using ex
    apply Finite.of_injective g
    intro a b he
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    have h := hg a (e.symm fun _ => x)
    rw [he,hg b,e.apply_symm_apply] at h
    exact h.symm
  choose r hr b hb using tr
  let d := e.trans (LinearEquiv.piCongrRight b)
  have hd (x) (i) : d x i = e (r i x) j := (hb i x).symm
  refine ⟨d,A,fa,ex,?_⟩
  intro g hg
  obtain ⟨σ,hσ⟩ := move g hg
  refine ⟨σ,fun i => ?_⟩
  obtain ⟨a,ha⟩ := hσ i
  let c := (b (σ i)).symm.trans (a.trans (b i))
  have hc (x : V) : d (g x) i = c (d x (σ i)) := by
    change b i (e (g x) i) = b i (a ((b (σ i)).symm (b (σ i) (e x (σ i)))))
    rw [ha,LinearEquiv.symm_apply_apply]
  refine ⟨c,?_,hc⟩
  refine ⟨r i * (g * (r (σ i))⁻¹),G.mul_mem (hr i) (G.mul_mem hg (G.inv_mem (hr _))),?_⟩
  intro x
  have h := hc ((r (σ i)).symm x)
  rw [hd,hd,LinearEquiv.apply_symm_apply] at h
  exact h

theorem block_two {t : ℕ} (G : Subgroup (V ≃ₗ[ℚ] V)) (pg : IsPGroup 2 G)
    (e : V ≃ₗ[ℚ] (Fin t → U)) (j : Fin t) (A : Subgroup (U ≃ₗ[ℚ] U))
    (lifts : ∀ a : A, ∃ g : G, ∀ x, e (g.val x) j = a.val (e x j)) :
    IsPGroup 2 A := by
  intro a
  obtain ⟨g,act⟩ := lifts a
  obtain ⟨k,hk⟩ := pg g
  have powers (n : ℕ) (x : V) : e ((g^n : G).val x) j = (a^n : A).val (e x j) := by
    induction n with
    | zero => rw [pow_zero,pow_zero]; rfl
    | succ n ih =>
      rw [pow_succ',pow_succ']
      change e (g.val ((g^n : G).val x)) j = a.val ((a^n : A).val (e x j))
      rw [act,ih]
  refine ⟨k,?_⟩
  apply Subtype.ext
  apply LinearEquiv.ext
  intro y
  have h := powers (2^k) (e.symm (fun _ => y))
  rw [hk,e.apply_symm_apply] at h
  change e (e.symm (fun _ => y)) j = _ at h
  rw [e.apply_symm_apply] at h
  exact h.symm

theorem two_blocks {n : ℕ} (ih : ∀ m : ℕ, m < n → TwoBound m)
    [FiniteDimensional ℚ V] (hn : finrank ℚ V = n)
    (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G] (pg : IsPGroup 2 G)
    (ir : ∀ P : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ P, g x ∈ P) → P = ⊥ ∨ P = ⊤)
    (im : LowRank.HasBlocks G) : Nat.card G ≤ 2^(n + padicValNat 2 n.factorial) := by
  obtain ⟨t,u,ht,hu,e,move⟩ := im
  have dim : n = t*u := by
    rw [← hn,e.finrank_eq,Module.finrank_pi_fintype]
    simp
  have : Nontrivial (Fin u → ℚ) := Module.finrank_pos_iff.mp
    (show 0 < finrank ℚ (Fin u → ℚ) by simpa)
  let j : Fin t := ⟨0,by omega⟩
  obtain ⟨d,A,fa,lifts,act⟩ := rational_lifts G e j move (transitive_blocks G ir e j move)
  have pa := block_two G pg e j A lifts
  have small := ih u (by nlinarith) (Fin u → ℚ) (by simp) hu A fa pa
  have dv := (two_card_iff pa).mp small
  obtain ⟨K,fK,size,mem⟩ := wreath d A
  have sub : G ≤ K := fun g hg => mem g (act g hg)
  apply (two_card_iff pg).mpr
  apply (Subgroup.card_dvd_of_le sub).trans
  rw [size,dim]
  apply (Nat.mul_dvd_mul (dvd_refl t.factorial) (pow_dvd_pow_of_dvd dv t)).trans
  rw [mul_pow, ← pow_mul, Nat.mul_comm u t, Nat.mul_left_comm t.factorial]
  exact Nat.mul_dvd_mul (dvd_refl _) (block_factorial_dvd t u hu)

end FreeJordan
end

/- TwoPrimitive -/
section
namespace FreeJordan
open Subgroup Module

private theorem central_element {Q : Type} [Group Q] [Finite Q] (pg : IsPGroup 2 Q)
    (D : Subgroup Q) [D.Normal] (nt : D ≠ ⊥) :
    ∃ z : Q, z ∈ D ∧ z ∈ center Q ∧ z ≠ 1 := by
  let : MulAction Q D := MulAction.compHom D (MulAut.conjNormal (H := D))
  have nontriv : Nontrivial D := D.nontrivial_iff_ne_bot.mpr nt
  obtain ⟨k,pos,eq⟩ := (pg.to_subgroup D).nontrivial_iff_card.mp nontriv
  have dvd : 2 ∣ Nat.card D := eq.symm ▸ dvd_pow_self 2 pos.ne'
  have fixed : (1 : D) ∈ MulAction.fixedPoints Q D := by
    intro q
    exact map_one (MulAut.conjNormal (H := D) q)
  obtain ⟨b,hb,ne⟩ := pg.exists_fixed_point_of_prime_dvd_card_of_fixed_point D dvd fixed
  refine ⟨b.val,b.property,mem_center_iff.mpr ?_,fun e => ne (Subtype.ext e.symm)⟩
  intro q
  apply mul_inv_eq_iff_eq_mul.mp
  exact congrArg D.subtype (hb q)

private theorem lift_abelian {G : Type} [Group G] (A : Subgroup G) [A.Normal]
    (ab : ∀ x y : A, x*y = y*x) (x : G) (cx : x ∈ centralizer (A : Set G))
    (z : G ⧸ A) (hz : QuotientGroup.mk' A x = z) (c : z ∈ center (G ⧸ A)) (ne : z ≠ 1) :
    ∃ B : Subgroup G, B.Normal ∧ (∀ u v : B, u*v = v*u) ∧ A < B := by
  let π := QuotientGroup.mk' A
  let B := (zpowers z).comap π
  have nc : (zpowers z).Normal := by
    constructor
    intro y hy g
    have cen := mem_center_iff.mp ((zpowers_le.mpr c) hy) g
    rwa [cen,mul_assoc,mul_inv_cancel,mul_one]
  have le : A ≤ B := by
    intro a ha
    change π a ∈ zpowers z
    have e : π a = 1 := (QuotientGroup.eq_one_iff _).mpr ha
    rw [e]
    exact one_mem _
  have xmem : x ∈ B := by
    change QuotientGroup.mk' A x ∈ zpowers z
    rw [hz]
    exact mem_zpowers_iff.mpr ⟨1,zpow_one _⟩
  have factor (y : B) : ∃ a ∈ A, ∃ k : ℤ, y.val = a*x^k := by
    obtain ⟨k,hk⟩ := mem_zpowers_iff.mp (show π y.val ∈ zpowers z from y.property)
    refine ⟨y.val*(x^k)⁻¹,?_,k,by group⟩
    apply (QuotientGroup.eq_one_iff _).mp
    change π _ = 1
    rw [map_mul,map_inv,map_zpow, show π x = z from hz,hk,mul_inv_cancel]
  refine ⟨B,nc.comap π,?_,lt_of_le_not_ge le ?_⟩
  · intro u v
    obtain ⟨a,ha,i,iu⟩ := factor u
    obtain ⟨b,hb,j,jv⟩ := factor v
    apply Subtype.ext
    change u.val*v.val = v.val*u.val
    rw [iu,jv]
    have ac : Commute a x := mem_centralizer_iff.mp cx _ ha
    have bc : Commute b x := mem_centralizer_iff.mp cx _ hb
    have amb : Commute a b := congrArg A.subtype (ab ⟨a,ha⟩ ⟨b,hb⟩)
    exact (amb.mul_right (ac.zpow_right j)).mul_left
      ((bc.zpow_right i).symm.mul_right (((Commute.refl x).zpow_left i).zpow_right j))
  · intro rev
    exact ne (hz.symm.trans ((QuotientGroup.eq_one_iff _).mpr (rev xmem)))

theorem full_centralizer {G : Type} [Group G] [Finite G] (pg : IsPGroup 2 G) :
    ∃ A : Subgroup G, A.Normal ∧ (∀ u v : A, u*v = v*u) ∧ centralizer (A : Set G) ≤ A := by
  let S : Set (Subgroup G) := {A | A.Normal ∧ ∀ u v : A, u*v = v*u}
  have ex : S.Nonempty := ⟨⊥,inferInstance,fun _ _ => Subsingleton.elim _ _⟩
  obtain ⟨A,⟨na,ab⟩,maximal⟩ := (Set.toFinite S).exists_maximal ex
  refine ⟨A,na,ab,?_⟩
  let π := QuotientGroup.mk' A
  let C := centralizer (A : Set G)
  let D := C.map π
  have nC : C.Normal := Subgroup.normal_centralizer
  have nD : D.Normal := nC.map π (QuotientGroup.mk'_surjective A)
  have bot : D = ⊥ := by
    by_contra nt
    obtain ⟨z,hz,cz,ne⟩ := central_element (pg.to_quotient A) D nt
    obtain ⟨x,cx,hx⟩ := hz
    obtain ⟨B,nb,b,lt⟩ := lift_abelian A ab x cx z hx cz ne
    exact lt.not_ge (maximal (show B ∈ S from ⟨nb,b⟩) lt.le)
  intro x hx
  have mem : π x ∈ D := ⟨x,hx,rfl⟩
  rw [bot] at mem
  exact (QuotientGroup.eq_one_iff _).mp (Subgroup.mem_bot.mp mem)

private theorem degree_count {s n : ℕ} (one : 1 ≤ n)
    (div : (2^s : ℕ).totient ∣ n) :
    2^s * (2^s : ℕ).totient ≤ 2^(n + padicValNat 2 n.factorial) := by
  cases s with
  | zero =>
    rw [pow_zero,Nat.totient_one,one_mul]
    exact Nat.one_le_pow _ _ (by decide)
  | succ k =>
    rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 2),
      show 2-1=1 by decide,mul_one] at div ⊢
    rw [← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    by_cases z : k = 0
    · omega
    have h := (Nat.mul_le_pow (by decide : 2 ≠ 1) k).trans (Nat.le_of_dvd one div)
    have two : 2 ∣ n.factorial := Nat.dvd_factorial (by decide) (by omega)
    have pos := (padicValNat_dvd_iff_le (p := 2) (n := 1) (Nat.factorial_ne_zero n)).mp
      (by simpa using two)
    omega

theorem two_primitive {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    {n : ℕ} (hn : finrank ℚ V = n) (pos : 1 ≤ n)
    (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G] (pg : IsPGroup 2 G)
    (ir : ∀ U : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ U, g x ∈ U) → U = ⊥ ∨ U = ⊤)
    (pr : ¬ LowRank.HasBlocks G) :
    Nat.card G ≤ 2^(n + padicValNat 2 n.factorial) := by
  obtain ⟨A,na,ab,c⟩ := full_centralizer pg
  obtain ⟨cyc,div⟩ := CyclotomicGap.normal_abelian (by omega) G ir pr A na ab
  let f := MulAut.conjNormal (H := A)
  have le : f.ker ≤ A := by
    intro x hx
    apply c
    apply mem_centralizer_iff.mpr
    intro a ha
    have e : f x = 1 := MonoidHom.mem_ker.mp hx
    have h : x*a*x⁻¹ = a := congrArg (fun t : MulAut A => (t ⟨a,ha⟩).val) e
    exact (mul_inv_eq_iff_eq_mul.mp h).symm
  have idx := (Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
    (Subgroup.index_dvd_of_le le)).trans (Short.aut_index A)
  rw [← A.card_mul_index]
  apply (Nat.mul_le_mul_left _ idx).trans
  obtain ⟨k,hk⟩ := (pg.to_subgroup A).exists_card_eq
  rw [hk,hn] at div
  rw [hk]
  exact degree_count pos div

end FreeJordan
end

/- MinkowskiBound -/
section
namespace FreeJordan
open Module

theorem two_induction (n : ℕ) : TwoBound n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ _ hn pos G fg pg
    by_cases ir : ∀ U : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ U, g x ∈ U) → U = ⊥ ∨ U = ⊤
    · by_cases im : LowRank.HasBlocks G
      · exact two_blocks ih hn G pg ir im
      exact two_primitive hn pos G pg ir im
    exact two_split ih hn G pg ir

variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] {n : ℕ}

theorem minkowski_two (hn : finrank ℚ V = n) (pos : 1 ≤ n)
    (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G] :
    (Nat.card G).factorization 2 ≤ n + padicValNat 2 n.factorial := by
  let P : Sylow 2 G := Classical.arbitrary _
  let S := P.toSubgroup
  let H := S.map G.subtype
  have fs : Finite H := Finite.of_equiv S (S.equivMapOfInjective G.subtype G.subtype_injective).toEquiv
  have b := two_induction n V hn pos H fs (P.isPGroup'.map G.subtype)
  rw [show Nat.card H = Nat.card S from Subgroup.card_map_of_injective G.subtype_injective,
    show Nat.card S = 2^(Nat.card G).factorization 2 from P.card_eq_multiplicity] at b
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp b

def mu (n p : ℕ) := n/(p-1) + padicValNat p (n/(p-1)).factorial

theorem minkowski (hn : finrank ℚ V = n) (pos : 1 ≤ n)
    (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G] {p : ℕ} (hp : p.Prime) :
    (Nat.card G).factorization p ≤ mu n p := by
  by_cases e : p = 2
  · subst p
    simpa [mu] using minkowski_two hn pos G
  exact minkowski_odd hn G hp e

theorem prime_support (hn : finrank ℚ V = n) (pos : 1 ≤ n)
    (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G] (p : ℕ) (hp : p.Prime) (dv : p ∣ Nat.card G) :
    p ≤ n+1 := by
  by_contra h
  have b := minkowski hn pos G hp
  simp [mu, Nat.div_eq_of_lt (show n < p-1 by omega)] at b
  exact ((Nat.factorization_eq_zero_iff _ _).mp b).elim (fun hh => hh hp)
    (fun hh => hh.elim (fun f => f dv) (Nat.card_pos (α:=G)).ne')

theorem support_dvd (hn : finrank ℚ V = n) (pos : 1 ≤ n)
    (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G] (r : ℕ)
    (s : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → p ≤ r) :
    Nat.card G ∣ ∏ p ∈ (Finset.range (r+1)).filter Nat.Prime, p ^ mu n p := by
  refine (Nat.prod_primeFactors_pow_factorization (Nat.card_pos (α:=G)).ne').dvd.trans ?_
  refine dvd_trans (Finset.prod_dvd_prod_of_dvd _ (fun p => p ^ mu n p) ?_)
    (Finset.prod_dvd_prod_of_subset _ _ _ ?_)
  · exact fun p hp => Nat.pow_dvd_pow p (minkowski hn pos G (Nat.prime_of_mem_primeFactors hp))
  · intro p hp
    have pr := Nat.prime_of_mem_primeFactors hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
      (s p pr (Nat.dvd_of_mem_primeFactors hp))),pr⟩

def minkowskiNumber (n : ℕ) := ∏ p ∈ (Finset.range (n+2)).filter Nat.Prime, p ^ mu n p

theorem order_dvd (hn : finrank ℚ V = n) (pos : 1 ≤ n)
    (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G] : Nat.card G ∣ minkowskiNumber n :=
  support_dvd hn pos G (n+1) (prime_support hn pos G)

end FreeJordan
end

/- LargeComparison -/
section
namespace FreeJordan

def w (n p : ℕ) : ℕ := n/(p-1) + (n/(p-1)-1)/(p-1)

end FreeJordan
end

/- PrimeParts -/
section
namespace FreeJordan
open Module

def legendreSteps : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | i+1, k, p => legendreSteps i (k/p) p + k/p

theorem legendreSteps_eq {p : ℕ} (hp : p.Prime) (i k : ℕ) (lt : k < p^i) :
    legendreSteps i k p = padicValNat p k.factorial := by
  let : Fact p.Prime := ⟨hp⟩
  induction i generalizing k with
  | zero =>
    rw [pow_zero] at lt
    simp [show k = 0 by omega,legendreSteps]
  | succ i ih =>
    rw [pow_succ] at lt
    rw [legendreSteps, ih (k/p) ((Nat.div_lt_iff_lt_mul hp.pos).mpr lt),
      ← padicValNat_factorial_mul (p:=p) (k/p), padicValNat_mul_div_factorial]

def upperExp (n p : ℕ) :=
  if n < 128 then n/(p-1) + legendreSteps 7 (n/(p-1)) p else w n p

theorem mu_le_w (n : ℕ) {p : ℕ} (hp : p.Prime) : mu n p ≤ w n p := by
  let : Fact p.Prime := ⟨hp⟩
  have ge := hp.two_le
  apply Nat.add_le_add_left
  by_cases z : n/(p-1) = 0
  · simp [z]
  apply (Nat.le_div_iff_mul_le (by omega : 0 < p-1)).mpr
  rw [Nat.mul_comm]
  have h := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p z
  omega

theorem exponent_choice (n : ℕ) {p : ℕ} (hp : p.Prime) :
    mu n p ≤ upperExp n p ∧ upperExp n p ≤ w n p := by
  have h := mu_le_w n hp
  unfold upperExp
  split
  next hn =>
    have lt := lt_of_le_of_lt (Nat.div_le_self n (p-1)) (hn.trans_le
      (show 128 ≤ p^7 from Nat.pow_le_pow_left hp.two_le 7))
    rw [legendreSteps_eq hp 7 _ lt]
    exact ⟨le_rfl,h⟩
  exact ⟨h,le_rfl⟩

end FreeJordan
end

/- SmallHOne -/
section
namespace FreeJordan
open Module LowRank OMA.R_oeis_a085495_R1_H2_R2
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] {n : ℕ}

theorem two_primitive_square {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    {n : ℕ} (hn : finrank ℚ V = n) (pos : 1 ≤ n)
    (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G] (pg : IsPGroup 2 G)
    (ir : ∀ U : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ U, g x ∈ U) → U = ⊥ ∨ U = ⊤)
    (pr : ¬ LowRank.HasBlocks G) :
    Nat.card G ≤ 2*n*n := by
  obtain ⟨A,na,ab,c⟩ := full_centralizer pg
  obtain ⟨cyc,div⟩ := CyclotomicGap.normal_abelian (by omega) G ir pr A na ab
  let f := MulAut.conjNormal (H := A)
  have le : f.ker ≤ A := by
    intro x hx
    apply c
    apply Subgroup.mem_centralizer_iff.mpr
    intro a ha
    have e : f x = 1 := MonoidHom.mem_ker.mp hx
    have h : x*a*x⁻¹ = a := congrArg (fun t : MulAut A => (t ⟨a,ha⟩).val) e
    exact (mul_inv_eq_iff_eq_mul.mp h).symm
  have idx := (Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
    (Subgroup.index_dvd_of_le le)).trans (Short.aut_index A)
  rw [hn] at div
  have h := Nat.le_of_dvd pos div
  rw [← A.card_mul_index]
  apply Nat.mul_le_mul _ (idx.trans h)
  obtain ⟨k,hk⟩ := (pg.to_subgroup A).exists_card_eq
  rw [hk] at h ⊢
  cases k with
  | zero => rw [pow_zero]; omega
  | succ k =>
    rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 2),
      show 2-1=1 by decide,mul_one] at h
    rw [pow_succ]
    omega

end FreeJordan
end

/- SLBase -/
section
namespace FreeJordan
open Module

def SLInd (m : ℕ) : Prop :=
  ∀ V : Type, ∀ [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V],
    finrank ℚ V = m → 1 ≤ m → ∀ G : Subgroup (V ≃ₗ[ℚ] V), Finite G →
      IsPGroup 2 G → (∀ g ∈ G, LinearEquiv.det g = 1) →
        Nat.card G < 2^(m + padicValNat 2 m.factorial)

end FreeJordan
end

/- SLSplit -/
section
namespace FreeJordan
open Module OMA.R_oeis_a085495_R1_H2_R2

private theorem sl_split_arithmetic (r s : ℕ) :
    2^(r + padicValNat 2 r.factorial) * 2^(s + padicValNat 2 s.factorial) ≤
      2^(r+s + padicValNat 2 (r+s).factorial) := by
  have h : padicValNat 2 r.factorial + padicValNat 2 s.factorial ≤
      padicValNat 2 (r+s).factorial := by
    apply (padicValNat_dvd_iff_le (Nat.factorial_ne_zero (r+s))).mp
    rw [pow_add]
    exact (mul_dvd_mul pow_padicValNat_dvd pow_padicValNat_dvd).trans
      (Nat.factorial_mul_factorial_dvd_factorial_add r s)
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem sl_split {n : ℕ} (ih : ∀ m : ℕ, m < n → SLInd m)
    {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (hn : finrank ℚ V = n) (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G] (pg : IsPGroup 2 G)
    (red : ¬ ∀ P : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ P, g x ∈ P) → P = ⊥ ∨ P = ⊤)
    (det : ∀ g ∈ G, LinearEquiv.det g = 1) :
    Nat.card G < 2^(n + padicValNat 2 n.factorial) := by
  push Not at red
  obtain ⟨P,hP,ne,nt⟩ := red
  obtain ⟨Q,hq,hQ⟩ := invariant_complement G P hP
  obtain ⟨f,hf⟩ := restrict_group G P hP
  obtain ⟨g,hg⟩ := restrict_group G Q hQ
  have fa : Finite f.range := (Set.finite_range f).to_subtype
  have fb : Finite g.range := (Set.finite_range g).to_subtype
  let e := P.prodEquivOfIsCompl Q hq
  obtain ⟨K,fK,card,mem⟩ := blocks e f.range g.range
  have sub : G ≤ K := by
    intro x hx
    let t : G := ⟨x,hx⟩
    have eq : e.symm.trans (((f t).prodCongr (g t)).trans e) = x := by
      ext y
      obtain ⟨⟨u,v⟩,rfl⟩ := e.surjective y
      simp only [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,LinearEquiv.prodCongr_apply]
      change (f t u : V) + (g t v : V) = x (u.val+v.val)
      rw [hf,hg,map_add]
    exact eq ▸ mem _ ⟨t,rfl⟩ _ ⟨t,rfl⟩
  have pl := Submodule.one_le_finrank_iff.mpr ne
  have pu := Submodule.finrank_lt nt
  have hd := (Submodule.finrank_add_eq_of_isCompl hq).trans hn
  have pa := pg.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  have pb := pg.of_surjective g.rangeRestrict g.rangeRestrict_surjective
  have a := two_induction (finrank ℚ P) P rfl pl f.range fa pa
  have b := two_induction (finrank ℚ Q) Q rfl (by omega) g.range fb pb
  have split := sl_split_arithmetic (finrank ℚ P) (finrank ℚ Q)
  rw [hd] at split
  by_contra! big
  have eq : G = K := by
    apply Subgroup.eq_of_le_of_card_ge sub
    rw [card]
    exact (Nat.mul_le_mul a b).trans (split.trans big)
  have detA (x) (hx : x ∈ f.range) : LinearEquiv.det x = 1 := by
    rw [← block_det e x]
    apply det
    rw [eq]
    exact mem _ hx _ g.range.one_mem
  have strict := ih (finrank ℚ P) (by omega) P rfl pl f.range fa pa detA
  have lt := Nat.mul_lt_mul_of_pos_right strict (Nat.card_pos (α := g.range))
  rw [eq,card] at big
  exact big.not_gt (lt.trans_le ((Nat.mul_le_mul_left _ b).trans split))

end FreeJordan
end

/- SLBlocks -/
section
namespace FreeJordan
open Module OMA.R_oeis_a085495_R1_H2_R2

theorem sl_card_iff {n : ℕ} {X : Type} [Group X] [Finite X] (pg : IsPGroup 2 X) :
    Nat.card X < 2^(n + padicValNat 2 n.factorial) ↔ 2 * Nat.card X ∣ 2^n * n.factorial := by
  obtain ⟨k,hk⟩ := IsPGroup.iff_card.mp pg
  have hp := Nat.factorial_pos n
  rw [hk, ← pow_succ', Nat.pow_lt_pow_iff_right (by decide : 1 < 2),
    padicValNat_dvd_iff_le (by positivity),padicValNat.mul (by positivity) hp.ne',
    padicValNat.prime_pow]
  omega

variable {V U : Type} [AddCommGroup V] [Module ℚ V]
  [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]

private theorem block_det_image {t : ℕ} (d : V ≃ₗ[ℚ] (Fin t → U)) (j : Fin t)
    (A : Subgroup (U ≃ₗ[ℚ] U)) (K : Subgroup (V ≃ₗ[ℚ] V))
    (mem : ∀ g : V ≃ₗ[ℚ] V, (∃ σ : Equiv.Perm (Fin t), ∀ i, ∃ a ∈ A,
      ∀ x : V, d (g x) i = a (d x (σ i))) → g ∈ K) :
    (LinearEquiv.det.comp A.subtype).range ≤ (LinearEquiv.det.comp K.subtype).range := by
  classical
  rintro _ ⟨⟨a,ha⟩,rfl⟩
  let f := fun i : Fin t => if i = j then a else (1 : U ≃ₗ[ℚ] U)
  let R : (Fin t → U) ≃ₗ[ℚ] (Fin t → U) := LinearEquiv.piCongrRight f
  let g := (d.trans R).trans d.symm
  have hg : g ∈ K := by
    apply mem
    refine ⟨1,fun i => ⟨f i,?_,?_⟩⟩
    · unfold f; split
      · exact ha
      · exact A.one_mem
    · intro x
      change d (d.symm (R (d x))) i = f i (d x i)
      rw [LinearEquiv.apply_symm_apply]; rfl
  refine ⟨⟨g,hg⟩,?_⟩
  change LinearEquiv.det g = LinearEquiv.det a
  apply (LinearEquiv.det_conj R d.symm).trans
  apply Units.ext
  rw [LinearEquiv.coe_det,LinearEquiv.coe_det]
  have hv (i : Fin t) : LinearMap.det (f i).toLinearMap =
      if i = j then LinearMap.det a.toLinearMap else 1 := by
    unfold f; split
    · rfl
    · exact map_one (LinearMap.det : Module.End ℚ U →* ℚ)
  apply (LinearMap.det_pi (fun i => (f i).toLinearMap)).trans
  simp only [hv,Finset.prod_ite_eq',Finset.mem_univ,if_true]

private theorem even_det_index (G K : Subgroup (V ≃ₗ[ℚ] V)) [Finite K]
    (sub : G ≤ K) (det : ∀ g ∈ G, LinearEquiv.det g = 1)
    (dv : 2 ∣ Nat.card (LinearEquiv.det.comp K.subtype).range) :
    2 * Nat.card G ∣ Nat.card K := by
  let D := LinearEquiv.det.comp K.subtype
  let e := Subgroup.inclusion sub
  have inc : e.range ≤ D.ker := by
    rintro _ ⟨x,rfl⟩
    exact MonoidHom.mem_ker.mpr (det x.val x.property)
  have h : Nat.card G ∣ Nat.card D.ker := by
    rw [Nat.card_congr (MonoidHom.ofInjective (Subgroup.inclusion_injective sub)).toEquiv]
    exact Subgroup.card_dvd_of_le inc
  rw [← D.ker.index_mul_card,Subgroup.index_ker]
  exact Nat.mul_dvd_mul dv h

theorem sl_blocks {n : ℕ} (ih : ∀ m : ℕ, m < n → SLInd m)
    [FiniteDimensional ℚ V] (hn : finrank ℚ V = n)
    (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G] (pg : IsPGroup 2 G)
    (ir : ∀ P : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ P, g x ∈ P) → P = ⊥ ∨ P = ⊤)
    (im : LowRank.HasBlocks G) (det : ∀ g ∈ G, LinearEquiv.det g = 1) :
    Nat.card G < 2^(n + padicValNat 2 n.factorial) := by
  obtain ⟨t,u,ht,hu,e,move⟩ := im
  have dim : n = t*u := by
    rw [← hn,e.finrank_eq,Module.finrank_pi_fintype]
    simp
  have : Nontrivial (Fin u → ℚ) := Module.finrank_pos_iff.mp
    (show 0 < finrank ℚ (Fin u → ℚ) by simpa)
  let j : Fin t := ⟨0,by omega⟩
  obtain ⟨d,A,fa,lifts,act⟩ := rational_lifts G e j move (transitive_blocks G ir e j move)
  have pa := block_two G pg e j A lifts
  obtain ⟨K,fK,size,mem⟩ := wreath d A
  have sub : G ≤ K := fun g hg => mem g (act g hg)
  have step : 2 * Nat.card G ∣ t.factorial * (2^u * u.factorial)^t := by
    by_cases detA : ∀ a ∈ A, LinearEquiv.det a = 1
    · have small := ih u (by nlinarith) (Fin u → ℚ) (by simp) hu A fa pa detA
      have dv := (sl_card_iff pa).mp small
      apply (Nat.mul_dvd_mul (dvd_refl 2) (Subgroup.card_dvd_of_le sub)).trans
      rw [size,Nat.mul_left_comm]
      apply Nat.mul_dvd_mul (dvd_refl _)
      apply dvd_trans _ (pow_dvd_pow_of_dvd dv t)
      rw [mul_pow]
      have two : 2 ∣ 2^t := by simpa using Nat.pow_dvd_pow 2 (show 1 ≤ t by omega)
      exact Nat.mul_dvd_mul two (dvd_refl _)
    let δ := LinearEquiv.det.comp A.subtype
    have ne : δ.range ≠ ⊥ := by
      intro h
      apply detA
      intro a ha
      have mem' : δ ⟨a,ha⟩ ∈ δ.range := ⟨_,rfl⟩
      rw [h] at mem'
      exact Subgroup.mem_bot.mp mem'
    have : Finite δ.range := (Set.finite_range δ).to_subtype
    have pa' := pa.of_surjective δ.rangeRestrict δ.rangeRestrict_surjective
    obtain ⟨k,hk,eq⟩ := pa'.nontrivial_iff_card.mp (δ.range.nontrivial_iff_ne_bot.mpr ne)
    have even : 2 ∣ Nat.card δ.range := by
      rw [eq]
      simpa using Nat.pow_dvd_pow 2 (show 1 ≤ k by omega)
    have dk := even.trans (Subgroup.card_dvd_of_le (block_det_image d j A K mem))
    apply (even_det_index G K sub det dk).trans
    rw [size]
    have dv := (two_card_iff pa).mp (two_induction u _ (by simp) hu A fa pa)
    exact Nat.mul_dvd_mul (dvd_refl _) (pow_dvd_pow_of_dvd dv t)
  apply (sl_card_iff pg).mpr
  apply step.trans
  rw [dim,mul_pow,← pow_mul,Nat.mul_comm u t,Nat.mul_left_comm t.factorial]
  exact Nat.mul_dvd_mul (dvd_refl _) (block_factorial_dvd t u hu)

end FreeJordan
end

/- SLPrimitive -/
section
namespace FreeJordan
open Module LowRank
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] {n : ℕ}

theorem sl_odd_or_two (hn : finrank ℚ V = n) (pos : 1 ≤ n)
    (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G] (pg : IsPGroup 2 G)
    (det : ∀ g ∈ G, LinearEquiv.det g = 1) (dim : Odd n ∨ n = 2) :
    Nat.card G < 2^(n + padicValNat 2 n.factorial) := by
  let S : Set ℕ := {m | ∃ K : Subgroup (V ≃ₗ[ℚ] V), Finite K ∧ G ≤ K ∧ m = Nat.card K}
  have fs : S.Finite := by
    apply (Set.finite_Iic (minkowskiNumber n)).subset
    rintro _ ⟨K,fK,_,rfl⟩
    exact Nat.le_of_dvd (by
      unfold minkowskiNumber
      exact Finset.prod_pos (fun p hp => pow_pos (Finset.mem_filter.mp hp).2.pos _)) (order_dvd hn pos K)
  have ex : S.Nonempty := ⟨Nat.card G,G,inferInstance,le_rfl,rfl⟩
  obtain ⟨_,⟨K,fK,le,rfl⟩,maximal⟩ := fs.exists_maximal ex
  have mx (L : Subgroup (V ≃ₗ[ℚ] V)) (fl : Finite L) (ll : K ≤ L) : K = L := by
    by_contra bad
    have lt : Nat.card K < Nat.card L := by
      change Nat.card ↥(K : Set (V ≃ₗ[ℚ] V)) < Nat.card ↥(L : Set (V ≃ₗ[ℚ] V))
      rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
      have strict : K < L := lt_of_le_of_ne ll bad
      exact Set.ncard_lt_ncard
        (show (K : Set (V ≃ₗ[ℚ] V)) ⊂ (L : Set (V ≃ₗ[ℚ] V)) from strict) (Set.toFinite _)
    exact lt.not_ge (maximal (show Nat.card L ∈ S from ⟨L,fl,le.trans ll,rfl⟩) lt.le)
  let f : K →* ℚˣ := LinearEquiv.det.comp K.subtype
  have ff : Finite f.range := (Set.finite_range f).to_subtype
  have even : 2 ∣ Nat.card f.range := by
    rcases Nat.even_or_odd (Nat.card f.range) with h|h
    · exact even_iff_two_dvd.mp h
    have hd (x) (hx : x ∈ K) : LinearEquiv.det x = 1 := by
      let z := f.rangeRestrict ⟨x,hx⟩
      have e := congrArg (fun y : f.range => y.val.val) (pow_card_eq_one' (x := z))
      apply Units.ext
      apply h.pow_injective
      simpa [z, f] using e
    rcases dim with od|two
    · exact (odd_not_maximal (hn.symm ▸ od) K hd mx).elim
    · exact (rankTwo (hn.trans two) K hd mx).elim
  have div : Nat.card G ∣ Nat.card f.ker := by
    have sub : G.subgroupOf K ≤ f.ker :=
      fun x hx => MonoidHom.mem_ker.mpr (det x.val hx)
    rw [← Nat.card_congr (Subgroup.subgroupOfEquivOfLe le).toEquiv]
    exact Subgroup.card_dvd_of_le sub
  obtain ⟨k,hk⟩ := pg.exists_card_eq
  have dv : 2^(k+1) ∣ Nat.card K := by
    rw [pow_succ,← hk,← f.ker.card_mul_index,Subgroup.index_ker]
    exact mul_dvd_mul div even
  rw [hk]
  apply Nat.pow_lt_pow_right (by decide)
  exact ((Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 2)
    (Nat.card_pos (α := K)).ne').mp dv).trans (minkowski_two hn pos K)

private theorem quadratic_lt (lo : 4 ≤ n) :
    2*n*n < 2^(n + padicValNat 2 n.factorial) := by
  have square : n*n ≤ 2^n := by
    induction n,lo using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      rw [pow_succ]
      nlinarith
  have v := (padicValNat_dvd_iff_le (p := 2) (n := 2) (Nat.factorial_ne_zero n)).mp
    (Nat.dvd_factorial (by decide) lo)
  apply lt_of_le_of_lt (b := 2^(n+1))
  · rw [pow_succ]; nlinarith
  exact Nat.pow_lt_pow_right (by decide) (by omega)

theorem sl_primitive (hn : finrank ℚ V = n) (pos : 1 ≤ n)
    (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G] (pg : IsPGroup 2 G)
    (ir : ∀ U : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ U, g x ∈ U) → U = ⊥ ∨ U = ⊤)
    (pr : ¬ LowRank.HasBlocks G) (det : ∀ g ∈ G, LinearEquiv.det g = 1) :
    Nat.card G < 2^(n + padicValNat 2 n.factorial) := by
  by_cases lo : 4 ≤ n
  · exact lt_of_le_of_lt (two_primitive_square hn pos G pg ir pr) (quadratic_lt lo)
  apply sl_odd_or_two hn pos G pg det
  rcases Nat.even_or_odd n with ⟨k,h⟩|od
  · right; omega
  exact Or.inl od

end FreeJordan
end

/- SpecialBound -/
section
namespace FreeJordan
open Module

theorem sl_induction (n : ℕ) : SLInd n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ _ hn pos G fg pg det
    by_cases ir : ∀ U : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ U, g x ∈ U) → U = ⊥ ∨ U = ⊤
    · by_cases im : LowRank.HasBlocks G
      · exact sl_blocks ih hn G pg ir im det
      exact sl_primitive hn pos G pg ir im det
    exact sl_split ih hn G pg ir det

variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] {n : ℕ}

theorem special_two (hn : finrank ℚ V = n) (pos : 1 ≤ n)
    (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G] (det : ∀ g ∈ G, LinearEquiv.det g = 1) :
    (Nat.card G).factorization 2 < n + padicValNat 2 n.factorial := by
  let P : Sylow 2 G := Classical.arbitrary _
  let S := P.toSubgroup
  let H := S.map G.subtype
  have fs : Finite H := Finite.of_equiv S (S.equivMapOfInjective G.subtype G.subtype_injective).toEquiv
  have hdet : ∀ g ∈ H, LinearEquiv.det g = 1 := by
    rintro _ ⟨a,_,rfl⟩
    exact det a.val a.property
  have b := sl_induction n V hn pos H fs (P.isPGroup'.map G.subtype) hdet
  rw [show Nat.card H = Nat.card S from Subgroup.card_map_of_injective G.subtype_injective,
    show Nat.card S = 2^(Nat.card G).factorization 2 from P.card_eq_multiplicity] at b
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp b

theorem special_dvd (hn : finrank ℚ V = n) (pos : 1 ≤ n)
    (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G] (det : ∀ g ∈ G, LinearEquiv.det g = 1) :
    2 * Nat.card G ∣ minkowskiNumber n := by
  let a := 2 * Nat.card G
  have ha : 0 < a := Nat.mul_pos (by decide) Nat.card_pos
  refine (Nat.prod_primeFactors_pow_factorization ha.ne').dvd.trans ?_
  unfold minkowskiNumber
  refine dvd_trans (Finset.prod_dvd_prod_of_dvd _ (fun p => p ^ mu n p) ?_)
    (Finset.prod_dvd_prod_of_subset _ _ _ ?_)
  · intro p hp
    apply Nat.pow_dvd_pow
    have pr := Nat.prime_of_mem_primeFactors hp
    unfold a
    rw [Nat.factorization_mul (by decide) Nat.card_pos.ne',Finsupp.add_apply]
    by_cases e : p = 2
    · subst p
      rw [Nat.prime_two.factorization_self,add_comm]
      simpa [mu] using Nat.succ_le_of_lt (special_two hn pos G det)
    have nd : ¬ p ∣ 2 := fun h => e ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp h)
    rw [Nat.factorization_eq_zero_of_not_dvd nd,zero_add]
    exact minkowski hn pos G pr
  · intro p hp
    have pr := Nat.prime_of_mem_primeFactors hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,pr⟩
    rcases pr.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hp) with d|d
    · have := Nat.le_of_dvd (by decide : 0 < 2) d
      omega
    exact Nat.lt_succ_of_le (prime_support hn pos G p pr d)

end FreeJordan
end

/- SixthCircle -/
section
namespace Ternary
open Complex

noncomputable def root (m : ℕ) : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I / ↑m)

theorem prim {m : ℕ} (hm : 0 < m) : IsPrimitiveRoot (root m) m :=
  Complex.isPrimitiveRoot_exp m hm.ne'

end Ternary
end

/- VirtualCharacter -/
section
namespace Ternary
open Module
section
variable {X : Type} [Group X]

inductive Virtual : (X → ℂ) → Prop
  | ofRep {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (r : Representation ℂ X W) : Virtual r.character
  | sub {f g} : Virtual f → Virtual g → Virtual (f-g)

namespace Virtual
variable {f g : X → ℂ}

theorem lin (f : X →* ℂ) : Virtual (f : X → ℂ) := by
  let r : Representation ℂ X ℂ :=
    { toFun := fun x => f x • (1 : Module.End ℂ ℂ)
      map_one' := by rw [map_one,one_smul]
      map_mul' := by
        intro x y
        rw [map_mul,smul_mul_assoc,mul_smul_comm,one_mul,smul_smul] }
  have e : r.character = (f : X → ℂ) := by
    funext x
    change LinearMap.trace ℂ ℂ (f x • (1 : Module.End ℂ ℂ)) = f x
    simp [LinearMap.trace_one]
  exact e ▸ (ofRep r)

theorem one : Virtual (1 : X → ℂ) := lin 1

theorem zero : Virtual (0 : X → ℂ) := by
  simpa using (one (X:=X)).sub one

theorem add (hf : Virtual f) (hg : Virtual g) : Virtual (f+g) := by
  simpa using hf.sub (zero.sub hg)

theorem mul (hf : Virtual f) (hg : Virtual g) : Virtual (f*g) := by
  induction hf with
  | sub _ _ i j => rw [sub_mul]; exact i.sub j
  | ofRep r =>
    induction hg with
    | sub _ _ i j => rw [mul_sub]; exact i.sub j
    | ofRep s =>
      rw [← Representation.char_tensor]
      exact ofRep _

theorem integral [Fintype X] (hf : Virtual f) : ∃ z : ℤ, (∑ x : X, f x) = (Nat.card X : ℂ) * z := by
  have ne : (Nat.card X : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  let := invertibleOfNonzero ne
  induction hf with
  | ofRep r =>
    refine ⟨(finrank ℂ r.invariants : ℤ),?_⟩
    rw [Int.cast_natCast,← Representation.card_inv_mul_sum_char_eq_finrank r,
      ← mul_assoc,mul_inv_cancel₀ ne,one_mul]
  | sub _ _ i j =>
    obtain ⟨x,hx⟩ := i
    obtain ⟨y,hy⟩ := j
    exact ⟨x-y,by simp only [Pi.sub_apply,Finset.sum_sub_distrib,hx,hy,Int.cast_sub,mul_sub]⟩

end Virtual
end
variable {V : Type} [AddCommGroup V] [Module ℂ V] (G : Subgroup (V ≃ₗ[ℂ] V))

def naturalRep : Representation ℂ G V where
  toFun g := g.val.toLinearMap
  map_one' := rfl
  map_mul' _ _ := rfl

variable [FiniteDimensional ℂ V]
end Ternary
end

/- MeanPower -/
section
namespace Ternary
open Subgroup

def residues (m : ℕ) : Finset ℕ := (Finset.range m).filter (fun k => m.gcd k = 1)

end Ternary
end

/- Simultaneous -/
section
namespace Arc
open Module Subgroup Ternary
open Module.End Polynomial
variable {V : Type} [AddCommGroup V] [Module ℂ V] {G : Subgroup (V ≃ₗ[ℂ] V)}
  [Finite G]

theorem semisimple (g : G) : Module.End.IsSemisimple g.val.toLinearMap := by
  have hc : (Nat.card G : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have hpow : (g.val.toLinearMap : Module.End ℂ V) ^ (Nat.card G) = 1 := by
    ext x
    rw [Module.End.pow_apply]
    change (⇑g.val)^[Nat.card G] x = x
    rw [← LinearEquiv.pow_apply]
    change (g^(Nat.card G)).val x = x
    rw [pow_card_eq_one']
    rfl
  exact isSemisimple_of_squarefree_aeval_eq_zero
    (separable_X_pow_sub_C (1 : ℂ) hc one_ne_zero).squarefree (by simp [hpow])

theorem simultaneous [FiniteDimensional ℂ V] {d : ℕ} (dim : finrank ℂ V = d)
    {I : Type} (g : I → G) (comm : ∀ i j, g i * g j = g j * g i) :
    ∃ b : Basis (Fin d) ℂ V, ∃ a : I → Fin d → ℂ,
      ∀ i k, (g i).val (b k) = a i k • b k := by
  classical
  let f (i : I) : Module.End ℂ V := (g i).val.toLinearMap
  have pair : Pairwise fun i j => Commute (f i) (f j) := by
    intro i j _
    change f i * f j = f j * f i
    exact congrArg (fun u : G => u.val.toLinearMap) (comm i j)
  have top := iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
    f pair (fun _ => iSup_maxGenEigenspace_eq_top _)
  let S : Set V := {x | ∀ i, ∃ a : ℂ, (g i).val x = a • x}
  have span : ⊤ ≤ Submodule.span ℂ S := by
    rw [← top]
    refine iSup_le fun a x hx => Submodule.subset_span ?_
    intro i
    refine ⟨a i,Module.End.mem_eigenspace_iff.mp ?_⟩
    have le : (⨅ j, (f j).maxGenEigenspace (a j)) ≤ (f i).maxGenEigenspace (a i) :=
      iInf_le _ i
    have hi := le hx
    rw [show f i = (g i).val.toLinearMap from rfl,
      (semisimple _).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace] at hi
    exact hi
  obtain ⟨t,sub,eq,li⟩ := exists_linearIndependent ℂ S
  let v := Basis.mk li (by rw [Subtype.range_coe,eq];exact span)
  have : Finite t := Module.Finite.finite_basis v
  let := Fintype.ofFinite t
  have card : Fintype.card t = d := (Module.finrank_eq_card_basis v).symm.trans dim
  let e := Fintype.equivFinOfCardEq card
  let w := v.reindex e
  have mem (i : Fin d) : w i ∈ S := by
    rw [show w = v.reindex e from rfl,Basis.reindex_apply]
    simp only [v,Basis.mk_apply]
    exact sub (e.symm i).property
  choose a h using fun (i : I) (k : Fin d) => mem k i
  exact ⟨w,a,h⟩

omit [Finite G] in
theorem eigen_pow {g : G} {v : V} {a : ℂ} (eig : g.val v = a • v) (n : ℕ) :
    (g^n).val v = a^n • v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ]
    change g.val ((g^n).val v) = _
    rw [ih,map_smul,eig,smul_smul]

omit [Finite G] in
theorem eigen_order {g : G} {v : V} {a : ℂ} (ne : v ≠ 0) (eig : g.val v = a • v) :
    a^(Nat.card G) = 1 := by
  have h := eigen_pow eig (Nat.card G)
  rw [pow_card_eq_one'] at h
  exact smul_left_injective ℂ ne (h.symm.trans (one_smul ℂ _).symm)

theorem eigen_norm {g : G} {v : V} {a : ℂ} (ne : v ≠ 0) (eig : g.val v = a • v) :
    ‖a‖ = 1 := by
  have h := congrArg Norm.norm (eigen_order ne eig)
  rw [norm_pow,norm_one] at h
  exact (pow_left_inj₀ (norm_nonneg a) zero_le_one (Nat.card_pos (α:=G)).ne').mp (by rwa [one_pow])

end Arc
end

/- TraceIdentity -/
section
namespace TraceOrbit
open Module Subgroup Ternary
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {G : Subgroup (V ≃ₗ[ℂ] V)}
variable [Fintype G]

noncomputable def tr (g : G) := LinearMap.trace ℂ V g.val.toLinearMap

end TraceOrbit
end

/- PowerIdentity -/
section
namespace TraceOrbit
open Module Subgroup Ternary Polynomial
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {G : Subgroup (V ≃ₗ[ℂ] V)}

omit [FiniteDimensional ℂ V] in
theorem trace_eigen {ι : Type} [Fintype ι] (g : G) (b : Basis ι ℂ V)
    {a : ι → ℂ} (e : ∀ i, g.val (b i) = a i • b i) :
    tr g = ∑ i, a i := by
  classical
  rw [tr,LinearMap.trace_eq_matrix_trace ℂ b,Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Matrix.diag_apply,LinearMap.toMatrix_apply,e]

theorem trace_power [Finite G] (g : G) :
    ∃ P : ℚ[X], ∀ k : ℕ, aeval (root (Nat.card G) ^ k) P = tr (g^k) := by
  classical
  have hm : 0 < Nat.card G := Nat.card_pos
  have : NeZero (Nat.card G) := ⟨hm.ne'⟩
  obtain ⟨b,a,e⟩ := Arc.simultaneous rfl (fun _ : Unit => g) fun _ _ => rfl
  have phases (i : Fin (finrank ℂ V)) :
      ∃ t : ℕ, root (Nat.card G) ^ t = a () i := by
    obtain ⟨t,_,h⟩ := (prim hm).eq_pow_of_pow_eq_one (Arc.eigen_order (b.ne_zero i) (e () i))
    exact ⟨t,h⟩
  choose t ht using phases
  refine ⟨∑ i, Polynomial.X ^ t i,fun k => ?_⟩
  rw [map_sum,trace_eigen _ b (fun i => Arc.eigen_pow (e () i) k)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_pow,aeval_X,← pow_mul,mul_comm,pow_mul,ht]

theorem preserve {m k : ℕ} (hm : 0 < m) (hk : m.Coprime k) (P : ℚ[X])
    (zero : aeval (root m) P = 0) : aeval (root m ^ k) P = 0 := by
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero (m : ℚ) := ⟨by exact_mod_cast hm.ne'⟩
  have h := prim hm
  have h' := h.pow_of_coprime k hk.symm
  have eq : minpoly ℚ (root m) = minpoly ℚ (root m ^ k) := by
    rw [← h.minpoly_eq_cyclotomic_of_irreducible (Polynomial.cyclotomic.irreducible_rat hm),
      ← h'.minpoly_eq_cyclotomic_of_irreducible (Polynomial.cyclotomic.irreducible_rat hm)]
  have dvd := minpoly.dvd ℚ (root m) zero
  rw [eq] at dvd
  obtain ⟨Q,rfl⟩ := dvd
  rw [map_mul,minpoly.aeval,zero_mul]

variable [Fintype G]
end TraceOrbit
end

/- RamGeneral -/
section
namespace TraceOrbit
open Ternary ArithmeticFunction

theorem card_residues (m : ℕ) : (residues m).card = m.totient :=
  (Nat.totient_eq_card_coprime m).symm

end TraceOrbit
end

/- TraceInterpolation -/
section
namespace TraceGap
open Ternary
variable {X : Type} [Group X] {χ : X → ℂ}

theorem const_virtual (n : ℕ) : Virtual (fun _ : X => (n : ℂ)) := by
  induction n with
  | zero => simp only [Nat.cast_zero]; exact Virtual.zero
  | succ n ih =>
    have a := ih.add (Virtual.one (X:=X))
    simpa [Nat.cast_add,Pi.add_def,Pi.one_def] using a

noncomputable def interp (χ : X → ℂ) (s n r : ℕ) (x : X) :=
  ∏ i ∈ Finset.range r, (χ x + ((s+1+i : ℕ) : ℂ) - n)

theorem interp_virtual (h : Virtual χ) (s n r : ℕ) :
    Virtual (interp χ s n r) := by
  induction r with
  | zero =>
    unfold interp
    simp only [Finset.range_zero,Finset.prod_empty]
    exact Virtual.one
  | succ r ih =>
    have v := ih.mul ((h.add (const_virtual (s+1+r))).sub (const_virtual n))
    have e : interp χ s n (r+1) = interp χ s n r *
        (χ + (fun _ => ((s+1+r : ℕ) : ℂ)) - (fun _ => (n : ℂ))) := by
      ext x
      simp [interp,Finset.prod_range_succ]
    exact e.symm ▸ v

theorem factorial_dvd [Finite X] {n s m : ℕ} (le : s ≤ m)
    (h : Virtual χ) (id : χ 1 = n)
    (range : ∀ x : X, x ≠ 1 → ∃ a : ℕ, s < a ∧ a ≤ m ∧ χ x + a = (n : ℂ)) :
    Nat.card X * s.factorial ∣ m.factorial := by
  classical
  let := Fintype.ofFinite X
  have z (x : X) (hx : x ≠ 1) : interp χ s n (m-s) x = 0 := by
    obtain ⟨a,ha,am,e⟩ := range x hx
    apply Finset.prod_eq_zero (Finset.mem_range.mpr (show a-(s+1) < m-s by omega))
    rw [Nat.add_sub_of_le ha,e,sub_self]
  obtain ⟨k,hk⟩ := (interp_virtual h s n (m-s)).integral
  rw [Finset.sum_eq_single 1 (fun x _ hx => z x hx) (by simp)] at hk
  have base : interp χ s n (m-s) 1 = ((s+1).ascFactorial (m-s) : ℂ) := by
    rw [interp,Nat.ascFactorial_eq_prod_range,Nat.cast_prod]
    exact Finset.prod_congr rfl (fun i _ => by rw [id];ring)
  rw [base] at hk
  have dv : Nat.card X ∣ (s+1).ascFactorial (m-s) := by
    rw [← Int.natCast_dvd_natCast]
    refine ⟨k,?_⟩
    exact_mod_cast hk
  have r := Nat.mul_dvd_mul_left s.factorial dv
  rw [Nat.factorial_mul_ascFactorial,Nat.add_sub_of_le le,mul_comm] at r
  exact r

end TraceGap
end

/- TracePowers -/
section
namespace TraceGap
open Module Ternary TraceOrbit Polynomial
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {G : Subgroup (V ≃ₗ[ℂ] V)} [Finite G]

theorem integral_trace (g : G) : IsIntegral ℤ (tr g) := by
  obtain ⟨b,a,e⟩ := Arc.simultaneous rfl (fun _ : Unit => g) fun _ _ => rfl
  rw [trace_eigen g b (e ())]
  apply IsIntegral.sum
  intro i _
  apply IsIntegral.of_pow (Nat.card_pos (α:=G))
  rw [Arc.eigen_order (b.ne_zero i) (e () i)]
  exact isIntegral_one

theorem upper (g : G) : (tr g).re ≤ finrank ℂ V := by
  obtain ⟨b,a,e⟩ := Arc.simultaneous rfl (fun _ : Unit => g) fun _ _ => rfl
  rw [trace_eigen g b (e ()),Complex.re_sum]
  apply le_trans (Finset.sum_le_card_nsmul _ _ (1 : ℝ) ?_)
  · simp
  exact fun i _ => (Complex.re_le_norm _).trans_eq (Arc.eigen_norm (b.ne_zero i) (e () i))

theorem power_total (g : G) : 0 ≤ ∑ k ∈ Finset.range (Nat.card G), (tr (g^k)).re := by
  obtain ⟨b,a,e⟩ := Arc.simultaneous rfl (fun _ : Unit => g) fun _ _ => rfl
  have pow (k : ℕ) : tr (g^k) = ∑ i, a () i ^ k :=
    trace_eigen _ b (fun i => Arc.eigen_pow (e () i) k)
  simp_rw [pow,Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [← Complex.re_sum]
  by_cases h : a () i = 1
  · simp [h]
  have eq : ∑ k ∈ Finset.range (Nat.card G), (a () i)^k = 0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr h)
    rw [geom_sum_mul,Arc.eigen_order (b.ne_zero _) (e () _),sub_self,zero_mul]
  rw [eq,Complex.zero_re]

theorem same_trace {g : G} {u : ℚ} (h : tr g = (algebraMap ℚ ℂ) u)
    {k : ℕ} (hk : (Nat.card G).Coprime k) : tr (g^k) = tr g := by
  obtain ⟨P,hp⟩ := trace_power g
  have z : aeval (root (Nat.card G)) (P - C u) = 0 := by
    rw [map_sub,aeval_C,← h,sub_eq_zero]
    simpa using hp 1
  have z' := preserve Nat.card_pos hk _ z
  rwa [map_sub,hp,aeval_C,← h,sub_eq_zero] at z'

end TraceGap
end

/- TracePrime -/
section
namespace TraceGap
open Module Ternary TraceOrbit
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {G : Subgroup (V ≃ₗ[ℂ] V)} [Finite G]

theorem lower {p a : ℕ} (hp : p.Prime) (order : Nat.card G = p^(a+1))
    {g : G} {u : ℚ} (h : tr g = (algebraMap ℚ ℂ) u) :
    0 ≤ ((p-1 : ℕ) : ℝ) * (tr g).re + (finrank ℂ V : ℝ) := by
  let N := Nat.card G
  let I := Finset.range N
  let test := fun k => N.gcd k = 1
  let B := I.filter (fun k => ¬ test k)
  let f := fun k : ℕ => (tr (g^k)).re
  have c : (residues N).card = p^a * (p-1) := by
    rw [card_residues,show N = p^(a+1) from order,Nat.totient_prime_pow_succ hp]
  have cb : B.card = p^a := by
    have d : (residues N).card + B.card = I.card :=
      Finset.card_filter_add_card_filter_not test
    have e : p^a*(p-1) + p^a = N := by
      rw [← Nat.mul_succ,show (p-1).succ = p by have := hp.pos;omega,← pow_succ,← order]
    rw [c,show I.card = N from Finset.card_range N] at d
    exact Nat.add_left_cancel (d.trans e.symm)
  have f1 : ∑ k ∈ residues N, f k = (↑(p^a*(p-1) : ℕ)) * (tr g).re := by
    rw [← c,← nsmul_eq_mul,← Finset.sum_const]
    refine Finset.sum_congr rfl fun k hk => ?_
    unfold f
    rw [same_trace h (Finset.mem_filter.mp hk).2]
  have f2 : ∑ k ∈ B, f k ≤ (↑(p^a : ℕ)) * finrank ℂ V := by
    rw [← cb,← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun k _ => upper _
  have sum : ∑ k ∈ residues N, f k + ∑ k ∈ B, f k = ∑ k ∈ I, f k :=
    Finset.sum_filter_add_sum_filter_not I test f
  have t := (power_total g).trans (sum.ge.trans (add_le_add (le_of_eq f1) f2))
  rw [Nat.cast_mul,mul_assoc,← mul_add] at t
  exact nonneg_of_mul_nonneg_right t (by exact_mod_cast pow_pos hp.pos a)

theorem deficit (n p : ℕ) (hp : p.Prime) (z : ℤ)
    (h : 0 ≤ ((p-1 : ℕ) : ℤ) * z + (n : ℤ)) :
    ((n : ℤ)-z).toNat ≤ n + n/(p-1) := by
  by_cases hz : 0 ≤ z
  · exact le_trans (show ((n:ℤ)-z).toNat ≤ n by omega) (Nat.le_add_right _ _)
  have d : (-z).toNat ≤ n/(p-1) := by
    apply (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hp.one_lt)).mpr
    rw [← Int.ofNat_le,Int.natCast_mul,Int.toNat_of_nonneg (by omega)]
    linarith
  omega

theorem p_bound {p a n s : ℕ} (hp : p.Prime) (order : Nat.card G = p^(a+1))
    (dim : finrank ℂ V = n) (le : s ≤ n)
    (gap : ∀ g : G, g ≠ 1 → ∃ z : ℤ, tr g = (z : ℂ) ∧ z + s < n) :
    Nat.card G * s.factorial ∣ (n+n/(p-1)).factorial := by
  refine factorial_dvd (n:=n) (le.trans (Nat.le_add_right _ _)) (Virtual.ofRep (naturalRep G))
    (by rw [Representation.char_one,dim]) ?_
  intro g hg
  obtain ⟨z,e,lt⟩ := gap g hg
  have l := lower hp order (g:=g) (u:=(z:ℚ)) (by rw [e];simp)
  rw [e,Complex.intCast_re,dim] at l
  refine ⟨((n:ℤ)-z).toNat,by omega,deficit n p hp z (by exact_mod_cast l),?_⟩
  change tr g + _ = _
  rw [e]
  exact_mod_cast (show z + (((n:ℤ)-z).toNat : ℤ) = (n:ℤ) by omega)

end TraceGap
end

/- TraceCutoff -/
section
namespace TraceGap
open FreeJordan

theorem factorial_step (m : ℕ) {p : ℕ} (hp : p.Prime) :
    m.factorial.factorization p = m/p + (m/p).factorial.factorization p := by
  let b := Nat.log p m + 1
  have h : Nat.log p (m / p) < b :=
    Nat.lt_succ_of_le (Nat.log_mono_right (Nat.div_le_self _ _))
  have g : Nat.log p m < b + 1 := by unfold b;omega
  rw [Nat.factorization_factorial hp g,Nat.factorization_factorial hp h,
    Finset.sum_eq_sum_Ico_succ_bot (show 1 < b+1 by unfold b;omega),pow_one,
    ← Finset.sum_Ico_add (fun i => m / p ^ i) 1 b 1]
  refine congrArg (m/p + ·) (Finset.sum_congr rfl (fun i _ => ?_))
  rw [Nat.div_div_eq_div_mul,pow_add,pow_one]

theorem div_cutoff (n : ℕ) {p : ℕ} (hp : p.Prime) :
    (n + n/(p-1))/p = n/(p-1) := by
  have h := Nat.div_add_mod n (p-1)
  have l := Nat.mod_lt n (Nat.sub_pos_of_lt hp.one_lt)
  have c : n/(p-1) * p = (p-1)*(n/(p-1)) + n/(p-1) := by
    rw [← Nat.succ_mul,show (p-1).succ = p by have := hp.pos;omega,mul_comm]
  apply Nat.div_eq_of_lt_le
  · omega
  rw [Nat.succ_mul]
  omega

theorem cutoff (n : ℕ) {p : ℕ} (hp : p.Prime) :
    (n+n/(p-1)).factorial.factorization p = mu n p := by
  rw [factorial_step _ hp,div_cutoff n hp,Nat.factorization_def _ hp,mu]

end TraceGap
end

/- TraceRational -/
section
namespace TraceGap
open Module TraceOrbit
variable {V : Type} [AddCommGroup V] [Module ℚ V]
  (G : Subgroup (V ≃ₗ[ℚ] V))

noncomputable def extend : G →* (TensorProduct ℚ ℂ V ≃ₗ[ℂ] TensorProduct ℚ ℂ V) where
  toFun g := LinearEquiv.baseChange ℚ ℂ V V g.val
  map_one' := by
    apply LinearEquiv.toLinearMap_injective
    exact LinearMap.baseChange_id
  map_mul' g h := by
    apply LinearEquiv.toLinearMap_injective
    exact LinearMap.baseChange_comp h.val.toLinearMap g.val.toLinearMap

variable [FiniteDimensional ℚ V] {G} {n s p a : ℕ}

noncomputable def trQ (g : G) := LinearMap.trace ℚ V g.val.toLinearMap

def Gap (G : Subgroup (V ≃ₗ[ℚ] V)) (s : ℕ) : Prop :=
  ∀ g : G, g ≠ 1 → trQ g + s < (finrank ℚ V : ℚ)

theorem trace_ext (g : G) :
    tr ((extend G).rangeRestrict g) = algebraMap ℚ ℂ (trQ g) :=
  LinearMap.trace_baseChange g.val.toLinearMap ℂ

theorem injective (h : Gap G s) : Function.Injective (extend G) := by
  apply (injective_iff_map_eq_one _).mpr
  intro g he
  by_contra hg
  have he' : (extend G).rangeRestrict g = 1 := Subtype.ext he
  have e := trace_ext g
  rw [he',show tr (1 : (extend G).range) = _ from
    LinearMap.trace_id ℂ (TensorProduct ℚ ℂ V), Module.finrank_baseChange] at e
  have z : trQ g = finrank ℚ V := by
    apply FaithfulSMul.algebraMap_injective ℚ ℂ
    rw [← e,map_natCast]
  have l := h g hg
  rw [z] at l
  linarith [Nat.cast_nonneg (α:=ℚ) s]

theorem int_value [Finite G] (g : G) : ∃ z : ℤ, trQ g = (z : ℚ) := by
  have : Finite (extend G).range :=
    Finite.of_surjective _ (extend G).rangeRestrict_surjective
  have a := integral_trace ((extend G).rangeRestrict g)
  rw [trace_ext] at a
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (IsIntegral.tower_bot (FaithfulSMul.algebraMap_injective ℚ ℂ) a)
  exact ⟨z,by simpa using hz.symm⟩

theorem rational_p [Finite G] (dim : finrank ℚ V = n) (hp : p.Prime)
    (order : Nat.card G = p^a) (le : s ≤ n) (gap : Gap G s) :
    Nat.card G * s.factorial ∣ (n+n/(p-1)).factorial := by
  cases a with
  | zero =>
    rw [order,pow_zero,one_mul]
    exact Nat.factorial_dvd_factorial (le.trans (Nat.le_add_right _ _))
  | succ a =>
    have eq : Nat.card G = Nat.card (extend G).range :=
      Nat.card_congr (MonoidHom.ofInjective (injective gap)).toEquiv
    have : Finite (extend G).range :=
      Finite.of_equiv G (MonoidHom.ofInjective (injective gap)).toEquiv
    rw [eq]
    apply p_bound hp (eq.symm.trans order) (Module.finrank_baseChange.trans dim) le
    intro x hx
    obtain ⟨g,hg⟩ := x.property
    have he : (extend G).rangeRestrict g = x := Subtype.ext hg
    have ne : g ≠ 1 := fun e => hx (he.symm.trans (by rw [e,map_one]))
    obtain ⟨z,hz⟩ := int_value g
    refine ⟨z,by rw [← he,trace_ext,hz,map_intCast],?_⟩
    have lt := gap g ne
    rw [hz,dim] at lt
    exact_mod_cast lt

end TraceGap
end

/- TraceOrder -/
section
namespace TraceGap
open Module FreeJordan
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} [Finite G] {n s p : ℕ}

def PrimeGap (G : Subgroup (V ≃ₗ[ℚ] V)) (p s : ℕ) : Prop :=
  ∀ g : G, g ≠ 1 → (∃ a : ℕ, g^(p^a) = 1) → trQ g + s < (finrank ℚ V : ℚ)

omit [FiniteDimensional ℚ V] [Finite G] in
theorem sylow_gap (gap : PrimeGap G p s) (P : Sylow p G) :
    Gap (P.toSubgroup.map G.subtype) s := by
  intro y hy
  obtain ⟨g,hg,e⟩ := Subgroup.mem_map.mp y.property
  have h : g ≠ 1 := by
    intro eq
    exact hy (Subtype.ext (e.symm.trans (by rw [eq,map_one];rfl)))
  have hpow : ∃ a : ℕ, g^(p^a) = 1 := by
    obtain ⟨a,ha⟩ := P.isPGroup' ⟨g,hg⟩
    exact ⟨a,congrArg P.toSubgroup.subtype ha⟩
  have eq : trQ y = trQ g := by unfold trQ;rw [← e];rfl
  rw [eq]
  exact gap g h hpow

theorem prime_bound (dim : finrank ℚ V = n) (hp : p.Prime) (le : s ≤ n)
    (gap : PrimeGap G p s) :
    (Nat.card G).factorization p + s.factorial.factorization p ≤ mu n p := by
  have : Fact p.Prime := ⟨hp⟩
  let P := Classical.arbitrary (Sylow p G)
  let S := P.toSubgroup
  let H := S.map G.subtype
  have fs : Finite H := Finite.of_equiv S (S.equivMapOfInjective G.subtype G.subtype_injective).toEquiv
  have card : Nat.card H = p ^ (Nat.card G).factorization p :=
    (Subgroup.card_map_of_injective G.subtype_injective).trans P.card_eq_multiplicity
  have dv := rational_p dim hp card le (sylow_gap gap P)
  have l := (Nat.factorization_le_iff_dvd (Nat.mul_pos (Nat.card_pos (α:=H)) (Nat.factorial_pos s)).ne' (Nat.factorial_pos _).ne').mpr dv
  have v := l p
  rw [Nat.factorization_mul (Nat.card_pos (α:=H)).ne' (Nat.factorial_pos _).ne',
    Finsupp.add_apply,card,Nat.factorization_pow_self hp,cutoff n hp] at v
  exact v

theorem assembly {N : ℕ} (pos : 0 < N) (bound : ∀ p : ℕ, p.Prime → N.factorization p ≤ mu n p) :
    N ∣ minkowskiNumber n := by
  refine (Nat.prod_primeFactors_pow_factorization pos.ne').dvd.trans ?_
  refine dvd_trans (Finset.prod_dvd_prod_of_dvd _ (fun p => p ^ mu n p) ?_)
    (Finset.prod_dvd_prod_of_subset _ _ _ ?_)
  · exact fun p hp => Nat.pow_dvd_pow p (bound p (Nat.prime_of_mem_primeFactors hp))
  intro p hp
  have pr := Nat.prime_of_mem_primeFactors hp
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,pr⟩
  by_contra h
  have b := bound p pr
  simp [mu,Nat.div_eq_of_lt (show n < p-1 by omega)] at b
  exact ((Nat.factorization_eq_zero_iff _ _).mp b).elim (fun e => e pr)
    (fun e => e.elim (fun f => f (Nat.dvd_of_mem_primeFactors hp)) pos.ne')

end TraceGap
end

/- RationalFourBound -/
section
namespace Shortest
open Module
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℚ V]
variable {n : ℕ}

structure Shell (G : Subgroup (V ≃ₗ[ℚ] V)) (n : ℕ) where
  L : Submodule ℤ V
  stable : ∀ g : G, ∀ x ∈ L, g.val x ∈ L
  B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ
  symm : ∀ x y, B x y = B y x
  inv : ∀ g : G, ∀ x y, B (g.val x) (g.val y) = B x y
  positive : ∀ x, x ≠ 0 → 0 < B x x
  b : ℚ
  pos : 0 < b
  least : ∀ x ∈ L, x ≠ 0 → b ≤ B x x
  attained : ∃ x ∈ L, B x x = b
  col : V → (Fin n → ZMod 2)
  add : ∀ x ∈ L, ∀ y ∈ L, col (x+y) = col x + col y
  neg : ∀ x ∈ L, col (-x) = col x
  half : ∀ x ∈ L, col x = 0 → ∃ u ∈ L, x = u + u

omit [Module ℚ V] in
private theorem reduce_two (L : Submodule ℤ V) (b : Basis (Fin n) ℤ L) :
    ∃ c : V → (Fin n → ZMod 2),
    (∀ x ∈ L, ∀ y ∈ L, c (x+y) = c x + c y) ∧ (∀ x ∈ L, c (-x) = c x) ∧
    (∀ x ∈ L, c x = 0 → ∃ u ∈ L, x = u + u) := by
  classical
  let c : V → (Fin n → ZMod 2) := fun x =>
    if h : x ∈ L then fun i => (b.equivFun ⟨x,h⟩ i : ZMod 2) else 0
  have eq (x : L) (i : Fin n) : c x.val i = (b.equivFun x i : ZMod 2) := by
    simp [c,x.property]
  refine ⟨c,?_,?_,?_⟩
  · intro x hx y hy
    let X : L := ⟨x,hx⟩
    let Y : L := ⟨y,hy⟩
    funext i
    change c (X+Y).val i = c X.val i + c Y.val i
    rw [eq,eq,eq,map_add,Pi.add_apply,Int.cast_add]
  · intro x hx
    let X : L := ⟨x,hx⟩
    funext i
    change c (-X).val i = c X.val i
    rw [eq,eq,map_neg,Pi.neg_apply,Int.cast_neg]
    exact (by decide : ∀ z : ZMod 2, -z = z) _
  · intro x hx h
    let X : L := ⟨x,hx⟩
    have dvd (i : Fin n) : (2 : ℤ) ∣ b.equivFun X i := by
      have w : ((0 : ℤ) : ZMod 2) = (b.equivFun X i : ZMod 2) := by
        rw [← eq,Int.cast_zero]
        exact (congrFun h i).symm
      simpa using (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).mp w
    choose z hz using dvd
    let u := b.equivFun.symm z
    have hu : X = u + u := by
      apply b.equivFun.injective
      funext i
      rw [map_add,Pi.add_apply,hz,two_mul]
      rw [show b.equivFun u = z from b.equivFun.apply_symm_apply z]
    exact ⟨u.val,u.property,congrArg Subtype.val hu⟩

variable [FiniteDimensional ℚ V]

private theorem stable_lattice (hn : finrank ℚ V = n)
    (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G] :
    ∃ L : Submodule ℤ V, Module.Finite ℤ L ∧ Module.Free ℤ L ∧ finrank ℤ L = n ∧
      ∀ g : G, ∀ x ∈ L, g.val x ∈ L := by
  classical
  let b := Module.finBasisOfFinrankEq ℚ V hn
  let v : G × Fin n → V := fun gi => gi.1.val (b gi.2)
  let L := Submodule.span ℤ (Set.range v)
  have stable (g : G) : L ≤ L.comap (g.val.toLinearMap.restrictScalars ℤ) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨k,i⟩,rfl⟩
    exact Submodule.subset_span (s := Set.range v) ⟨(g*k,i),rfl⟩
  have mem (i : Fin n) : b i ∈ L :=
    Submodule.subset_span ⟨(1,i),rfl⟩
  have : Module.Finite ℤ L := Module.Finite.span_of_finite ℤ (Set.finite_range v)
  have : Module.IsTorsionFree ℤ V := Module.IsTorsionFree.trans ℚ
  have : Module.Free ℤ L := Module.free_of_finite_type_torsion_free'
  refine ⟨L,inferInstance,inferInstance,le_antisymm ?_ ?_,fun g _ hx => stable g hx⟩
  · let c := Module.finBasis ℤ L
    have li : LinearIndependent ℚ (L.subtype ∘ c) :=
      (LinearIndependent.iff_fractionRing ℤ ℚ).mp
        (c.linearIndependent.map' L.subtype L.ker_subtype)
    simpa [hn] using li.fintype_card_le_finrank
  · let w : Fin n → L := fun i => ⟨b i,mem i⟩
    have li : LinearIndependent ℤ w := LinearIndependent.of_comp L.subtype
      ((LinearIndependent.iff_fractionRing ℤ ℚ).mpr b.linearIndependent)
    simpa using li.fintype_card_le_finrank

theorem exists_shell (hn : finrank ℚ V = n) (pn : 0 < n)
    (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G] : Nonempty (Shell G n) := by
  classical
  let : Fintype G := Fintype.ofFinite _
  obtain ⟨L,fin,free,rank,stable⟩ := stable_lattice hn G
  let b := Module.finBasisOfFinrankEq ℤ L rank
  have li : LinearIndependent ℚ (L.subtype ∘ b) :=
    (LinearIndependent.iff_fractionRing ℤ ℚ).mp
      (b.linearIndependent.map' L.subtype L.ker_subtype)
  have sz : Fintype.card (Fin n) = finrank ℚ V := by simp [hn]
  let B := basisOfLinearIndependentOfCardEqFinrank' _ li sz
  have same (i : Fin n) : B i = (b i).val :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' _ li sz) i
  have coords (i : Fin n) (x : L) :
      algebraMap ℤ ℚ (b.repr x i) = B.repr x.val i := by
    have h : (Algebra.linearMap ℤ ℚ).comp (b.coord i) =
        ((B.coord i).restrictScalars ℤ).comp L.subtype := by
      apply b.ext
      intro j
      change algebraMap ℤ ℚ (b.repr (b j) i) = B.repr (b j).val i
      rw [← same,b.repr_self_apply,B.repr_self_apply]
      split <;> simp
    exact DFunLike.congr_fun h x
  let F (g : G) (i : Fin n) : V →ₗ[ℚ] ℚ := (B.coord i).comp g.val.toLinearMap
  let A : V →ₗ[ℚ] V →ₗ[ℚ] ℚ :=
    LinearMap.mk₂ ℚ (fun x y => ∑ g : G, ∑ i, F g i x * F g i y)
      (by intros; simp only [map_add,add_mul,Finset.sum_add_distrib])
      (by intros; simp only [map_smul,smul_eq_mul,Finset.mul_sum,mul_assoc])
      (by intros; simp only [map_add,mul_add,Finset.sum_add_distrib])
      (by intros; simp only [map_smul,smul_eq_mul,Finset.mul_sum,mul_left_comm])
  have form (x y : V) : A x y = ∑ g : G, ∑ i, F g i x * F g i y := rfl
  have sy (x y : V) : A x y = A y x := by
    rw [form,form]; apply Finset.sum_congr rfl; intros
    apply Finset.sum_congr rfl; intros; exact mul_comm _ _
  have inv (k : G) (x y : V) : A (k.val x) (k.val y) = A x y := by
    rw [form,form]
    exact Fintype.sum_equiv (Equiv.mulRight k) _ _ (fun _ => rfl)
  have pos (x : V) (h : x ≠ 0) : 0 < A x x := by
    have ne : ∃ i, F 1 i x ≠ 0 := by
      by_contra! he
      apply h
      apply B.repr.injective
      ext i
      rw [map_zero,Finsupp.zero_apply]
      exact he i
    obtain ⟨i,hi⟩ := ne
    rw [form]
    apply Finset.sum_pos' (fun _ _ => Finset.sum_nonneg (fun _ _ => mul_self_nonneg _))
    exact ⟨1,Finset.mem_univ _,Finset.sum_pos' (fun _ _ => mul_self_nonneg _)
      ⟨i,Finset.mem_univ _,mul_self_pos.mpr hi⟩⟩
  have norm (x : V) (hx : x ∈ L) (ne : x ≠ 0) : ∃ k : ℕ, A x x = k := by
    let v (g : G) : L := ⟨g.val x,stable g x hx⟩
    let t : ℤ := ∑ g : G, ∑ i, b.repr (v g) i * b.repr (v g) i
    have e : A x x = (t : ℚ) := by
      rw [form]
      simp only [t,Int.cast_sum,Int.cast_mul]
      apply Finset.sum_congr rfl; intro g _
      apply Finset.sum_congr rfl; intro i _
      have hc : F g i x = (b.repr (v g) i : ℚ) := (coords i (v g)).symm
      rw [hc]
    have ht : 0 ≤ t := by
      have h := (pos x ne).le
      rw [e] at h
      exact_mod_cast h
    exact ⟨t.toNat,by rw [e,← Int.cast_natCast,Int.toNat_of_nonneg ht]⟩
  let P (k : ℕ) := ∃ x ∈ L, x ≠ 0 ∧ A x x = k
  have ex : ∃ k, P k := by
    let i : Fin n := ⟨0,pn⟩
    have h : B i ∈ L := (same i).symm ▸ (b i).property
    obtain ⟨k,hk⟩ := norm _ h (B.ne_zero i)
    exact ⟨k,_,h,B.ne_zero i,hk⟩
  obtain ⟨x,hx,nx,eq⟩ := Nat.find_spec ex
  obtain ⟨c,add,neg,half⟩ := reduce_two L b
  refine ⟨L,stable,A,sy,inv,pos,Nat.find ex,eq ▸ pos x nx,?_,⟨x,hx,eq⟩,c,add,neg,half⟩
  intro y hy ny
  obtain ⟨k,hk⟩ := norm y hy ny
  rw [hk]
  exact Nat.cast_le.mpr (Nat.find_min' ex ⟨y,hy,ny,hk⟩)

end
end Shortest
namespace Shortest.Shell
open Module
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} {n : ℕ} (Q : Shell G n)

def S : Set V := {x | x ∈ Q.L ∧ Q.B x x = Q.b}

theorem nonempty : Q.S.Nonempty := by
  obtain ⟨x,hx,m⟩ := Q.attained
  exact ⟨x,hx,m⟩

variable {x y u : V}

theorem ne (hx : x ∈ Q.S) : x ≠ 0 := by
  intro h
  have e := hx.2
  rw [h,map_zero] at e
  exact Q.pos.ne e

theorem neg_ne (hx : x ∈ Q.S) : -x ≠ x := by
  intro e
  have z := congrArg (Q.B x) e
  rw [map_neg,hx.2] at z
  linarith [Q.pos]

theorem neg_mem (hx : x ∈ Q.S) : -x ∈ Q.S :=
  ⟨Q.L.neg_mem hx.1,by simp only [map_neg,LinearMap.neg_apply,neg_neg,hx.2]⟩

theorem act (g : G) (hx : x ∈ Q.S) : g.val x ∈ Q.S :=
  ⟨Q.stable g x hx.1,(Q.inv g x x).trans hx.2⟩

theorem doubled (hx : x ∈ Q.L) (hz : Q.col x = 0) (ne : x ≠ 0) :
    4*Q.b ≤ Q.B x x := by
  obtain ⟨w,hw,rfl⟩ := Q.half x hx hz
  have wn : w ≠ 0 := by intro e; exact ne (by rw [e,zero_add])
  simp only [map_add, LinearMap.add_apply]
  linarith [Q.least w hw wn]

theorem sum_rule (x y : V) : Q.B (x+y) (x+y) = Q.B x x + 2 * Q.B x y + Q.B y y := by
  simp only [map_add,LinearMap.add_apply,Q.symm y x]
  ring

theorem sub_rule (x y : V) : Q.B (x-y) (x-y) = Q.B x x - 2 * Q.B x y + Q.B y y := by
  simp only [map_sub,LinearMap.sub_apply,Q.symm y x]
  ring

theorem cost (hx : x ∈ Q.L) (hy : y ∈ Q.L) (hc : Q.col x = Q.col y)
    (hp : x ≠ y) (hm : x ≠ -y) : 4 * Q.b ≤ Q.B x x + Q.B y y := by
  have e : Q.col x + Q.col y = 0 := by
    rw [hc]
    funext i
    exact (by decide : ∀ z : ZMod 2, z + z = 0) _
  have a := Q.doubled (Q.L.add_mem hx hy) ((Q.add x hx y hy).trans e)
    (fun h => hm (eq_neg_of_add_eq_zero_left h))
  have h : Q.col (x-y) = 0 := by
    rw [sub_eq_add_neg,Q.add x hx _ (Q.L.neg_mem hy),Q.neg y hy,e]
  have d := Q.doubled (Q.L.sub_mem hx hy) h (sub_ne_zero.mpr hp)
  rw [Q.sum_rule] at a
  rw [Q.sub_rule] at d
  linarith

theorem same_class (hx : x ∈ Q.S) (hy : y ∈ Q.S) (hc : Q.col x = Q.col y) :
    x = y ∨ x = -y := by
  by_contra! h
  have e := Q.cost hx.1 hy.1 hc h.1 h.2
  linarith [hx.2,hy.2,Q.pos]

def colors (s : Set V) := Q.col '' s

theorem count {s : Set V} (sub : s ⊆ Q.S) (sgn : ∀ x ∈ s, -x ∈ s) :
    s.Finite ∧ s.ncard = 2 * (Q.colors s).ncard := by
  classical
  have lift (a : Q.colors s) : ∃ x ∈ s, Q.col x = a.val := a.property
  choose v hv eq using lift
  let f : Bool × Q.colors s → s :=
    fun a => if a.1 then ⟨-(v a.2),sgn _ (hv _)⟩ else ⟨v a.2,hv _⟩
  have val (i : Bool) (a : Q.colors s) : Q.col (f (i,a)).val = a.val := by
    cases i
    · exact eq a
    exact (Q.neg _ (sub (hv a)).1).trans (eq a)
  have inj : Function.Injective f := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    have e : a = b := Subtype.ext (by rw [← val i a,← val j b,h])
    subst b
    have ne := Q.neg_ne (sub (hv a))
    have k := congrArg Subtype.val h
    cases i <;> cases j
    · rfl
    · exact (ne k.symm).elim
    · exact (ne k).elim
    · rfl
  have sur : Function.Surjective f := by
    rintro ⟨x,hx⟩
    let a : Q.colors s := ⟨_,x,hx,rfl⟩
    rcases Q.same_class (sub hx) (sub (hv a)) (eq a).symm with h|h
    · exact ⟨(false,a),Subtype.ext h.symm⟩
    · exact ⟨(true,a),Subtype.ext h.symm⟩
  have : Finite s := Finite.of_surjective f sur
  refine ⟨Set.finite_coe_iff.mp this,?_⟩
  rw [← Nat.card_coe_set_eq,← Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩),
    Nat.card_prod,Nat.card_coe_set_eq]
  simp

theorem finite : Q.S.Finite := (Q.count (Set.Subset.refl _) (fun _ => Q.neg_mem)).1

end
end Shortest.Shell
namespace Shortest
open Module Subgroup FreeJordan OMA.R_oeis_a085495_R1_H2_R2
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {X : Type} [Group X] [Finite X]

theorem fixed_complement (ρ : X →* V ≃ₗ[ℚ] V) (faith : Function.Injective ρ)
    (det : ∀ g, LinearEquiv.det (ρ g) = 1) (P : Submodule ℚ V)
    (fix : ∀ g, ∀ x ∈ P, ρ g x = x) :
    ∃ Q : Submodule ℚ V, finrank ℚ P + finrank ℚ Q = finrank ℚ V ∧
      ∃ A : Subgroup (Q ≃ₗ[ℚ] Q), Finite A ∧ (∀ a ∈ A, LinearEquiv.det a = 1) ∧
        Nat.card X = Nat.card A := by
  let G := ρ.range
  have : Finite G := (Set.finite_range ρ).to_subtype
  have fx : ∀ g ∈ G, ∀ x ∈ P, g x = x := by
    rintro _ ⟨k,rfl⟩ x hx
    exact fix k x hx
  have hP : ∀ g ∈ G, ∀ x ∈ P, g x ∈ P := fun g hg x hx => (fx g hg x hx).symm ▸ hx
  obtain ⟨Q,hq,hQ⟩ := invariant_complement G P hP
  obtain ⟨f,hf⟩ := restrict_group G Q hQ
  let e := P.prodEquivOfIsCompl Q hq
  have eq (x : G) :
      e.symm.trans (((1 : P ≃ₗ[ℚ] P).prodCongr (f x)).trans e) = x.val := by
    ext y
    obtain ⟨⟨u,v⟩,rfl⟩ := e.surjective y
    simp only [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,LinearEquiv.prodCongr_apply]
    change u.val + (f x v : V) = x.val (u.val+v.val)
    rw [hf,map_add,fx x.val x.property _ u.property]
  have inj : Function.Injective f := by
    intro x y h
    exact Subtype.ext (by rw [← eq x,h,eq y])
  refine ⟨Q,Submodule.finrank_add_eq_of_isCompl hq,f.range,(Set.finite_range f).to_subtype,
    ?_,?_⟩
  · rintro _ ⟨g,rfl⟩
    rw [← block_det_right e,eq]
    obtain ⟨k,hk⟩ := g.property
    rw [← hk]
    exact det k
  · have hc : Nat.card f.range = Nat.card G := Nat.card_range_of_injective inj
    exact (Nat.card_range_of_injective faith).symm.trans hc.symm

theorem tiny {n : ℕ} (hn : finrank ℚ V = n) (pos : 0 < n) (small : n ≤ 4)
    (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G] (det : ∀ g ∈ G, LinearEquiv.det g = 1) :
    2 * Nat.card G ∣ (([2,3,5] : List ℕ).map (fun p => p^upperExp n p)).prod := by
  rw [← List.prod_toFinset _ (by decide : ([2,3,5] : List ℕ).Nodup)]
  apply (special_dvd hn pos G det).trans
  unfold minkowskiNumber
  refine dvd_trans (Finset.prod_dvd_prod_of_dvd _ (fun p => p^upperExp n p) ?_)
    (Finset.prod_dvd_prod_of_subset _ _ _ ?_)
  · exact fun p hp => Nat.pow_dvd_pow _ (exponent_choice n (Finset.mem_filter.mp hp).2).1
  · intro p hp
    obtain ⟨a,b⟩ := Finset.mem_filter.mp hp
    have h := Finset.mem_range.mp a
    have l := b.two_le
    have r : p ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ b)
    simp
    omega

theorem one_dim (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G] (det : ∀ g ∈ G, LinearEquiv.det g = 1)
    (hn : finrank ℚ V ≤ 1) : Nat.card G = 1 := by
  rw [show finrank ℚ V ≤ 1 ↔ finrank ℚ V = 0 ∨ finrank ℚ V = 1 by omega] at hn
  rcases hn with h|h
  · have he : (⊤ : Submodule ℚ V) = ⊥ :=
      Submodule.finrank_eq_zero.mp (by rw [finrank_top]; exact h)
    have z (x : V) : x = 0 := (Submodule.mem_bot ℚ).mp
      (by rw [← he]; exact Submodule.mem_top)
    have : Subsingleton G := ⟨fun g k => Subtype.ext (LinearEquiv.ext
      (fun x => (z _).trans (z _).symm))⟩
    exact Nat.card_unique
  have a := tiny h (by decide) (by decide) G det
  have b := Nat.le_of_dvd (by decide : 0 < 2) (show 2 * Nat.card G ∣ 2 from
    a.trans (by decide +kernel))
  have := Nat.card_pos (α:=G)
  omega

theorem fixed_hyperplane (ρ : X →* V ≃ₗ[ℚ] V) (faith : Function.Injective ρ)
    (det : ∀ g, LinearEquiv.det (ρ g) = 1) (P : Submodule ℚ V)
    (fix : ∀ g, ∀ x ∈ P, ρ g x = x) (d : finrank ℚ V ≤ finrank ℚ P + 1) :
    Nat.card X = 1 := by
  obtain ⟨Q,e,A,f,da,c⟩ := fixed_complement ρ faith det P fix
  exact c.trans (one_dim A da (by omega))

omit [Finite X] in
theorem orbit_order {Y : Type} [MulAction X Y] (x : Y) :
    (MulAction.orbit X x).ncard * Nat.card (MulAction.stabilizer X x) = Nat.card X := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (MulAction.orbitEquivQuotientStabilizer X x),
    ← Subgroup.index_eq_card,mul_comm,card_mul_index]

end Shortest
namespace Shortest
open Module Subgroup FreeJordan OMA.R_oeis_a085495_R1_H2_R2
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {X : Type} [Group X] [Finite X]

theorem fixed_point (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G]
    (det : ∀ g ∈ G, LinearEquiv.det g = 1) (x : V) (ne : x ≠ 0) :
    ∃ Q : Submodule ℚ V, 1 + finrank ℚ Q = finrank ℚ V ∧
      ∃ A : Subgroup (Q ≃ₗ[ℚ] Q), Finite A ∧ (∀ a ∈ A, LinearEquiv.det a = 1) ∧
        Nat.card (MulAction.stabilizer G x) = Nat.card A := by
  let H := MulAction.stabilizer G x
  have f (g : H) (y : V) (hy : y ∈ ℚ ∙ x) :
      (G.subtype.comp H.subtype) g y = y := by
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [map_smul]
    exact congrArg (a • ·) (show g.val.val x = x from g.property)
  have k := fixed_complement (G.subtype.comp H.subtype) (G.subtype_injective.comp H.subtype_injective)
    (fun g => det _ g.val.property) _ f
  rwa [finrank_span_singleton ne] at k

end Shortest
namespace Shortest
open Module
open scoped Pointwise
variable {V : Type} [AddCommGroup V] [Module ℚ V] {s : Set V}

def symmetries (s : Set V) : Subgroup (V ≃ₗ[ℚ] V) :=
  MulAction.stabilizer (V ≃ₗ[ℚ] V) s

theorem symmetry_iff {g : V ≃ₗ[ℚ] V} : g ∈ symmetries s ↔ ∀ y, g y ∈ s ↔ y ∈ s :=
  MulAction.mem_stabilizer_set

theorem symmetry {g : V ≃ₗ[ℚ] V} (fin : s.Finite) (sub : ∀ y ∈ s, g y ∈ s) :
    g ∈ symmetries s := by
  have maps : Set.MapsTo g s s := fun _ hy => sub _ hy
  have bij := (fin.injOn_iff_bijOn_of_mapsTo maps).mp g.injective.injOn
  apply symmetry_iff.mpr
  intro y
  refine ⟨fun h => ?_,sub y⟩
  obtain ⟨z,hz,e⟩ := bij.surjOn h
  exact g.injective e ▸ hz

theorem finite_symmetries (fin : s.Finite) (sp : Submodule.span ℚ s = ⊤) :
    Finite (symmetries s) := by
  have : Finite s := fin.to_subtype
  let f : symmetries s → s → s := fun g x =>
    ⟨g.val x.val,(symmetry_iff.mp g.property x.val).mpr x.property⟩
  refine Finite.of_injective f ?_
  intro g h eq
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_injective
  apply LinearMap.ext_on sp
  intro x hx
  exact congrArg Subtype.val (congrFun eq ⟨x,hx⟩)

theorem span_stable (G : Subgroup (V ≃ₗ[ℚ] V)) (h : G ≤ symmetries s) :
    ∀ g ∈ G, ∀ x ∈ Submodule.span ℚ s, g x ∈ Submodule.span ℚ s := by
  intro g hg
  let P := Submodule.span ℚ s
  have a : P ≤ P.comap g.toLinearMap := by
    apply Submodule.span_le.mpr
    intro x hx
    exact Submodule.subset_span ((symmetry_iff.mp (h hg) x).mpr hx)
  exact fun _ hx => a hx

theorem full_symmetries (G : Subgroup (V ≃ₗ[ℚ] V))
    (mx : ∀ K : Subgroup (V ≃ₗ[ℚ] V), Finite K → G ≤ K → G = K)
    (ir : ∀ P : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ P, g x ∈ P) → P = ⊥ ∨ P = ⊤)
    (fin : s.Finite) (nz : ∃ x ∈ s, x ≠ 0) (sub : ∀ g : G, ∀ x ∈ s, g.val x ∈ s) :
    G = symmetries s := by
  have le : G ≤ symmetries s := fun g hg => symmetry fin (sub ⟨g,hg⟩)
  refine mx _ ?_ le
  apply finite_symmetries fin
  rcases ir _ (span_stable G le) with h|h
  · obtain ⟨x,hx,ne⟩ := nz
    have hx' : x ∈ Submodule.span ℚ s := Submodule.subset_span hx
    rw [h,Submodule.mem_bot] at hx'
    exact (ne hx').elim
  exact h

end Shortest
namespace Shortest
open Module Subgroup
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} [Finite G] {x y : V}

theorem no_reflection (det : ∀ g ∈ G, LinearEquiv.det g = 1) (ne : -x ≠ x)
    {f : Module.Dual ℚ V} (hf : f x = 2) : Module.reflection hf ∉ G := by
  intro h
  let P := LinearMap.ker f
  let H := fixingSubgroup G (P : Set V)
  have bound : finrank ℚ V ≤ finrank ℚ P + 1 := by
    have l := f.range.finrank_le
    rw [Module.finrank_self] at l
    have e : finrank ℚ f.range + finrank ℚ P = finrank ℚ V :=
      f.finrank_range_add_finrank_ker
    omega
  have one : Nat.card H = 1 := fixed_hyperplane (G.subtype.comp H.subtype)
    (G.subtype_injective.comp H.subtype_injective) (fun g => det _ g.val.property)
    P (fun g => (mem_fixingSubgroup_iff G).mp g.property) bound
  let g : G := ⟨_,h⟩
  have m : g ∈ H := by
    apply (mem_fixingSubgroup_iff G).mpr
    intro z hz
    change Module.reflection hf z = z
    rw [Module.reflection_apply,show f z = 0 from hz,zero_smul,sub_zero]
  have sub := (Nat.card_eq_one_iff_unique.mp one).1
  have e : Module.reflection hf x = x :=
    congrArg (fun k : H => k.val.val x) (sub.allEq ⟨g,m⟩ 1)
  exact ne ((Module.reflection_apply_self hf).symm.trans e)

end Shortest
end

/- CellComparison -/
section
namespace Shortest.Cell
open Module
noncomputable section

abbrev I := Fin 4

abbrev E := I → ℚ

def sign (a : Bool) : ℚ := if a then -1 else 1

def axis (i : I) (a : Bool) : E := fun j => if j=i then 2 * sign a else 0

def corner (b : I → Bool) : E := fun j => sign (b j)

def roots : Set E :=
  (Set.range (fun p : I × Bool => axis p.1 p.2)) ∪ Set.range corner

theorem axial (i : I) (a : Bool) : axis i a ∈ roots :=
  .inl ⟨(i,a),rfl⟩

theorem vertex (b : I → Bool) : corner b ∈ roots := .inr ⟨b,rfl⟩

theorem finite_roots : roots.Finite := (Set.finite_range _).union (Set.finite_range _)

theorem full : Submodule.span ℚ roots = ⊤ := by
  let b := Pi.basisFun ℚ I
  apply top_unique
  rw [← b.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  have e : b i = (2:ℚ)⁻¹ • axis i false := by
    funext j
    by_cases h : j = i <;> simp [b,Pi.basisFun_apply,axis,sign,h,eq_comm]
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (axial i false))

def K := symmetries roots

instance : Finite K := finite_symmetries finite_roots full

def signed (b : I → Bool) (p : Equiv.Perm I) : E ≃ₗ[ℚ] E where
  toFun x i := sign (b i) * x (p i)
  invFun x i := sign (b (p.symm i)) * x (p.symm i)
  left_inv x := by
    funext i
    cases e : b (p.symm i) <;> simp [sign,e]
  right_inv x := by
    funext i
    cases e : b i <;> simp [sign,e]
  map_add' x y := by funext i; simp only [Pi.add_apply,mul_add]
  map_smul' c x := by funext i; simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_left_comm]

theorem act (b : I → Bool) (p : Equiv.Perm I) (x : E) (i : I) :
    signed b p x i = sign (b i) * x (p i) := rfl

theorem mul_sign (a b : Bool) : sign a * sign b = sign (xor a b) := by
  cases a <;> cases b <;> norm_num [sign]

theorem act_axis (b : I → Bool) (p : Equiv.Perm I) (i : I) (a : Bool) :
    signed b p (axis i a) = axis (p.symm i) (xor (b (p.symm i)) a) := by
  funext j
  rw [act]
  by_cases h : j = p.symm i
  · subst j
    simp only [axis,Equiv.apply_symm_apply,if_true,← mul_sign]
    ring
  have hn : p j ≠ i := fun e => h (p.eq_symm_apply.mpr e)
  simp [axis,h,hn]

theorem signed_mem (b : I → Bool) (p : Equiv.Perm I) : signed b p ∈ K := by
  apply symmetry finite_roots
  rintro _ (⟨⟨i,a⟩,rfl⟩|⟨c,rfl⟩)
  · rw [act_axis]; exact axial _ _
  have e : signed b p (corner c) = corner (fun i => xor (b i) (c (p i))) :=
    funext (fun i => mul_sign _ _)
  rw [e]
  exact vertex _

abbrev W := (I → Bool) × Equiv.Perm I

def signedElt (w : W) : K := ⟨_,signed_mem w.1 w.2⟩

theorem signed_inj : Function.Injective signedElt := by
  rintro ⟨b,p⟩ ⟨c,q⟩ e
  have eq (x : E) (i : I) : sign (b i) * x (p i) = sign (c i) * x (q i) :=
    congrArg (fun g : K => g.val x i) e
  have same (i : I) : b i = c i := by
    have h := eq (fun _ => 1) i
    rw [mul_one,mul_one] at h
    exact (by decide +kernel : ∀ a c : Bool, sign a = sign c → a = c) _ _ h
  have pp : p = q := by
    apply Equiv.ext
    intro i
    have h := eq (fun j => if j = p i then 1 else 0) i
    by_contra bad
    cases a : b i <;> norm_num [a,Ne.symm bad,sign] at h
  rw [funext same,pp]

end
end Shortest.Cell
namespace Shortest.Cell
open Module
noncomputable section

def normal : E := fun _ => 1

def evaluation : Module.Dual ℚ E where
  toFun x := (x 0 + x 1 + x 2 + x 3) / 2
  map_add' x y := by simp only [Pi.add_apply]; ring
  map_smul' c x := by simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul]; ring

theorem eval_normal : evaluation normal = 2 := by
  change ((1+1+1+1)/2 : ℚ) = 2
  norm_num

def turn := Module.reflection eval_normal

def shift (x : E) (i : I) : ℚ := x i - (x 0 + x 1 + x 2 + x 3)/2

theorem turn_apply (x : E) (i : I) : turn x i = shift x i := by
  rw [turn,Module.reflection_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    show normal i = 1 from rfl,mul_one]
  rfl

private def hit (x : E) : Prop :=
  (∃ i : I, ∃ a : Bool, ∀ j : I, x j = axis i a j) ∨ (∀ j : I, x j = -1 ∨ x j = 1)

private instance (x : E) : Decidable (hit x) := by unfold hit; infer_instance

private theorem to_roots {x : E} (h : hit x) : x ∈ roots := by
  rcases h with ⟨i,a,e⟩|h
  · rw [funext e]; exact axial i a
  let b := fun j => decide (x j = -1)
  have e : x = corner b := by
    funext j
    rcases h j with e|e <;> norm_num [corner,b,e,sign]
  rw [e]
  exact vertex b

private theorem turn_corner (b : I → Bool) : hit (shift (corner b)) := by
  have tab : ∀ a b c d : Bool, hit (shift (corner ![a,b,c,d])) := by
    decide +kernel
  have e : b = ![b 0,b 1,b 2,b 3] := by funext i; fin_cases i <;> rfl
  rw [e]
  exact tab _ _ _ _

theorem turn_mem : turn ∈ K := by
  apply symmetry finite_roots
  intro x hx
  rw [show turn x = shift x from funext (turn_apply x)]
  apply to_roots
  rcases hx with ⟨⟨i,a⟩,rfl⟩|⟨b,rfl⟩
  · exact (by decide +kernel : ∀ i : I, ∀ a : Bool, hit (shift (axis i a))) i a
  exact turn_corner b

def product (x : E) := x 0 * x 1 * x 2 * x 3

def minus : K := signedElt (fun i => decide (i=0),Equiv.refl _)

def half : K := ⟨turn,turn_mem⟩

theorem flip (x : E) : product (minus.val x) = -product x := by
  change product (signed (fun i => decide (i=0)) (Equiv.refl _) x) = _
  change (-1*x 0)*(1*x 1)*(1*x 2)*(1*x 3) = -(x 0 * x 1 * x 2 * x 3)
  ring

def move : Fin 3 → K := ![1,half,minus * half]

def label : Fin 3 → ℚ := ![0,-1,1]

theorem detect (t : Fin 3) (i : I) (a : Bool) :
    product ((move t).val (axis i a)) = label t := by
  have h : product (turn (axis i a)) = -1 := by
    rw [show turn (axis i a) = shift (axis i a) from funext (turn_apply _)]
    exact (by decide +kernel : ∀ j : I, ∀ b : Bool, product (shift (axis j b)) = -1) i a
  fin_cases t
  · exact (by decide +kernel : ∀ j : I, ∀ b : Bool, product (axis j b) = 0) i a
  · exact h
  change product (minus.val (turn (axis i a))) = 1
  rw [flip,h,neg_neg]

theorem order : 1152 ≤ Nat.card K := by
  let F : Fin 3 × W → K := fun z => move z.1 * signedElt z.2
  have code (t : Fin 3) (w : W) : product ((F (t,w)).val (axis 0 false)) = label t := by
    change product ((move t).val (signed w.1 w.2 (axis 0 false))) = label t
    rw [act_axis,detect]
  have inj : Function.Injective F := by
    rintro ⟨t,w⟩ ⟨u,z⟩ e
    have eq : label t = label u := by rw [← code t w,e,code]
    have te := (by decide +kernel : ∀ a b : Fin 3, label a = label b → a = b) t u eq
    subst u
    have we : w = z := signed_inj (mul_left_cancel (show
      move t * signedElt w = move t * signedElt z from e))
    rw [we]
  have c : Nat.card (Fin 3 × W) = 1152 := by
    rw [Nat.card_prod,Nat.card_fin,Nat.card_prod,Nat.card_fun,Nat.card_perm,
      show Nat.card I = 4 from Nat.card_fin _,show Nat.card Bool = 2 by simp]
    decide
  exact c.symm.le.trans (Nat.card_le_card_of_injective _ inj)

end
end Shortest.Cell
namespace Shortest
open Module
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

theorem comparison_group (dim : finrank ℚ V = 4) :
    ∃ K : Subgroup (V ≃ₗ[ℚ] V), Finite K ∧ 1152 ≤ Nat.card K := by
  let e : V ≃ₗ[ℚ] Cell.E := (finBasisOfFinrankEq ℚ V dim).equivFun
  let ρ : Cell.K →* V ≃ₗ[ℚ] V :=
    { toFun := fun g => e.trans (g.val.trans e.symm)
      map_one' := by ext v; exact e.symm_apply_apply v
      map_mul' := by
        intro g h
        ext v
        change e.symm (g.val (h.val (e v))) = e.symm (g.val (e (e.symm (h.val (e v)))))
        rw [e.apply_symm_apply] }
  have inj : Function.Injective ρ := by
    intro g h eq
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    obtain ⟨v,rfl⟩ := e.surjective x
    exact e.symm.injective (congrArg (fun k : V ≃ₗ[ℚ] V => k v) eq)
  refine ⟨ρ.range,(Set.finite_range ρ).to_subtype,?_⟩
  exact Cell.order.trans (Nat.card_range_of_injective inj).symm.le

end Shortest
end

/- ThirdPlane -/
section
namespace Shortest.Shell
open Module Subgroup
variable {V : Type} [AddCommGroup V] [Module ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} {n : ℕ} (Q : Shell G n)

theorem plane_minimum (U : Submodule ℚ V)
    (ne : ∃ v ∈ U, v ∈ Q.L ∧ v ≠ 0) :
    ∃ v ∈ U, v ∈ Q.L ∧ v ≠ 0 ∧
      ∀ w ∈ U, w ∈ Q.L → 4 * Q.B w w ≤ 3 * Q.B v v → w = 0 := by
  classical
  let cost (x : V) : ℕ := ⌊4 * Q.B x x / Q.b⌋₊
  let P (m : ℕ) := ∃ x ∈ U, x ∈ Q.L ∧ x ≠ 0 ∧ cost x = m
  have ex : ∃ m, P m := by
    obtain ⟨x,hx,hx',nx⟩ := ne
    exact ⟨_,x,hx,hx',nx,rfl⟩
  obtain ⟨x,hx,hx',nx,e⟩ := Nat.find_spec ex
  refine ⟨x,hx,hx',nx,?_⟩
  intro w hw hw' le
  by_contra nw
  have lb := Q.least _ hx' nx
  have lt : 4 * Q.B w w / Q.b + 1 ≤ 4 * Q.B x x / Q.b := by
    rw [← div_self Q.pos.ne',← add_div]
    exact (div_le_div_iff_of_pos_right Q.pos).mpr (by linarith)
  have ord : cost x ≤ cost w := e.trans_le (Nat.find_min' ex ⟨w,hw,hw',nw,rfl⟩)
  have low : (cost x : ℚ) ≤ 4 * Q.B w w / Q.b :=
    (Nat.cast_le.mpr ord).trans (Nat.floor_le (div_nonneg
      (mul_nonneg (by norm_num) (Q.positive _ nw).le) Q.pos.le))
  have hi : 4 * Q.B x x / Q.b < (cost x : ℚ) + 1 := Nat.lt_floor_add_one _
  linarith

theorem reduced_pair {U : Submodule ℚ V} {x y : V}
    (lx : x ∈ Q.L) (ly : y ∈ Q.L)
    (sh : ∀ w ∈ U, w ∈ Q.L → 4 * Q.B w w ≤ 3 * Q.B x x → w = 0)
    (span : U = Submodule.span ℚ ({x,y} : Set V))
    (sy : Q.B y y = Q.B x x) (ang : 2 * Q.B x y = - Q.B x x)
    {z : V} (hz : z ∈ U) (lz : z ∈ Q.L) :
    ∃ a b : ℤ, (a : ℚ) • x + (b : ℚ) • y = z := by
  rw [span] at hz
  obtain ⟨a,b,e⟩ := Submodule.mem_span_pair.mp hz
  let c := a - (round a : ℚ)
  let d := b - (round b : ℚ)
  let w := c • x + d • y
  have hw : w ∈ U := by
    rw [span]
    exact Submodule.mem_span_pair.mpr ⟨c,d,rfl⟩
  have eq : w = z - ((round a : ℚ) • x + (round b : ℚ) • y) := by
    rw [← e]
    dsimp [w,c,d]
    module
  have lw : w ∈ Q.L := by
    rw [eq,Int.cast_smul_eq_zsmul,Int.cast_smul_eq_zsmul]
    exact Q.L.sub_mem lz (Q.L.add_mem (Q.L.smul_mem _ lx) (Q.L.smul_mem _ ly))
  have neg : 0 ≤ Q.B x x := by
    by_cases h : x = 0
    · simp [h]
    exact (Q.positive _ h).le
  have small : 4 * Q.B w w ≤ 3 * Q.B x x := by
    have h : 4 * (c*c - c*d + d*d) ≤ 3 := by
      have ac : |c| ≤ 1/2 := abs_sub_round a
      have ad : |d| ≤ 1/2 := abs_sub_round b
      obtain ⟨cl,cu⟩ := abs_le.mp ac
      obtain ⟨dl,du⟩ := abs_le.mp ad
      nlinarith [mul_nonneg (sub_nonneg.mpr cu) (sub_nonneg.mpr cl),
        mul_nonneg (sub_nonneg.mpr du) (sub_nonneg.mpr dl),
        mul_nonneg (sub_nonneg.mpr cu) (sub_nonneg.mpr du),
        mul_nonneg (sub_nonneg.mpr cl) (sub_nonneg.mpr dl)]
    have cross : Q.B x y = -(Q.B x x)/2 := by linarith
    dsimp only [w]
    rw [Q.sum_rule]
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,sy,cross]
    linarith only [mul_le_mul_of_nonneg_right h neg]
  have zero := sh w hw lw small
  rw [eq] at zero
  exact ⟨_,_,(sub_eq_zero.mp zero).symm⟩

end Shortest.Shell
namespace Shortest
open Module Subgroup
variable {V : Type} [AddCommGroup V] [Module ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} {n : ℕ}

def moved (g : V ≃ₗ[ℚ] V) := LinearMap.range (LinearMap.id - g.toLinearMap)

theorem moved_mem (g : V ≃ₗ[ℚ] V) (x : V) : x - g x ∈ moved g :=
  ⟨x,rfl⟩

theorem moved_stable {g : V ≃ₗ[ℚ] V} {x : V} (h : x ∈ moved g) : g x ∈ moved g := by
  obtain ⟨y,rfl⟩ := h
  change g (y - g y) ∈ _
  rw [map_sub]
  exact moved_mem _ _

theorem moved_eq {g : V ≃ₗ[ℚ] V} (pow : g^3 = 1)
    {x : V} (h : x ∈ moved g) : x + g x + g (g x) = 0 := by
  obtain ⟨y,rfl⟩ := h
  have e : g (g (g y)) = y := congrArg (fun f : V ≃ₗ[ℚ] V => f y) pow
  change y - g y + g (y - g y) + g (g (y - g y)) = 0
  rw [map_sub,map_sub,e]
  abel

namespace Shell
variable (Q : Shell G n)

theorem third_geometry {g : G} (pow : g.val^3 = 1)
    {x : V} (hx : x ∈ moved g.val) :
    2 * Q.B x (g.val x) = -Q.B x x ∧
    ∀ w, Q.B (x - g.val x) (w - g.val w) = 3 * Q.B x w := by
  have e := moved_eq pow hx
  have rel (v : V) : Q.B x v + Q.B (g.val x) v + Q.B (g.val (g.val x)) v = 0 := by
    have h : Q.B (x + g.val x + g.val (g.val x)) v = 0 := by rw [e,map_zero]; rfl
    simpa only [map_add,LinearMap.add_apply] using h
  have eq (w : V) := rel (g.val w)
  simp only [Q.inv g] at eq
  constructor
  · have h := eq x
    rw [Q.symm (g.val x)] at h
    linarith
  intro w
  simp only [map_sub,LinearMap.sub_apply,Q.inv g]
  linarith [eq w]

variable [FiniteDimensional ℚ V]

theorem third_span {g : G} {x : V} (hx : x ∈ moved g.val) (nx : x ≠ 0)
    (ang : 2 * Q.B x (g.val x) = - Q.B x x)
    (dim : finrank ℚ (moved g.val) ≤ 2) :
    moved g.val = Submodule.span ℚ ({x,g.val x} : Set V) := by
  have off : g.val x ∉ ℚ ∙ x := by
    intro bad
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp bad
    have pos := Q.positive x nx
    rw [← ha,map_smul,smul_eq_mul] at ang
    have half : a = -1/2 := mul_right_cancel₀ pos.ne' (by linarith)
    have sy := Q.inv g x x
    rw [← ha,half] at sy
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul] at sy
    linarith
  have le : Submodule.span ℚ ({x,g.val x} : Set V) ≤ moved g.val := by
    apply Submodule.span_le.mpr
    rintro y (rfl|h)
    · exact hx
    rw [Set.mem_singleton_iff] at h
    exact h.symm ▸ moved_stable hx
  have lt : ℚ ∙ x < Submodule.span ℚ ({x,g.val x} : Set V) := by
    constructor
    · apply Submodule.span_mono
      exact Set.singleton_subset_iff.mpr (Set.mem_insert _ _)
    intro l
    exact off (l (Submodule.subset_span (by simp)))
  have d := Submodule.finrank_lt_finrank_of_lt lt
  rw [finrank_span_singleton nx] at d
  exact (Submodule.eq_of_le_of_finrank_le le (by omega)).symm

theorem third_integral {g : G} (pow : g.val^3 = 1)
    (dim : finrank ℚ (moved g.val) ≤ 2)
    (ne : ∃ v ∈ moved g.val, v ∈ Q.L ∧ v ≠ 0) :
    ∃ x ∈ Q.L, x ≠ 0 ∧ ∀ w ∈ Q.L, ∃ m : ℤ, 2 * Q.B x w = m * Q.B x x := by
  obtain ⟨x,hx,lx,nx,sh⟩ := Q.plane_minimum _ ne
  obtain ⟨ang,pair⟩ := Q.third_geometry pow hx
  have span := Q.third_span hx nx ang dim
  refine ⟨x,lx,nx,?_⟩
  intro w hw
  have l := Q.L.sub_mem hw (Q.stable g _ hw)
  obtain ⟨a,b,e⟩ := Q.reduced_pair lx (Q.stable g _ lx) sh span (Q.inv g x x) ang
    (moved_mem _ w) l
  refine ⟨a-b,?_⟩
  have h := pair w
  rw [← e] at h
  simp only [map_sub,LinearMap.sub_apply,map_add,map_smul,smul_eq_mul,
    Q.inv g,Q.symm (g.val x) x] at h
  rw [Int.cast_sub]
  linarith only [h,congrArg ((a : ℚ) * ·) ang,congrArg ((b : ℚ) * ·) ang]

end Shell
end Shortest
namespace Shortest
open Module Subgroup
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} [Finite G] {n : ℕ}

theorem Shell.no_root (Q : Shell G n) (det : ∀ g ∈ G, LinearEquiv.det g = 1)
    (eq : G = symmetries Q.S) {x : V} (lx : x ∈ Q.L) (nx : x ≠ 0)
    (root : ∀ w ∈ Q.L, ∃ m : ℤ, 2 * Q.B x w = m * Q.B x x) : False := by
  let f : Module.Dual ℚ V := (2 / Q.B x x) • Q.B x
  have pos := (Q.positive _ nx).ne'
  have val (y : V) : f y = 2 * Q.B x y / Q.B x x := by
    simp only [f,LinearMap.smul_apply,smul_eq_mul,div_mul_eq_mul_div]
  have hf : f x = 2 := by rw [val,mul_div_cancel_right₀ _ pos]
  have ne : -x ≠ x := by
    intro h
    have t := congrArg (Q.B x) h
    rw [map_neg] at t
    exact pos (neg_eq_self.mp t)
  apply no_reflection det ne hf
  rw [eq]
  apply symmetry Q.finite
  intro y hy
  obtain ⟨m,hm⟩ := root y hy.1
  rw [Module.reflection_apply,val,hm,mul_div_cancel_right₀ _ pos]
  constructor
  · rw [Int.cast_smul_eq_zsmul]
    exact Q.L.sub_mem hy.1 (Q.L.smul_mem _ lx)
  rw [Q.sub_rule,hy.2,Q.symm y ((m : ℚ) • x)]
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
  linarith only [congrArg ((m : ℚ) * ·) hm]

theorem no_third_plane (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G]
    (det : ∀ g ∈ G, LinearEquiv.det g = 1)
    (mx : ∀ K : Subgroup (V ≃ₗ[ℚ] V), Finite K → G ≤ K → G = K)
    (ir : ∀ P : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ P, g x ∈ P) → P = ⊥ ∨ P = ⊤)
    (g : G) (p : g^3 = 1) (ng : g ≠ 1) : 2 < finrank ℚ (moved g.val) := by
  have : Nontrivial V := by
    by_contra! h
    exact ng (Subtype.ext (LinearEquiv.ext fun x => Subsingleton.elim _ _))
  obtain ⟨Q⟩ := exists_shell rfl (finrank_pos_iff.mpr this) G
  obtain ⟨v,hv⟩ := Q.nonempty
  have eq := full_symmetries G mx ir Q.finite ⟨v,hv,Q.ne hv⟩ (fun h _ => Q.act h)
  have top : Submodule.span ℚ Q.S = ⊤ := by
    rcases ir _ (span_stable G eq.le) with b|t
    · have h : v ∈ Submodule.span ℚ Q.S := Submodule.subset_span hv
      rw [b,Submodule.mem_bot] at h
      exact (Q.ne hv h).elim
    exact t
  have mov : ∃ y ∈ Q.S, y ≠ g.val y := by
    by_contra! bad
    apply ng
    apply Subtype.ext
    apply LinearEquiv.toLinearMap_injective
    exact LinearMap.ext_on top (fun x h => (bad x h).symm)
  obtain ⟨y,hy,ny⟩ := mov
  have e : g.val^3 = 1 := congrArg G.subtype p
  by_contra! dim
  obtain ⟨x,lx,nx,hx⟩ := Q.third_integral e dim
    ⟨_,moved_mem _ y,Q.L.sub_mem hy.1 (Q.stable g y hy.1),sub_ne_zero.mpr ny⟩
  exact Q.no_root det eq lx nx hx

end Shortest
end

/- OrthogonalPacking -/
section
namespace BinaryPlane
open Module Subgroup

theorem two (x : (ZMod 2)) : x = 0 ∨ x = 1 :=
  (by decide : ∀ x : (ZMod 2), x = 0 ∨ x = 1) x

theorem twice (x : (ZMod 2)) : x + x = 0 :=
  (by decide : ∀ x : (ZMod 2), x + x = 0) x

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

theorem twiceV (x : V) : x + x = 0 := by
  have e := congrArg (fun c : (ZMod 2) => c • x) (twice 1)
  simpa only [add_smul,one_smul,zero_smul] using e

variable [FiniteDimensional (ZMod 2) V]
end BinaryPlane
end

/- ModTwo -/
section
namespace BinaryPlane
open Module Subgroup Shortest
variable {V : Type} [AddCommGroup V] [Module ℚ V] {n : ℕ}
  {G : Subgroup (V ≃ₗ[ℚ] V)}

structure Model (G : Subgroup (V ≃ₗ[ℚ] V)) (n : ℕ) where
  L : Submodule ℤ V
  base : Basis (Fin n) ℤ L
  stable : ∀ g : G, ∀ v ∈ L, g.val v ∈ L
  col : L →+ (Fin n → (ZMod 2))
  onto : Function.Surjective col
  half : ∀ v : L, col v = 0 → ∃ w : L, v = w + w
  action : G →* ((Fin n → (ZMod 2)) ≃ₗ[(ZMod 2)] (Fin n → (ZMod 2)))
  equiv : ∀ (g : G) (v : L), action g (col v) = col ⟨g.val v.val,stable g _ v.property⟩
  commute : ∀ x y : action.ker, x*y = y*x

omit [Module ℚ V] in
theorem colors_of_basis {L : Submodule ℤ V} (b : Basis (Fin n) ℤ L) :
    ∃ c : L →+ (Fin n → (ZMod 2)), Function.Surjective c ∧
      ∀ v, c v = 0 → ∃ w, v = w + w := by
  let c : L →+ (Fin n → (ZMod 2)) :=
    { toFun := fun v i => (b.equivFun v i : (ZMod 2))
      map_zero' := by ext i; simp
      map_add' := by intros;ext i;simp }
  refine ⟨c,?_,?_⟩
  · intro u
    refine ⟨b.equivFun.symm (fun i => (u i).val),?_⟩
    funext i
    change (b.equivFun (b.equivFun.symm _) i : (ZMod 2)) = u i
    rw [LinearEquiv.apply_symm_apply]
    simp
  intro v e
  have dv (i : Fin n) : (2 : ℤ) ∣ b.equivFun v i := by
    have h : ((0 : ℤ) : (ZMod 2)) = (b.equivFun v i : (ZMod 2)) := by
      rw [Int.cast_zero]
      exact (congrFun e i).symm
    simpa using (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).mp h
  choose z hz using dv
  refine ⟨b.equivFun.symm z,?_⟩
  apply b.equivFun.injective
  funext i
  rw [map_add,Pi.add_apply,hz,two_mul,LinearEquiv.apply_symm_apply]

theorem descend {L : Submodule ℤ V} (stab : ∀ g : G, ∀ v ∈ L, g.val v ∈ L)
    (c : L →+ (Fin n → (ZMod 2))) (onto : Function.Surjective c)
    (half : ∀ v, c v = 0 → ∃ w, v = w + w) :
    ∃ f : G →* ((Fin n → (ZMod 2)) ≃ₗ[(ZMod 2)] (Fin n → (ZMod 2))),
      ∀ (g : G) (v : L), f g (c v) = c ⟨g.val v.val,stab g _ v.property⟩ := by
  classical
  let A := Fin n → (ZMod 2)
  let r (g : G) := (g.val.toLinearMap.restrictScalars ℤ).restrict (stab g)
  have same (g : G) (u v : L) (e : c u = c v) : c (r g u) = c (r g v) := by
    obtain ⟨w,hw⟩ := half (u-v) (by rw [map_sub,e,sub_self])
    rw [← sub_eq_zero,← map_sub,← map_sub,hw,map_add,map_add,twiceV]
  choose s hs using (show ∀ y, ∃ x, c x = y from onto)
  let t (g : G) (y : A) := c (r g (s y))
  have conv (g : G) (v : L) : t g (c v) = c (r g v) := same g _ _ (hs _)
  have unit (g : G) : t g 0 = 0 := by
    have e := conv g 0
    rwa [map_zero,map_zero,map_zero] at e
  let f (g : G) : A ≃ₗ[(ZMod 2)] A :=
    { toFun := t g
      invFun := t g⁻¹
      map_add' := by
        intro x y
        obtain ⟨a,rfl⟩ := onto x
        obtain ⟨b,rfl⟩ := onto y
        rw [← map_add,conv,map_add,map_add,conv,conv]
      map_smul' := by
        intro a y
        rcases two a with rfl|rfl <;> simp [unit]
      left_inv := by
        intro x
        obtain ⟨v,rfl⟩ := onto x
        rw [conv g v,conv g⁻¹ (r g v),show r g⁻¹ (r g v) = v from Subtype.ext (g.val.symm_apply_apply v.val)]
      right_inv := by
        intro x
        obtain ⟨v,rfl⟩ := onto x
        rw [conv g⁻¹ v,conv g (r g⁻¹ v),show r g (r g⁻¹ v) = v from Subtype.ext (g.val.apply_symm_apply v.val)] }
  have app (g : G) (v : L) : f g (c v) = c (r g v) := conv g v
  refine ⟨{ toFun := f, map_one' := ?_, map_mul' := ?_ },app⟩
  · apply LinearEquiv.ext
    intro y
    obtain ⟨u,rfl⟩ := onto y
    rw [app]
    rfl
  intro g h
  apply LinearEquiv.ext
  intro y
  obtain ⟨u,rfl⟩ := onto y
  change f (g*h) (c u) = f g (f h (c u))
  rw [app (g*h),app h u,app g]
  rfl

end BinaryPlane
namespace BinaryPlane
open Module Subgroup Shortest
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {n : ℕ} {G : Subgroup (V ≃ₗ[ℚ] V)}

omit [FiniteDimensional ℚ V] in
theorem rank_span {L : Submodule ℤ V} [Module.Finite ℤ L] [Module.Free ℤ L]
    (s : Set V) (sub : s ⊆ L) (sp : Submodule.span ℚ s = ⊤) :
    finrank ℤ L = finrank ℚ V := by
  let b := Module.finBasis ℤ L
  have li : LinearIndependent ℚ (L.subtype ∘ b) :=
    (LinearIndependent.iff_fractionRing ℤ ℚ).mp
      (b.linearIndependent.map' L.subtype L.ker_subtype)
  have top : Submodule.span ℚ (Set.range (L.subtype ∘ b)) = ⊤ := by
    apply top_unique
    rw [← sp]
    apply Submodule.span_le.mpr
    have e : Submodule.span ℤ (Set.range (L.subtype ∘ b)) = L := by
      rw [Set.range_comp,← Submodule.map_span,b.span_eq,Submodule.map_top,Submodule.range_subtype]
    intro x hx
    exact Submodule.span_le_restrictScalars ℤ ℚ _ (e.symm ▸ sub hx)
  have d := finrank_span_eq_card li
  rw [top,finrank_top,Fintype.card_fin] at d
  exact d.symm

omit [FiniteDimensional ℚ V] in
theorem shell_model (Q : Shell G n) (dim : finrank ℚ V = n)
    (ir : ∀ U : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ U, g x ∈ U) → U = ⊥ ∨ U = ⊤) :
    Nonempty (Model G n) := by
  classical
  have sp : Submodule.span ℚ Q.S = ⊤ := by
    have le : G ≤ symmetries Q.S := fun g hg => symmetry Q.finite (fun _ => Q.act ⟨g,hg⟩)
    rcases ir _ (span_stable G le) with h|h
    · obtain ⟨x,hx⟩ := Q.nonempty
      have e : x ∈ Submodule.span ℚ Q.S := Submodule.subset_span hx
      rw [h,Submodule.mem_bot] at e
      exact (Q.ne hx e).elim
    exact h
  let L := Submodule.span ℤ Q.S
  have sub : L ≤ Q.L := Submodule.span_le.mpr fun _ hx => hx.1
  have stab (g : G) : ∀ x ∈ L, g.val x ∈ L := by
    have h : L ≤ L.comap (g.val.toLinearMap.restrictScalars ℤ) := by
      apply Submodule.span_le.mpr
      exact fun _ hx => Submodule.subset_span (Q.act g hx)
    exact fun _ hx => h hx
  have : Module.Finite ℤ L := Module.Finite.span_of_finite ℤ Q.finite
  have : Module.IsTorsionFree ℤ V := Module.IsTorsionFree.trans ℚ
  have : Module.Free ℤ L := Module.free_of_finite_type_torsion_free'
  have d : finrank ℤ L = n :=
    (rank_span (L:=L) _ Submodule.subset_span sp).trans dim
  let b := Module.finBasisOfFinrankEq ℤ L d
  obtain ⟨c,onto,half⟩ := colors_of_basis b
  obtain ⟨f,hf⟩ := descend stab c onto half
  have line (g : f.ker) (x : V) (hx : x ∈ Q.S) :
      g.val.val x = x ∨ g.val.val x = -x := by
    let u : L := ⟨x,Submodule.subset_span hx⟩
    let v : L := ⟨g.val.val x,stab g.val _ u.property⟩
    have eq : c v = c u := by
      have e := hf g.val u
      rw [show f g.val = 1 from g.property] at e
      exact e.symm
    obtain ⟨w,hw⟩ := half (v-u) (by rw [map_sub,eq,sub_self])
    have e : g.val.val x = w.val+w.val+x := sub_eq_iff_eq_add.mp (congrArg Subtype.val hw)
    have hc : Q.col (g.val.val x) = Q.col x := by
      have mem := sub w.property
      rw [e,Q.add _ (Q.L.add_mem mem mem) x hx.1,Q.add _ mem _ mem,twiceV,zero_add]
    exact Q.same_class (Q.act g.val hx) hx hc
  refine ⟨⟨L,b,stab,c,onto,half,f,hf,?_⟩⟩
  intro g h
  apply Subtype.ext
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_injective
  apply LinearMap.ext_on sp
  intro x hx
  change g.val.val (h.val.val x) = h.val.val (g.val.val x)
  rcases line g x hx with a|a <;> rcases line h x hx with b|b <;>
    simp only [a,b,map_neg]

end BinaryPlane
namespace BinaryPlane
open Module Subgroup Shortest
variable {V : Type} [AddCommGroup V] [Module ℚ V]
  {n : ℕ} {G : Subgroup (V ≃ₗ[ℚ] V)}

def fixed {K W : Type} [Field K] [AddCommGroup W] [Module K W] (g : W ≃ₗ[K] W) :=
  LinearMap.ker (LinearMap.id - g.toLinearMap)

theorem fixed_iff {K W : Type} [Field K] [AddCommGroup W] [Module K W] {g : W ≃ₗ[K] W}
    {x : W} : x ∈ fixed g ↔ g x = x := by
  change x - g x = 0 ↔ _
  rw [sub_eq_zero,eq_comm]

namespace Model
variable (M : Model G n)

def onL (g : G) : M.L →ₗ[ℤ] M.L :=
  (g.val.toLinearMap.restrictScalars ℤ).restrict (M.stable g)

theorem act (g : G) (x : M.L) : M.col (M.onL g x) = M.action g (M.col x) :=
  (M.equiv g x).symm

variable [FiniteDimensional ℚ V]
end Model
end BinaryPlane
end

/- OctaveLattice -/
section
namespace Shortest.Octave
open Module
noncomputable section

abbrev I := Fin 8

abbrev E := I → ℚ

def sphere : Set E :=
  {x | (∃ (c : ℤ) (a : I → ℤ), ∀ i, x i = c + 2*(a i : ℚ)) ∧
    (∃ k : ℤ, ∑ i, x i = 4*(k : ℚ)) ∧ (∑ i, x i ^ 2) = 16}

theorem finite_sphere : sphere.Finite := by
  let R := Set.Icc (-4 : ℤ) 4
  have : Finite R := (Set.finite_Icc _ _).to_subtype
  let f (z : I → R) : E := fun i => (z i).val
  apply (Set.finite_range f).subset
  rintro x ⟨⟨c,a,h⟩,_,norm⟩
  let z (i : I) := c + 2*a i
  have e (i : I) : x i = (z i : ℚ) := by rw [h]; simp [z]
  have b (i : I) : z i ∈ R := by
    have le : x i ^ 2 ≤ 16 := by
      rw [← norm]
      exact Finset.single_le_sum (f:=fun j => x j ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ i)
    rw [e] at le
    have p : (-4 : ℚ) ≤ z i ∧ (z i : ℚ) ≤ 4 := by constructor <;> nlinarith
    change (-4:ℤ) ≤ z i ∧ z i ≤ 4
    exact_mod_cast p
  exact ⟨fun i => ⟨z i,b i⟩,funext fun i => (e i).symm⟩

def axis (i : I) : E := fun j => if j = i then 4 else 0

theorem axial (i : I) : axis i ∈ sphere := by
  refine ⟨⟨0,fun j => if j = i then 2 else 0,?_⟩,⟨1,?_⟩,?_⟩
  · intro j
    by_cases e : j = i <;> norm_num [axis,e]
  · simp [axis]
  norm_num [axis,ite_pow]

theorem full : Submodule.span ℚ sphere = ⊤ := by
  let b := Pi.basisFun ℚ I
  apply top_unique
  rw [← b.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  have e : b i = (4:ℚ)⁻¹ • axis i := by
    funext j
    by_cases h : j = i <;> simp [b,Pi.basisFun_apply,axis,h,eq_comm]
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (axial i))

def K := symmetries sphere

instance : Finite K := finite_symmetries finite_sphere full

def normal : E := fun _ => 1

def evaluation : Module.Dual ℚ E where
  toFun x := (∑ i, x i) / 4
  map_add' x y := by simp only [Pi.add_apply,Finset.sum_add_distrib]; ring
  map_smul' c x := by
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
    ring

theorem eval_normal : evaluation normal = 2 := by
  change (∑ _i : I, (1:ℚ))/4 = 2
  norm_num [I]

def turn := Module.reflection eval_normal

theorem turn_apply (x : E) (i : I) : turn x i = x i - (∑ j, x j)/4 := by
  rw [turn,Module.reflection_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    show normal i = 1 from rfl,mul_one]
  rfl

theorem turn_mem : turn ∈ K := by
  apply symmetry finite_sphere
  rintro x ⟨⟨c,a,h⟩,⟨k,e⟩,norm⟩
  have act (i : I) : turn x i = x i - k := by rw [turn_apply,e];ring
  refine ⟨⟨c-k,a,?_⟩,⟨-k,?_⟩,?_⟩
  · intro i
    rw [act,h,Int.cast_sub]
    ring
  · simp only [act,Finset.sum_sub_distrib,e,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,Int.cast_neg]
    norm_num
    ring
  simp only [act,sub_sq,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.sum_mul,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,norm,e]
  norm_num
  ring

end
end Shortest.Octave
namespace Shortest.Octave
open Module
noncomputable section

def sig (B : Finset I) (i : I) : ℚ := if i ∈ B then -1 else 1

theorem sig_sq (B : Finset I) (i : I) : sig B i ^ 2 = 1 := by
  by_cases h : i ∈ B <;> norm_num [sig,h]

def signed (B : Finset I) (p : Equiv.Perm I) : E ≃ₗ[ℚ] E where
  toFun x i := sig B i * x (p i)
  invFun x i := sig B (p.symm i) * x (p.symm i)
  left_inv x := by
    funext i
    simp only [Equiv.apply_symm_apply,← mul_assoc,← sq,sig_sq,one_mul]
  right_inv x := by
    funext i
    simp only [Equiv.symm_apply_apply,← mul_assoc,← sq,sig_sq,one_mul]
  map_add' x y := by funext i; simp only [Pi.add_apply,mul_add]
  map_smul' c x := by funext i; simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_left_comm]

theorem act (B : Finset I) (p : Equiv.Perm I) (x : E) (i : I) :
    signed B p x i = sig B i * x (p i) := rfl

theorem signed_mem (B : Finset I) (even : Even B.card) (p : Equiv.Perm I) :
    signed B p ∈ K := by
  apply symmetry finite_sphere
  rintro x ⟨⟨c,a,h⟩,⟨k,e⟩,norm⟩
  obtain ⟨u,hu⟩ := even
  let t := ∑ i ∈ B, a (p i)
  refine ⟨⟨c,fun i => if i ∈ B then -c-a (p i) else a (p i),?_⟩,
    ⟨k-((u:ℤ)*c+t),?_⟩,?_⟩
  · intro i
    rw [act,h]
    by_cases hi : i ∈ B <;> simp [sig,hi]; ring
  · have step (i : I) : signed B p x i = x (p i) - 2*(if i ∈ B then x (p i) else 0) := by
      by_cases hi : i ∈ B <;> simp [act,sig,hi]; ring
    have sub : ∑ i ∈ B, x (p i) = ((u:ℚ)+u)*c + 2*(t:ℚ) := by
      simp only [h,Finset.sum_add_distrib,Finset.sum_const,hu,nsmul_eq_mul,
        Nat.cast_add,← Finset.mul_sum,t,Int.cast_sum]
    simp only [step,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_ite_mem,
      Finset.univ_inter,sub,Equiv.sum_comp p x,e]
    push_cast
    ring
  simp only [act,mul_pow,sig_sq,one_mul]
  exact (Equiv.sum_comp p (fun i => x i ^ 2)).trans norm

theorem signed_inj {B C : Finset I} {p q : Equiv.Perm I}
    (e : signed B p = signed C q) : B = C ∧ p = q := by
  have eq (x : E) (i : I) : sig B i * x (p i) = sig C i * x (q i) :=
    congrArg (fun g : E ≃ₗ[ℚ] E => g x i) e
  constructor
  · ext i
    have h := eq (fun _ => 1) i
    by_cases a : i ∈ B <;> by_cases b : i ∈ C <;> norm_num [sig,a,b] at h <;> simp [a,b]
  apply Equiv.ext
  intro i
  have h := eq (fun j => if j = p i then 1 else 0) i
  by_contra bad
  by_cases a : i ∈ B <;> norm_num [a,Ne.symm bad,sig] at h

theorem correct_signs (B : Finset I) (i : I) :
    ∃ C : Finset I, Even C.card ∧ ∀ j, j ≠ i → (j ∈ C ↔ j ∈ B) := by
  let S := B.erase i
  by_cases e : Even S.card
  · exact ⟨S,e,fun j h => by simp [S,h]⟩
  refine ⟨insert i S,?_,fun j h => by simp [S,h]⟩
  rw [Finset.card_insert_of_notMem (by simp [S]),Nat.even_add_one]
  exact e

end
end Shortest.Octave
namespace Shortest.Octave
open Module MulAction
noncomputable section

abbrev J := {i : I // i ≠ 0}

abbrev H := stabilizer K (axis 0)

def sites := ((Finset.univ : Finset I).erase 0).erase 1

abbrev Mask := ↥sites.powerset

theorem lower_stab : 322560 ≤ Nat.card H := by
  classical
  let f : J ≃ {i : I // i ≠ 0} := Equiv.refl J
  let perm (g : Equiv.Perm J) := g.extendDomain (p:=fun i : I => i ≠ 0) f
  have fix (g : Equiv.Perm J) : perm g 0 = 0 :=
    Equiv.Perm.extendDomain_apply_not_subtype g f (not_not.mpr rfl)
  have inj : Function.Injective perm := by
    intro g h e
    apply Equiv.ext
    intro j
    have t : perm g (f j).val = perm h (f j).val := congrArg (fun p : Equiv.Perm I => p (f j).val) e
    unfold perm at t
    rw [Equiv.Perm.extendDomain_apply_image,Equiv.Perm.extendDomain_apply_image] at t
    exact f.injective (Subtype.ext t)
  choose B even same using (fun b : Mask => correct_signs b.val 1)
  have incl (b : Mask) : b.val ⊆ sites := Finset.mem_powerset.mp b.property
  have zero (b : Mask) : 0 ∉ B b := by
    rw [same b 0 (by decide)]
    intro h
    exact (show 0 ∉ sites by decide) (incl b h)
  have faithful : Function.Injective B := by
    intro b c h
    apply Subtype.ext
    ext j
    by_cases ne : j = 1
    · subst j
      have n (x : Mask) : 1 ∉ x.val := fun t => (show 1 ∉ sites by decide) (incl x t)
      simp [n]
    rw [← same b j ne,h,same c j ne]
  let elt (w : Mask × Equiv.Perm J) : K := ⟨_,signed_mem (B w.1) (even w.1) (perm w.2)⟩
  have mem (w : Mask × Equiv.Perm J) : elt w ∈ H := by
    change signed (B w.1) (perm w.2) (axis 0) = axis 0
    funext j
    have e : perm w.2 j = 0 ↔ j = 0 := by
      rw [← fix w.2,Equiv.apply_eq_iff_eq]
      rw [fix]
    by_cases z : j = 0
    · subst j
      simp [act,axis,fix,sig,zero]
    simp [act,axis,e,z]
  let d (w : Mask × Equiv.Perm J) : H := ⟨elt w,mem w⟩
  have di : Function.Injective d := by
    intro x y eq
    have h : signed (B x.1) (perm x.2) = signed (B y.1) (perm y.2) :=
      congrArg (fun u : H => u.val.val) eq
    exact Prod.ext (faithful (signed_inj h).1) (inj (signed_inj h).2)
  have sz := Nat.card_le_card_of_injective d di
  have sj : Nat.card J = 7 := by rw [Nat.card_eq_fintype_card];decide +kernel
  have sm : Nat.card Mask = 64 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe,Finset.card_powerset]
    decide +kernel
  rw [Nat.card_prod,Nat.card_perm,sj,sm] at sz
  exact sz

end
end Shortest.Octave
end

/- OctaveComparison -/
section
namespace Shortest.Octave
open Module MulAction
noncomputable section

def O := orbit K (axis 0)

theorem signed_point {x : E} (h : x ∈ O) (B : Finset I) (even : Even B.card)
    (p : Equiv.Perm I) : signed B p x ∈ O :=
  mem_orbit_of_mem_orbit (⟨_,signed_mem B even p⟩ : K) h

theorem turned {x : E} (h : x ∈ O) : turn x ∈ O :=
  mem_orbit_of_mem_orbit (⟨_,turn_mem⟩ : K) h

theorem axis_mem (i : I) : axis i ∈ O := by
  let p := Equiv.swap i 0
  have e : signed ∅ p (axis 0) = axis i := by
    funext j
    have eq : p j = 0 ↔ j = i := by
      have h : p i = 0 := Equiv.swap_apply_left _ _
      exact ⟨fun z => p.injective (z.trans h.symm),fun z => (congrArg p z).trans h⟩
    simp [act,sig,axis,eq]
  rw [← e]
  exact signed_point (mem_orbit_self _) _ (by simp) _

def pole (p : I × Bool) : E := if p.2 then -axis p.1 else axis p.1

theorem pole_mem (p : I × Bool) : pole p ∈ O := by
  unfold pole
  split
  · have e : signed Finset.univ 1 (axis p.1) = -axis p.1 := by
      funext j
      simp [act,sig]
    rw [← e]
    exact signed_point (axis_mem _) _ (by decide) _
  exact axis_mem _

theorem pole_sq (p : I × Bool) (j : I) :
    pole p j ^ 2 = if j = p.1 then 16 else 0 := by
  unfold pole
  split <;> by_cases h : j = p.1 <;> norm_num [axis,h]

theorem pole_inj : Function.Injective pole := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  have e : i = j := by
    by_contra bad
    have t := congrArg (fun x : E => x i ^ 2) h
    simp [pole_sq,bad] at t
  subst j
  have t := congrFun h i
  cases b <;> cases c <;> norm_num [pole,axis] at t <;> rfl

def tip (i : I) := turn (axis i)

theorem tip_apply (i j : I) : tip i j = if j = i then 3 else -1 := by
  rw [tip,turn_apply]
  by_cases a : j = i <;> norm_num [axis,a]

theorem signs_one : ∃ B : Fin 128 → Finset I, Function.Injective B ∧ ∀ i, Even (B i).card := by
  let S := (Finset.univ : Finset I).erase 0
  have sz : Fintype.card ↥S.powerset = 128 := by
    rw [Fintype.card_coe,Finset.card_powerset]
    decide +kernel
  let e := (Fintype.equivFinOfCardEq sz).symm
  choose B ev eq using (fun i => correct_signs (e i).val 0)
  refine ⟨B,?_,ev⟩
  intro i j h
  apply e.injective
  apply Subtype.ext
  ext k
  by_cases ne : k = 0
  · subst k
    have n (x : Fin 128) : 0 ∉ (e x).val := fun a =>
      (Finset.notMem_erase _ _) ((Finset.mem_powerset.mp (e x).property) a)
    simp [n]
  rw [← eq i k ne,h,eq j k ne]

def oddPoint (B : Fin 128 → Finset I) (p : I × Fin 128) :=
  signed (B p.2) 1 (tip p.1)

theorem odd_sq (B : Fin 128 → Finset I) (p : I × Fin 128) (j : I) :
    oddPoint B p j ^ 2 = if j = p.1 then 9 else 1 := by
  rw [oddPoint,act,mul_pow,sig_sq,one_mul]
  change tip p.1 j ^ 2 = _
  rw [tip_apply]
  split <;> norm_num

theorem odd_inj {B : Fin 128 → Finset I} (inj : Function.Injective B) :
    Function.Injective (oddPoint B) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  have e : i = j := by
    by_contra bad
    have t := congrArg (fun x : E => x i ^ 2) h
    simp [odd_sq,bad] at t
  subst j
  refine Prod.ext rfl (inj ?_)
  change B b = B c
  ext k
  have nz : tip i k ≠ 0 := by rw [tip_apply];split <;> norm_num
  have t : sig (B b) k * tip i k = sig (B c) k * tip i k := congrFun h k
  have v := mul_right_cancel₀ nz t
  by_cases a : k ∈ B b <;> by_cases d : k ∈ B c <;> norm_num [sig,a,d] at v <;> simp [a,d]

end
end Shortest.Octave
namespace Shortest.Octave
open Module MulAction
noncomputable section

abbrev Four := ↥(Finset.powersetCard 4 (Finset.univ : Finset I))

abbrev SignedFour := (S : Four) × ↥S.val.powerset

theorem four (S : Four) : S.val.card = 4 := (Finset.mem_powersetCard.mp S.property).2

theorem other_four (S : Four) : S.valᶜ.card = 4 := by
  rw [Finset.card_compl,four]
  rfl

theorem marked (S : Four) : S.val.Nonempty := Finset.card_pos.mp (by rw [four];decide)

def tag (S : Four) : I := (marked S).choose

theorem marked_mem (S : Four) : tag S ∈ S.val := (marked S).choose_spec

def ready (S : Four) := signed S.valᶜ 1 (tip (tag S))

theorem ready_apply (S : Four) (j : I) :
    ready S j = 1 + (if j = tag S then 4 else 0) - 2*(if j ∈ S.val then 1 else 0) := by
  rw [ready,act]
  change sig S.valᶜ j * tip (tag S) j = _
  rw [tip_apply]
  by_cases e : j = tag S
  · subst j
    norm_num [sig,marked_mem]
  by_cases t : j ∈ S.val <;> norm_num [sig,t,e]

theorem sum_ready (S : Four) : ∑ j, ready S j = 4 := by
  simp only [ready_apply,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_ite_eq',
    Finset.mem_univ,if_true,Finset.sum_const,Finset.card_univ,four]
  norm_num [I]

def base (S : Four) := turn (ready S)

theorem base_mem (S : Four) : base S ∈ O := by
  apply turned
  exact signed_point (turned (axis_mem _)) _ (by rw [other_four];decide) _

theorem base_sq (S : Four) (j : I) : base S j ^ 2 = if j ∈ S.val then 4 else 0 := by
  rw [base,turn_apply,sum_ready,ready_apply]
  by_cases e : j = tag S
  · subst j
    norm_num [marked_mem]
  by_cases t : j ∈ S.val <;> norm_num [t,e]

def cross (w : SignedFour) : E := signed w.2.val 1 (base w.1)

theorem cross_sq (w : SignedFour) (j : I) :
    cross w j ^ 2 = if j ∈ w.1.val then 4 else 0 := by
  rw [cross,act,mul_pow,sig_sq,one_mul]
  exact base_sq _ _

theorem cross_mem (w : SignedFour) : cross w ∈ O := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < w.1.valᶜ.card by rw [other_four];decide)
  obtain ⟨B,ev,same⟩ := correct_signs w.2.val i
  have e : cross w = signed B 1 (base w.1) := by
    funext j
    change sig w.2.val j * base w.1 j = sig B j * base w.1 j
    by_cases z : j = i
    · subst j
      have b := base_sq w.1 i
      rw [if_neg (Finset.mem_compl.mp hi)] at b
      rw [sq_eq_zero_iff.mp b,mul_zero,mul_zero]
    simp [sig,same j z]
  rw [e]
  exact signed_point (base_mem _) B ev _

theorem cross_inj : Function.Injective cross := by
  rintro ⟨S,T⟩ ⟨A,B⟩ h
  have e : (S : Four) = A := by
    apply Subtype.ext
    ext i
    have u := congrArg (fun x : E => x i ^ 2) h
    rw [cross_sq,cross_sq] at u
    change (if i ∈ S.val then (4:ℚ) else 0) = (if i ∈ A.val then 4 else 0) at u
    by_cases s : i ∈ S.val <;> by_cases a : i ∈ A.val <;>
      norm_num [s,a] at u <;> simp [s,a]
  subst A
  suffices t : T = B by rw [t]
  apply Subtype.ext
  ext i
  by_cases hi : i ∈ S.val
  · have sq := base_sq S i
    rw [if_pos hi] at sq
    have nz : base S i ≠ 0 := by intro z;norm_num [z] at sq
    have v : sig T.val i * base S i = sig B.val i * base S i := congrFun h i
    have u := mul_right_cancel₀ nz v
    by_cases t : i ∈ T.val <;> by_cases b : i ∈ B.val <;>
      norm_num [sig,t,b] at u <;> simp [t,b]
  have n (C : ↥S.val.powerset) : i ∉ C.val :=
    fun z => hi (Finset.mem_powerset.mp C.property z)
  simp [n]

theorem signed_count : Nat.card SignedFour = 1120 := by
  have card : Fintype.card Four = 70 := by
    rw [Fintype.card_coe,Finset.card_powersetCard]
    decide +kernel
  have sub (S : Four) : Nat.card ↥S.val.powerset = 16 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe,Finset.card_powerset,four]
    rfl
  rw [Nat.card_sigma]
  simp only [sub,Finset.sum_const,Finset.card_univ,card,smul_eq_mul]

end
end Shortest.Octave
namespace Shortest.Octave
open Module MulAction
noncomputable section

abbrev Labels := (I × Bool) ⊕ (I × Fin 128) ⊕ SignedFour

theorem orbit_lower : 2160 ≤ O.ncard := by
  obtain ⟨B,inj,ev⟩ := signs_one
  have ab (p : I × Bool) (q : I × Fin 128) : pole p ≠ oddPoint B q := by
    intro e
    have t := congrArg (fun x : E => x 0 ^ 2) e
    change pole p 0 ^ 2 = oddPoint B q 0 ^ 2 at t
    rw [pole_sq,odd_sq] at t
    split at t <;> split at t <;> norm_num at t
  have ac (p : I × Bool) (q : SignedFour) : pole p ≠ cross q := by
    intro e
    have t := congrArg (fun x : E => x p.1 ^ 2) e
    change pole p p.1 ^ 2 = cross q p.1 ^ 2 at t
    rw [pole_sq,if_pos rfl,cross_sq] at t
    split at t <;> norm_num at t
  have bc (p : I × Fin 128) (q : SignedFour) : oddPoint B p ≠ cross q := by
    intro e
    have t := congrArg (fun x : E => x p.1 ^ 2) e
    change oddPoint B p p.1 ^ 2 = cross q p.1 ^ 2 at t
    rw [odd_sq,if_pos rfl,cross_sq] at t
    split at t <;> norm_num at t
  let f : Labels → E := Sum.elim pole (Sum.elim (oddPoint B) cross)
  have mem : ∀ x : Labels, f x ∈ O := by
    rintro (p|p|p)
    · exact pole_mem p
    · exact signed_point (turned (axis_mem _)) _ (ev _) _
    exact cross_mem p
  have fi : Function.Injective f := by
    rintro (p|p|p) (q|q|q) e
    · rw [pole_inj e]
    · exact (ab _ _ e).elim
    · exact (ac _ _ e).elim
    · exact (ab _ _ e.symm).elim
    · rw [odd_inj inj e]
    · exact (bc _ _ e).elim
    · exact (ac _ _ e.symm).elim
    · exact (bc _ _ e.symm).elim
    rw [cross_inj e]
  have : Finite O := (Set.finite_range (fun k : K => k.val (axis 0))).to_subtype
  have le := Nat.card_le_card_of_injective (fun x : Labels => (⟨f x,mem x⟩ : O))
    (fun _ _ h => fi (congrArg Subtype.val h))
  rw [Nat.card_coe_set_eq] at le
  have sz : Nat.card Labels = 2160 := by
    rw [Nat.card_sum,Nat.card_sum,Nat.card_prod,Nat.card_prod,signed_count,
      Nat.card_fin,Nat.card_fin,Nat.card_eq_fintype_card (α:=Bool)]
    decide +kernel
  rwa [sz] at le

theorem order : 696729600 ≤ Nat.card K := by
  have h := Nat.mul_le_mul orbit_lower lower_stab
  exact h.trans_eq (orbit_order (X:=K) (axis 0))

end
end Shortest.Octave
namespace Shortest
open Module
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

theorem comparison_eight (dim : finrank ℚ V = 8) :
    ∃ K : Subgroup (V ≃ₗ[ℚ] V), Finite K ∧ 696729600 ≤ Nat.card K := by
  let e : V ≃ₗ[ℚ] Octave.E := (finBasisOfFinrankEq ℚ V dim).equivFun
  let ρ : Octave.K →* V ≃ₗ[ℚ] V :=
    { toFun := fun g => e.trans (g.val.trans e.symm)
      map_one' := by ext v; exact e.symm_apply_apply v
      map_mul' := by
        intro g h
        ext v
        change e.symm (g.val (h.val (e v))) = e.symm (g.val (e (e.symm (h.val (e v)))))
        rw [e.apply_symm_apply] }
  have inj : Function.Injective ρ := by
    intro g h eq
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    obtain ⟨v,rfl⟩ := e.surjective x
    exact e.symm.injective (congrArg (fun k : V ≃ₗ[ℚ] V => k v) eq)
  refine ⟨ρ.range,(Set.finite_range ρ).to_subtype,?_⟩
  exact Octave.order.trans (Nat.card_range_of_injective inj).symm.le

end Shortest
end

/- CyclotomicPID -/
section
namespace ShortCyclo
open NumberField IsCyclotomicExtension IsCyclotomicExtension.Rat Ideal
open Real Module

noncomputable def bound (K : Type) [Field K] [NumberField K] : ℕ :=
  ⌊(4 / π)^InfinitePlace.nrComplexPlaces K *
    (((finrank ℚ K).factorial : ℝ) / (finrank ℚ K : ℝ)^(finrank ℚ K) * √|↑(discr K)|)⌋₊

variable (K : Type) [Field K] [NumberField K]

theorem bound_seven [IsCyclotomicExtension {7} ℚ K] : bound K ≤ 4 := by
  have : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  apply Nat.le_of_lt_succ
  change bound K < 5
  unfold bound
  rw [Nat.floor_lt (by positivity),discr_prime 7 K,IsCyclotomicExtension.finrank (n:=7) K
    (Polynomial.cyclotomic.irreducible_rat (by decide)),nrComplexPlaces_eq_totient_div_two 7,
    Nat.totient_prime Nat.prime_seven]
  norm_num [Nat.factorial]
  have hs : √(16807 : ℝ) ≤ 130 := by rw [Real.sqrt_le_iff];norm_num
  calc
    _ ≤ (4/(3:ℝ))^3 * (5 / 324 * 130) := by gcongr; exact pi_gt_three.le
    _ < 5 := by norm_num

theorem bound_eleven [IsCyclotomicExtension {11} ℚ K] : bound K ≤ 59 := by
  have : Fact (Nat.Prime 11) := ⟨Nat.prime_eleven⟩
  apply Nat.le_of_lt_succ
  change bound K < 60
  unfold bound
  rw [Nat.floor_lt (by positivity),discr_prime 11 K,IsCyclotomicExtension.finrank (n:=11) K
    (Polynomial.cyclotomic.irreducible_rat (by decide)),nrComplexPlaces_eq_totient_div_two 11,
    Nat.totient_prime Nat.prime_eleven]
  norm_num [Nat.factorial]
  have hs : √(2357947691 : ℝ) ≤ 48600 := by rw [Real.sqrt_le_iff];norm_num
  calc
    _ ≤ (4/(3.14:ℝ))^5 * (567 / 1562500 * 48600) := by
      gcongr; exact pi_gt_d2.le
    _ < 60 := by norm_num

theorem norm_residue {q p : ℕ} [Fact q.Prime] [Fact p.Prime]
    [IsCyclotomicExtension {p} ℚ K] (P : Ideal (𝓞 K))
    [P.IsPrime] [P.LiesOver (span {(q:ℤ)})] (ne : q ≠ p) :
    1 < q^(P.inertiaDeg ℤ) ∧ q^(P.inertiaDeg ℤ) % p = 1 := by
  have qp : Nat.Prime q := Fact.out
  have pp : Nat.Prime p := Fact.out
  have nd : ¬ q ∣ p := fun h => ne ((Nat.prime_dvd_prime_iff_eq qp pp).mp h)
  rw [inertiaDeg_eq_of_not_dvd q K P nd]
  have nz : (q : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => ne ((Nat.prime_dvd_prime_iff_eq pp qp).mp h).symm
  have e := congrArg ZMod.val (pow_orderOf_eq_one (q : ZMod p))
  rw [← Nat.cast_pow,ZMod.val_natCast,ZMod.val_one] at e
  have pos : 0 < orderOf (q : ZMod p) := orderOf_pos_iff.mpr
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨p-1, Nat.sub_pos_of_lt pp.one_lt, ZMod.pow_card_sub_one_eq_one nz⟩)
  exact ⟨Nat.one_lt_pow pos.ne' qp.one_lt,e⟩

end ShortCyclo
namespace ShortCyclo
open NumberField IsCyclotomicExtension IsCyclotomicExtension.Rat Ideal
variable {R : Type} [CommRing R]

theorem poly23 {z : R} (h : ∑ k ∈ Finset.range 11, z^k = 0) :
    (1+z+z^3) ∣ z-4 ∧ (1+z+z^3) ∣ 23 := by
  simp only [Finset.sum_range_succ,Finset.sum_range_zero] at h
  constructor
  · refine ⟨1+3*z+3*z^2+2*z^3+z^4+2*z^5+2*z^6+3*z^7+z^8+3*z^9,?_⟩
    linear_combination (-5+2*z-3*z^2) * h
  refine ⟨-2-14*z-17*z^2-12*z^3-5*z^4-9*z^5-10*z^6-16*z^7-6*z^8-15*z^9,?_⟩
  linear_combination (25-9*z+15*z^2) * h

theorem residue_integer (J : Ideal R) (z : R)
    (gen : Algebra.adjoin ℤ ({z} : Set R) = ⊤) (val : z - 4 ∈ J)
    (x : R) : ∃ a : ℤ, Ideal.Quotient.mk J x = ↑a := by
  have hx : x ∈ Algebra.adjoin ℤ ({z} : Set R) := by rw [gen];trivial
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain rfl : y = z := hy
    refine ⟨4,?_⟩
    have e := Ideal.Quotient.eq_zero_iff_mem.mpr val
    rw [map_sub,sub_eq_zero] at e
    rw [map_ofNat] at e
    simpa using e
  | algebraMap a =>
    exact ⟨a,by simp⟩
  | add y w _ _ iy iw =>
    obtain ⟨a,ha⟩ := iy
    obtain ⟨b,hb⟩ := iw
    exact ⟨a+b,by rw [map_add,ha,hb,Int.cast_add]⟩
  | mul y w _ _ iy iw =>
    obtain ⟨a,ha⟩ := iy
    obtain ⟨b,hb⟩ := iw
    exact ⟨a*b,by rw [map_mul,ha,hb,Int.cast_mul]⟩

theorem ideal23 (P : Ideal R) (char : ∀ a : ℤ, (a:R) ∈ P ↔ (23:ℤ) ∣ a)
    (z : R) (gen : Algebra.adjoin ℤ ({z} : Set R) = ⊤)
    (hz : ∑ k ∈ Finset.range 11, z^k = 0) (rh : Ideal.Quotient.mk P z = 4) :
    Submodule.IsPrincipal P := by
  let J := Ideal.span ({1 + z + z^3} : Set R)
  obtain ⟨d,t⟩ := poly23 hz
  have mem : (23:R) ∈ P := by simpa using (char 23).mpr (dvd_refl _)
  have le : J ≤ P := by
    apply (Ideal.span_singleton_le_iff_mem P).mpr
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have m := Ideal.Quotient.eq_zero_iff_mem.mpr mem
    rw [map_add,map_add,map_pow,rh,map_one]
    rw [map_ofNat] at m
    linear_combination 3 * m
  have rev : P ≤ J := by
    intro x hx
    obtain ⟨a,ha⟩ := residue_integer J z gen (Ideal.mem_span_singleton.mpr d) x
    have dj : x - (a:R) ∈ J := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_sub,ha,map_intCast,sub_self]
    have hp : (a:R) ∈ P := by
      have f := P.sub_mem hx (le dj)
      rwa [sub_sub_cancel] at f
    have aj : (a:R) ∈ J := by
      apply Ideal.mem_span_singleton.mpr
      apply t.trans
      obtain ⟨b,e⟩ := (char a).mp hp
      exact ⟨b,by rw [e,Int.cast_mul,Int.cast_ofNat]⟩
    have h := J.add_mem dj aj
    rwa [sub_add_cancel] at h
  rw [le_antisymm rev le]
  exact ⟨1+z+z^3,rfl⟩

end ShortCyclo
namespace ShortCyclo
open NumberField IsCyclotomicExtension IsCyclotomicExtension.Rat Ideal
variable {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {11} ℚ K]

theorem choose_generator (P : Ideal (𝓞 K)) [P.IsPrime]
    [P.LiesOver (span {(23:ℤ)})] :
    Submodule.IsPrincipal P := by
  have char (a : ℤ) : (a : 𝓞 K) ∈ P ↔ (23:ℤ) ∣ a := by
    simpa [Ideal.mem_span_singleton] using
      (Ideal.mem_of_liesOver P (span {(23:ℤ)}) a).symm
  let f := Ideal.Quotient.mk P
  have char' (a : ℤ) : (a : (𝓞 K) ⧸ P) = 0 ↔ (23:ℤ) ∣ a := by
    rw [← map_intCast f,← char]
    exact Ideal.Quotient.eq_zero_iff_mem
  have c23 : (23 : (𝓞 K) ⧸ P) = 0 := by simpa using (char' 23).mpr (dvd_refl _)
  have c11 : (11 : (𝓞 K) ⧸ P) ≠ 0 := by simpa using (char' 11).not.mpr (by decide)
  have c3 : (3 : (𝓞 K) ⧸ P) ≠ 0 := by simpa using (char' 3).not.mpr (by decide)
  have h := zeta_spec 11 ℚ K
  let u := h.toInteger
  have hu : IsPrimitiveRoot u 11 := h.toInteger_isPrimitiveRoot
  have ne : f u ≠ 1 := by
    intro e
    have z := congrArg f (hu.geom_sum_eq_zero (by decide))
    simp only [map_sum,map_pow,e,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
      mul_one,map_zero] at z
    exact c11 z
  have pr : Fact (Nat.Prime 11) := ⟨Nat.prime_eleven⟩
  have ord : orderOf (f u) = 11 := orderOf_eq_prime (by rw [← map_pow,hu.pow_eq_one,map_one]) ne
  have hr : IsPrimitiveRoot (f u) 11 := ord ▸ IsPrimitiveRoot.orderOf (f u)
  have pw : (4 : (𝓞 K) ⧸ P)^11 = 1 := by linear_combination 182361 * c23
  obtain ⟨i,lt,e⟩ := hr.eq_pow_of_pow_eq_one pw
  have ni : i ≠ 0 := by
    intro z
    rw [z,pow_zero] at e
    apply c3
    linear_combination -e
  have h' := h.pow_of_coprime i (Nat.coprime_of_lt_prime ni lt Nat.prime_eleven).symm
  apply ideal23 P char h'.toInteger (adjoin_singleton_eq_top h')
    (h'.toInteger_isPrimitiveRoot.geom_sum_eq_zero (by decide))
  have hu' : h'.toInteger = u ^ i := by
    apply NumberField.RingOfIntegers.coe_injective
    rw [map_pow]
    exact (h'.coe_toInteger).trans (congrArg (· ^ i) h.coe_toInteger.symm)
  rw [hu',map_pow]
  exact e

end ShortCyclo
namespace ShortCyclo
open NumberField IsCyclotomicExtension IsCyclotomicExtension.Rat Ideal

theorem residue23 {q k : ℕ} (prime : q.Prime)
    (gt : 1 < q^k) (le : q^k ≤ 59) (val : q^k % 11 = 1) :
    q = 23 := by
  have reject (a b : ℕ) (pa : a.Prime) (pb : b.Prime)
      (ha : a ∣ q^k) (hb : b ∣ q^k) (ne : a ≠ b) : False := by
    have ea := (Nat.prime_dvd_prime_iff_eq pa prime).mp (pa.dvd_of_dvd_pow ha)
    have eb := (Nat.prime_dvd_prime_iff_eq pb prime).mp (pb.dvd_of_dvd_pow hb)
    exact ne (ea.trans eb.symm)
  have cases : q^k = 12 ∨ q^k = 23 ∨ q^k = 34 ∨ q^k = 45 ∨ q^k = 56 := by omega
  rcases cases with e|e|e|e|e
  · exact (reject 2 3 (by decide) (by decide) (by rw [e];decide)
      (by rw [e];decide) (by decide)).elim
  · have ne : k ≠ 0 := by intro z;rw [z,pow_zero] at gt;omega
    exact (Nat.prime_dvd_prime_iff_eq prime (by decide : Nat.Prime 23)).mp
      (by rw [← e]; exact dvd_pow_self q ne)
  · exact (reject 2 17 (by decide) (by decide) (by rw [e];decide)
      (by rw [e];decide) (by decide)).elim
  · exact (reject 3 5 (by decide) (by decide) (by rw [e];decide)
      (by rw [e];decide) (by decide)).elim
  exact (reject 2 7 (by decide) (by decide) (by rw [e];decide)
    (by rw [e];decide) (by decide)).elim

variable (K : Type) [Field K] [NumberField K]

theorem seven_pid [IsCyclotomicExtension {7} ℚ K] : IsPrincipalIdealRing (𝓞 K) := by
  have : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  apply RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_pow_le_of_mem_primesOver_of_mem_Icc
  rintro q _ pq P ⟨pP,lP⟩ le
  have : Fact q.Prime := ⟨pq⟩
  by_cases e : q = 7
  · subst q
    rw [eq_span_zeta_sub_one_of_liesOver' 7 K (zeta_spec 7 ℚ K) P]
    exact ⟨_,rfl⟩
  have b : q ^ (P.inertiaDeg ℤ) ≤ 4 := le.trans (bound_seven K)
  obtain ⟨gt,h⟩ := norm_residue K P e
  omega

theorem eleven_pid [IsCyclotomicExtension {11} ℚ K] : IsPrincipalIdealRing (𝓞 K) := by
  have : Fact (Nat.Prime 11) := ⟨Nat.prime_eleven⟩
  apply RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_pow_le_of_mem_primesOver_of_mem_Icc
  rintro q _ pq P ⟨pP,lP⟩ le
  have : Fact q.Prime := ⟨pq⟩
  by_cases e : q = 11
  · subst q
    rw [eq_span_zeta_sub_one_of_liesOver' 11 K (zeta_spec 11 ℚ K) P]
    exact ⟨_,rfl⟩
  have b : q ^ (P.inertiaDeg ℤ) ≤ 59 := le.trans (bound_eleven K)
  obtain ⟨gt,h⟩ := norm_residue K P e
  have u := residue23 pq gt b h
  subst q
  exact choose_generator P

end ShortCyclo
end

/- PrimeLattice -/
section
namespace PrimeMotion
open Module Polynomial Shortest IsCyclotomicExtension
variable {V : Type} [AddCommGroup V] [Module ℚ V]

def step (g : V ≃ₗ[ℚ] V) : Module.End ℚ (moved g) :=
  g.toLinearMap.restrict (fun _ hx => moved_stable hx)

theorem step_pow (g : V ≃ₗ[ℚ] V) (i : ℕ) (x : moved g) :
    ((step g ^ i) x).val = (g^i) x.val := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ',pow_succ']
    exact congrArg g ih

theorem step_sum {g : V ≃ₗ[ℚ] V} {p : ℕ} (pow : g^p = 1) :
    ∑ i ∈ Finset.range p, step g ^ i = 0 := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rw [LinearMap.sum_apply,Submodule.coe_sum]
  simp only [step_pow]
  obtain ⟨y,hy⟩ := x.property
  let a (i : ℕ) := (g^i) y
  change y - g y = x.val at hy
  rw [← hy]
  change ∑ i ∈ Finset.range p, (g ^ i) (y - g y) = 0
  have f (i : ℕ) : (g^i) (y - g y) = a i - a (i+1) := by
    unfold a
    rw [map_sub,pow_succ]
    rfl
  simp only [f]
  rw [Finset.sum_range_sub']
  unfold a
  rw [pow,pow_zero,sub_self]

theorem field_representation {p : ℕ} [pr : Fact p.Prime] {g : V ≃ₗ[ℚ] V}
    (pow : g^p = 1) {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {z : K} (hz : IsPrimitiveRoot z p) :
    ∃ ρ : K →ₐ[ℚ] Module.End ℚ (moved g), ρ z = step g := by
  let b := hz.powerBasis ℚ
  have gen : b.gen = z := hz.powerBasis_gen ℚ
  have h : aeval (step g) (minpoly ℚ b.gen) = 0 := by
    rw [gen,← hz.minpoly_eq_cyclotomic_of_irreducible
      (cyclotomic.irreducible_rat pr.out.pos),cyclotomic_prime,map_sum]
    simp only [map_pow,aeval_X]
    exact step_sum pow
  exact ⟨b.lift _ h,gen ▸ b.lift_gen _ h⟩

theorem single_copy {K W : Type} [Field K] [NumberField K]
    [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W] [Nontrivial W]
    (ρ : K →ₐ[ℚ] Module.End ℚ W) (small : finrank ℚ W < 2 * finrank ℚ K) :
    finrank ℚ K = finrank ℚ W := by
  let : Module K W := Module.compHom W ρ.toRingHom
  have : IsScalarTower ℚ K W := by
    apply IsScalarTower.of_algebraMap_smul
    intro q x
    change ρ (algebraMap ℚ K q) x = q • x
    rw [ρ.commutes]
    rfl
  have mul := Module.finrank_mul_finrank ℚ K W
  have pos : 0 < finrank ℚ W := finrank_pos
  have e : finrank K W = 1 := by
    rcases Nat.eq_zero_or_pos (finrank K W) with h|h
    · rw [h,mul_zero] at mul
      omega
    by_contra ne
    have ge : 2 ≤ finrank K W := by omega
    nlinarith [Nat.mul_le_mul_left (finrank ℚ K) ge]
  rwa [e,mul_one] at mul

theorem identify {K W : Type} [Field K] [NumberField K]
    [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W] [Nontrivial W]
    (ρ : K →ₐ[ℚ] Module.End ℚ W) (small : finrank ℚ W < 2 * finrank ℚ K) :
    ∃ f : K ≃ₗ[ℚ] W, ∀ a b : K, f (a*b) = ρ a (f b) := by
  obtain ⟨v,nv⟩ := exists_ne (0 : W)
  let f : K →ₗ[ℚ] W := (LinearMap.applyₗ v).comp ρ.toLinearMap
  have mul (a b : K) : f (a*b) = ρ a (f b) := by
    change ρ (a*b) v = ρ a (ρ b v)
    rw [map_mul]
    rfl
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro x hx
    by_contra ne
    apply nv
    have h := mul x⁻¹ x
    rw [inv_mul_cancel₀ ne,hx,map_zero] at h
    change ρ 1 v = 0 at h
    rwa [map_one] at h
  have top : LinearMap.range f = ⊤ := by
    apply Submodule.eq_of_le_of_finrank_le le_top
    rw [finrank_top,LinearMap.finrank_range_of_inj inj,single_copy ρ small]
  exact ⟨LinearEquiv.ofBijective f ⟨inj,LinearMap.range_eq_top.mp top⟩,mul⟩

end PrimeMotion
namespace PrimeMotion
open Module NumberField IsCyclotomicExtension IsCyclotomicExtension.Rat
open scoped nonZeroDivisors
variable {V K : Type} [AddCommGroup V] [Module ℚ V]
  [Field K] [NumberField K] {p : ℕ} [NeZero p] [IsCyclotomicExtension {p} ℚ K]
  {z : K}

theorem stable_integer (hz : IsPrimitiveRoot z p)
    (F : K →ₗ[ℚ] V) (L : Submodule ℤ V)
    (stable : ∀ x, F x ∈ L → F (z * x) ∈ L)
    (a : 𝓞 K) : ∀ x, F x ∈ L → F (a • x) ∈ L := by
  have mem : a ∈ Algebra.adjoin ℤ ({hz.toInteger} : Set (𝓞 K)) := by
    rw [adjoin_singleton_eq_top hz]
    trivial
  induction mem using Algebra.adjoin_induction with
  | mem w hw =>
    obtain rfl : w = hz.toInteger := hw
    intro x h
    rw [Algebra.smul_def]
    change F (z * x) ∈ L
    exact stable x h
  | algebraMap i =>
    intro x h
    rw [IsScalarTower.algebraMap_smul,map_zsmul]
    exact L.smul_mem _ h
  | add a b _ _ ia ib =>
    intro x h
    rw [add_smul,map_add]
    exact L.add_mem (ia x h) (ib x h)
  | mul a b _ _ ia ib =>
    intro x h
    rw [mul_smul]
    exact ia _ (ib _ h)

omit [NeZero p] [IsCyclotomicExtension {p} ℚ K] in
theorem fg_pullback (F : K →ₗ[ℚ] V) (inj : Function.Injective F)
    (L : Submodule ℤ V) [Module.Finite ℤ L]
    (A : Submodule (𝓞 K) K) (mem : ∀ x ∈ A, F x ∈ L) :
    A.FG := by
  let f : (A.restrictScalars ℤ) →ₗ[ℤ] L :=
    ((F.restrictScalars ℤ).comp (A.restrictScalars ℤ).subtype).codRestrict L
      (fun x => mem _ x.property)
  have fi : Function.Injective f := fun _ _ h => Subtype.ext (inj (congrArg Subtype.val h))
  have fin : Module.Finite ℤ (A.restrictScalars ℤ) := Module.Finite.of_injective f fi
  exact Submodule.FG.of_restrictScalars ℤ (Submodule.FG.of_finite (N:=A.restrictScalars ℤ))

theorem gen_integer [IsPrincipalIdealRing (𝓞 K)] (hz : IsPrimitiveRoot z p)
    (F : K →ₗ[ℚ] V) (inj : Function.Injective F)
    (L : Submodule ℤ V) [Module.Finite ℤ L]
    (stable : ∀ x, F x ∈ L → F (z * x) ∈ L)
    (nonzero : ∃ x : K, F x ∈ L ∧ x ≠ 0) :
    ∃ b : K, b ≠ 0 ∧ F b ∈ L ∧ ∀ x, F x ∈ L → ∃ a : 𝓞 K, a • b = x := by
  let A : Submodule (𝓞 K) K :=
    { carrier := {x | F x ∈ L}
      zero_mem' := by simp
      add_mem' := fun {x y} hx hy => by
        change F (x+y) ∈ L
        rw [map_add]
        exact L.add_mem hx hy
      smul_mem' := fun a {x} hx => stable_integer hz F L stable a x hx }
  have fg := fg_pullback F inj L A (fun _ h => h)
  let I : FractionalIdeal (𝓞 K)⁰ K := ⟨A,FractionalIdeal.isFractional_of_fg fg⟩
  have pr : A.IsPrincipal := I.isPrincipal
  obtain ⟨b,e⟩ := Submodule.isPrincipal_iff A |>.mp pr
  have claim (x : K) (h : F x ∈ L) : ∃ a : 𝓞 K, a • b = x :=
    Submodule.mem_span_singleton.mp (show x ∈ Submodule.span (𝓞 K) {b} from e ▸ (show x ∈ A from h))
  have mb : b ∈ A := by rw [e];exact Submodule.mem_span_singleton_self _
  refine ⟨b,?_,mb,claim⟩
  intro h
  obtain ⟨x,hx,nx⟩ := nonzero
  obtain ⟨a,ha⟩ := claim x hx
  rw [h,smul_zero] at ha
  exact nx ha.symm

end PrimeMotion
namespace PrimeMotion
open Module NumberField IsCyclotomicExtension Shortest
variable {V K : Type} [AddCommGroup V] [Module ℚ V]
  [Field K] [NumberField K] {p : ℕ} [pr : Fact p.Prime]
  [IsCyclotomicExtension {p} ℚ K] {z : K}

noncomputable def scaleField (b : K) (nb : b ≠ 0) : K ≃ₗ[ℚ] K where
  toFun x := x*b
  invFun x := x*b⁻¹
  map_add' x y := add_mul _ _ _
  map_smul' c x := smul_mul_assoc _ _ _
  left_inv x := by simp only [mul_assoc,mul_inv_cancel₀ nb,mul_one]
  right_inv x := by simp only [mul_assoc,inv_mul_cancel₀ nb,mul_one]

noncomputable def cyclic (g : V ≃ₗ[ℚ] V) (v : V) : Submodule ℤ V :=
  Submodule.span ℤ (Set.range (fun i : ℕ => (g^i) v))

theorem mem_cyclic (g : V ≃ₗ[ℚ] V) (v : V) : v ∈ cyclic g v :=
  Submodule.subset_span ⟨0,rfl⟩

theorem cyclic_stable (g : V ≃ₗ[ℚ] V) (v : V) :
    ∀ x ∈ cyclic g v, g x ∈ cyclic g v := by
  have h : cyclic g v ≤ (cyclic g v).comap (g.toLinearMap.restrictScalars ℤ) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change g ((g^i) v) ∈ cyclic g v
    exact Submodule.subset_span ⟨i+1,by change (g^(i+1)) v = _; rw [pow_succ'];rfl⟩
  exact fun _ hx => h hx

theorem coordinate_basis (hz : IsPrimitiveRoot z p)
    {g : V ≃ₗ[ℚ] V} (f : K ≃ₗ[ℚ] moved g)
    (act : ∀ a : K, (f (z*a)).val = g (f a).val)
    {b : K} (nb : b ≠ 0) :
    ∃ (d : ℕ) (B : Basis (Fin d) ℚ (moved g)),
      d + 1 = p ∧ ∀ i, (B i).val = (g^(i.val+1)) (f b).val := by
  let pb := hz.powerBasis ℚ
  let S := scaleField (z*b) (mul_ne_zero (hz.ne_zero pr.out.ne_zero) nb)
  have sz : pb.dim + 1 = p := by
    have eq := finrank_eq_card_basis pb.basis
    rw [IsCyclotomicExtension.finrank (n:=p) K (Polynomial.cyclotomic.irreducible_rat pr.out.pos),
      Nat.totient_prime pr.out,Fintype.card_fin] at eq
    have := pr.out.pos
    omega
  have pow (i : ℕ) : (f (z^i*b)).val = (g^i) (f b).val := by
    induction i with
    | zero => rw [pow_zero,one_mul,pow_zero];rfl
    | succ i ih =>
      rw [pow_succ',mul_assoc,act,ih,pow_succ']
      rfl
  refine ⟨pb.dim,pb.basis.map (S.trans f),sz,?_⟩
  intro i
  rw [Basis.map_apply,pb.basis_eq_pow,show pb.gen = z from hz.powerBasis_gen ℚ]
  change (f (z^i.val * (z*b))).val = _
  rw [← mul_assoc,← pow_succ,pow]

variable [FiniteDimensional ℚ V]

theorem lattice_basis [IsPrincipalIdealRing (𝓞 K)]
    (hz : IsPrimitiveRoot z p) {g : V ≃ₗ[ℚ] V} (pow : g^p = 1)
    (small : finrank ℚ (moved g) < 2*(p-1))
    (L : Submodule ℤ V) [Module.Finite ℤ L]
    (stable : ∀ x ∈ L, g x ∈ L)
    (nonzero : ∃ x ∈ moved g, x ∈ L ∧ x ≠ 0) :
    ∃ (v : V) (d : ℕ) (B : Basis (Fin d) ℚ (moved g)),
      v ∈ L ∧ v ∈ moved g ∧ (∀ y ∈ moved g, y ∈ L → y ∈ cyclic g v) ∧
      d + 1 = p ∧ ∀ i, (B i).val = (g^(i.val+1)) v := by
  obtain ⟨x,mx,lx,nx⟩ := nonzero
  have : Nontrivial (moved g) := ⟨⟨x,mx⟩,0,fun h => nx (congrArg Subtype.val h)⟩
  obtain ⟨ρ,hρ⟩ := field_representation pow hz
  have rank : finrank ℚ K = p-1 := by
    rw [IsCyclotomicExtension.finrank (n:=p) K (Polynomial.cyclotomic.irreducible_rat pr.out.pos),
      Nat.totient_prime pr.out]
  obtain ⟨f,hf⟩ := identify ρ (by rw [rank]; exact small)
  let F : K →ₗ[ℚ] V := (moved g).subtype.comp f.toLinearMap
  have act (a : K) : F (z*a) = g (F a) := by
    change (f (z*a)).val = g (f a).val
    rw [hf,hρ]
    rfl
  have inj : Function.Injective F := fun _ _ h => f.injective (Subtype.ext h)
  have comp (S : Submodule ℤ V) (st : ∀ y ∈ S, g y ∈ S) (a : K) (mem : F a ∈ S) :
      F (z*a) ∈ S := by rw [act];exact st _ mem
  obtain ⟨t,ht⟩ := f.surjective ⟨x,mx⟩
  have ht' : F t = x := congrArg Subtype.val ht
  have nz : t ≠ 0 := fun e => nx (by rw [← ht',e,map_zero])
  obtain ⟨b,nb,lb,gen⟩ := gen_integer hz F inj L (comp L stable) ⟨t,ht'.symm ▸ lx,nz⟩
  obtain ⟨d,B,e,r⟩ := coordinate_basis hz f act nb
  refine ⟨F b,d,B,lb,(f b).property,?_,e,r⟩
  intro y my ly
  obtain ⟨a,ha⟩ := f.surjective ⟨y,my⟩
  have eq : F a = y := congrArg Subtype.val ha
  obtain ⟨u,hu⟩ := gen a (eq.symm ▸ ly)
  have h := stable_integer hz F _ (comp _ (cyclic_stable g (F b))) u b (mem_cyclic g _)
  rwa [hu,eq] at h

end PrimeMotion
namespace PrimeMotion
open Module Equiv

theorem rev_six : Perm.sign (Fin.revPerm (n:=6)) = -1 := by
  have h : (Fin.revPerm (n:=6)) = swap 0 5 * swap 1 4 * swap 2 3 := by
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl
  rw [h,map_mul,map_mul,Perm.sign_swap (by decide : (0:Fin 6) ≠ 5),
    Perm.sign_swap (by decide : (1:Fin 6) ≠ 4),Perm.sign_swap (by decide : (2:Fin 6) ≠ 3)]
  simp

theorem rev_ten : Perm.sign (Fin.revPerm (n:=10)) = -1 := by
  have h : (Fin.revPerm (n:=10)) =
      swap 0 9 * swap 1 8 * swap 2 7 * swap 3 6 * swap 4 5 := by
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl
  rw [h,map_mul,map_mul,map_mul,map_mul,Perm.sign_swap (by decide : (0:Fin 10) ≠ 9),
    Perm.sign_swap (by decide : (1:Fin 10) ≠ 8),Perm.sign_swap (by decide : (2:Fin 10) ≠ 7),
    Perm.sign_swap (by decide : (3:Fin 10) ≠ 6),Perm.sign_swap (by decide : (4:Fin 10) ≠ 5)]
  simp

variable {W : Type} [AddCommGroup W] [Module ℚ W] {d : ℕ}

noncomputable def mirror (b : Basis (Fin d) ℚ W) : W ≃ₗ[ℚ] W :=
  b.equiv b Fin.revPerm

theorem mirrored (b : Basis (Fin d) ℚ W) (i : Fin d) :
    mirror b (b i) = b i.rev := b.equiv_apply _ _ _

theorem mirror_det (b : Basis (Fin d) ℚ W)
    (sg : Perm.sign (Fin.revPerm (n:=d)) = -1) :
    LinearEquiv.det (mirror b) ≠ 1 := by
  have : FiniteDimensional ℚ W := Module.Finite.of_basis b
  let T := b.equiv b Fin.revPerm
  have mat : ((LinearMap.toMatrix b b) T.toLinearMap) =
      (1 : Matrix (Fin d) (Fin d) ℚ).submatrix id Fin.revPerm := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change b.repr (T (b j)) i = _
    rw [show T (b j) = b (Fin.revPerm j) from b.equiv_apply _ _ _,Basis.repr_self_apply,
      Matrix.submatrix_apply,Matrix.one_apply]
    simp [eq_comm]
  intro h
  have t := congrArg (fun z : ℚˣ => (z:ℚ)) h
  change (LinearEquiv.det T : ℚ) = 1 at t
  rw [LinearEquiv.coe_det,← LinearMap.det_toMatrix b,mat,Matrix.det_permute',sg,Matrix.det_one] at t
  norm_num at t

end PrimeMotion
namespace PrimeMotion
open Module FreeJordan Shortest BinaryPlane OMA.R_oeis_a085495_R1_H2_R2
variable {V : Type} [AddCommGroup V] [Module ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} {n : ℕ} (Q : Shell G n)

theorem perp (g : G) {x y : V} (hx : x ∈ fixed g.val) (hy : y ∈ moved g.val) :
    Q.B x y = 0 := by
  obtain ⟨z,rfl⟩ := hy
  change Q.B x (z - g.val z) = 0
  have h := Q.inv g x z
  rw [fixed_iff.mp hx] at h
  rw [map_sub,h,sub_self]

include Q in
theorem perp_disjoint (g : G) :
    Disjoint (fixed g.val) (moved g.val) := by
  apply Submodule.disjoint_def.mpr
  intro x hx hy
  by_contra ne
  exact (Q.positive x ne).ne' (perp Q g hx hy)

variable [FiniteDimensional ℚ V]

include Q in
theorem complementary (g : G) : IsCompl (fixed g.val) (moved g.val) := by
  have dis := perp_disjoint Q g
  refine ⟨dis,codisjoint_iff.mpr ?_⟩
  apply Submodule.eq_of_le_of_finrank_le le_top
  have dim : finrank ℚ (moved g.val) + finrank ℚ (fixed g.val) = finrank ℚ V :=
    LinearMap.finrank_range_add_finrank_ker _
  have t := Submodule.finrank_sup_add_finrank_inf_eq (fixed g.val) (moved g.val)
  rw [disjoint_iff.mp dis,finrank_bot] at t
  rw [finrank_top]
  omega

theorem extend (g : G) (T : moved g.val ≃ₗ[ℚ] moved g.val)
    (isom : ∀ w : moved g.val, Q.B (T w).val (T w).val = Q.B w.val w.val) :
    ∃ A : V ≃ₗ[ℚ] V, LinearEquiv.det A = LinearEquiv.det T ∧
      (∀ x : V, Q.B (A x) (A x) = Q.B x x) ∧
      (∀ u ∈ fixed g.val, A u = u) ∧
      ∀ w : moved g.val, A w.val = (T w).val := by
  let e := (fixed g.val).prodEquivOfIsCompl (moved g.val) (complementary Q g)
  let A := e.symm.trans (((1 : fixed g.val ≃ₗ[ℚ] fixed g.val).prodCongr T).trans e)
  have pair (u : fixed g.val) (w : moved g.val) :
      A (u.val+w.val) = u.val + (T w).val := by
    change A (e (u,w)) = _
    unfold A
    rw [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
    rfl
  refine ⟨A,block_det_right e T,?_,?_,?_⟩
  · intro x
    obtain ⟨⟨u,w⟩,rfl⟩ := e.surjective x
    change Q.B (A (u.val+w.val)) (A (u.val+w.val)) = Q.B (u.val+w.val) (u.val+w.val)
    rw [pair,Q.sum_rule,Q.sum_rule,perp Q g u.property (T w).property,
      perp Q g u.property w.property,isom]
  · intro u hu
    simpa using pair ⟨u,hu⟩ 0
  intro w
  simpa using pair 0 w

omit [FiniteDimensional ℚ V] in
theorem onto_symmetry
    (A : V ≃ₗ[ℚ] V) (isom : ∀ x, Q.B (A x) (A x) = Q.B x x)
    (stable : ∀ x ∈ Q.S, A x ∈ Q.L)
    (mx : ∀ K : Subgroup (V ≃ₗ[ℚ] V), Finite K → G ≤ K → G = K)
    (ir : ∀ U : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ U, g x ∈ U) → U = ⊥ ∨ U = ⊤) :
    A ∈ G := by
  obtain ⟨v,hv⟩ := Q.nonempty
  have eq := full_symmetries G mx ir Q.finite ⟨v,hv,Q.ne hv⟩ (fun k _ => Q.act k)
  rw [eq]
  exact symmetry Q.finite (fun y hy => ⟨stable y hy,(isom y).trans hy.2⟩)

end PrimeMotion
end

/- MovingPrimes -/
section
namespace PrimeMotion
open Module Shortest BinaryPlane
variable {V : Type} [AddCommGroup V] [Module ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} {n : ℕ} (Q : Shell G n)

include Q in
theorem projection [FiniteDimensional ℚ V] (g : G) :
    ∃ P : V →ₗ[ℚ] V, (∀ x, P x ∈ moved g.val) ∧
      (∀ x, x - P x ∈ fixed g.val) ∧ ∀ x, P (g.val x) = g.val (P x) := by
  let e := (fixed g.val).prodEquivOfIsCompl (moved g.val) (complementary Q g)
  let p := ((LinearMap.snd ℚ (fixed g.val) (moved g.val)).comp e.symm.toLinearMap)
  let P := (moved g.val).subtype.comp p
  have range (x : V) : P x ∈ moved g.val := (p x).property
  have rest (x : V) : x - P x ∈ fixed g.val := by
    obtain ⟨⟨u,w⟩,rfl⟩ := e.surjective x
    have b : P (e (u,w)) = w.val :=
      congrArg (fun t : fixed g.val × moved g.val => t.2.val) (e.symm_apply_apply (u,w))
    rw [b]
    change u.val + w.val - w.val ∈ _
    rw [add_sub_cancel_right]
    exact u.property
  refine ⟨P,range,rest,?_⟩
  intro x
  apply sub_eq_zero.mp
  apply (Submodule.disjoint_def.mp (perp_disjoint Q g))
  · have a := fixed_iff.mp (rest x)
    have b := (fixed g.val).sub_mem (rest x) (rest (g.val x))
    rw [map_sub] at a
    rw [← a] at b
    convert b using 1
    abel
  exact (moved g.val).sub_mem (range _) (moved_stable (range x))

theorem integral_span (g : G) (x : V)
    (h : x ∈ Submodule.span ℤ Q.S) :
    g.val x ∈ Submodule.span ℤ Q.S := by
  have stable : Submodule.span ℤ Q.S ≤
      (Submodule.span ℤ Q.S).comap (g.val.toLinearMap.restrictScalars ℤ) :=
    Submodule.span_le.mpr (fun _ hx => Submodule.subset_span (Q.act g hx))
  exact stable h

theorem moving_point
    (ir : ∀ U : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ U, g x ∈ U) → U = ⊥ ∨ U = ⊤)
    (g : G) (ng : g ≠ 1) : ∃ y ∈ Q.S, y ≠ g.val y := by
  obtain ⟨v,hv⟩ := Q.nonempty
  have hS : G ≤ symmetries Q.S := fun _ hg => symmetry Q.finite fun _ =>
    Q.act ⟨_,hg⟩
  have top : Submodule.span ℚ Q.S = ⊤ := by
    rcases ir _ (span_stable G hS) with b|t
    · have h : v ∈ Submodule.span ℚ Q.S := Submodule.subset_span hv
      rw [b,Submodule.mem_bot] at h
      exact (Q.ne hv h).elim
    exact t
  by_contra! bad
  apply ng
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_injective
  exact LinearMap.ext_on top (fun x h => (bad x h).symm)

end PrimeMotion
namespace PrimeMotion
open Module Shortest BinaryPlane
variable {V : Type} [AddCommGroup V] [Module ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} {n d : ℕ} (Q : Shell G n)

theorem mirror_isometry {g : G} {v : V} (b : Basis (Fin d) ℚ (moved g.val))
    (pow : g.val^(d+1) = 1) (label : ∀ i, (b i).val = (g.val^(i.val+1)) v) :
    ∀ w : moved g.val, Q.B (mirror b w).val (mirror b w).val = Q.B w.val w.val := by
  have back (i : Fin d) : (g.val^(i.val+1)) (b i.rev).val = v := by
    rw [label]
    change (g.val^(i.val+1) * g.val^(i.rev.val+1)) v = v
    rw [← pow_add,Fin.val_rev,show i.val+1+(d-(i.val+1)+1) = d+1 by omega,pow]
    rfl
  have moved_back (i j : Fin d) :
      (g.val^(i.val+1+j.val+1)) (b i.rev).val = (b j).val := by
    rw [show i.val+1+j.val+1=j.val+1+(i.val+1) by omega,pow_add]
    change (g.val^(j.val+1)) ((g.val^(i.val+1)) (b i.rev).val) = _
    rw [back,label]
  have a (i j : Fin d) :
      Q.B (mirror b (b i)).val (mirror b (b j)).val = Q.B (b i).val (b j).val := by
    rw [mirrored,mirrored,← Q.inv (g^(i.val+1+j.val+1)),Subgroup.coe_pow,moved_back]
    rw [show i.val+1+j.val+1=j.val+1+i.val+1 by omega,moved_back]
    exact Q.symm _ _
  intro x
  have f (i : Fin d) :
      Q.B (mirror b (b i)).val (mirror b x).val = Q.B (b i).val x.val := by
    rw [← b.sum_repr x]
    simp only [map_sum,map_smul,Submodule.coe_sum,Submodule.coe_smul_of_tower,a]
  have second (y : moved g.val) :
      Q.B (mirror b y).val (mirror b x).val = Q.B y.val x.val := by
    rw [← b.sum_repr y]
    simp only [map_sum,map_smul,Submodule.coe_sum,Submodule.coe_smul_of_tower,
      LinearMap.sum_apply,LinearMap.smul_apply,f]
  exact second x

theorem sum_orbit {g : V ≃ₗ[ℚ] V} {v : V} (mv : v ∈ moved g)
    (b : Basis (Fin d) ℚ (moved g))
    (pow : g^(d+1) = 1) (label : ∀ i, (b i).val = (g^(i.val+1)) v) :
    (∑ i, (b i).val) + v = 0 := by
  let x : moved g := ⟨v,mv⟩
  have e := congrArg (fun t : Module.End ℚ (moved g) => (t x).val) (step_sum pow)
  change ((∑ i ∈ Finset.range (d+1), step g ^ i) x).val = 0 at e
  rw [LinearMap.sum_apply,Submodule.coe_sum] at e
  simp only [step_pow] at e
  rw [Finset.sum_range_succ',← Fin.sum_univ_eq_sum_range] at e
  simp only [label]
  exact e

theorem mirror_powers {g : V ≃ₗ[ℚ] V} {v : V} (mv : v ∈ moved g)
    (b : Basis (Fin d) ℚ (moved g))
    (pow : g^(d+1) = 1) (label : ∀ i, (b i).val = (g^(i.val+1)) v)
    (A : V ≃ₗ[ℚ] V) (ext : ∀ w : moved g, A w.val = (mirror b w).val) :
    ∀ k : ℕ, ∃ j : ℕ, A ((g^k) v) = (g^j) v := by
  have acts (i : Fin d) : A (b i).val = (b (Fin.revPerm i)).val := by rw [ext,mirrored]; rfl
  have same : A v = v := by
    have s := sum_orbit mv b pow label
    have u := congrArg A s
    rw [map_add,map_sum,map_zero] at u
    simp only [acts] at u
    rw [Equiv.sum_comp Fin.revPerm (fun i => (b i).val)] at u
    exact add_left_cancel (u.trans s.symm)
  intro k
  have eq : g^k = g^(k%(d+1)) := by
    conv_lhs => rw [← Nat.mod_add_div k (d+1),pow_add,pow_mul,pow,one_pow,mul_one]
  rw [eq]
  rcases Nat.eq_zero_or_pos (k%(d+1)) with e|h
  · exact ⟨0,by rw [e];exact same⟩
  let i : Fin d := ⟨k%(d+1)-1,by have := Nat.mod_lt k (by omega : 0 < d+1);omega⟩
  have z : k%(d+1) = i.val+1 := by unfold i;simp;omega
  refine ⟨(Fin.revPerm i).val+1,?_⟩
  rw [z,← label,acts,label]

end PrimeMotion
namespace PrimeMotion
open Module Shortest BinaryPlane
variable {V : Type} [AddCommGroup V] [Module ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} {n : ℕ} (Q : Shell G n)

theorem fixed_pow {g : V ≃ₗ[ℚ] V} {x : V} (h : x ∈ fixed g) (i : ℕ) :
    (g^i) x = x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ']
    change g ((g^i) x) = x
    rw [ih,fixed_iff.mp h]

theorem cyclic_displacement {g : V ≃ₗ[ℚ] V} (A : V ≃ₗ[ℚ] V)
    (L : Submodule ℤ V) (stable : ∀ y ∈ L, g y ∈ L)
    (v y : V) (ly : y ∈ L) (rest : y-v ∈ fixed g)
    (perm : ∀ k : ℕ, ∃ j : ℕ, A ((g^k) v) = (g^j) v) :
    ∀ w ∈ cyclic g v, A w - w ∈ L := by
  have act (i : ℕ) : (g^i) y ∈ L := by
    induction i with
    | zero => exact ly
    | succ i ih =>
      rw [pow_succ']
      exact stable _ ih
  have e (i : ℕ) : (g^i) y - (g^i) v = y-v := by
    rw [← map_sub]
    exact fixed_pow rest _
  let D : V →ₗ[ℤ] V := (A.toLinearMap - LinearMap.id).restrictScalars ℤ
  have sub : cyclic g v ≤ L.comap D := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨j,hj⟩ := perm i
    change A ((g^i) v) - (g^i) v ∈ L
    rw [hj]
    have eq : (g^j) v - (g^i) v = (g^j) y - (g^i) y := by
      have q : (g^j) v = (g^j) y - (y-v) := by rw [← e j];abel
      have u : (g^i) v = (g^i) y - (y-v) := by rw [← e i];abel
      rw [q,u]
      abel
    rw [eq]
    exact L.sub_mem (act _) (act _)
  exact fun _ hw => sub hw

theorem lift_symmetry (g : G) (A : V ≃ₗ[ℚ] V)
    (P : V →ₗ[ℚ] V) (rest : ∀ x, x - P x ∈ fixed g.val)
    (v y : V) (ly : y ∈ Submodule.span ℤ Q.S) (py : P y = v)
    (incl : ∀ x ∈ Q.S, P x ∈ cyclic g.val v)
    (fix : ∀ u ∈ fixed g.val, A u = u)
    (perm : ∀ k : ℕ, ∃ j : ℕ, A ((g.val^k) v) = (g.val^j) v) :
    ∀ x ∈ Q.S, A x ∈ Q.L := by
  have sub : Submodule.span ℤ Q.S ≤ Q.L := Submodule.span_le.mpr fun _ hx => hx.1
  have h := cyclic_displacement A _ (integral_span Q g) v y ly (by rw [← py];exact rest _) perm
  intro x hx
  have z := fix _ (rest x)
  rw [map_sub] at z
  have a : A x = (A (P x) - P x) + x := by
    rw [sub_eq_iff_eq_add.mp z]
    abel
  rw [a]
  exact Q.L.add_mem (sub (h _ (incl x hx))) hx.1

end PrimeMotion
namespace PrimeMotion
open Module Shortest NumberField IsCyclotomicExtension BinaryPlane
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} [Finite G]

theorem double_motion {p : ℕ} [Fact p.Prime]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    [IsPrincipalIdealRing (𝓞 K)] {z : K} (hz : IsPrimitiveRoot z p)
    (neg : ∀ d : ℕ, d+1 = p → Equiv.Perm.sign (Fin.revPerm (n:=d)) = -1)
    (det : ∀ g ∈ G, LinearEquiv.det g = 1)
    (mx : ∀ H : Subgroup (V ≃ₗ[ℚ] V), Finite H → G ≤ H → G = H)
    (ir : ∀ U : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ U, g x ∈ U) → U = ⊥ ∨ U = ⊤)
    (g : G) (pow : g^p = 1) (ng : g ≠ 1) :
    2*(p-1) ≤ finrank ℚ (moved g.val) := by
  by_contra! small
  have : Nontrivial V := by
    by_contra! h
    exact ng (Subtype.ext (LinearEquiv.ext fun x => Subsingleton.elim _ _))
  obtain ⟨Q⟩ := exists_shell rfl (finrank_pos_iff.mpr this) G
  obtain ⟨P,range,rest,comm⟩ := projection Q g
  let L := Submodule.span ℤ Q.S
  let U := L.map (P.restrictScalars ℤ)
  have fin : Module.Finite ℤ L := Module.Finite.span_of_finite ℤ Q.finite
  have fu : Module.Finite ℤ U := Module.Finite.map _ _
  have stable : ∀ x ∈ U, g.val x ∈ U := by
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨g.val y,integral_span Q g y hy,comm y⟩
  have sub (x) (hx : x ∈ Q.S) : P x ∈ U := ⟨x,Submodule.subset_span hx,rfl⟩
  have nz : ∃ x ∈ moved g.val, x ∈ U ∧ x ≠ 0 := by
    obtain ⟨x,hx,ne⟩ := moving_point Q ir g ng
    refine ⟨P x,range x,sub _ hx,fun e => ne ?_⟩
    have h := rest x
    rw [e,sub_zero] at h
    exact (fixed_iff.mp h).symm
  have lift : g.val^p = 1 := congrArg G.subtype pow
  obtain ⟨v,d,b,lv,mv,gen,eq,label⟩ := lattice_basis hz lift small U stable nz
  have pwr : g.val^(d+1) = 1 := by rw [eq,lift]
  obtain ⟨A,da,form,fix,ext⟩ := extend Q g (mirror b) (mirror_isometry Q b pwr label)
  obtain ⟨y,hy,py⟩ := lv
  have ok := lift_symmetry Q g A P rest v y hy py
    (fun x hx => gen _ (range _) (sub x hx)) fix (mirror_powers mv b pwr label A ext)
  have mem := onto_symmetry Q A form ok mx ir
  exact mirror_det b (neg d eq) (da.symm.trans (det _ mem))

theorem seven_motion (det : ∀ g ∈ G, LinearEquiv.det g = 1)
    (mx : ∀ H : Subgroup (V ≃ₗ[ℚ] V), Finite H → G ≤ H → G = H)
    (ir : ∀ U : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ U, g x ∈ U) → U = ⊥ ∨ U = ⊤)
    (g : G) (pow : g^7 = 1) (ng : g ≠ 1) :
    12 ≤ finrank ℚ (moved g.val) := by
  let K := CyclotomicField 7 ℚ
  have : IsCyclotomicExtension {7} ℚ K := CyclotomicField.isCyclotomicExtension 7 ℚ
  have : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have : NumberField K := IsCyclotomicExtension.numberField {7} ℚ K
  have : IsPrincipalIdealRing (𝓞 K) := ShortCyclo.seven_pid K
  refine double_motion (zeta_spec 7 ℚ K) ?_ det mx ir g pow ng
  intro d e
  rw [show d = 6 by omega]
  exact rev_six

theorem eleven_motion (det : ∀ g ∈ G, LinearEquiv.det g = 1)
    (mx : ∀ H : Subgroup (V ≃ₗ[ℚ] V), Finite H → G ≤ H → G = H)
    (ir : ∀ U : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ U, g x ∈ U) → U = ⊥ ∨ U = ⊤)
    (g : G) (pow : g^11 = 1) (ng : g ≠ 1) :
    20 ≤ finrank ℚ (moved g.val) := by
  let K := CyclotomicField 11 ℚ
  have : IsCyclotomicExtension {11} ℚ K := CyclotomicField.isCyclotomicExtension 11 ℚ
  have : Fact (Nat.Prime 11) := ⟨Nat.prime_eleven⟩
  have : NumberField K := IsCyclotomicExtension.numberField {11} ℚ K
  have : IsPrincipalIdealRing (𝓞 K) := ShortCyclo.eleven_pid K
  refine double_motion (zeta_spec 11 ℚ K) ?_ det mx ir g pow ng
  intro d e
  rw [show d = 10 by omega]
  exact rev_ten

end PrimeMotion
end

/- QuarterTurn -/
section
namespace Shortest
open Module Subgroup
variable {V : Type} [AddCommGroup V] [Module ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} {n : ℕ}
namespace Shell
variable (Q : Shell G n)

theorem square_pair {U : Submodule ℚ V} {x y : V}
    (lx : x ∈ Q.L) (ly : y ∈ Q.L)
    (sh : ∀ w ∈ U, w ∈ Q.L → 4 * Q.B w w ≤ 3 * Q.B x x → w = 0)
    (span : U = Submodule.span ℚ ({x,y} : Set V))
    (sy : Q.B y y = Q.B x x) (ang : Q.B x y = 0)
    {z : V} (hz : z ∈ U) (lz : z ∈ Q.L) :
    ∃ a b : ℤ, (a : ℚ) • x + (b : ℚ) • y = z := by
  rw [span] at hz
  obtain ⟨a,b,e⟩ := Submodule.mem_span_pair.mp hz
  let c := a - (round a : ℚ)
  let d := b - (round b : ℚ)
  let w := c • x + d • y
  have hw : w ∈ U := by
    rw [span]
    exact Submodule.mem_span_pair.mpr ⟨c,d,rfl⟩
  have eq : w = z - ((round a : ℚ) • x + (round b : ℚ) • y) := by
    rw [← e]
    dsimp [w,c,d]
    module
  have lw : w ∈ Q.L := by
    rw [eq,Int.cast_smul_eq_zsmul,Int.cast_smul_eq_zsmul]
    exact Q.L.sub_mem lz (Q.L.add_mem (Q.L.smul_mem _ lx) (Q.L.smul_mem _ ly))
  have neg : 0 ≤ Q.B x x := by
    by_cases h : x = 0
    · simp [h]
    exact (Q.positive _ h).le
  have small : 4 * Q.B w w ≤ 3 * Q.B x x := by
    have h : 4 * (c*c + d*d) ≤ 3 := by
      have ac : |c| ≤ 1/2 := abs_sub_round a
      have ad : |d| ≤ 1/2 := abs_sub_round b
      obtain ⟨cl,cu⟩ := abs_le.mp ac
      obtain ⟨dl,du⟩ := abs_le.mp ad
      nlinarith [mul_nonneg (sub_nonneg.mpr cu) (sub_nonneg.mpr cl),
        mul_nonneg (sub_nonneg.mpr du) (sub_nonneg.mpr dl)]
    dsimp only [w]
    rw [Q.sum_rule]
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,sy,ang]
    linarith only [mul_le_mul_of_nonneg_right h neg]
  have zero := sh w hw lw small
  rw [eq] at zero
  exact ⟨_,_,(sub_eq_zero.mp zero).symm⟩

theorem square_geometry {g : G} {x : V} (sq : g.val (g.val x) = -x) :
    Q.B x (g.val x) = 0 ∧
    ∀ w, Q.B (x - g.val x) (w - g.val w) = 2 * Q.B x w := by
  have eq (w : V) : Q.B (g.val x) w = - Q.B x (g.val w) := by
    rw [← Q.inv g (g.val x) w,sq,map_neg]
    rfl
  constructor
  · have h := eq x
    rw [Q.symm (g.val x)] at h
    linarith
  intro w
  simp only [map_sub,LinearMap.sub_apply,Q.inv g]
  linarith [eq w]

variable [FiniteDimensional ℚ V]

theorem square_span {g : G} {x : V} (hx : x ∈ moved g.val) (nx : x ≠ 0)
    (ang : Q.B x (g.val x) = 0)
    (dim : finrank ℚ (moved g.val) ≤ 2) :
    moved g.val = Submodule.span ℚ ({x,g.val x} : Set V) := by
  have off : g.val x ∉ ℚ ∙ x := by
    intro bad
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp bad
    have pos := Q.positive x nx
    rw [← ha,map_smul,smul_eq_mul] at ang
    have half : a = 0 := (mul_eq_zero.mp ang).resolve_right pos.ne'
    have sy := Q.inv g x x
    rw [← ha,half] at sy
    simp at sy
    exact pos.ne sy
  have le : Submodule.span ℚ ({x,g.val x} : Set V) ≤ moved g.val := by
    apply Submodule.span_le.mpr
    rintro y (rfl|h)
    · exact hx
    rw [Set.mem_singleton_iff] at h
    exact h.symm ▸ moved_stable hx
  have lt : ℚ ∙ x < Submodule.span ℚ ({x,g.val x} : Set V) := by
    constructor
    · apply Submodule.span_mono
      exact Set.singleton_subset_iff.mpr (Set.mem_insert _ _)
    intro l
    exact off (l (Submodule.subset_span (by simp)))
  have d := Submodule.finrank_lt_finrank_of_lt lt
  rw [finrank_span_singleton nx] at d
  exact (Submodule.eq_of_le_of_finrank_le le (by omega)).symm

theorem quarter_integral {g : G} (sq : ∀ y ∈ moved g.val, g.val (g.val y) = -y)
    (dim : finrank ℚ (moved g.val) ≤ 2)
    (ne : ∃ v ∈ moved g.val, v ∈ Q.L ∧ v ≠ 0) :
    ∃ x ∈ Q.L, x ≠ 0 ∧ ∀ w ∈ Q.L, ∃ m : ℤ, 2 * Q.B x w = m * Q.B x x := by
  obtain ⟨x,hx,lx,nx,sh⟩ := Q.plane_minimum _ ne
  obtain ⟨ang,pair⟩ := Q.square_geometry (sq _ hx)
  have span := Q.square_span hx nx ang dim
  refine ⟨x,lx,nx,?_⟩
  intro w hw
  have l := Q.L.sub_mem hw (Q.stable g _ hw)
  obtain ⟨a,b,e⟩ := Q.square_pair lx (Q.stable g _ lx) sh span (Q.inv g x x) ang
    (moved_mem _ w) l
  refine ⟨a-b,?_⟩
  have h := pair w
  rw [← e] at h
  simp only [map_sub,LinearMap.sub_apply,map_add,map_smul,smul_eq_mul,
    Q.inv g,Q.symm (g.val x) x,ang] at h
  rw [Int.cast_sub]
  linarith only [h]

end Shell
variable [FiniteDimensional ℚ V]

theorem no_quarter (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G]
    (det : ∀ g ∈ G, LinearEquiv.det g = 1)
    (mx : ∀ K : Subgroup (V ≃ₗ[ℚ] V), Finite K → G ≤ K → G = K)
    (ir : ∀ P : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ P, g x ∈ P) → P = ⊥ ∨ P = ⊤)
    (g : G) (sq : ∀ y ∈ moved g.val, g.val (g.val y) = -y) (ng : g ≠ 1) : 2 < finrank ℚ (moved g.val) := by
  have : Nontrivial V := by
    by_contra! h
    exact ng (Subtype.ext (LinearEquiv.ext fun x => Subsingleton.elim _ _))
  obtain ⟨Q⟩ := exists_shell rfl (finrank_pos_iff.mpr this) G
  obtain ⟨v,hv⟩ := Q.nonempty
  have eq := full_symmetries G mx ir Q.finite ⟨v,hv,Q.ne hv⟩ (fun h _ => Q.act h)
  have top : Submodule.span ℚ Q.S = ⊤ := by
    rcases ir _ (span_stable G eq.le) with b|t
    · have h : v ∈ Submodule.span ℚ Q.S := Submodule.subset_span hv
      rw [b,Submodule.mem_bot] at h
      exact (Q.ne hv h).elim
    exact t
  have mov : ∃ y ∈ Q.S, y ≠ g.val y := by
    by_contra! bad
    apply ng
    apply Subtype.ext
    apply LinearEquiv.toLinearMap_injective
    exact LinearMap.ext_on top (fun x h => (bad x h).symm)
  obtain ⟨y,hy,ny⟩ := mov
  by_contra! dim
  obtain ⟨x,lx,nx,hx⟩ := Q.quarter_integral sq dim
    ⟨_,moved_mem _ y,Q.L.sub_mem hy.1 (Q.stable g y hy.1),sub_ne_zero.mpr ny⟩
  exact Q.no_root det eq lx nx hx

end Shortest
end

/- QuarterDivisor -/
section
namespace Quarter
open Module Shortest FreeJordan OMA.R_oeis_a085495_R1_H2_R2
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)}

def Avoid (G : Subgroup (V ≃ₗ[ℚ] V)) : Prop :=
  ∀ g ∈ G, (∀ y ∈ moved g, g (g y) = -y) → finrank ℚ (moved g) ≤ 2 → g = 1

omit [FiniteDimensional ℚ V] in
theorem supported {P Q : Submodule ℚ V} (compl : IsCompl P Q)
    {a : P ≃ₗ[ℚ] P} {h : V ≃ₗ[ℚ] V}
    (act : ∀ u : P, (a u).val = h u.val)
    (fix : ∀ w : Q, h w.val = w.val) :
    h = (P.prodEquivOfIsCompl Q compl).symm.trans
      ((a.prodCongr (1 : Q ≃ₗ[ℚ] Q)).trans (P.prodEquivOfIsCompl Q compl)) ∧
    moved h = (moved a).map P.subtype := by
  let e := P.prodEquivOfIsCompl Q compl
  constructor
  · ext x
    obtain ⟨⟨u,w⟩,rfl⟩ := e.surjective x
    change h (e (u,w)) = e ((a.prodCongr (1 : Q ≃ₗ[ℚ] Q)) (e.symm (e (u,w))))
    rw [LinearEquiv.symm_apply_apply]
    change h (u.val + w.val) = (a u).val + w.val
    rw [map_add,act,fix]
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    obtain ⟨⟨u,w⟩,rfl⟩ := e.surjective x
    refine ⟨u-a u,moved_mem _ _,?_⟩
    change u.val - (a u).val = u.val + w.val - h (u.val + w.val)
    rw [map_add,act,fix]
    abel
  rintro _ ⟨_,⟨u,rfl⟩,rfl⟩
  change u.val - (a u).val ∈ moved h
  rw [act]
  exact moved_mem _ _

theorem avoid_on {P Q : Submodule ℚ V} (compl : IsCompl P Q)
    (avoid : Avoid G) (det : ∀ g ∈ G, LinearEquiv.det g = 1)
    {a : P ≃ₗ[ℚ] P} {h : V ≃ₗ[ℚ] V} (mem : h ∈ G)
    (act : ∀ u : P, (a u).val = h u.val)
    (fix : ∀ w : Q, h w.val = w.val) :
    LinearEquiv.det a = 1 ∧
    ((∀ y ∈ moved a, a (a y) = -y) → finrank ℚ (moved a) ≤ 2 → a = 1) := by
  obtain ⟨eq,range⟩ := supported compl act fix
  constructor
  · rw [← block_det (P.prodEquivOfIsCompl Q compl) a,← eq]
    exact det _ mem
  intro sq small
  have he : h = 1 := by
    refine avoid h mem ?_ ?_
    · rw [range]
      rintro _ ⟨u,hu,rfl⟩
      change h (h u.val) = -u.val
      rw [← act,← act,sq _ hu]
      rfl
    rw [range]
    exact (Submodule.finrank_map_le _ _).trans small
  ext u
  rw [act,he]
  rfl

end Quarter
namespace Quarter
open Module Shortest FreeJordan OMA.R_oeis_a085495_R1_H2_R2

def Bound (n : ℕ) : Prop :=
  ∀ V : Type, ∀ [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V],
    finrank ℚ V = n → 2 ≤ n →
    ∀ G : Subgroup (V ≃ₗ[ℚ] V), Finite G → IsPGroup 2 G →
    (∀ g ∈ G, LinearEquiv.det g = 1) → Avoid G → 4 * Nat.card G ∣ 2^n * n.factorial

variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} [Finite G]

theorem split_part {P Q : Submodule ℚ V} (compl : IsCompl P Q)
    (p : 2 ≤ finrank ℚ P) (q : 1 ≤ finrank ℚ Q)
    (ind : Bound (finrank ℚ P)) (pg : IsPGroup 2 G)
    (det : ∀ g ∈ G, LinearEquiv.det g = 1) (avoid : Avoid G)
    (hP : ∀ g ∈ G, ∀ x ∈ P, g x ∈ P)
    (hQ : ∀ g ∈ G, ∀ x ∈ Q, g x ∈ Q) :
    4 * Nat.card G ∣ (2^finrank ℚ P * (finrank ℚ P).factorial) *
      (2^finrank ℚ Q * (finrank ℚ Q).factorial) := by
  obtain ⟨f,hf⟩ := restrict_group G P hP
  obtain ⟨g,hg⟩ := restrict_group G Q hQ
  have fix (t : g.ker) (x : Q) : t.val.val x.val = x.val := by
    rw [← hg,MonoidHom.mem_ker.mp t.property]
    rfl
  let a := f.comp g.ker.subtype
  have inj : Function.Injective a := by
    intro t u eq
    apply Subtype.ext
    apply Subtype.ext
    have e : f t.val = f u.val := eq
    ext x
    obtain ⟨⟨v,w⟩,rfl⟩ := (P.prodEquivOfIsCompl Q compl).surjective x
    change t.val.val (v.val+w.val) = u.val.val (v.val+w.val)
    rw [map_add,map_add,fix,fix,← hf,← hf,e]
  have fa : Finite a.range := (Set.finite_range a).to_subtype
  have fb : Finite g.range := (Set.finite_range g).to_subtype
  have pa := (pg.of_injective _ g.ker.subtype_injective).of_surjective
    a.rangeRestrict a.rangeRestrict_surjective
  have pb := pg.of_surjective g.rangeRestrict g.rangeRestrict_surjective
  have det' : ∀ h ∈ a.range, LinearEquiv.det h = 1 := by
    rintro _ ⟨t,rfl⟩
    exact (avoid_on compl avoid det t.val.property (hf _) (fix t)).1
  have no : Avoid a.range := by
    rintro _ ⟨t,rfl⟩
    exact (avoid_on compl avoid det t.val.property (hf _) (fix t)).2
  have u := ind P rfl p a.range fa pa det' no
  have v := (two_card_iff pb).mp (two_induction _ Q rfl q g.range fb pb)
  have eq : Nat.card a.range = Nat.card g.ker := Nat.card_range_of_injective inj
  rw [eq] at u
  rw [← g.ker.card_mul_index,Subgroup.index_ker,← mul_assoc]
  exact Nat.mul_dvd_mul u v

end Quarter
namespace Quarter
open Module Shortest FreeJordan Subgroup

theorem rank_two : Bound 2 := by
  classical
  intro V _ _ _ dim _ G fG pg det avoid
  have flip (g : G) (ne : g ≠ 1) (sq : g^2 = 1) (x : V) : g.val x = -x := by
    suffices g.val x + x = 0 by exact eq_neg_of_add_eq_zero_left this
    by_contra nz
    obtain ⟨W,d,A,f,hD,c⟩ := fixed_point G det _ nz
    rw [one_dim A hD (by omega)] at c
    have mem : g ∈ MulAction.stabilizer G (g.val x + x) := by
      change g.val (g.val x + x) = g.val x + x
      have e : g.val (g.val x) = x := congrArg (fun u : G => u.val x) sq
      rw [map_add,e,add_comm]
    rw [Subgroup.eq_bot_of_card_eq _ c] at mem
    exact ne mem
  have invol (g : G) : g^2 = 1 := by
    obtain ⟨n,h⟩ := pg g
    induction n generalizing g with
    | zero => simp at h; simp [h]
    | succ n ih =>
      by_contra ne
      rw [pow_succ',pow_mul] at h
      have e := ih (g^2) h
      have eq := avoid g.val g.property (fun y _ => flip (g^2) ne e y)
        ((moved g.val).finrank_le.trans_eq dim)
      exact ne (by rw [show g = 1 from Subtype.ext eq,one_pow])
  let i : G → Bool := fun g => decide (g = 1)
  have inj : Function.Injective i := by
    intro g h he
    have iff : g = 1 ↔ h = 1 := by simpa [i] using he
    by_cases ng : g = 1
    · exact ng.trans (iff.mp ng).symm
    apply Subtype.ext
    ext x
    rw [flip g ng (invol g),flip h (mt iff.mpr ng) (invol h)]
  have sz := Nat.card_le_card_of_injective i inj
  rw [show Nat.card Bool = 2 by simp] at sz
  have pos : 0 < Nat.card G := Nat.card_pos
  rcases (show Nat.card G = 1 ∨ Nat.card G = 2 by omega) with e|e <;> rw [e] <;> decide

end Quarter
namespace Quarter
open Subgroup

theorem inside_half {X : Type} [Group X] [Finite X] (pg : IsPGroup 2 X)
    (H : Subgroup X) (nt : H ≠ ⊤) :
    ∃ K : Subgroup X, H ≤ K ∧ K.index = 2 := by
  classical
  let S := {K : Subgroup X | H ≤ K ∧ K ≠ ⊤}
  obtain ⟨K,⟨le,ne⟩,maximal⟩ := S.toFinite.exists_maximal
    (show S.Nonempty from ⟨H,le_rfl,nt⟩)
  have mx : IsCoatom K := by
    refine ⟨ne,?_⟩
    intro L hl
    by_contra n
    exact hl.not_ge (maximal ⟨le.trans hl.le,n⟩ hl.le)
  have : Group.IsNilpotent X := pg.isNilpotent
  have : K.Normal := NormalizerCondition.normal_of_coatom K
    Group.normalizerCondition_of_isNilpotent mx
  refine ⟨K,le,?_⟩
  rw [index_eq_card]
  have card : Nat.card (X ⧸ K) ≠ 1 := by
    rw [← index_eq_card]
    exact mt index_eq_one.mp ne
  obtain ⟨m,hm⟩ := (pg.to_quotient K).exists_card_eq
  have dv : 2 ∣ Nat.card (X ⧸ K) := by
    rw [hm] at card ⊢
    cases m with
    | zero => exact (card rfl).elim
    | succ m => rw [pow_succ];exact dvd_mul_left _ _
  obtain ⟨g,ord⟩ := exists_prime_orderOf_dvd_card' 2 dv
  have ng : g ≠ 1 := by
    intro e
    rw [e,orderOf_one] at ord
    omega
  let f := QuotientGroup.mk' K
  have hf := QuotientGroup.mk'_surjective K
  have bot : comap f ⊥ = K := QuotientGroup.ker_mk' K
  have lt : K < comap f (zpowers g) := by
    refine lt_of_le_of_ne (bot.ge.trans (comap_mono bot_le)) ?_
    intro e
    have a := mem_zpowers g
    rw [← comap_injective hf (bot.trans e)] at a
    exact ng a
  have top : zpowers g = ⊤ := (comap_injective hf) ((mx.2 _ lt).trans (comap_top _).symm)
  have e := Nat.card_zpowers g
  rwa [top,card_top,ord] at e

end Quarter
namespace Quarter
open Module LowRank Subgroup
variable {V : Type} [AddCommGroup V] [Module ℚ V] {G : Subgroup (V ≃ₗ[ℚ] V)}

theorem reducible_half [Finite G] (pg : IsPGroup 2 G)
    (ir : ∀ P : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ P, g x ∈ P) → P = ⊥ ∨ P = ⊤)
    (im : HasBlocks G) :
    ∃ K : Subgroup G, K.index = 2 ∧ ∃ U : Submodule ℚ V, U ≠ ⊥ ∧ U ≠ ⊤ ∧
      ∀ g ∈ K, ∀ x ∈ U, g.val x ∈ U := by
  classical
  obtain ⟨t,u,ht,hu,e,move⟩ := im
  let j : Fin t := ⟨0,by omega⟩
  let k : Fin t := ⟨1,by omega⟩
  have jk : j ≠ k := by simp [j,k]
  let z : Fin u → ℚ := fun _ => 1
  have nz : z ≠ 0 := fun eq => one_ne_zero (congrFun eq ⟨0,hu⟩)
  let v (i : Fin t) := e.symm (fun a => if a = i then z else 0)
  have ev (i a : Fin t) : e (v i) a = if a = i then z else 0 := by simp [v]
  have nv (i : Fin t) : e (v i) i ≠ 0 := by simpa [ev] using nz
  let H : Subgroup G :=
    { carrier := {g | ∀ x, e (g.val x) j = 0 ↔ e x j = 0}
      one_mem' := fun _ => Iff.rfl
      mul_mem' := fun {a b} ha hb x => (ha (b.val x)).trans (hb x)
      inv_mem' := by
        intro a ha x
        have h := ha (a.val.symm x)
        rw [LinearEquiv.apply_symm_apply] at h
        exact h.symm }
  have proper : H ≠ ⊤ := by
    intro eq
    let L := LinearMap.ker ((LinearMap.proj j).comp e.toLinearMap)
    have inv : ∀ g ∈ G, ∀ x ∈ L, g x ∈ L := by
      intro g hg x hx
      have hm : (⟨g,hg⟩ : G) ∈ H := eq.symm ▸ mem_top _
      exact (hm x).mpr hx
    rcases ir L inv with b|s
    · have m : v k ∈ L := by
        change e (v k) j = 0
        simp [ev,jk]
      rw [b,Submodule.mem_bot] at m
      apply nv k
      rw [m,map_zero];rfl
    exact nv j (show v j ∈ L from s.symm ▸ Submodule.mem_top)
  obtain ⟨K,le,idx⟩ := inside_half pg H proper
  let U : Submodule ℚ V :=
    { carrier := {x | ∀ g : G, g ∉ K → e (g.val x) j = 0}
      add_mem' := by intro x y hx hy g ng; simp [hx g ng,hy g ng]
      zero_mem' := by intro g _;simp
      smul_mem' := by intro r x hx g ng;simp [hx g ng] }
  have incl : v j ∈ U := by
    intro g ng
    obtain ⟨σ,hσ⟩ := move _ g.property
    obtain ⟨a,ha⟩ := hσ j
    have off : σ j ≠ j := by
      intro eq
      apply ng
      apply le
      intro x
      rw [ha,eq,map_eq_zero_iff _ a.injective]
    rw [ha,ev,if_neg off,map_zero]
  refine ⟨K,idx,U,?_,?_,?_⟩
  · intro b
    rw [b,Submodule.mem_bot] at incl
    apply nv j
    rw [incl,map_zero];rfl
  · intro t
    obtain ⟨a,na,_⟩ := index_eq_two_iff_exists_notMem_and'.mp idx
    have h : a.val.symm (v j) ∈ U := t.symm ▸ Submodule.mem_top
    have m := h a na
    rw [LinearEquiv.apply_symm_apply] at m
    exact nv j m
  intro g hg x hx a na
  exact hx (a*g) (fun h => na ((mul_mem_iff_of_index_two idx).mp h |>.mpr hg))

end Quarter
namespace Quarter
open Module Subgroup
variable {V : Type} [AddCommGroup V] [Module ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)}

theorem split_half (K : Subgroup G) (idx : K.index = 2)
    (ir : ∀ P : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ P, g x ∈ P) → P = ⊥ ∨ P = ⊤)
    (U : Submodule ℚ V) (nb : U ≠ ⊥) (nt : U ≠ ⊤)
    (st : ∀ g ∈ K, ∀ x ∈ U, g.val x ∈ U) :
    ∃ W : Submodule ℚ V, IsCompl U W ∧ finrank ℚ W = finrank ℚ U ∧
      ∀ g ∈ K, ∀ x ∈ W, g.val x ∈ W := by
  obtain ⟨a,na,_⟩ := index_eq_two_iff_exists_notMem_and'.mp idx
  let W := U.map a.val.toLinearMap
  have out (g : G) (ng : g ∉ K) (x : V) (hx : x ∈ U) : g.val x ∈ W := by
    have h : a⁻¹*g ∈ K := (mul_mem_iff_of_index_two idx).mpr
      (iff_of_false (fun e => na (K.inv_mem_iff.mp e)) ng)
    refine ⟨_,st _ h _ hx,?_⟩
    exact LinearEquiv.apply_symm_apply a.val (g.val x)
  have inside (g : G) (hg : g ∈ K) (x : V) (hx : x ∈ W) : g.val x ∈ W := by
    obtain ⟨y,hy,rfl⟩ := hx
    exact out (g*a) (fun h => na ((mul_mem_iff_of_index_two idx).mp h |>.mp hg)) y hy
  have other (g : G) (ng : g ∉ K) (x : V) (hx : x ∈ W) : g.val x ∈ U := by
    obtain ⟨y,hy,rfl⟩ := hx
    exact st (g*a) ((mul_mem_iff_of_index_two idx).mpr (iff_of_false ng na)) y hy
  refine ⟨W,?_,a.val.finrank_map_eq U,inside⟩
  have inf : U ⊓ W = ⊥ := by
    apply Or.resolve_right (ir _ ?_)
    · intro eq
      exact nt (top_unique (eq.ge.trans inf_le_left))
    intro g hg x hx
    by_cases h : (⟨g,hg⟩ : G) ∈ K
    · exact ⟨st _ h x hx.1,inside _ h x hx.2⟩
    exact ⟨other _ h x hx.2,out _ h x hx.1⟩
  have sup : U ⊔ W = ⊤ := by
    apply Or.resolve_left (ir _ ?_)
    · intro eq
      exact nb (bot_unique (le_sup_left.trans eq.le))
    intro g hg x hx
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add]
    by_cases h : (⟨g,hg⟩ : G) ∈ K
    · exact Submodule.mem_sup.mpr ⟨_,st _ h _ hy,_,inside _ h _ hz,rfl⟩
    exact Submodule.mem_sup.mpr ⟨_,other _ h _ hz,_,out _ h _ hy,add_comm _ _⟩
  exact ⟨disjoint_iff.mpr inf,codisjoint_iff.mpr sup⟩

end Quarter
namespace Quarter
open Module FreeJordan LowRank OMA.R_oeis_a085495_R1_H2_R2

theorem primitive_three {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (hn : finrank ℚ V = 3)
    (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G] (pg : IsPGroup 2 G)
    (ir : ∀ U : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ U, g x ∈ U) → U = ⊥ ∨ U = ⊤)
    (pr : ¬ LowRank.HasBlocks G) :
    Nat.card G ≤ 6 := by
  have pos : 1 ≤ (3:ℕ) := by decide
  obtain ⟨A,na,ab,c⟩ := full_centralizer pg
  obtain ⟨cyc,div⟩ := CyclotomicGap.normal_abelian (by omega) G ir pr A na ab
  let f := MulAut.conjNormal (H := A)
  have le : f.ker ≤ A := by
    intro x hx
    apply c
    apply Subgroup.mem_centralizer_iff.mpr
    intro a ha
    have e : f x = 1 := MonoidHom.mem_ker.mp hx
    have h : x*a*x⁻¹ = a := congrArg (fun t : MulAut A => (t ⟨a,ha⟩).val) e
    exact (mul_inv_eq_iff_eq_mul.mp h).symm
  have idx := (Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
    (Subgroup.index_dvd_of_le le)).trans (Short.aut_index A)
  rw [hn] at div
  have h := Nat.le_of_dvd pos div
  rw [← A.card_mul_index]
  have hi := idx.trans h
  suffices s : Nat.card A ≤ 2 from (Nat.mul_le_mul s hi)
  obtain ⟨k,hk⟩ := (pg.to_subgroup A).exists_card_eq
  rw [hk] at div h ⊢
  cases k with
  | zero => rw [pow_zero]; omega
  | succ k =>
    rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 2),
      show 2-1=1 by decide,mul_one] at div
    by_cases t : k = 0
    · rw [t];decide
    have even : 2 ∣ 2^k := by simpa using Nat.pow_dvd_pow 2 (show 1 ≤ k by omega)
    exact ((by decide : ¬ 2 ∣ 3) (even.trans div)).elim

theorem primitive_part {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    {n : ℕ} (hn : finrank ℚ V = n) (lo : 3 ≤ n)
    (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G] (pg : IsPGroup 2 G)
    (ir : ∀ U : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ U, g x ∈ U) → U = ⊥ ∨ U = ⊤)
    (pr : ¬ LowRank.HasBlocks G) :
    4 * Nat.card G ∣ 2^n * n.factorial := by
  obtain ⟨k,hk⟩ := pg.exists_card_eq
  by_cases e : n = 3
  · subst e
    have b := primitive_three hn G pg ir pr
    rw [hk] at b ⊢
    have lt : k < 3 := by
      by_contra! h
      exact (by decide : ¬ 2^3 ≤ 6) ((Nat.pow_le_pow_right (by decide) h).trans b)
    interval_cases k <;> decide
  have large : 4 ≤ n := by omega
  have b := two_primitive_square hn (by omega) G pg ir pr
  have square : n*n ≤ 2^n := by
    clear hn b lo e
    induction n,large using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      rw [pow_succ]; nlinarith
  have h : 2^(k+2) ≤ 2^(n+3) := by
    rw [pow_add,pow_add,← hk]
    nlinarith
  have d : 2^(k+2) ∣ 2^(n+3) :=
    Nat.pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h)
  rw [hk,show 4 * 2^k = 2^(k+2) by rw [pow_add,mul_comm];rfl]
  apply d.trans
  rw [pow_add]
  exact Nat.mul_dvd_mul_left _ ((by decide : 2^3 ∣ Nat.factorial 4).trans
    (Nat.factorial_dvd_factorial large))

end Quarter
namespace Quarter
open Module Shortest FreeJordan OMA.R_oeis_a085495_R1_H2_R2

theorem half_arith {t g : ℕ} (pos : 1 ≤ t)
    (div : 4*g ∣ (2^t * t.factorial)*(2^t * t.factorial)) :
    4*(2*g) ∣ 2^(t+t)*(t+t).factorial := by
  rw [mul_left_comm]
  apply (Nat.mul_dvd_mul_left 2 div).trans
  have b : 2 * (t.factorial * t.factorial) ∣ (t+t).factorial := by
    have h := block_factorial_dvd 2 t pos
    simpa [two_mul,pow_two] using h
  rw [pow_add]
  convert Nat.mul_dvd_mul_left (2^t * 2^t) b using 1
  all_goals ac_rfl

theorem sum_arith {r s g : ℕ}
    (div : 4*g ∣ (2^r * r.factorial)*(2^s * s.factorial)) :
    4*g ∣ 2^(r+s)*(r+s).factorial := by
  apply div.trans
  rw [pow_add,mul_mul_mul_comm]
  exact Nat.mul_dvd_mul_left _ (Nat.factorial_mul_factorial_dvd_factorial_add r s)

variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} [Finite G]

theorem half_step {n : ℕ} (hi : 3 ≤ n) (dim : finrank ℚ V = n)
    (ih : ∀ m, m < n → Bound m) (pg : IsPGroup 2 G)
    (det : ∀ g ∈ G, LinearEquiv.det g = 1) (avoid : Avoid G)
    (ir : ∀ P : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ P, g x ∈ P) → P = ⊥ ∨ P = ⊤)
    (im : LowRank.HasBlocks G) : 4 * Nat.card G ∣ 2^n * n.factorial := by
  obtain ⟨K,idx,U,nb,nt,st⟩ := reducible_half pg ir im
  obtain ⟨W,comp,same,sw⟩ := split_half K idx ir U nb nt st
  have eq := (Submodule.finrank_add_eq_of_isCompl comp).trans dim
  let H := K.map G.subtype
  have f : Finite H := Finite.of_equiv K (K.equivMapOfInjective _ G.subtype_injective).toEquiv
  have sub : H ≤ G := Subgroup.map_subtype_le K
  have ph := (pg.to_subgroup K).map G.subtype
  have div := split_part comp (by omega) (by omega)
    (ih _ (by omega)) ph (fun h hh => det _ (sub hh))
    (fun h hh => avoid _ (sub hh)) (by rintro _ ⟨g,hg,rfl⟩;exact st g hg)
    (by rintro _ ⟨g,hg,rfl⟩;exact sw g hg)
  rw [Subgroup.card_map_of_injective G.subtype_injective,same] at div
  rw [same] at eq
  rw [← eq,← K.index_mul_card,idx]
  exact half_arith (by omega) div

theorem sum_step {n : ℕ} (hi : 3 ≤ n) (dim : finrank ℚ V = n)
    (ih : ∀ m, m < n → Bound m) (pg : IsPGroup 2 G)
    (det : ∀ g ∈ G, LinearEquiv.det g = 1) (avoid : Avoid G)
    (red : ¬ ∀ P : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ P, g x ∈ P) → P = ⊥ ∨ P = ⊤) :
    4 * Nat.card G ∣ 2^n * n.factorial := by
  push Not at red
  obtain ⟨P,hP,ne,nt⟩ := red
  obtain ⟨Q,hq,hQ⟩ := invariant_complement G P hP
  have lo := Submodule.one_le_finrank_iff.mpr ne
  have lt := Submodule.finrank_lt nt
  have eq := (Submodule.finrank_add_eq_of_isCompl hq).trans dim
  by_cases h : 2 ≤ finrank ℚ P
  · rw [← eq]
    exact sum_arith (split_part hq h (by omega) (ih _ (by omega)) pg det avoid hP hQ)
  rw [← eq,add_comm]
  exact sum_arith (split_part hq.symm (by omega) lo (ih _ (by omega)) pg det avoid hQ hP)

theorem induction (n : ℕ) : Bound n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases e : n = 2
    · rw [e];exact rank_two
    intro V _ _ _ dim pos G fg pg det avoid
    by_cases ir : ∀ P : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ P, g x ∈ P) → P = ⊥ ∨ P = ⊤
    · by_cases im : LowRank.HasBlocks G
      · exact half_step (by omega) dim ih pg det avoid ir im
      exact primitive_part dim (by omega) G pg ir im
    exact sum_step (by omega) dim ih pg det avoid ir

end Quarter
namespace Quarter
open Shortest FreeJordan Module
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] {n : ℕ}

theorem tight_two (hn : finrank ℚ V = n) (pos : 2 ≤ n)
    (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G] (det : ∀ g ∈ G, LinearEquiv.det g = 1)
    (avoid : Avoid G) :
    2 + (Nat.card G).factorization 2 ≤ n + padicValNat 2 n.factorial := by
  let P : Sylow 2 G := Classical.arbitrary _
  let S := P.toSubgroup
  let H := S.map G.subtype
  have fs : Finite H := Finite.of_equiv S (S.equivMapOfInjective G.subtype G.subtype_injective).toEquiv
  have hdet : ∀ g ∈ H, LinearEquiv.det g = 1 := by
    rintro _ ⟨a,_,rfl⟩
    exact det a.val a.property
  have no : Avoid H := fun g hg => avoid _ (Subgroup.map_subtype_le S hg)
  have b := Quarter.induction n V hn pos H fs (P.isPGroup'.map G.subtype) hdet no
  rw [show Nat.card H = Nat.card S from Subgroup.card_map_of_injective G.subtype_injective,
    show Nat.card S = 2^(Nat.card G).factorization 2 from P.card_eq_multiplicity] at b
  rw [show 4 = 2^2 by decide,← pow_add,
    padicValNat_dvd_iff_le (Nat.mul_pos (by positivity) (Nat.factorial_pos n)).ne',
    padicValNat.mul (by positivity) (Nat.factorial_pos _).ne',
    padicValNat.prime_pow] at b
  exact b

end Quarter
end

/- PrimeDiscriminant -/
section
namespace SquareClass
open Matrix
open scoped Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem skew_diag {A : Matrix ι ι ℚ} (skew : Aᵀ = -A) (i : ι) : A i i = 0 := by
  have eq : A i i = - A i i := congrArg (fun M : Matrix ι ι ℚ => M i i) skew
  linarith

theorem skew_step (A : Matrix (Fin 2) (Fin 2) ℚ)
    (B : Matrix (Fin 2) ι ℚ) (C : Matrix ι (Fin 2) ℚ) (D : Matrix ι ι ℚ)
    (s : Aᵀ = -A) (t : Cᵀ = -B) (u : Dᵀ = -D) (nz : A 0 1 ≠ 0)
    (ih : ∀ M : Matrix ι ι ℚ, Mᵀ = -M → IsSquare M.det) :
    IsSquare (fromBlocks A B C D).det := by
  have b : Bᵀ = -C := by rw [← neg_eq_iff_eq_neg.mpr t,transpose_neg,transpose_transpose]
  have e : A 1 0 = -A 0 1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ => M 0 1) s
  have val : A.det = A 0 1 * A 0 1 := by
    rw [det_fin_two,skew_diag s,e]
    ring
  have unit : IsUnit A := (isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (by rw [val];exact mul_ne_zero nz nz))
  let : Invertible A := unit.invertible
  have inv : (⅟A)ᵀ = -⅟A := by
    have h : (⅟A)ᵀ * Aᵀ = 1 := by rw [← transpose_mul,mul_invOf_self,transpose_one]
    rw [s,mul_neg,neg_eq_iff_eq_neg] at h
    calc
      _ = (⅟A)ᵀ * A * ⅟A := by rw [mul_assoc,mul_invOf_self,mul_one]
      _ = _ := by rw [h,neg_mul,one_mul]
  rw [det_fromBlocks₁₁]
  refine IsSquare.mul ⟨_,val⟩ (ih _ ?_)
  rw [transpose_sub,transpose_mul,transpose_mul,t,b,u,inv,
    Matrix.neg_mul (⅟A),Matrix.mul_neg (⅟A),neg_neg,Matrix.neg_mul C,← Matrix.mul_assoc]
  abel

end SquareClass
namespace SquareClass
open Matrix
open scoped Matrix

theorem pair_equiv {n : ℕ} {i j : Fin (2+n)} (ne : i ≠ j) :
    ∃ e : Fin 2 ⊕ Fin n ≃ Fin (2+n), e (Sum.inl 0) = i ∧ e (Sum.inl 1) = j := by
  let f := (finSumFinEquiv (m:=2) (n:=n))
  let u : Fin 2 ⊕ Fin n := Sum.inl 0
  let v : Fin 2 ⊕ Fin n := Sum.inl 1
  let g := f.trans (Equiv.swap (f u) i)
  have eq : g u = i := Equiv.swap_apply_left (f u) i
  have off : g u ≠ g v := g.injective.ne (by simp [u,v])
  refine ⟨g.trans (Equiv.swap (g v) j),?_,?_⟩
  · change Equiv.swap (g v) j (g u) = i
    rw [Equiv.swap_apply_of_ne_of_ne off (fun q => ne (eq.symm.trans q)),eq]
  exact Equiv.swap_apply_left (g v) j

theorem skew_det (n : ℕ) (M : Matrix (Fin n) (Fin n) ℚ) (h : Mᵀ = -M) :
    IsSquare M.det := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases z : M = 0
    · subst M
      cases n with
      | zero => exact ⟨1,by simp⟩
      | succ n => exact ⟨0,by simp⟩
    obtain ⟨i,j,nz⟩ : ∃ i j, M i j ≠ 0 := by
      by_contra! all
      exact z (Matrix.ext all)
    have ne : i ≠ j := by rintro rfl;exact nz (skew_diag h _)
    obtain ⟨r,rfl⟩ : ∃ r, n = 2+r := by
      refine ⟨n-2,?_⟩
      have v : i.val ≠ j.val := fun e => ne (Fin.ext e)
      omega
    obtain ⟨e,a,b⟩ := pair_equiv ne
    let T := M.submatrix e e
    have hs : Tᵀ = -T := by unfold T;rw [transpose_submatrix,h];rfl
    have ht (i j) : T j i = -T i j := congrArg
      (fun A : Matrix (Fin 2 ⊕ Fin r) (Fin 2 ⊕ Fin r) ℚ => A i j) hs
    rw [← det_submatrix_equiv_self e]
    change IsSquare T.det
    rw [← fromBlocks_toBlocks T]
    apply skew_step _ _ _ _ (Matrix.ext fun x y => ht (.inl x) (.inl y))
      (Matrix.ext fun x y => ht (.inl x) (.inr y)) (Matrix.ext fun x y => ht (.inr x) (.inr y))
      _ (ih r (by omega))
    rwa [a,b]

end SquareClass
namespace SquareClass
open Module Polynomial IsCyclotomicExtension
variable {V : Type} [AddCommGroup V] [Module ℚ V]

theorem rot_pow (g : V ≃ₗ[ℚ] V) (n : ℕ) :
    g.toLinearMap^n = (g^n).toLinearMap := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ,pow_succ,ih];rfl

theorem rotation {p : ℕ} [pr : Fact p.Prime] {g : V ≃ₗ[ℚ] V}
    (pow : g^p = 1) (free : ∀ v, g v = v → v = 0)
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    {z : K} (hz : IsPrimitiveRoot z p) :
    ∃ ρ : K →ₐ[ℚ] Module.End ℚ V, ρ (z - z⁻¹) = g.toLinearMap - g.symm.toLinearMap := by
  have sum : ∑ i ∈ Finset.range p, g.toLinearMap^i = 0 := by
    apply LinearMap.ext
    intro x
    apply free
    have h := mul_geom_sum g.toLinearMap p
    rw [rot_pow,pow,show (1 : V ≃ₗ[ℚ] V).toLinearMap = 1 from rfl,sub_self,sub_mul,one_mul] at h
    exact congrArg (fun t : Module.End ℚ V => t x) (sub_eq_zero.mp h)
  let b := hz.powerBasis ℚ
  have gen : b.gen = z := hz.powerBasis_gen ℚ
  have h : aeval g.toLinearMap (minpoly ℚ b.gen) = 0 := by
    rw [gen,← hz.minpoly_eq_cyclotomic_of_irreducible
      (cyclotomic.irreducible_rat pr.out.pos),cyclotomic_prime,map_sum]
    simp only [map_pow,aeval_X]
    exact sum
  let ρ := b.lift _ h
  have rz : ρ z = g.toLinearMap := gen ▸ b.lift_gen _ h
  have rinv : ρ (z⁻¹) = g.symm.toLinearMap := by
    have mul : g.toLinearMap * ρ (z⁻¹) = 1 := by
      rw [← rz,← map_mul,mul_inv_cancel₀ (hz.ne_zero pr.out.ne_zero),map_one]
    ext x
    apply g.injective
    change g (ρ (z⁻¹) x) = g (g.symm x)
    rw [LinearEquiv.apply_symm_apply]
    exact congrArg (fun t : Module.End ℚ V => t x) mul
  exact ⟨ρ,by rw [map_sub,rz,rinv]⟩

end SquareClass
namespace SquareClass
open Module Polynomial IsCyclotomicExtension
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

theorem root_norm {p : ℕ} [pr : Fact p.Prime] (odd : p ≠ 2)
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    {z : K} (hz : IsPrimitiveRoot z p) :
    Algebra.norm ℚ (z - z⁻¹) = (p : ℚ) := by
  have cop : Nat.Coprime 2 p :=
    (Nat.coprime_primes Nat.prime_two pr.out).mpr (Ne.symm odd)
  have irr := cyclotomic.irreducible_rat pr.out.pos
  have eq : (z - z⁻¹) * z = z^2-1 := by
    rw [sub_mul,inv_mul_cancel₀ (hz.ne_zero pr.out.ne_zero),sq]
  have e := congrArg (Algebra.norm ℚ) eq
  rw [map_mul,hz.norm_eq_one odd irr,mul_one] at e
  exact e.trans ((hz.pow_of_coprime 2 cop).norm_sub_one_of_prime_ne_two' irr odd)

theorem scalar_det {K : Type} [Field K] [NumberField K] {a : K}
    (ρ : K →ₐ[ℚ] Module.End ℚ V) :
    ∃ m : ℕ, finrank ℚ V = finrank ℚ K * m ∧
      LinearMap.det (ρ a) = (Algebra.norm ℚ a)^m := by
  let : Module K V := Module.compHom V ρ.toRingHom
  have : IsScalarTower ℚ K V := by
    apply IsScalarTower.of_algebraMap_smul
    intro q x
    change ρ (algebraMap ℚ K q) x = q • x
    rw [ρ.commutes]
    rfl
  have : FiniteDimensional K V := Module.Finite.of_restrictScalars_finite ℚ K V
  refine ⟨finrank K V,(finrank_mul_finrank ℚ K V).symm,?_⟩
  have eq : ρ a = (a • (LinearMap.id : Module.End K V)).restrictScalars ℚ := by
    ext
    rfl
  rw [eq,LinearMap.det_restrictScalars,LinearMap.det_smul,LinearMap.det_id,mul_one,map_pow]

theorem prime_det {g : V ≃ₗ[ℚ] V} {p : ℕ} [pr : Fact p.Prime]
    (odd : p ≠ 2) (pow : g^p = 1) (free : ∀ v, g v = v → v = 0) :
    ∃ m : ℕ, finrank ℚ V = (p-1)*m ∧
      LinearMap.det (g.toLinearMap - g.symm.toLinearMap) = (p : ℚ)^m := by
  let j : ℕ+ := ⟨p,pr.out.pos⟩
  let K := CyclotomicField j ℚ
  have : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension j ℚ
  have : NumberField K := IsCyclotomicExtension.numberField {p} ℚ K
  have hz := zeta_spec p ℚ K
  obtain ⟨ρ,eq⟩ := rotation pow free hz
  obtain ⟨m,dim,d⟩ := scalar_det (a:=zeta p ℚ K - (zeta p ℚ K)⁻¹) ρ
  rw [IsCyclotomicExtension.Rat.finrank p K,Nat.totient_prime pr.out] at dim
  rw [eq,root_norm odd hz] at d
  exact ⟨m,dim,d⟩

end SquareClass
namespace SquareClass
open Module Shortest LinearMap
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} {n : ℕ}

noncomputable def disc (Q : Shell G n) : ℚ :=
  (LinearMap.BilinForm.toMatrix (Module.finBasis ℚ V) Q.B).det

theorem disc_ne (Q : Shell G n) : disc Q ≠ 0 := by
  apply (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero _).mp
  exact ⟨fun x hx => Classical.byContradiction fun ne => (Q.positive x ne).ne' (hx x),
    fun x hx => Classical.byContradiction fun ne => (Q.positive x ne).ne' (hx x)⟩

theorem square_value (Q : Shell G n) (g : G) :
    IsSquare (LinearMap.det (g.val.toLinearMap - g.val.symm.toLinearMap) * disc Q) := by
  let b := Module.finBasis ℚ V
  let a := g.val.toLinearMap - g.val.symm.toLinearMap
  let M := LinearMap.BilinForm.toMatrix b (LinearMap.BilinForm.comp Q.B a LinearMap.id)
  have rel (x y : V) : Q.B (g.val.symm x) y = Q.B x (g.val y) := by
    rw [← Q.inv g (g.val.symm x) y,LinearEquiv.apply_symm_apply]
  have h : M.transpose = -M := by
    ext i j
    simp only [M,Matrix.transpose_apply,Matrix.neg_apply,LinearMap.BilinForm.toMatrix_apply,
      LinearMap.BilinForm.comp_apply,a,LinearMap.id_apply,LinearMap.sub_apply,LinearEquiv.coe_coe,
      map_sub,rel]
    rw [Q.symm (g.val (b j)),Q.symm (b j) (g.val (b i))]
    ring
  have z := skew_det _ M h
  unfold M at z
  rw [LinearMap.BilinForm.toMatrix_comp b b,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,
    LinearMap.det_toMatrix,LinearMap.det_toMatrix,LinearMap.det_id,mul_one] at z
  exact z

theorem compatible [Finite G] (dim : finrank ℚ V = n) (pos : 0 < n)
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (op : p ≠ 2) (oq : q ≠ 2)
    (g h : G) (pg : g^p = 1) (ph : h^q = 1)
    (fg : ∀ v, g.val v = v → v = 0) (fh : ∀ v, h.val v = v → v = 0) :
    ∃ a b : ℕ, n = (p-1)*a ∧ n = (q-1)*b ∧ IsSquare (p^a * q^b) := by
  obtain ⟨Q⟩ := exists_shell dim pos G
  obtain ⟨a,da,ea⟩ := prime_det op (show g.val^p = 1 from congrArg G.subtype pg) fg
  obtain ⟨b,db,eb⟩ := prime_det oq (show h.val^q = 1 from congrArg G.subtype ph) fh
  refine ⟨a,b,dim.symm.trans da,dim.symm.trans db,?_⟩
  have e := ((square_value Q g).mul (square_value Q h)).div (IsSquare.sq (disc Q))
  rw [ea,eb,mul_mul_mul_comm,pow_two (disc Q), mul_div_cancel_right₀ _ (mul_ne_zero (disc_ne Q) (disc_ne Q))] at e
  apply Rat.isSquare_natCast_iff.mp
  simpa only [Nat.cast_mul,Nat.cast_pow] using e

end SquareClass
end

/- SingerDivisor -/
section
namespace BinaryPlane
open Module Shortest

theorem free_iff {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {g : V ≃ₗ[K] V} : fixed g = ⊥ ↔ ∀ v, g v = v → v = 0 := by
  constructor
  · intro e v hv
    have h : v ∈ fixed g := fixed_iff.mpr hv
    rwa [e,Submodule.mem_bot] at h
  intro h
  exact eq_bot_iff.mpr (fun v hv => h v (fixed_iff.mp hv))

variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} {n : ℕ}

theorem free_of_moved (dim : finrank ℚ V = n) {g : V ≃ₗ[ℚ] V}
    (full : n ≤ finrank ℚ (moved g)) : ∀ v, g v = v → v = 0 := by
  have a : finrank ℚ (moved g) + finrank ℚ (fixed g) = n :=
    (LinearMap.finrank_range_add_finrank_ker _).trans dim
  exact free_iff.mp (Submodule.finrank_eq_zero.mp (by omega))

end BinaryPlane
end

/- TwelveComparison -/
section
namespace BinaryPlane
open FreeJordan

theorem remove_prime {p x y : ℕ} (pr : p.Prime) (ne : ¬ p ∣ x) (div : x ∣ p*y) :
    x ∣ y := (pr.coprime_iff_not_dvd.mpr ne).symm.dvd_of_dvd_mul_left div

end BinaryPlane
end

/- PrimeNormalizer -/
section
namespace LocalOrder
open Module Shortest FreeJordan OMA.R_oeis_a085495_R1_H2_R2
variable {W : Type} [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]

theorem rigid {p : ℕ} (prime : p.Prime) (dim : finrank ℚ W = p-1)
    {H : Subgroup (W ≃ₗ[ℚ] W)} [Finite H] (g : H) (pow : g^p = 1)
    (free : ∀ x, g.val x = x → x = 0) :
    ∀ U : Submodule ℚ W, (∀ x ∈ U, g.val x ∈ U) → U = ⊥ ∨ U = ⊤ := by
  intro U stable
  by_cases nt : U = ⊤
  · exact Or.inr nt
  left
  by_contra nb
  have lo := Submodule.one_le_finrank_iff.mpr nb
  have hi := U.finrank_lt nt
  let S := (Subgroup.zpowers g).map H.subtype
  have fS : Finite S := Finite.of_equiv _ ((Subgroup.zpowers g).equivMapOfInjective
    H.subtype H.subtype_injective).toEquiv
  have inv : ∀ h ∈ S, ∀ x ∈ U, h x ∈ U := by
    rintro _ ⟨h,hh,rfl⟩ x hx
    obtain ⟨k,hk⟩ : ∃ k : ℕ, g^k = h := mem_powers_iff_mem_zpowers.mpr hh
    rw [← hk,map_pow]
    clear hk
    induction k with
    | zero => exact hx
    | succ k ih =>
      rw [pow_succ']
      exact stable _ ih
  obtain ⟨f,hf⟩ := restrict_group S U inv
  have fs : Finite f.range := (Set.finite_range f).to_subtype
  let a : S := ⟨g.val,⟨g,Subgroup.mem_zpowers _,rfl⟩⟩
  have pg : a^p = 1 := Subtype.ext (congrArg H.subtype pow)
  let b := f.rangeRestrict a
  have pb : b^p = 1 := by unfold b;rw [← map_pow,pg,map_one]
  have nz : b ≠ 1 := by
    intro e
    have : Nontrivial U := finrank_pos_iff.mp lo
    obtain ⟨x,nx⟩ := exists_ne (0 : U)
    apply nx
    apply Subtype.ext
    apply free
    have eq : f a = 1 := congrArg Subtype.val e
    change a.val x.val = x.val
    rw [← hf,eq];rfl
  have : Fact p.Prime := ⟨prime⟩
  have ord := orderOf_eq_prime pb nz
  have dv := orderOf_dvd_natCard b
  rw [ord] at dv
  have h := prime_support rfl lo f.range p prime dv
  omega

omit [FiniteDimensional ℚ W] in
theorem commuting {H : Subgroup (W ≃ₗ[ℚ] W)} {g : W ≃ₗ[ℚ] W} (mem : g ∈ H)
    (comm : ∀ x ∈ H, x*g = g*x)
    (ir : ∀ U : Submodule ℚ W, (∀ x ∈ U, g x ∈ U) → U = ⊥ ∨ U = ⊤) :
    ∀ a b : H, a*b = b*a := by
  intro a b
  apply Subtype.ext
  ext v
  change a.val (b.val v) = b.val (a.val v)
  by_cases z : v = 0
  · simp [z]
  have eq (h : H) (y : W) : h.val (g y) = g (h.val y) :=
    congrArg (fun u : W ≃ₗ[ℚ] W => u y) (comm h.val h.property)
  let U : Submodule ℚ W :=
    { carrier := {w | ∃ f : W →ₗ[ℚ] W, f v = w ∧ ∀ h : H, ∀ y, f (h.val y) = h.val (f y)}
      add_mem' := by
        rintro _ _ ⟨f,rfl,hf⟩ ⟨k,rfl,hk⟩
        exact ⟨f+k,rfl,fun h y => by simp [hf,hk]⟩
      zero_mem' := ⟨0,rfl,fun _ _ => (map_zero _).symm⟩
      smul_mem' := by
        rintro c _ ⟨f,rfl,hf⟩
        exact ⟨c • f,rfl,fun h y => by simp [hf]⟩ }
  have big : U = ⊤ := by
    apply Or.resolve_left (ir _ ?_)
    · intro e
      have m : v ∈ U := ⟨LinearMap.id,rfl,fun _ _ => rfl⟩
      rw [e,Submodule.mem_bot] at m
      exact z m
    rintro _ ⟨f,rfl,hf⟩
    refine ⟨g.toLinearMap.comp f,rfl,?_⟩
    intro h y
    change g (f (h.val y)) = h.val (g (f y))
    rw [hf,eq]
  have m : a.val v ∈ U := big.symm ▸ Submodule.mem_top
  obtain ⟨f,hv,hf⟩ := m
  let K := LinearMap.ker (f - a.val.toLinearMap)
  have iff (x) : x ∈ K ↔ f x = a.val x := sub_eq_zero
  have top : K = ⊤ := by
    apply Or.resolve_left (ir _ ?_)
    · intro h
      have q := (iff v).mpr hv
      rw [h,Submodule.mem_bot] at q
      exact z q
    intro x hx
    apply (iff _).mpr
    have z' : f (g x) = g (f x) := hf ⟨g,mem⟩ x
    rw [z',eq a,(iff x).mp hx]
  have t := (iff (b.val v)).mp (top.symm ▸ Submodule.mem_top)
  rw [← t,hf,hv]

end LocalOrder
namespace LocalOrder
open Module

theorem totient_bound {p d : ℕ} (pr : p.Prime) (pos : 0 < d)
    (div : p ∣ d) (low : d.totient ∣ p-1) : d ∣ p*2 := by
  have a := Nat.le_of_dvd (Nat.sub_pos_of_lt pr.one_lt) low
  obtain ⟨k,rfl⟩ := div
  have co : Nat.Coprime p k := by
    apply pr.coprime_iff_not_dvd.mpr
    intro kp
    have h := Nat.totient_dvd_of_dvd (show p^(1+1) ∣ p*k by
      rw [pow_succ',pow_one]
      exact Nat.mul_dvd_mul_left p kp)
    rw [Nat.totient_prime_pow_succ pr,pow_one] at h
    have t := Nat.le_of_dvd ((Nat.totient_pos).mpr pos) h
    exact (lt_mul_of_one_lt_left (Nat.sub_pos_of_lt pr.one_lt) pr.one_lt).not_ge (t.trans a)
  rw [Nat.totient_mul co,Nat.totient_prime pr] at a
  have e : k.totient = 1 := by
    have v : 0 < k.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (fun e => by rw [e,mul_zero] at pos;omega))
    have b : k.totient ≤ 1 := Nat.le_of_mul_le_mul_left (a.trans (mul_one _).symm.le)
      (Nat.sub_pos_of_lt pr.one_lt)
    omega
  exact Nat.mul_dvd_mul_left p (by rcases Nat.totient_eq_one_iff.mp e with r|r <;> simp [r])

theorem image_order {W : Type} [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
    {p : ℕ} [pr : Fact p.Prime] (dim : finrank ℚ W = p-1)
    (H : Subgroup (W ≃ₗ[ℚ] W)) [Finite H] (g : H) (pow : g^p = 1)
    (free : ∀ x, g.val x = x → x = 0) (comm : ∀ x ∈ H, x*g.val = g.val*x) :
    Nat.card H ∣ p*2 := by
  have pos : 0 < finrank ℚ W := by rw [dim];exact Nat.sub_pos_of_lt pr.out.one_lt
  have ir := rigid pr.out dim g pow free
  have ab := commuting g.property comm ir
  obtain ⟨_,h⟩ := Short.abelian_irreducible pos H ab
    (fun U st => ir U (st g.val g.property))
  rw [dim] at h
  have ne : g ≠ 1 := by
    intro e
    have : Nontrivial W := finrank_pos_iff.mp pos
    obtain ⟨x,nx⟩ := exists_ne (0 : W)
    exact nx (free x (by rw [e];rfl))
  have ord := orderOf_eq_prime pow ne
  apply totient_bound pr.out Nat.card_pos _ h
  rw [← ord]
  exact orderOf_dvd_natCard _

end LocalOrder
namespace LocalOrder
open Module Subgroup Shortest BinaryPlane PrimeMotion
open OMA.R_oeis_a085495_R1_H2_R2
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} [Finite G] {p : ℕ} [pr : Fact p.Prime]

theorem prime_rank {a : V ≃ₗ[ℚ] V} (pow : a^p = 1) (ne : a ≠ 1)
    (small : finrank ℚ V < 2*(p-1)) : finrank ℚ (moved a) = p-1 := by
  let j : ℕ+ := ⟨p,pr.out.pos⟩
  let K := CyclotomicField j ℚ
  have : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension j ℚ
  have : NumberField K := IsCyclotomicExtension.numberField {p} ℚ K
  have : Nontrivial (moved a) := by
    by_contra! s
    apply ne
    ext x
    have h : (⟨x-a x,moved_mem a x⟩ : moved a) = 0 := Subsingleton.elim _ _
    exact (sub_eq_zero.mp (congrArg Subtype.val h)).symm
  obtain ⟨ρ,_⟩ := field_representation pow (IsCyclotomicExtension.zeta_spec p ℚ K)
  have d : finrank ℚ K = p-1 := (IsCyclotomicExtension.Rat.finrank p K).trans
    (Nat.totient_prime pr.out)
  rw [← d]
  symm
  apply single_copy ρ
  rw [d]
  exact (moved a).finrank_le.trans_lt small

def Pointwise (G : Subgroup (V ≃ₗ[ℚ] V)) (r d : ℕ) : Prop :=
  ∀ U : Submodule ℚ V, finrank ℚ U + r = finrank ℚ V →
    ∀ A : Subgroup G, (∀ x ∈ A, ∀ u ∈ U, x.val u = u) → Nat.card A ∣ d

end LocalOrder
namespace LocalOrder
open Module Shortest FreeJordan Quarter OMA.R_oeis_a085495_R1_H2_R2
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] {n : ℕ}

theorem stable_dvd (hn : finrank ℚ V = n) (pos : 2 ≤ n)
    (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G] (det : ∀ g ∈ G, LinearEquiv.det g = 1)
    (avoid : Avoid G) :
    4 * Nat.card G ∣ minkowskiNumber n := by
  let a := 4 * Nat.card G
  have ha : 0 < a := Nat.mul_pos (by decide) Nat.card_pos
  refine (Nat.prod_primeFactors_pow_factorization ha.ne').dvd.trans ?_
  unfold minkowskiNumber
  refine dvd_trans (Finset.prod_dvd_prod_of_dvd _ (fun p => p ^ mu n p) ?_)
    (Finset.prod_dvd_prod_of_subset _ _ _ ?_)
  · intro p hp
    apply Nat.pow_dvd_pow
    have pr := Nat.prime_of_mem_primeFactors hp
    unfold a
    rw [Nat.factorization_mul (by decide) Nat.card_pos.ne',Finsupp.add_apply]
    by_cases e : p = 2
    · subst p
      rw [show (Nat.factorization 4) 2 = 2 by decide +kernel]
      simpa [mu] using Quarter.tight_two hn pos G det avoid
    have nd : ¬ p ∣ 4 := fun h => e ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp
      (pr.dvd_of_dvd_pow (show p ∣ 2^2 from h)))
    rw [Nat.factorization_eq_zero_of_not_dvd nd,zero_add]
    exact minkowski hn (by omega) G pr
  · intro p hp
    have pr := Nat.prime_of_mem_primeFactors hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,pr⟩
    rcases pr.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hp) with d|d
    · have e := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp
        (pr.dvd_of_dvd_pow (show p ∣ 2^2 from d))
      omega
    exact Nat.lt_succ_of_le (prime_support hn (by omega) G p pr d)

variable {G : Subgroup (V ≃ₗ[ℚ] V)} [Finite G]

theorem pointwise_dvd {r : ℕ} (pos : 2 ≤ r)
    (det : ∀ g ∈ G, LinearEquiv.det g = 1) (avoid : Avoid G)
    (U : Submodule ℚ V) (dim : finrank ℚ U + r = finrank ℚ V)
    (A : Subgroup G) (fix : ∀ x ∈ A, ∀ u ∈ U, x.val u = u) :
    4 * Nat.card A ∣ minkowskiNumber r := by
  let H := A.map G.subtype
  have : Finite H := Finite.of_equiv A (A.equivMapOfInjective _ G.subtype_injective).toEquiv
  have sub : H ≤ G := Subgroup.map_subtype_le A
  have fx : ∀ g ∈ H, ∀ y ∈ U, g y = y := by
    rintro _ ⟨a,ha,rfl⟩
    exact fix a ha
  have st : ∀ g ∈ H, ∀ y ∈ U, g y ∈ U := fun g hg y hy => (fx g hg y hy).symm ▸ hy
  obtain ⟨P,c,hP⟩ := invariant_complement H U st
  have sum := Submodule.finrank_add_eq_of_isCompl c
  obtain ⟨f,hf⟩ := restrict_group H P hP
  have ff : Finite f.range := (Set.finite_range f).to_subtype
  have inj : Function.Injective f := by
    intro x y e
    apply Subtype.ext
    ext v
    obtain ⟨⟨u,w⟩,rfl⟩ := (U.prodEquivOfIsCompl P c).surjective v
    change x.val (u.val+w.val) = y.val (u.val+w.val)
    rw [map_add,map_add,fx _ x.property _ u.property,fx _ y.property _ u.property,← hf,← hf,e]
  have act (g : H) := avoid_on c.symm avoid det (sub g.property) (hf g)
    (fun u => fx g.val g.property _ u.property)
  have det' : ∀ z ∈ f.range, LinearEquiv.det z = 1 := by
    rintro _ ⟨g,rfl⟩;exact (act g).1
  have no : Avoid f.range := by rintro _ ⟨g,rfl⟩;exact (act g).2
  have d := stable_dvd (V:=P) (by omega : finrank ℚ P = r) pos f.range det' no
  rw [show Nat.card f.range = Nat.card H from Nat.card_range_of_injective inj,
    show Nat.card H = Nat.card A from Subgroup.card_map_of_injective G.subtype_injective] at d
  exact d

theorem pointwise_two
    (det : ∀ g ∈ G, LinearEquiv.det g = 1)
    (mx : ∀ K : Subgroup (V ≃ₗ[ℚ] V), Finite K → G ≤ K → G = K)
    (ir : ∀ U : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ U, g x ∈ U) → U = ⊥ ∨ U = ⊤) :
    Pointwise G 2 2 := by
  intro U dim A fix
  have no : Avoid G := by
    intro g mem sq sm
    by_contra ne
    exact (no_quarter G det mx ir ⟨g,mem⟩ sq
      (fun e => ne (congrArg Subtype.val e))).not_ge sm
  have d := pointwise_dvd (by decide) det no U dim A fix
  have e : Nat.card A ∣ 3 * 2 := (Nat.dvd_div_of_mul_dvd d).trans (by decide +kernel)
  apply BinaryPlane.remove_prime Nat.prime_three _ e
  intro a
  obtain ⟨x,ord⟩ := exists_prime_orderOf_dvd_card' 3 a
  have ne : x.val ≠ 1 := by
    intro h
    rw [show x = 1 from Subtype.ext h,orderOf_one] at ord
    omega
  have p : x.val^3 = 1 := by rw [← Subgroup.coe_pow,← ord,pow_orderOf_eq_one,Subgroup.coe_one]
  have big := no_third_plane G det mx ir x.val p ne
  have le : U ≤ BinaryPlane.fixed x.val.val := fun u hu =>
    BinaryPlane.fixed_iff.mpr (fix _ x.property u hu)
  have size : finrank ℚ (moved x.val.val) + finrank ℚ (BinaryPlane.fixed x.val.val) =
      finrank ℚ V := LinearMap.finrank_range_add_finrank_ker _
  have h := Submodule.finrank_mono le
  omega

end LocalOrder
end

/- CoupledTurn -/
section
namespace Shortest.Shell
open Module
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} {n : ℕ} (Q : Shell G n)

theorem coupled_span {g k : G} {x : V} (hx : x ∈ moved k.val) (nx : x ≠ 0)
    (hy : g.val x ∈ moved k.val)
    (ang : Q.B x (g.val x) = 0)
    (dim : finrank ℚ (moved k.val) ≤ 2) :
    moved k.val = Submodule.span ℚ ({x,g.val x} : Set V) := by
  have off : g.val x ∉ ℚ ∙ x := by
    intro bad
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp bad
    have pos := Q.positive x nx
    rw [← ha,map_smul,smul_eq_mul] at ang
    have half : a = 0 := (mul_eq_zero.mp ang).resolve_right pos.ne'
    have sy := Q.inv g x x
    rw [← ha,half] at sy
    simp at sy
    exact pos.ne sy
  have le : Submodule.span ℚ ({x,g.val x} : Set V) ≤ moved k.val := by
    apply Submodule.span_le.mpr
    rintro y (rfl|h)
    · exact hx
    rw [Set.mem_singleton_iff] at h
    exact h.symm ▸ hy
  have lt : ℚ ∙ x < Submodule.span ℚ ({x,g.val x} : Set V) := by
    constructor
    · apply Submodule.span_mono
      exact Set.singleton_subset_iff.mpr (Set.mem_insert _ _)
    intro l
    exact off (l (Submodule.subset_span (by simp)))
  have d := Submodule.finrank_lt_finrank_of_lt lt
  rw [finrank_span_singleton nx] at d
  exact (Submodule.eq_of_le_of_finrank_le le (by omega)).symm

theorem coupled_integral (k g : G)
    (neg : ∀ x ∈ moved k.val, k.val x = -x)
    (keep : ∀ x ∈ moved k.val, g.val x ∈ moved k.val)
    (rot : ∀ x ∈ moved k.val, g.val (g.val x) = -x)
    (dim : finrank ℚ (moved k.val) ≤ 2)
    (ne : ∃ v ∈ moved k.val, v ∈ Q.L ∧ v ≠ 0) :
    ∃ x ∈ Q.L, x ≠ 0 ∧ ∀ w ∈ Q.L, ∃ m : ℤ, 2 * Q.B x w = m * Q.B x x := by
  obtain ⟨x,hx,lx,nx,sh⟩ := Q.plane_minimum _ ne
  have ang := (Q.square_geometry (rot _ hx)).1
  have span := Q.coupled_span hx nx (keep _ hx) ang dim
  refine ⟨x,lx,nx,?_⟩
  intro w hw
  have l := Q.L.sub_mem hw (Q.stable k _ hw)
  obtain ⟨a,b,e⟩ := Q.square_pair lx (Q.stable g _ lx) sh span (Q.inv g x x) ang
    (moved_mem _ w) l
  refine ⟨a,?_⟩
  have eq := Q.inv k x w
  rw [neg _ hx,map_neg,LinearMap.neg_apply] at eq
  have t := congrArg (Q.B x) e
  simp only [map_add,map_sub,map_smul,smul_eq_mul,ang] at t
  linarith

end Shortest.Shell
namespace Coupled
open Module Shortest PrimeMotion
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)}

def Avoid (G : Subgroup (V ≃ₗ[ℚ] V)) : Prop :=
  ∀ k ∈ G, ∀ g ∈ G, (∀ x ∈ moved k, k x = -x) →
    (∀ x ∈ moved k, g x ∈ moved k) → (∀ x ∈ moved k, g (g x) = -x) →
    finrank ℚ (moved k) ≤ 2 → k = 1

theorem avoid [Finite G] (det : ∀ g ∈ G, LinearEquiv.det g = 1)
    (mx : ∀ K : Subgroup (V ≃ₗ[ℚ] V), Finite K → G ≤ K → G = K)
    (ir : ∀ P : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ P, g x ∈ P) → P = ⊥ ∨ P = ⊤) :
    Avoid G := by
  intro k hk g hg neg keep rot dim
  by_contra nk
  have : Nontrivial V := by
    by_contra! h
    exact nk (LinearEquiv.ext fun _ => Subsingleton.elim _ _)
  obtain ⟨Q⟩ := exists_shell rfl (finrank_pos_iff.mpr this) G
  obtain ⟨y,hy,ny⟩ := moving_point Q ir ⟨k,hk⟩ (fun e => nk (congrArg Subtype.val e))
  have eq := full_symmetries G mx ir Q.finite ⟨y,hy,Q.ne hy⟩ (fun h _ => Q.act h)
  obtain ⟨x,lx,nx,hx⟩ := Q.coupled_integral ⟨k,hk⟩ ⟨g,hg⟩ neg keep rot dim
    ⟨_,moved_mem _ y,Q.L.sub_mem hy.1 (Q.stable ⟨k,hk⟩ y hy.1),sub_ne_zero.mpr ny⟩
  exact Q.no_root det eq lx nx hx

end Coupled
end

/- EightDivisor -/
section
namespace Coupled
open Module FreeJordan Shortest

theorem rat_two {a : ℚ} {k : ℕ} (p : a^(2^k) = 1) : a = 1 ∨ a = -1 := by
  induction k generalizing a with
  | zero => left; simpa using p
  | succ k ih =>
    rw [pow_succ',pow_mul] at p
    rcases ih p with e|e
    · exact sq_eq_one_iff.mp e
    nlinarith [sq_nonneg a]

theorem units_card (H : Subgroup ℚˣ) [Finite H] (pg : IsPGroup 2 H) : Nat.card H ∣ 2 := by
  have dich (x : H) : x.val.val = 1 ∨ x.val.val = -1 := by
    obtain ⟨k,e⟩ := pg x
    apply rat_two (k:=k)
    simpa using congrArg (fun y : H => y.val.val) e
  let f : H → Fin 2 := fun x => if x.val.val = 1 then 0 else 1
  have inj : Function.Injective f := by
    intro x y eq
    apply Subtype.ext
    apply Units.ext
    unfold f at eq
    split_ifs at eq with hx hy hy
    · exact hx.trans hy.symm
    · contradiction
    · contradiction
    exact ((dich x).resolve_left hx).trans ((dich y).resolve_left hy).symm
  have u := Nat.card_le_card_of_injective f inj
  rw [Nat.card_fin] at u
  have l : 0 < Nat.card H := Nat.card_pos
  interval_cases (Nat.card H) <;> decide

end Coupled
end

/- MotionTrace -/
section
namespace TraceGap
open Module Shortest BinaryPlane
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)}

theorem orbit_average (g : G) {N : ℕ} (pos : 0 < N) (pow : g^N = 1) :
    (∑ i ∈ Finset.range N, trQ (g^i)) = (N : ℚ) * finrank ℚ (fixed g.val) := by
  let F : V →ₗ[ℚ] V := ∑ i ∈ Finset.range N, (g^i).val.toLinearMap
  have inv : ∀ x, F x ∈ fixed g.val := by
    intro x
    apply fixed_iff.mpr
    unfold F
    rw [LinearMap.sum_apply,map_sum]
    have e := (Finset.sum_range_succ' (fun i => (g^i).val x) N).symm.trans
      (Finset.sum_range_succ _ _)
    rw [pow,pow_zero] at e
    exact (show ∑ i ∈ Finset.range N, g.val ((g^i).val x) = ∑ i ∈ Finset.range N, (g^i).val x by
      simpa only [pow_succ',Subgroup.coe_mul,LinearEquiv.mul_apply,add_left_inj] using e)
  have nz : (N:ℚ) ≠ 0 := by positivity
  have fix : LinearMap.IsProj (fixed g.val) ((N:ℚ)⁻¹ • F) := by
    refine ⟨fun x => (fixed g.val).smul_mem _ (inv x),?_⟩
    intro x hx
    have a : F x = (N:ℚ) • x := by
      unfold F
      rw [LinearMap.sum_apply]
      simp only [LinearEquiv.coe_coe,Subgroup.coe_pow,PrimeMotion.fixed_pow hx,
        Finset.sum_const,Finset.card_range,Nat.cast_smul_eq_nsmul]
    rw [LinearMap.smul_apply,a,inv_smul_smul₀ nz]
  have t := fix.trace
  rw [map_smul,smul_eq_mul] at t
  rw [← t,← mul_assoc,mul_inv_cancel₀ nz,one_mul]
  exact (map_sum (LinearMap.trace ℚ V) (fun i => (g^i).val.toLinearMap) _).symm

end TraceGap
namespace TraceGap
open Module Shortest BinaryPlane

theorem chunk (f : ℕ → ℚ) (p N : ℕ) :
    (∑ i ∈ Finset.range (N*p), f i) =
    ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range p, f (i*p + j) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.succ_mul,Finset.sum_range_add,ih,Finset.sum_range_succ]

variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} [Finite G]

theorem coprime_trace (g : G) {N k : ℕ} (pow : g^N = 1) (co : N.Coprime k) :
    trQ (g^k) = trQ g := by
  let S := (Subgroup.zpowers g).map G.subtype
  have fS : Finite S := Finite.of_equiv _ ((Subgroup.zpowers g).equivMapOfInjective
    G.subtype G.subtype_injective).toEquiv
  let x : S := ⟨g.val,⟨g,Subgroup.mem_zpowers _,rfl⟩⟩
  have fr : Finite (extend S).range :=
    Finite.of_surjective _ (extend S).rangeRestrict_surjective
  have div : Nat.card (extend S).range ∣ N := by
    rw [← Subgroup.index_ker]
    refine (MonoidHom.ker (extend S)).index_dvd_card.trans ?_
    unfold S
    rw [Subgroup.card_map_of_injective G.subtype_injective,Nat.card_zpowers]
    exact orderOf_dvd_of_pow_eq_one pow
  have e := same_trace (trace_ext x) (co.of_dvd_left div)
  rw [← map_pow,trace_ext,trace_ext] at e
  exact FaithfulSMul.algebraMap_injective ℚ ℂ e

end TraceGap
namespace TraceGap
open Module Shortest BinaryPlane
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} [Finite G]

theorem prime_formula (g : G) {p a : ℕ} (pr : p.Prime) (pow : g^(p^(a+1)) = 1) :
    ((p-1 : ℕ) : ℚ) * trQ g + finrank ℚ (fixed (g^p).val) =
    (p : ℚ) * finrank ℚ (fixed g.val) := by
  let N := p^a
  have pos : 0 < N := pow_pos pr.pos _
  have pow' : g^(N*p) = 1 := pow
  have pp : (g^p)^N = 1 := by rw [← pow_mul,mul_comm];exact pow'
  have h := orbit_average g (Nat.mul_pos pos pr.pos) pow'
  have b (i : ℕ) : (∑ j ∈ Finset.range p, trQ (g^(i*p+j))) =
      ((p-1 : ℕ) : ℚ) * trQ g + trQ ((g^p)^i) := by
    have e : p-1+1 = p := Nat.sub_add_cancel pr.pos
    rw [← e,Finset.sum_range_succ',e,add_zero,pow_mul']
    apply congrArg (· + trQ ((g^p)^i))
    refine Eq.trans (b := ∑ _ ∈ Finset.range (p-1), trQ g) ?_ (by simp)
    apply Finset.sum_congr rfl
    intro j hj
    refine coprime_trace g pow (Nat.Coprime.pow_left _ ?_)
    rw [add_comm,Nat.coprime_add_mul_right_right]
    exact pr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega)
      (by have := Finset.mem_range.mp hj;omega))
  rw [chunk (fun k => trQ (g^k)),Nat.cast_mul] at h
  simp_rw [b] at h
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    orbit_average (g^p) pos pp,← mul_add,mul_assoc (N:ℚ) (p:ℚ)] at h
  exact mul_left_cancel₀ (by positivity : (N:ℚ) ≠ 0) h

end TraceGap
namespace TraceGap
open Module Shortest BinaryPlane FreeJordan
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} [Finite G] {n p s : ℕ}

omit [Finite G] in
theorem monotone_fixed (g : G) (k : ℕ) :
    finrank ℚ (fixed g.val) ≤ finrank ℚ (fixed (g^k).val) := by
  apply Submodule.finrank_mono
  intro x hx
  rw [Subgroup.coe_pow,fixed_iff]
  exact PrimeMotion.fixed_pow hx _

theorem trace_le_fixed (g : G) (pr : p.Prime) (h : ∃ a : ℕ, g^(p^a) = 1) :
    trQ g ≤ finrank ℚ (fixed g.val) := by
  obtain ⟨a,ha⟩ := h
  have eq := prime_formula g (a:=a) pr (by rw [pow_succ,pow_mul,ha,one_pow])
  have b := monotone_fixed g p
  have l : (0:ℚ) < ((p-1 : ℕ) : ℚ) := by exact_mod_cast Nat.sub_pos_of_lt pr.one_lt
  apply le_of_mul_le_mul_left _ l
  rw [Nat.cast_sub pr.pos,Nat.cast_one] at eq ⊢
  have m : (finrank ℚ (fixed g.val) : ℚ) ≤ finrank ℚ (fixed (g^p).val) := by exact_mod_cast b
  linarith

omit [Finite G] in
theorem prime_motion
    (lo : ∀ g : G, g^p = 1 → g ≠ 1 → s < finrank ℚ (moved g.val))
    (g : G) (ng : g ≠ 1) {a : ℕ} (pow : g^(p^a) = 1) :
    s + finrank ℚ (fixed g.val) < finrank ℚ V := by
  induction a generalizing g with
  | zero => simp [ng] at pow
  | succ a ih =>
    by_cases e : g^p = 1
    · have d : finrank ℚ (moved g.val) + finrank ℚ (fixed g.val) = finrank ℚ V :=
        LinearMap.finrank_range_add_finrank_ker _
      exact (Nat.add_lt_add_right (lo _ e ng) _).trans_eq d
    rw [pow_succ',pow_mul] at pow
    exact lt_of_le_of_lt (Nat.add_le_add_left (monotone_fixed g p) _) (ih _ e pow)

theorem motion_gap (pr : p.Prime)
    (lo : ∀ g : G, g^p = 1 → g ≠ 1 → s < finrank ℚ (moved g.val)) :
    PrimeGap G p s := by
  rintro g ng ⟨a,h⟩
  have high := trace_le_fixed g pr ⟨a,h⟩
  rw [add_comm]
  exact lt_of_le_of_lt (add_le_add_right high _) (by exact_mod_cast prime_motion lo g ng h)

theorem motion_bound (dim : finrank ℚ V = n) (pr : p.Prime) (le : s ≤ n)
    (lo : ∀ g : G, g^p = 1 → g ≠ 1 → s < finrank ℚ (moved g.val)) :
    (Nat.card G).factorization p + s.factorial.factorization p ≤ mu n p :=
  prime_bound dim pr le (motion_gap pr lo)

end TraceGap
end

/- PairedDivisor -/
section
namespace Paired
open Module FreeJordan Shortest Subgroup OMA.R_oeis_a085495_R1_H2_R2

def boundExp (n : ℕ) : ℕ := n + padicValNat 2 (n/2).factorial

theorem sum_boundExp (r s : ℕ) : boundExp r + boundExp s ≤ boundExp (r+s) := by
  have le : padicValNat 2 (r/2).factorial + padicValNat 2 (s/2).factorial ≤
      padicValNat 2 ((r+s)/2).factorial := by
    apply (padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)).mp
    rw [pow_add]
    exact (mul_dvd_mul pow_padicValNat_dvd pow_padicValNat_dvd).trans
      ((Nat.factorial_mul_factorial_dvd_factorial_add _ _).trans
        (Nat.factorial_dvd_factorial (by omega)))
  unfold boundExp
  omega

theorem double_boundExp {r : ℕ} (lo : 2 ≤ r) :
    boundExp r + boundExp r + 1 ≤ boundExp (r+r) := by
  have d : 2 * ((r/2).factorial * (r/2).factorial) ∣ r.factorial := by
    have b := block_factorial_dvd 2 (r/2) (by omega)
    have e : 2 * ((r/2).factorial * (r/2).factorial) ∣ (2*(r/2)).factorial := by
      simpa [pow_two] using b
    exact e.trans (Nat.factorial_dvd_factorial (by omega))
  have le : 1 + (padicValNat 2 (r/2).factorial + padicValNat 2 (r/2).factorial) ≤
      padicValNat 2 r.factorial := by
    apply (padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)).mp
    rw [pow_add,pow_one,pow_add]
    exact (Nat.mul_dvd_mul_left _ (mul_dvd_mul pow_padicValNat_dvd pow_padicValNat_dvd)).trans d
  unfold boundExp
  rw [show (r+r)/2=r by omega]
  omega

theorem square_boundExp {n : ℕ} (lo : 4 ≤ n) : 2*n^2 ≤ 2^boundExp n := by
  have v : 1 ≤ padicValNat 2 (n/2).factorial := by
    apply (padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)).mp
    rw [pow_one]
    exact Nat.prime_two.dvd_factorial.mpr (by omega)
  have b : n^2 ≤ 2^n := by
    clear v
    induction n,lo using Nat.le_induction with
    | base => decide
    | succ m hm ih => rw [pow_succ 2 m]; nlinarith
  rw [boundExp,pow_add,mul_comm]
  exact Nat.mul_le_mul b (by simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) v))

end Paired
namespace Paired
open Subgroup
variable {X : Type} [Group X] [Finite X]

theorem large_center (sz : Nat.card X = 8) (A : Subgroup X) (c : A ≤ center X)
    (big : 4 ≤ Nat.card A) : ∀ x y : X, x*y = y*x := by
  have small : (center X).index ≤ 2 := by
    have h := (center X).card_mul_index
    have hi := Nat.mul_le_mul_right (center X).index (big.trans (card_le_of_le c))
    omega
  have pos : 0 < (center X).index := Nat.pos_of_ne_zero index_ne_zero_of_finite
  have div : Nat.card (X ⧸ center X) ∣ 2 := by
    rw [← index_eq_card]
    interval_cases (center X).index <;> decide
  have : IsCyclic (X ⧸ center X) := isCyclic_of_card_dvd_prime div
  apply isMulCommutative_iff.mp
  exact MonoidHom.isMulCommutative_of_isCyclic_of_ker_le_center (QuotientGroup.mk' (center X))
    (by rw [QuotientGroup.ker_mk'])

theorem small_sub {A : Subgroup X} (sz : Nat.card X = 8) (big : 4 < Nat.card A) :
    A = ⊤ := by
  apply A.eq_top_of_card_eq
  have b := A.card_mul_index
  by_cases h : A.index = 1
  · rw [h,mul_one] at b
    exact b
  have lo : 2 ≤ A.index := by have : 0 < A.index := Nat.pos_of_ne_zero index_ne_zero_of_finite;omega
  have := Nat.mul_le_mul (show 5 ≤ Nat.card A by omega) lo
  omega

theorem small_product (sz : Nat.card X = 8)
    (nonab : ¬ ∀ x y : X, x*y = y*x) (A B : Subgroup X)
    (triv : ⁅A,B⁆ = ⊥) : Nat.card A * Nat.card B ≤ 16 := by
  have ba := Nat.card_le_card_of_injective _ A.subtype_injective
  have bb := Nat.card_le_card_of_injective _ B.subtype_injective
  by_cases a : 4 < Nat.card A
  · rw [small_sub sz a] at triv
    have cb : B ≤ center X := by
      intro b hb
      apply mem_center_iff.mpr
      intro x
      exact commutatorElement_eq_one_iff_mul_comm.mp
        (commutator_le.mp triv.le x (mem_top _) b hb)
    have lo : Nat.card B ≤ 2 := by
      have low : ¬ 4 ≤ Nat.card B := fun t => nonab (large_center sz B cb t)
      have dv := B.card_subgroup_dvd_card
      rw [sz] at dv
      have h : Nat.card B ≠ 3 := fun e => (by decide : ¬ 3 ∣ 8) (e ▸ dv)
      omega
    exact Nat.mul_le_mul (ba.trans_eq sz) lo
  by_cases b : 4 < Nat.card B
  · rw [small_sub sz b,commutator_comm] at triv
    have ca : A ≤ center X := by
      intro a ha
      apply mem_center_iff.mpr
      intro x
      exact commutatorElement_eq_one_iff_mul_comm.mp
        (commutator_le.mp triv.le x (mem_top _) a ha)
    have lo : Nat.card A ≤ 2 := by
      have low : ¬ 4 ≤ Nat.card A := fun t => nonab (large_center sz A ca t)
      have dv := A.card_subgroup_dvd_card
      rw [sz] at dv
      have h : Nat.card A ≠ 3 := fun e => (by decide : ¬ 3 ∣ 8) (e ▸ dv)
      omega
    exact Nat.mul_le_mul lo (bb.trans_eq sz)
  exact Nat.mul_le_mul (le_of_not_gt a) (le_of_not_gt b)

end Paired
namespace Paired
open Module Shortest FreeJordan Subgroup
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)}

def Safe (G : Subgroup (V ≃ₗ[ℚ] V)) (A B : Subgroup G) : Prop :=
  ∀ k ∈ ⁅A,B⁆, ∀ h : G, (∀ x ∈ moved k.val, k.val x = -x) →
    (∀ x ∈ moved k.val, h.val x ∈ moved k.val) →
    (∀ x ∈ moved k.val, h.val (h.val x) = -x) →
    finrank ℚ (moved k.val) ≤ 2 → k = 1

omit [FiniteDimensional ℚ V] in
theorem reverse {A B : Subgroup G} (ok : Safe G A B) : Safe G B A := by
  unfold Safe
  rw [commutator_comm]
  exact ok

variable [Finite G]

theorem flip (dim : finrank ℚ V = 2)
  (det : ∀ g ∈ G, LinearEquiv.det g = 1) (g : G) (ne : g ≠ 1) (sq : g^2 = 1) (x : V) : g.val x = -x := by
  suffices g.val x + x = 0 by exact eq_neg_of_add_eq_zero_left this
  by_contra nz
  obtain ⟨W,d,A,f,hD,c⟩ := fixed_point G det _ nz
  rw [one_dim A hD (by omega)] at c
  have mem : g ∈ MulAction.stabilizer G (g.val x + x) := by
    change g.val (g.val x + x) = g.val x + x
    have e : g.val (g.val x) = x := congrArg (fun u : G => u.val x) sq
    rw [map_add,e,add_comm]
  rw [Subgroup.eq_bot_of_card_eq _ c] at mem
  exact ne mem

theorem get_turn (dim : finrank ℚ V = 2) (sz : Nat.card G = 4)
    (det : ∀ g ∈ G, LinearEquiv.det g = 1) :
    ∃ h : G, ∀ y, h.val (h.val y) = -y := by
  classical
  by_cases iv : ∀ g : G, g^2 = 1
  · have inj : Function.Injective (fun g : G => decide (g = 1)) := by
      intro g h he
      have iff : g = 1 ↔ h = 1 := by simpa using he
      by_cases ng : g = 1
      · exact ng.trans (iff.mp ng).symm
      apply Subtype.ext
      ext x
      rw [flip dim det g ng (iv g),flip dim det h (mt iff.mpr ng) (iv h)]
    have le := Nat.card_le_card_of_injective _ inj
    rw [show Nat.card Bool = 2 by simp,sz] at le
    omega
  push Not at iv
  obtain ⟨g,ng⟩ := iv
  have q : (g^2)^2 = 1 := by
    rw [← pow_mul,show 2*2 = Nat.card G from sz.symm]
    exact pow_card_eq_one'
  refine ⟨g,fun y => ?_⟩
  exact flip dim det _ ng q y

end Paired
namespace Paired
open Module Shortest FreeJordan Subgroup
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} [Finite G]

theorem plane_comm (dim : finrank ℚ V = 2) (sz : Nat.card G = 8) (pg : IsPGroup 2 G)
    {A B : Subgroup G} (ok : Safe G A B) : ⁅A,B⁆ = ⊥ := by
  let f := LinearEquiv.det.comp G.subtype
  let J := f.ker.map G.subtype
  have fj : Finite J := Finite.of_equiv f.ker
    (f.ker.equivMapOfInjective G.subtype G.subtype_injective).toEquiv
  have pj := (pg.to_subgroup f.ker).map G.subtype
  have dj : ∀ x ∈ J, LinearEquiv.det x = 1 := by
    rintro _ ⟨x,hx,rfl⟩
    exact MonoidHom.mem_ker.mp hx
  have fr : Finite f.range := (Set.finite_range f).to_subtype
  have um := Coupled.units_card f.range (pg.of_surjective f.rangeRestrict f.rangeRestrict_surjective)
  have hi : Nat.card J < 8 := by
    have le := sl_induction 2 V dim (by decide) J fj pj dj
    rw [show 2^(2+padicValNat 2 (Nat.factorial 2)) = 8 by decide +kernel] at le
    exact le
  have cj : Nat.card J = 4 := by
    have d : Nat.card G ∣ 2 * Nat.card J := by
      unfold J
      rw [card_map_of_injective G.subtype_injective,← f.ker.index_mul_card,Subgroup.index_ker]
      exact Nat.mul_dvd_mul_right um _
    rw [sz] at d
    have pos : 0 < Nat.card J := Nat.card_pos
    omega
  obtain ⟨h,turn⟩ := get_turn dim cj dj
  let y : G := ⟨h.val,map_subtype_le f.ker h.property⟩
  by_contra nt
  let C := ⁅A,B⁆
  have dv := (pg.to_subgroup C).card_eq_or_dvd.resolve_left (fun e => nt (card_eq_one.mp e))
  obtain ⟨c,hc⟩ := exists_prime_orderOf_dvd_card' 2 dv
  have ne : c.val ≠ 1 := by
    intro e
    rw [show c = 1 from Subtype.ext e,orderOf_one] at hc
    omega
  have der : c.val ∈ _root_.commutator G :=
    commutator_mono (le_top (a:=A)) (le_top (a:=B)) c.property
  let k : J := ⟨c.val.val,⟨c.val,Abelianization.commutator_subset_ker f der,rfl⟩⟩
  have nk : k ≠ 1 := fun e => ne (Subtype.ext (congrArg (fun t : J => t.val) e))
  have kc : k^2 = 1 := by
    have e : c^2 = 1 := by rw [← hc,pow_orderOf_eq_one]
    exact Subtype.ext (congrArg (fun z : C => z.val.val) e)
  have neg : ∀ x, c.val.val x = -x := flip dim dj k nk kc
  apply ne
  refine ok c.val c.property y (fun x _ => neg x) ?_ (fun x _ => turn x)
    ((moved c.val.val).finrank_le.trans_eq dim)
  rintro _ ⟨x,rfl⟩
  change y.val (x-c.val.val x) ∈ moved c.val.val
  rw [map_sub,neg,map_neg,← neg (y.val x)]
  exact moved_mem _ _

end Paired
namespace Paired
open Subgroup
variable {X Y Z : Type} [Group X] [Group Y] [Group Z]

theorem card_inter [Finite X] (A K : Subgroup X) :
    Nat.card A ≤ K.index * Nat.card (A ⊓ K : Subgroup X) := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero
    (show A.index ≠ 0 from index_ne_zero_of_finite))
  rw [A.index_mul_card,← mul_assoc]
  have h := Nat.mul_le_mul_right (Nat.card (A ⊓ K : Subgroup X))
    (index_inf_le (H:=A) (K:=K))
  rw [index_mul_card] at h
  exact h

theorem card_project (A : Subgroup X) (f : X →* Y) :
    Nat.card A = Nat.card (A.map f) * Nat.card (A ⊓ f.ker : Subgroup X) := by
  have eq := (f.comp A.subtype).ker.index_mul_card
  rw [index_ker,MonoidHom.range_comp,A.range_subtype] at eq
  have h : (f.comp A.subtype).ker.map A.subtype = A ⊓ f.ker := by
    ext x
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨a.property,ha⟩
    rintro ⟨hx,hf⟩
    exact ⟨⟨x,hx⟩,hf,rfl⟩
  rw [← h,card_map_of_injective A.subtype_injective]
  exact eq.symm

theorem projected_kernel (A : Subgroup X) (f : X →* Y) (g : X →* Z)
    (inj : ∀ a b : X, f a = f b → g a = g b → a = b) :
    Nat.card ((A ⊓ f.ker : Subgroup X).map g) = Nat.card (A ⊓ f.ker : Subgroup X) := by
  let K : Subgroup X := A ⊓ f.ker
  have e : Function.Injective (g.comp K.subtype) := by
    intro a b eq
    apply Subtype.ext
    exact inj _ _ ((MonoidHom.mem_ker.mp a.property.2).trans
      (MonoidHom.mem_ker.mp b.property.2).symm) eq
  have c : Nat.card (g.comp K.subtype).range = Nat.card K := Nat.card_range_of_injective e
  rw [MonoidHom.range_comp,K.range_subtype] at c
  exact c

theorem cross_card (A B : Subgroup X) (f : X →* Y) (g : X →* Z)
    (inj : ∀ a b : X, f a = f b → g a = g b → a = b) :
    Nat.card A * Nat.card B =
      (Nat.card (A.map f) * Nat.card ((B ⊓ g.ker : Subgroup X).map f)) *
      (Nat.card ((A ⊓ f.ker : Subgroup X).map g) * Nat.card (B.map g)) := by
  rw [projected_kernel B g f (fun a b h k => inj a b k h),projected_kernel A f g inj,
    card_project A f,card_project B g]
  ac_rfl

end Paired
namespace Paired
open Module Shortest FreeJordan Subgroup
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} {A B : Subgroup G}

theorem descend (ok : Safe G A B) {P Q : Submodule ℚ V} (compl : IsCompl P Q)
    (f : G →* (P ≃ₗ[ℚ] P)) (hf : ∀ t : G, ∀ x : P, (f t x).val = t.val x.val)
    (g : G →* (Q ≃ₗ[ℚ] Q)) (hg : ∀ t : G, ∀ x : Q, (g t x).val = t.val x.val) :
    Safe f.range (A.map f.rangeRestrict)
      ((B ⊓ g.ker : Subgroup G).map f.rangeRestrict) := by
  intro k hk h neg st sq dm
  rw [← map_commutator] at hk
  obtain ⟨a,ha,rfl⟩ := hk
  obtain ⟨b,rfl⟩ := f.rangeRestrict_surjective h
  have sub : a ∈ ⁅A,B⁆ := commutator_mono le_rfl inf_le_left ha
  have ak : a ∈ g.ker :=
    commutator_le_right A g.ker (commutator_mono le_rfl inf_le_right ha)
  have fix (x : Q) : a.val x.val = x.val := by
    rw [← hg,MonoidHom.mem_ker.mp ak]
    rfl
  have range := (Quarter.supported compl (hf a) fix).2
  change ∀ x ∈ moved (f a), (f a) x = -x at neg
  change ∀ x ∈ moved (f a), f b x ∈ moved (f a) at st
  change ∀ x ∈ moved (f a), f b (f b x) = -x at sq
  have e : a = 1 := by
    apply ok a sub b
    · rw [range]
      rintro _ ⟨x,hx,rfl⟩
      change a.val x.val = -x.val
      rw [← hf,neg _ hx]
      rfl
    · rw [range]
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨_,st _ hx,hf _ _⟩
    · rw [range]
      rintro _ ⟨x,hx,rfl⟩
      change b.val (b.val x.val) = -x.val
      rw [← hf,← hf,sq _ hx]
      rfl
    rw [range]
    exact (Submodule.finrank_map_le _ _).trans dm
  rw [e,map_one]

end Paired
namespace Paired
open Module Shortest FreeJordan Subgroup OMA.R_oeis_a085495_R1_H2_R2

def Bound (n : ℕ) : Prop :=
  ∀ V : Type, ∀ [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V],
    finrank ℚ V = n → 1 ≤ n →
    ∀ G : Subgroup (V ≃ₗ[ℚ] V), Finite G → IsPGroup 2 G →
    ∀ A B : Subgroup G, Safe G A B → Nat.card A * Nat.card B ≤ 2^boundExp n * 2^boundExp n

variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    {G : Subgroup (V ≃ₗ[ℚ] V)} [Finite G] {A B : Subgroup G}

theorem split {P Q : Submodule ℚ V} (compl : IsCompl P Q)
    (p : 1 ≤ finrank ℚ P) (q : 1 ≤ finrank ℚ Q)
    (ip : Bound (finrank ℚ P)) (iq : Bound (finrank ℚ Q))
    (pg : IsPGroup 2 G) (ok : Safe G A B)
    (hP : ∀ g ∈ G, ∀ x ∈ P, g x ∈ P) (hQ : ∀ g ∈ G, ∀ x ∈ Q, g x ∈ Q) :
    Nat.card A * Nat.card B ≤
      2^(boundExp (finrank ℚ P) + boundExp (finrank ℚ Q)) *
      2^(boundExp (finrank ℚ P) + boundExp (finrank ℚ Q)) := by
  obtain ⟨f,hf⟩ := restrict_group G P hP
  obtain ⟨g,hg⟩ := restrict_group G Q hQ
  have ff : Finite f.range := (Set.finite_range f).to_subtype
  have fg : Finite g.range := (Set.finite_range g).to_subtype
  have pf := pg.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  have qg := pg.of_surjective g.rangeRestrict g.rangeRestrict_surjective
  have inj : ∀ a b : G, f.rangeRestrict a = f.rangeRestrict b →
      g.rangeRestrict a = g.rangeRestrict b → a = b := by
    intro a b e d
    have u : f a = f b := congrArg Subtype.val e
    have v : g a = g b := congrArg Subtype.val d
    apply Subtype.ext
    ext x
    obtain ⟨⟨x,y⟩,rfl⟩ := (P.prodEquivOfIsCompl Q compl).surjective x
    change a.val (x.val+y.val) = b.val (x.val+y.val)
    rw [map_add,map_add,← hf,← hf,← hg,← hg,u,v]
  have x := ip P rfl p f.range ff pf _ _ (descend ok compl f hf g hg)
  have y := iq Q rfl q g.range fg qg _ _ (reverse (descend (reverse ok) compl.symm g hg f hf))
  rw [cross_card A B f.rangeRestrict g.rangeRestrict inj,
    MonoidHom.ker_rangeRestrict,MonoidHom.ker_rangeRestrict,pow_add]
  convert Nat.mul_le_mul x y using 1
  ac_rfl

end Paired
namespace Paired
open Module Shortest FreeJordan Subgroup OMA.R_oeis_a085495_R1_H2_R2

theorem direct {X : Type} [Group X] [Finite X] (A B : Subgroup X) {t : ℕ}
    (h : Nat.card X ≤ t) : Nat.card A * Nat.card B ≤ t * t :=
  Nat.mul_le_mul ((Nat.card_le_card_of_injective _ A.subtype_injective).trans h)
    ((Nat.card_le_card_of_injective _ B.subtype_injective).trans h)

variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    {G : Subgroup (V ≃ₗ[ℚ] V)} [Finite G] {A B : Subgroup G}

theorem degree_two (dim : finrank ℚ V = 2) (pg : IsPGroup 2 G)
    (ir : ∀ P : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ P, g x ∈ P) → P = ⊥ ∨ P = ⊤)
    (ok : Safe G A B) : Nat.card A * Nat.card B ≤ 2^boundExp 2 * 2^boundExp 2 := by
  have hi := two_induction 2 V dim (by decide) G inferInstance pg
  rw [show 2^(2+padicValNat 2 (Nat.factorial 2)) = 8 by decide +kernel] at hi
  rw [show 2^boundExp 2 = 4 by decide +kernel]
  by_cases lo : Nat.card G ≤ 4
  · exact direct _ _ lo
  have sz : Nat.card G = 8 := by
    obtain ⟨k,h⟩ := pg.exists_card_eq
    have s : k ≤ 3 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (h.ge.trans hi)
    have t : 2 < k := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      ((lt_of_not_ge lo).trans_eq h)
    rw [h,show k = 3 by omega]
    rfl
  refine small_product sz ?_ A B (plane_comm dim sz pg ok)
  intro ab
  obtain ⟨_,dv⟩ := Short.abelian_irreducible (by omega) G ab ir
  rw [dim,sz] at dv
  exact (by decide +kernel : ¬ Nat.totient 8 ∣ 2) dv

theorem primitive {n : ℕ} (dim : finrank ℚ V = n) (lo : 3 ≤ n)
    (pg : IsPGroup 2 G)
    (ir : ∀ P : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ P, g x ∈ P) → P = ⊥ ∨ P = ⊤)
    (pr : ¬ LowRank.HasBlocks G) : Nat.card G ≤ 2^boundExp n := by
  by_cases e : n = 3
  · subst e
    exact (Quarter.primitive_three dim G pg ir pr).trans (by decide +kernel)
  have b := two_primitive_square dim (by omega) G pg ir pr
  apply le_trans _ (square_boundExp (by omega))
  nlinarith

end Paired
namespace Paired
open Module Shortest FreeJordan Subgroup
variable {V : Type} [AddCommGroup V] [Module ℚ V]
    {G H : Subgroup (V ≃ₗ[ℚ] V)} {A B : Subgroup G}

theorem restrict_pair (le : H ≤ G) (ok : Safe G A B) :
    Safe H (A.comap (inclusion le)) (B.comap (inclusion le)) := by
  intro k hk h n s q d
  have sub : (⁅A.comap (inclusion le),B.comap (inclusion le)⁆ : Subgroup H).map
      (inclusion le) ≤ ⁅A,B⁆ := by
    rw [map_commutator]
    exact commutator_mono (map_comap_le _ _) (map_comap_le _ _)
  exact Subtype.ext (congrArg (fun z : G => z.val) (ok _ (sub ⟨_,hk,rfl⟩) (inclusion le h) n s q d))

theorem restrict_card [Finite G] (K : Subgroup G) (A : Subgroup G) :
    Nat.card A ≤ K.index *
      Nat.card (A.comap (inclusion (map_subtype_le K))) := by
  have le := map_subtype_le K
  have e : (A.comap (inclusion le)).map (inclusion le) = A ⊓ K := by
    ext x
    constructor
    · rintro ⟨u,hu,rfl⟩
      refine ⟨hu,?_⟩
      obtain ⟨v,hv,ev⟩ := u.property
      have h : v = inclusion le u := Subtype.ext ev
      exact h ▸ hv
    rintro ⟨ha,hk⟩
    exact ⟨⟨x.val,⟨x,hk,rfl⟩⟩,ha,rfl⟩
  have h := card_inter A K
  rw [← e,card_map_of_injective (inclusion_injective le)] at h
  exact h

end Paired
namespace Paired
open Module Shortest FreeJordan Subgroup OMA.R_oeis_a085495_R1_H2_R2
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    {G : Subgroup (V ≃ₗ[ℚ] V)} [Finite G] {A B : Subgroup G}

theorem half_step {n : ℕ} (hi : 3 ≤ n) (dim : finrank ℚ V = n)
    (ih : ∀ m, m < n → Bound m) (pg : IsPGroup 2 G) (ok : Safe G A B)
    (ir : ∀ P : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ P, g x ∈ P) → P = ⊥ ∨ P = ⊤)
    (im : LowRank.HasBlocks G) : Nat.card A * Nat.card B ≤ 2^boundExp n * 2^boundExp n := by
  obtain ⟨K,idx,U,nb,nt,st⟩ := Quarter.reducible_half pg ir im
  obtain ⟨W,comp,same,sw⟩ := Quarter.split_half K idx ir U nb nt st
  have eq := (Submodule.finrank_add_eq_of_isCompl comp).trans dim
  let H := K.map G.subtype
  have f : Finite H := Finite.of_equiv K (K.equivMapOfInjective _ G.subtype_injective).toEquiv
  have sub : H ≤ G := Subgroup.map_subtype_le K
  have ph := (pg.to_subgroup K).map G.subtype
  have b := split comp (by omega) (by omega) (ih _ (by omega)) (ih _ (by omega))
    ph (restrict_pair sub ok)
    (by rintro _ ⟨g,hg,rfl⟩;exact st g hg)
    (by rintro _ ⟨g,hg,rfl⟩;exact sw g hg)
  rw [same] at b eq
  apply (Nat.mul_le_mul (restrict_card K A) (restrict_card K B)).trans
  rw [mul_mul_mul_comm,idx]
  apply (Nat.mul_le_mul_left (2*2) b).trans
  rw [mul_mul_mul_comm]
  have ar : boundExp (finrank ℚ U) + boundExp (finrank ℚ U) + 1 ≤ boundExp n :=
    (double_boundExp (by omega)).trans_eq (congrArg boundExp eq)
  have v := Nat.pow_le_pow_right (by decide : 0 < 2) ar
  rw [pow_succ'] at v
  exact Nat.mul_le_mul v v

end Paired
namespace Paired
open Module Shortest FreeJordan Subgroup OMA.R_oeis_a085495_R1_H2_R2

theorem induction (n : ℕ) : Bound n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ _ dim pos G fg pg A B ok
    by_cases e : n = 1
    · subst e
      apply direct
      have h := two_induction 1 V dim pos G fg pg
      rw [show (1 + padicValNat 2 (Nat.factorial 1)) = boundExp 1 by decide +kernel] at h
      exact h
    by_cases red : ∀ P : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ P, g x ∈ P) → P = ⊥ ∨ P = ⊤
    · by_cases t : n = 2
      · subst t
        exact degree_two dim pg red ok
      by_cases im : LowRank.HasBlocks G
      · exact half_step (by omega) dim ih pg ok red im
      exact direct _ _ (primitive dim (by omega) pg red im)
    push Not at red
    obtain ⟨P,hP,ne,nt⟩ := red
    obtain ⟨Q,hq,hQ⟩ := invariant_complement G P hP
    have lo := Submodule.one_le_finrank_iff.mpr ne
    have lt := Submodule.finrank_lt nt
    have eq := (Submodule.finrank_add_eq_of_isCompl hq).trans dim
    have b := split hq lo (by omega) (ih _ (by omega)) (ih _ (by omega)) pg ok hP hQ
    have a := Nat.pow_le_pow_right (by decide : 0 < 2)
      ((sum_boundExp _ _).trans_eq (congrArg boundExp eq))
    exact b.trans (Nat.mul_le_mul a a)

variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} [Finite G] {n : ℕ}

theorem two_bound (dim : finrank ℚ V = n) (pos : 1 ≤ n)
    (pg : IsPGroup 2 G) (no : Coupled.Avoid G) : Nat.card G ≤ 2^boundExp n := by
  have ok : Safe G ⊤ ⊤ := by
    intro k _ h neg st sq d
    exact Subtype.ext (no _ k.property _ h.property neg st sq d)
  have b := induction n V dim pos G inferInstance pg ⊤ ⊤ ok
  rw [card_top] at b
  by_contra! lt
  exact b.not_gt (mul_self_lt_mul_self (Nat.zero_le _) lt)

theorem two_part (dim : finrank ℚ V = n) (pos : 1 ≤ n) (no : Coupled.Avoid G) :
    (Nat.card G).factorization 2 ≤ boundExp n := by
  let P : Sylow 2 G := Classical.arbitrary _
  let S := P.toSubgroup
  let H := S.map G.subtype
  have fs : Finite H := Finite.of_equiv S (S.equivMapOfInjective G.subtype G.subtype_injective).toEquiv
  have co : Coupled.Avoid H := fun k hk g hg =>
    no _ (Subgroup.map_subtype_le S hk) _ (Subgroup.map_subtype_le S hg)
  have b := two_bound dim pos (P.isPGroup'.map G.subtype) co
  rw [show Nat.card H = Nat.card S from Subgroup.card_map_of_injective G.subtype_injective,
    show Nat.card S = 2^(Nat.card G).factorization 2 from P.card_eq_multiplicity] at b
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp b

end Paired
namespace Paired
open Module Shortest PrimeMotion FreeJordan
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    {G : Subgroup (V ≃ₗ[ℚ] V)} [Finite G] {n : ℕ}

omit [Finite G] in
theorem third_gap (g : G) (pow : g^3 = 1)
    (hi : 2 < finrank ℚ (moved g.val)) : 3 < finrank ℚ (moved g.val) := by
  by_contra! lo
  let K := CyclotomicField 3 ℚ
  have : IsCyclotomicExtension {3} ℚ K := CyclotomicField.isCyclotomicExtension 3 ℚ
  have : NumberField K := IsCyclotomicExtension.numberField {3} ℚ K
  have : Nontrivial (moved g.val) := finrank_pos_iff.mp (by omega : 0 < finrank ℚ (moved g.val))
  obtain ⟨ρ,_⟩ := field_representation (show g.val^3 = 1 from congrArg G.subtype pow)
    (IsCyclotomicExtension.zeta_spec 3 ℚ K)
  have d : finrank ℚ K = 2 := (IsCyclotomicExtension.Rat.finrank 3 K).trans (by decide +kernel)
  have a := single_copy ρ (by omega)
  omega

theorem extra_two (n : ℕ) : n/2 + boundExp n = mu n 2 := by
  have e := TraceGap.factorial_step n Nat.prime_two
  rw [Nat.factorization_def _ Nat.prime_two,Nat.factorization_def _ Nat.prime_two] at e
  simp only [boundExp,mu,show 2-1 = 1 by rfl,Nat.div_one]
  omega

theorem uniform_dvd (dim : finrank ℚ V = n) (lo : 11 ≤ n)
    (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G] (det : ∀ g ∈ G, LinearEquiv.det g = 1)
    (mx : ∀ K : Subgroup (V ≃ₗ[ℚ] V), Finite K → G ≤ K → G = K)
    (ir : ∀ U : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ U, g x ∈ U) → U = ⊥ ∨ U = ⊤) :
    2^(n/2) * (231 * Nat.card G) ∣ minkowskiNumber n := by
  apply TraceGap.assembly (Nat.mul_pos (by positivity) (Nat.mul_pos (by decide) Nat.card_pos))
  intro p pr
  rw [Nat.factorization_mul (by positivity) (Nat.mul_pos (by decide) Nat.card_pos).ne',
    Finsupp.add_apply,Nat.factorization_mul (by decide) Nat.card_pos.ne',Finsupp.add_apply]
  by_cases even : p = 2
  · subst p
    rw [Nat.factorization_pow_self Nat.prime_two,show (Nat.factorization 231) 2 = 0 by decide +kernel,
      zero_add,← extra_two]
    exact Nat.add_le_add_left (two_part dim (by omega) (Coupled.avoid det mx ir)) _
  have ne : ¬ p ∣ 2^(n/2) := fun d => even ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp
    (pr.dvd_of_dvd_pow d))
  rw [Nat.factorization_eq_zero_of_not_dvd ne,zero_add,add_comm]
  by_cases a : p = 3
  · subst p
    rw [show (Nat.factorization 231) 3 = (Nat.factorial 3).factorization 3 by decide +kernel]
    exact TraceGap.motion_bound dim pr (by omega) (fun g pg ng =>
      third_gap g pg (no_third_plane G det mx ir g pg ng))
  by_cases b : p = 7
  · subst p
    rw [show (Nat.factorization 231) 7 = (Nat.factorial 7).factorization 7 by decide +kernel]
    exact TraceGap.motion_bound dim pr (by omega) (fun g pg ng =>
      lt_of_lt_of_le (by decide : 7 < 12) (seven_motion det mx ir g pg ng))
  by_cases c : p = 11
  · subst p
    rw [show (Nat.factorization 231) 11 = (Nat.factorial 11).factorization 11 by decide +kernel]
    exact TraceGap.motion_bound dim pr (by omega) (fun g pg ng =>
      lt_of_lt_of_le (by decide : 11 < 20) (eleven_motion det mx ir g pg ng))
  have nd : ¬ p ∣ 231 := by
    intro d
    rcases pr.dvd_mul.mp (show p ∣ 3*(7*11) from d) with h|h
    · exact a ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp h)
    rcases pr.dvd_mul.mp h with e|e
    · exact b ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_seven).mp e)
    exact c ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_eleven).mp e)
  rw [Nat.factorization_eq_zero_of_not_dvd nd,add_zero]
  exact minkowski dim (by omega) G pr

end Paired
end

/- TraceEndpoints -/
section
namespace TraceGap
open Module Shortest BinaryPlane
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} [Finite G] {n s p k a : ℕ}

theorem strict_lower (dim : finrank ℚ V = n) (pr : p.Prime)
    (div : n = (p-1)*k)
    (no : ¬ ∃ g : G, g^p = 1 ∧ ∀ x, g.val x = x → x = 0)
    (g : G) (pow : ∃ a : ℕ, g^(p^a) = 1) : -(k:ℚ) < trQ g := by
  obtain ⟨b,hb⟩ := pow
  have eq := prime_formula g (a:=b) pr (by rw [pow_succ,pow_mul,hb,one_pow])
  have pos : (0:ℚ) < ((p-1:ℕ) : ℚ) := by exact_mod_cast Nat.sub_pos_of_lt pr.one_lt
  apply lt_of_mul_lt_mul_left _ pos.le
  rw [mul_neg,← Nat.cast_mul,← div]
  have hi : (finrank ℚ (fixed (g^p).val) : ℚ) ≤ n := by
    exact_mod_cast (fixed (g^p).val).finrank_le.trans_eq dim
  by_cases e : fixed g.val = ⊥
  · have nt : fixed (g^p).val ≠ ⊤ := by
      intro z
      apply no
      refine ⟨g,?_,free_iff.mp e⟩
      exact Subtype.ext (LinearEquiv.ext (fun x => fixed_iff.mp (show x ∈ fixed (g^p).val by
        rw [z];exact Submodule.mem_top)))
    have lt : (finrank ℚ (fixed (g^p).val) : ℚ) < n := by
      exact_mod_cast (Submodule.finrank_lt nt).trans_eq dim
    rw [e,finrank_bot,Nat.cast_zero,mul_zero] at eq
    linarith
  have pl : 0 < (p:ℚ) * finrank ℚ (fixed g.val) :=
    mul_pos (by exact_mod_cast pr.pos)
      (by exact_mod_cast (Submodule.one_le_finrank_iff.mpr e))
  linarith

omit [Finite G] in
theorem nonzero_motion (g : G) (ne : g ≠ 1) : 0 < finrank ℚ (moved g.val) := by
  apply Submodule.one_le_finrank_iff.mpr
  intro e
  apply ne
  apply Subtype.ext
  ext x
  have m := moved_mem g.val x
  rw [e,Submodule.mem_bot] at m
  exact (sub_eq_zero.mp m).symm

theorem zero_gap (pr : p.Prime) : PrimeGap G p 0 :=
  motion_gap pr (fun g _ ne => nonzero_motion g ne)

end TraceGap
namespace TraceGap
open Module Shortest BinaryPlane Ternary
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} [Finite G] {n s p k a : ℕ}

theorem force_free (dim : finrank ℚ V = n) (pr : p.Prime)
    (div : n = (p-1)*k) (le : s ≤ n+k-1) (gap : PrimeGap G p s)
    (test : ¬ p^a * s.factorial ∣ (n+k-1).factorial)
    (dvd : p^a ∣ Nat.card G) :
    ∃ g : G, g^p = 1 ∧ ∀ x, g.val x = x → x = 0 := by
  by_contra no
  have : Fact p.Prime := ⟨pr⟩
  let P := Classical.arbitrary (Sylow p G)
  let S := P.toSubgroup
  have d : p^a ∣ Nat.card S := by
    rw [show Nat.card S = p^(Nat.card G).factorization p from P.card_eq_multiplicity]
    apply Nat.pow_dvd_pow
    have q := (Nat.factorization_le_iff_dvd (pow_pos pr.pos _).ne'
      (Nat.card_pos (α:=G)).ne').mpr dvd p
    rwa [Nat.factorization_pow_self pr] at q
  let r : Representation ℂ S (TensorProduct ℚ ℂ V) :=
    (naturalRep (extend G).range).comp ((extend G).rangeRestrict.comp S.subtype)
  apply test
  apply (Nat.mul_dvd_mul_right d _).trans
  refine factorial_dvd (n:=n) le (Virtual.ofRep r)
    (by rw [Representation.char_one,Module.finrank_baseChange,dim]) ?_
  intro x hx
  have ne : x.val ≠ 1 := fun e => hx (Subtype.ext e)
  obtain ⟨a,ha⟩ := P.isPGroup' x
  have pp : ∃ a : ℕ, x.val^(p^a) = 1 := ⟨a,congrArg S.subtype ha⟩
  have hi := gap _ ne pp
  have lo := strict_lower dim pr div no _ pp
  obtain ⟨z,hz⟩ := int_value x.val
  rw [hz,dim] at hi
  rw [hz] at lo
  have high : z + s < (n : ℤ) := by exact_mod_cast hi
  have low : -(k:ℤ) < z := by exact_mod_cast lo
  refine ⟨((n:ℤ)-z).toNat,by omega,by omega,?_⟩
  change TraceOrbit.tr ((extend G).rangeRestrict x.val) + _ = _
  rw [trace_ext,hz,map_intCast]
  exact_mod_cast (show z + (((n:ℤ)-z).toNat : ℤ) = (n:ℤ) by omega)

end TraceGap
end

/- UniqueInvolution -/
section
namespace LocalOrder
open Module Shortest FreeJordan Subgroup BinaryPlane OMA.R_oeis_a085495_R1_H2_R2

theorem sole_two {X : Type} [Group X] [Finite X] [IsCyclic X] {x y : X}
    (hx : x^2 = 1) (hy : y^2 = 1) (nx : x ≠ 1) (ny : y ≠ 1) : x = y := by
  classical
  let := Fintype.ofFinite X
  by_contra ne
  have sub : ({1,x,y} : Finset X) ⊆ Finset.univ.filter (fun a => a^2 = 1) := by
    intro a ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl <;> simp [hx,hy]
  have b := (Finset.card_le_card sub).trans (IsCyclic.card_pow_eq_one_le (by decide : 0 < 2))
  simp [Ne.symm nx,Ne.symm ny,ne] at b

theorem central_two {X : Type} [Group X] [Finite X] (A : Subgroup X) [A.Normal]
    [IsCyclic A] {x : X} (mem : x ∈ A) (sq : x^2 = 1) (ne : x ≠ 1) : x ∈ center X := by
  apply mem_center_iff.mpr
  intro y
  apply mul_inv_eq_iff_eq_mul.mp
  let h : A := ⟨x,mem⟩
  let f := MulAut.conjNormal (H:=A) y
  have q : h^2 = 1 := Subtype.ext sq
  have n : h ≠ 1 := fun e => ne (congrArg Subtype.val e)
  have m : f h ≠ 1 := fun e => n (f.injective (e.trans (map_one f).symm))
  have e := sole_two (x:=f h) (by rw [← map_pow,q,map_one]) q m n
  exact congrArg A.subtype e

variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} [Finite G] {n : ℕ}

theorem kernel_fix (pos : 0 < finrank ℚ V)
    (ir : ∀ U : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ U, g x ∈ U) → U = ⊥ ∨ U = ⊤)
    (prim : ¬ LowRank.HasBlocks G) (M : Model G n)
    (k : G) (ker : M.action k = 1) (sq : k^2 = 1) (ne : k ≠ 1) :
    fixed k.val = ⊥ := by
  have : IsCyclic M.action.ker :=
    (CyclotomicGap.normal_abelian pos G ir prim M.action.ker inferInstance M.commute).1
  have ce := central_two M.action.ker (MonoidHom.mem_ker.mpr ker) sq ne
  have inv : ∀ h ∈ G, ∀ x ∈ fixed k.val, h x ∈ fixed k.val := by
    intro h hh x hx
    rw [fixed_iff] at hx ⊢
    let u : G := ⟨h,hh⟩
    change (k*u).val x = _
    rw [← mem_center_iff.mp ce u]
    change h (k.val x) = _
    rw [hx]
  exact (ir _ inv).resolve_right (fun t => by
    apply ne
    exact Subtype.ext (LinearEquiv.ext fun x => fixed_iff.mp (by rw [t];exact Submodule.mem_top)))

end LocalOrder
end

/- ColorInvolution -/
section
namespace LocalOrder
open Module Shortest FreeJordan Subgroup BinaryPlane PrimeMotion OMA.R_oeis_a085495_R1_H2_R2
variable {V : Type} [AddCommGroup V] [Module ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} {n m : ℕ}

theorem even_color (M : Model G n) (g k : G) (odd : Odd m) (pow : g^m = 1)
    (fix : ∀ v ∈ moved g.val, k.val v = v)
    (neg : ∀ v ∈ fixed g.val, k.val v = -v) :
    M.action k = 1 := by
  apply LinearEquiv.ext
  intro v
  obtain ⟨x,rfl⟩ := M.onto v
  change M.action k (M.col x) = M.col x
  rw [← M.act,← sub_eq_zero,← map_sub]
  let D := M.onL k - LinearMap.id
  let a : ℕ → M.L := fun i => M.onL (g^i) x
  have step (i : ℕ) : M.onL g (a i) = a (i+1) := by
    unfold a
    rw [pow_succ']
    rfl
  have terminal : a m = a 0 := by unfold a;rw [pow,pow_zero]
  have c (i : ℕ) : D (a i) = D x := by
    induction i with
    | zero => unfold a;rw [pow_zero];rfl
    | succ i ih =>
      rw [← step,← ih,eq_comm,← sub_eq_zero,← map_sub]
      apply Subtype.ext
      change k.val ((a i).val - g.val (a i).val) - ((a i).val - g.val (a i).val) = 0
      rw [fix _ (moved_mem _ _),sub_self]
  let y := ∑ i ∈ Finset.range m, a i
  have fy : y.val ∈ fixed g.val := by
    have e : M.onL g y = y := by
      unfold y
      rw [map_sum]
      simp only [step]
      have h := Finset.sum_range_succ' a m
      rw [Finset.sum_range_succ,terminal] at h
      exact (add_right_cancel h).symm
    exact fixed_iff.mpr (congrArg Subtype.val e)
  have u : M.col (D y) = 0 := by
    have e : M.onL k y = -y := Subtype.ext (neg _ fy)
    change M.col (M.onL k y - y) = 0
    rw [e,sub_eq_add_neg,map_add,twiceV]
  unfold y at u
  rw [map_sum] at u
  simp only [c,Finset.sum_const,Finset.card_range,map_nsmul] at u
  obtain ⟨j,hj⟩ := odd
  rw [hj,add_smul,one_smul,mul_smul,two_smul,twiceV,zero_add] at u
  exact u

end LocalOrder
end

/- PlaneKernel -/
section
namespace LocalOrder
open Module Shortest FreeJordan Subgroup BinaryPlane PrimeMotion Quarter OMA.R_oeis_a085495_R1_H2_R2
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} [Finite G] {m : ℕ}

theorem plane_kernel
    (det : ∀ g ∈ G, LinearEquiv.det g = 1)
    (mx : ∀ K : Subgroup (V ≃ₗ[ℚ] V), Finite K → G ≤ K → G = K)
    (ir : ∀ U : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ U, g x ∈ U) → U = ⊥ ∨ U = ⊤)
    (prim : ¬ LowRank.HasBlocks G)
    (g : G) (ne : g.val ≠ 1) (odd : Odd m) (pow : g^m = 1)
    (dim : finrank ℚ (moved g.val) + 2 = finrank ℚ V)
    (A : Subgroup G) (cg : ∀ x ∈ A, x*g = g*x)
    (fix : ∀ x ∈ A, ∀ v ∈ moved g.val, x.val v = v) : Nat.card A ∣ 1 := by
  have pos : 0 < finrank ℚ V := by omega
  obtain ⟨Q⟩ := exists_shell rfl pos G
  obtain ⟨M⟩ := shell_model Q rfl ir
  let U := fixed g.val
  let W := moved g.val
  have compl : IsCompl U W := complementary Q g
  have sum := Submodule.finrank_add_eq_of_isCompl compl
  have size : finrank ℚ U = 2 := by change finrank ℚ W + 2 = _ at dim;omega
  have card := pointwise_two det mx ir W dim A fix
  have : Subsingleton A := by
    suffices h : ∀ a : A, a = 1 from ⟨fun x y => (h x).trans (h y).symm⟩
    intro a
    by_contra an
    let k := a.val
    have kn : k ≠ 1 := fun e => an (Subtype.ext e)
    have sq : k^2 = 1 := congrArg A.subtype
      (orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_natCard a).trans card))
    let H := A.map G.subtype
    have sub : H ≤ G := Subgroup.map_subtype_le A
    have inv : ∀ h ∈ H, ∀ v ∈ U, h v ∈ U := by
      rintro _ ⟨x,hx,rfl⟩ v hv
      have e : x.val (g.val v) = g.val (x.val v) :=
        congrArg (fun t : G => t.val v) (cg x hx)
      rw [fixed_iff.mp hv] at e
      exact fixed_iff.mpr e.symm
    obtain ⟨f,hf⟩ := restrict_group H U inv
    have : Finite H := Finite.of_equiv A (A.equivMapOfInjective _ G.subtype_injective).toEquiv
    have : Finite f.range := (Set.finite_range f).to_subtype
    have det' : ∀ h ∈ f.range, LinearEquiv.det h = 1 := by
      rintro _ ⟨x,rfl⟩
      have fx (w : W) : x.val w.val = w.val := by
        obtain ⟨u,hu,e⟩ := x.property
        rw [← e]
        exact fix u hu _ w.property
      have eq := (supported compl (hf x) fx).1
      rw [← block_det (U.prodEquivOfIsCompl W compl) (f x),← eq]
      exact det _ (sub x.property)
    let y : H := ⟨k.val,⟨k,a.property,rfl⟩⟩
    let b := f.rangeRestrict y
    have bs : b^2 = 1 := by
      have ys : y^2 = 1 := Subtype.ext (congrArg G.subtype sq)
      unfold b
      rw [← map_pow,ys,map_one]
    have bn : b ≠ 1 := by
      intro e
      apply kn
      apply Subtype.ext
      ext v
      obtain ⟨⟨u,w⟩,rfl⟩ := (U.prodEquivOfIsCompl W compl).surjective v
      have h : k.val u.val = u.val := (hf y u).symm.trans
        (congrArg (fun t : f.range => (t.val u).val) e)
      change k.val (u.val+w.val) = u.val+w.val
      rw [map_add,h,fix _ a.property _ w.property]
    have neg (v : V) (hv : v ∈ U) : k.val v = -v := by
      let u : U := ⟨v,hv⟩
      exact (hf y u).symm.trans (congrArg Subtype.val (Paired.flip size det' b bn bs u))
    have ker := even_color M g k odd pow (fix _ a.property) neg
    have z := kernel_fix pos ir prim M k ker sq kn
    apply ne
    ext v
    have h : v - g.val v ∈ fixed k.val := fixed_iff.mpr (fix _ a.property _ (moved_mem _ _))
    rw [z,Submodule.mem_bot,sub_eq_zero] at h
    exact h.symm
  rw [Nat.card_unique]

end LocalOrder
end

/- TwentyThreeNormalizer -/
section
namespace LocalOrder
open Subgroup

theorem inverting {G : Type} [Group G] [Finite G] {p : ℕ} [pr : Fact p.Prime]
    (size : Nat.card G = p) (a : MulAut G) (sq : a^2 = 1) (ne : a ≠ 1)
    (x : G) : a x = x⁻¹ := by
  have : IsCyclic G := isCyclic_of_prime_card size
  let y := a x * x
  have fix : a y = y := by
    have e : a (a x) = x := congrArg (fun z : MulAut G => z x) sq
    unfold y
    rw [map_mul,e,(IsCyclic.isMulCommutative (α:=G)).is_comm.comm]
  apply eq_inv_of_mul_eq_one_left
  by_contra ny
  have top : zpowers y = ⊤ := zpowers_eq_top_of_prime_card size (g:=y) ny
  apply ne
  apply MulEquiv.ext
  intro t
  obtain ⟨i,rfl⟩ := Subgroup.mem_zpowers_iff.mp (show t ∈ zpowers y from top.symm ▸ Subgroup.mem_top _)
  rw [map_zpow,fix]
  rfl

theorem no_inverse_test {G : Type} [Group G] [Finite G] {p d : ℕ} [pr : Fact p.Prime]
    (eq : p = 23) (no : ∀ g : G, orderOf g = p → ∀ h : G, h*g*h⁻¹ ≠ g⁻¹)
    (dv : p ∣ Nat.card G) (simple : ¬ p^2 ∣ Nat.card G)
    (control : ∀ g : G, orderOf g = p → ∀ C : Subgroup G, g ∈ C →
      (∀ x ∈ C, x * g = g * x) → Nat.card C ∣ p * d) :
    ∃ t : ℕ, t ∣ d*11 ∧ Nat.card G/p ≡ t [MOD p] := by
  obtain ⟨P⟩ := Sylow.nonempty (p:=p) (G:=G)
  have e : (Nat.card G).factorization p = 1 := by
    have iff (k : ℕ) : p^k ∣ Nat.card G ↔ k ≤ (Nat.card G).factorization p := (Nat.Prime.pow_dvd_iff_le_factorization pr.out
      (Nat.card_pos (α:=G)).ne')
    have one := (iff 1).mp (by rw [pow_one];exact dv)
    have two := mt (iff 2).mpr simple
    omega
  let S : Subgroup G := P.toSubgroup
  have sz : Nat.card S = p := by rw [show Nat.card S = _ from P.card_eq_multiplicity,e,pow_one]
  let N := normalizer (S : Set G)
  let U := S.subgroupOf N
  have le : S ≤ N := le_normalizer
  have usz : Nat.card U = p := (Nat.card_congr (subgroupOfEquivOfLe le).toEquiv).trans sz
  have : U.Normal := normal_subgroupOf_of_le_normalizer le_rfl
  have : IsCyclic U := isCyclic_of_prime_card usz
  let f := MulAut.conjNormal (H:=U)
  let C := f.ker.map N.subtype
  obtain ⟨g,ord⟩ := exists_prime_orderOf_dvd_card' p (show p ∣ Nat.card U by rw [usz])
  have og : orderOf g.val.val = p := by rw [Subgroup.orderOf_coe,Subgroup.orderOf_coe,ord]
  have mem : g.val.val ∈ C := by
    refine ⟨g.val,MonoidHom.mem_ker.mpr ?_,rfl⟩
    ext h
    have t : g*h = h*g := (IsCyclic.isMulCommutative (α:=U)).is_comm.comm g h
    have m := congrArg U.subtype t
    change g.val * h.val = h.val * g.val at m
    apply congrArg Subtype.val
    change g.val * h.val * g.val⁻¹ = h.val
    rw [m,mul_inv_cancel_right]
  have comm : ∀ x ∈ C, x * g.val.val = g.val.val * x := by
    rintro _ ⟨x,hx,rfl⟩
    have h : f x = 1 := MonoidHom.mem_ker.mp hx
    have i : x*g.val*x⁻¹ = g.val := congrArg (fun t : MulAut U => (t g).val) h
    exact congrArg N.subtype (mul_inv_eq_iff_eq_mul.mp i)
  have cd := control _ og C mem comm
  rw [show Nat.card C = Nat.card f.ker from Subgroup.card_map_of_injective N.subtype_injective] at cd
  have nd : Nat.card N ∣ p * (d * 11) := by
    rw [← f.ker.card_mul_index,index_ker,← mul_assoc]
    apply Nat.mul_dvd_mul cd
    have z := Subgroup.card_subgroup_dvd_card f.range
    have q : Nat.card (MulAut U) = 22 := by
      rw [IsCyclic.card_mulAut,usz,Nat.totient_prime pr.out,eq]
    rw [q] at z
    have ndv : ¬ 2 ∣ Nat.card f.range := by
      intro dv2
      obtain ⟨a,ha⟩ := exists_prime_orderOf_dvd_card' 2 dv2
      obtain ⟨sq,ne⟩ := orderOf_eq_prime_iff.mp ha
      have i := inverting usz a.val (congrArg f.range.subtype sq)
        (fun e => ne (Subtype.ext e)) g
      obtain ⟨h,hh⟩ := a.property
      rw [← hh] at i
      exact no _ og h.val (congrArg (fun v : U => v.val.val) i)
    exact (Nat.coprime_comm.mp (Nat.prime_two.coprime_iff_not_dvd.mpr ndv)).dvd_of_dvd_mul_left
      (show Nat.card f.range ∣ 2 * 11 from z)
  have pn : p ∣ Nat.card N := usz ▸ Subgroup.card_subgroup_dvd_card U
  obtain ⟨t,ht⟩ := pn
  refine ⟨t,(Nat.mul_dvd_mul_iff_left pr.out.pos).mp (ht ▸ nd),?_⟩
  have count : N.index ≡ 1 [MOD p] := by
    rw [show N.index = _ from P.card_eq_index_normalizer.symm]
    exact card_sylow_modEq_one p G
  rw [← N.card_mul_index,ht,mul_assoc,Nat.mul_div_cancel_left _ pr.out.pos]
  simpa using count.mul_left t

end LocalOrder
namespace LocalOrder
open Module Subgroup Shortest BinaryPlane PrimeMotion OMA.R_oeis_a085495_R1_H2_R2
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} [Finite G]

theorem plane_central {p : ℕ} [pr : Fact p.Prime]
    (small : finrank ℚ V < 2*(p-1)) (eq : p-1+2 = finrank ℚ V) (odd : Odd p)
    (det : ∀ g ∈ G, LinearEquiv.det g = 1)
    (mx : ∀ K : Subgroup (V ≃ₗ[ℚ] V), Finite K → G ≤ K → G = K)
    (ir : ∀ U : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ U, g x ∈ U) → U = ⊥ ∨ U = ⊤)
    (prim : ¬ LowRank.HasBlocks G)
    (g : G) (ord : orderOf g = p) (C : Subgroup G) (mem : g ∈ C)
    (comm : ∀ x ∈ C, x*g = g*x) :
    Nat.card C ∣ p*2 := by
  have pg : g^p = 1 := by rw [← ord,pow_orderOf_eq_one]
  have ne : g.val ≠ 1 := by
    intro e
    rw [show g = 1 from Subtype.ext e,orderOf_one] at ord
    exact pr.out.ne_one ord.symm
  let W := moved g.val
  have sz : finrank ℚ W = p-1 := prime_rank (show g.val^p = 1 from congrArg G.subtype pg) ne small
  obtain ⟨Q⟩ := exists_shell rfl (show 0 < finrank ℚ V by
    have := pr.out.two_le;omega) G
  have inv : ∀ h ∈ C.map G.subtype, ∀ v ∈ W, h v ∈ W := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,rfl⟩
    have e : x.val (g.val y) = g.val (x.val y) := congrArg
      (fun z : G => z.val y) (comm _ hx)
    change x.val (y - g.val y) ∈ W
    rw [map_sub,e]
    exact moved_mem _ _
  obtain ⟨a,ha⟩ := restrict_group _ W inv
  let f := a.comp (C.equivMapOfInjective G.subtype G.subtype_injective).toMonoidHom
  have hf (x : C) (w : W) : (f x w).val = x.val.val w.val := ha _ _
  have ffin : Finite f.range := (Set.finite_range f).to_subtype
  let u : C := ⟨g,mem⟩
  let v := f.rangeRestrict u
  have pv : v^p = 1 := by
    unfold v
    rw [← map_pow,show u^p = 1 from Subtype.ext pg,map_one]
  have free (x : W) (fix : v.val x = x) : x = 0 := by
    have h : g.val x.val = x.val := (hf u x).symm.trans (congrArg Subtype.val fix)
    exact Subtype.ext (Submodule.disjoint_def.mp (perp_disjoint Q g) x.val
      (fixed_iff.mpr h) x.property)
  have cm : ∀ x ∈ f.range, x*v.val = v.val*x := by
    rintro _ ⟨h,rfl⟩
    change f h * f u = f u * f h
    rw [← map_mul,← map_mul,show h*u = u*h from Subtype.ext (comm _ h.property)]
  have left := image_order sz f.range v pv free cm
  have right : Nat.card f.ker ∣ 1 := by
    rw [← Subgroup.card_map_of_injective (K:=f.ker) C.subtype_injective]
    apply plane_kernel det mx ir prim g ne odd pg (show finrank ℚ W + 2 = _ by omega)
    · rintro _ ⟨x,_,rfl⟩
      exact comm x.val x.property
    rintro _ ⟨x,hx,rfl⟩ y hy
    have t := hf x ⟨y,hy⟩
    rw [MonoidHom.mem_ker.mp hx] at t
    exact t.symm
  rw [← f.ker.index_mul_card,index_ker]
  simpa using Nat.mul_dvd_mul left right

theorem twenty_three_test (dim : finrank ℚ V = 24)
    (det : ∀ g ∈ G, LinearEquiv.det g = 1)
    (mx : ∀ K : Subgroup (V ≃ₗ[ℚ] V), Finite K → G ≤ K → G = K)
    (ir : ∀ U : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ U, g x ∈ U) → U = ⊥ ∨ U = ⊤)
    (prim : ¬ LowRank.HasBlocks G)
    (no : ∀ g : G, orderOf g = 23 → ∀ h : G, h*g*h⁻¹ ≠ g⁻¹)
    (dv : 23 ∣ Nat.card G) (simple : ¬ 23^2 ∣ Nat.card G) :
    ∃ t : ℕ, t ∣ 22 ∧ Nat.card G/23 ≡ t [MOD 23] := by
  have : Fact (Nat.Prime 23) := ⟨by decide⟩
  exact no_inverse_test (d:=2) rfl no dv simple
    (plane_central (by omega) (by omega) (by decide) det mx ir prim)

end LocalOrder
namespace LocalOrder
open FreeJordan BinaryPlane

set_option maxRecDepth 22000 in
set_option maxHeartbeats 2200000 in
theorem rank24_arithmetic {x : ℕ} (full : 2^(24/2) * (231*x) ∣ minkowskiNumber 24)
    (nineteen : ¬ 19 ∣ x)
    (norm : 23 ∣ x → ¬ 23^2 ∣ x → ∃ t : ℕ, t ∣ 22 ∧ x/23 ≡ t [MOD 23]) :
    x ≤ 2400761264475012763484160000000 := by
  have f : x ∣ 19 * 14404567586850076580904960000000 :=
    (Nat.dvd_div_of_mul_dvd (Nat.dvd_div_of_mul_dvd full)).trans (by decide +kernel)
  have a : x ∣ 14404567586850076580904960000000 := remove_prime (by decide : Nat.Prime 19) nineteen f
  by_contra! big
  obtain ⟨k,e⟩ := a
  have l : k < 6 := by
    by_contra! h
    have r := Nat.mul_le_mul_left x h
    omega
  have c : x = 14404567586850076580904960000000 ∨
      x = 7202283793425038290452480000000 ∨
      x = 4801522528950025526968320000000 ∨
      x = 3601141896712519145226240000000 ∨
      x = 2880913517370015316180992000000 := by
    interval_cases k <;> omega
  have test : ∀ i : Fin 23, i.val ∣ 22 →
      ¬ 14404567586850076580904960000000/23 ≡ i.val [MOD 23] ∧
      ¬ 7202283793425038290452480000000/23 ≡ i.val [MOD 23] ∧
      ¬ 4801522528950025526968320000000/23 ≡ i.val [MOD 23] ∧
      ¬ 3601141896712519145226240000000/23 ≡ i.val [MOD 23] ∧
      ¬ 2880913517370015316180992000000/23 ≡ i.val [MOD 23] := by decide +kernel
  obtain ⟨t,ht,r⟩ := norm (by rcases c with h|h|h|h|h <;> rw [h] <;> decide)
    (by rcases c with h|h|h|h|h <;> rw [h] <;> decide)
  have le := Nat.le_of_dvd (by decide : 0 < 22) ht
  obtain ⟨a,b,d,e,f⟩ := test ⟨t,by omega⟩ ht
  rcases c with h|h|h|h|h <;> rw [h] at r
  · exact a r
  · exact b r
  · exact d r
  · exact e r
  exact f r

end LocalOrder
namespace PrimeMotion
open Module
variable {W : Type} [AddCommGroup W] [Module ℚ W]

theorem integer_det (J : Submodule ℤ W) [Module.Finite ℤ J]
    (full : Submodule.span ℚ (J : Set W) = ⊤)
    (T : Module.End ℚ W) (F : Module.End ℤ J) (act : ∀ x : J, (F x).val = T x.val) :
    ((LinearMap.det F : ℤ) : ℚ) = LinearMap.det T := by
  classical
  have : Module.IsTorsionFree ℤ W := Module.IsTorsionFree.trans ℚ
  have : Module.Free ℤ J := Module.free_of_finite_type_torsion_free'
  let b := Module.finBasis ℤ J
  have li : LinearIndependent ℚ (J.subtype ∘ b) :=
    (LinearIndependent.iff_fractionRing ℤ ℚ).mp
      (b.linearIndependent.map' J.subtype J.ker_subtype)
  have sp : ⊤ ≤ Submodule.span ℚ (Set.range (J.subtype ∘ b)) := by
    rw [← full]
    apply Submodule.span_le.mpr
    intro x hx
    have h : (⟨x,hx⟩ : J) ∈ Submodule.span ℤ (Set.range b) := by rw [b.span_eq];exact Submodule.mem_top
    have m : x ∈ (Submodule.span ℤ (Set.range b)).map J.subtype := ⟨_,h,rfl⟩
    rw [Submodule.map_span,← Set.range_comp] at m
    exact Submodule.span_le_restrictScalars ℤ ℚ _ m
  let B := Basis.mk li sp
  have co (i) : B i = (b i).val := Basis.mk_apply li sp i
  have rep (x : J) (i) : B.repr x.val i = (b.repr x i : ℚ) := by
    have h : x.val = ∑ j, b.repr x j • B j := by
      simp_rw [co]
      exact (congrArg J.subtype (b.sum_repr x)).symm.trans (by rw [map_sum];simp)
    rw [h,map_sum,Finsupp.finsetSum_apply]
    simp [Finsupp.single_apply]
  rw [← LinearMap.det_toMatrix b,← LinearMap.det_toMatrix B]
  change (Int.castRingHom ℚ) _ = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  rw [RingHom.mapMatrix_apply,Matrix.map_apply,LinearMap.toMatrix_apply,
      LinearMap.toMatrix_apply,co,← act,rep]
  rfl

theorem lattice_index (J : Submodule ℤ W) [Module.Finite ℤ J]
    (full : Submodule.span ℚ (J : Set W) = ⊤)
    (T : Module.End ℚ W) (F : Module.End ℤ J) (act : ∀ x : J, (F x).val = T x.val)
    (inj : Function.Injective T) {p : ℕ} (det : LinearMap.det T = (p : ℚ)) :
    Nat.card (J ⧸ F.range) = p := by
  have : Module.IsTorsionFree ℤ W := Module.IsTorsionFree.trans ℚ
  have : Module.Free ℤ J := Module.free_of_finite_type_torsion_free'
  have fi : Function.Injective F := by
    intro x y h
    exact Subtype.ext (inj ((act x).symm.trans ((congrArg Subtype.val h).trans (act y))))
  have d : LinearMap.det F = (p : ℤ) := by
    exact_mod_cast (integer_det J full T F act).trans det
  have e := Submodule.natAbs_det_equiv F.range (LinearEquiv.ofInjective F fi)
  change (LinearMap.det F).natAbs = _ at e
  rw [← e,d,Int.natAbs_natCast]

end PrimeMotion
namespace PrimeMotion
open Module

theorem signed_generator {L : Type} [AddCommGroup L] {p : ℕ} [hp : Fact p.Prime]
    (odd : p ≠ 2) (N : Submodule ℤ L) (card : Nat.card (L ⧸ N) = p)
    (T : L →ₗ[ℤ] L) (sq : ∀ x, T (T x) = x) :
    ∃ y : L, y ≠ 0 ∧ (T y = y ∨ T y = -y) ∧
      ∀ x : L, ∃ a : ℤ, x - a • y ∈ N := by
  have : Finite (L ⧸ N) := Nat.finite_of_card_ne_zero (by rw [card];exact hp.out.ne_zero)
  have : Nontrivial (L ⧸ N) := by
    by_contra! h
    rw [Nat.card_unique] at card
    exact hp.out.ne_one card.symm
  obtain ⟨v,nv⟩ := exists_ne (0 : L ⧸ N)
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective N v
  change N.mkQ x ≠ 0 at nv
  have aux : ∃ y, N.mkQ y ≠ 0 ∧ (T y = y ∨ T y = -y) := by
    by_cases ne : N.mkQ (x + T x) ≠ 0
    · exact ⟨_,ne,Or.inl (by rw [map_add,sq,add_comm])⟩
    refine ⟨x - T x,?_,Or.inr (by rw [map_sub,sq,neg_sub])⟩
    intro h
    have e := not_ne_iff.mp ne
    rw [map_sub,sub_eq_zero] at h
    rw [map_add,← h,← two_nsmul] at e
    have d := addOrderOf_dvd_natCard (N.mkQ x)
    rw [card] at d
    have o := (Nat.dvd_prime hp.out |>.mp d).resolve_left
      (fun f => nv (by simpa only [f,one_smul] using addOrderOf_nsmul_eq_zero (N.mkQ x)))
    exact odd ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp
      (o ▸ (addOrderOf_dvd_iff_nsmul_eq_zero.mpr e)))
  obtain ⟨y,ny,sign⟩ := aux
  refine ⟨y,fun e => ny (by rw [e,map_zero]),sign,?_⟩
  intro z
  have top := zmultiples_eq_top_of_prime_card card ny
  obtain ⟨a,ha⟩ := AddSubgroup.mem_zmultiples_iff.mp
    (show N.mkQ z ∈ AddSubgroup.zmultiples (N.mkQ y) from top.symm ▸ AddSubgroup.mem_top _)
  refine ⟨a,(Submodule.Quotient.mk_eq_zero N).mp ?_⟩
  change N.mkQ (z - a • y) = 0
  rw [map_sub,map_zsmul,ha,sub_self]

end PrimeMotion
namespace PrimeMotion
open Module Shortest BinaryPlane
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} {n : ℕ} (Q : Shell G n)

theorem projected
    (ir : ∀ U : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ U, g x ∈ U) → U = ⊥ ∨ U = ⊤)
    (g : G) :
    ∃ J : Submodule ℤ (moved g.val), Module.Finite ℤ J ∧
      Submodule.span ℚ (J : Set (moved g.val)) = ⊤ ∧
      (∀ v ∈ J, step g.val v ∈ J) ∧
      (∀ x ∈ Q.S, ∃ v ∈ J, x - v.val ∈ fixed g.val) ∧
      (∀ v ∈ J, g.val v.val - v.val ∈ Q.L) ∧
      (∀ h : G, (∀ u ∈ fixed g.val, h.val u ∈ fixed g.val) →
        ∀ v ∈ J, ∀ w : moved g.val, w.val = h.val v.val → w ∈ J) := by
  obtain ⟨P,range,rest,comm⟩ := projection Q g
  let W := moved g.val
  let R := P.codRestrict W range
  let L := Submodule.span ℤ Q.S
  let J := L.map (R.restrictScalars ℤ)
  have fin : Module.Finite ℤ L := Module.Finite.span_of_finite ℤ Q.finite
  have proj (x : V) (hx : x ∈ Q.S) : R x ∈ J := ⟨x,Submodule.subset_span hx,rfl⟩
  have uniq (x : V) (v : W) (e : x - v.val ∈ fixed g.val) : R x = v := by
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply Submodule.disjoint_def.mp (perp_disjoint Q g)
    · change P x - v.val ∈ _
      simpa using (fixed g.val).sub_mem e (rest x)
    exact W.sub_mem (R x).property v.property
  refine ⟨J,Module.Finite.map _ _,?_,?_,?_,?_,?_⟩
  · have top : Submodule.span ℚ Q.S = ⊤ := by
      have hS : G ≤ symmetries Q.S := fun _ hg => symmetry Q.finite fun _ => Q.act ⟨_,hg⟩
      rcases ir _ (span_stable G hS) with b|t
      · obtain ⟨v,hv⟩ := Q.nonempty
        have h : v ∈ Submodule.span ℚ Q.S := Submodule.subset_span hv
        rw [b,Submodule.mem_bot] at h
        exact (Q.ne hv h).elim
      exact t
    have le : Submodule.span ℚ Q.S ≤ (Submodule.span ℚ (J : Set W)).comap R :=
      Submodule.span_le.mpr (fun x hx => Submodule.subset_span (proj x hx))
    rw [top] at le
    apply top_unique
    intro v _
    have h : R v.val ∈ Submodule.span ℚ (J : Set W) := le Submodule.mem_top
    rwa [uniq v.val v (by rw [sub_self];exact Submodule.zero_mem _)] at h
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨g.val x,integral_span Q g x hx,Subtype.ext (comm x)⟩
  · exact fun x hx => ⟨R x,proj x hx,rest x⟩
  · rintro _ ⟨x,hx,rfl⟩
    have e := fixed_iff.mp (rest x)
    rw [map_sub] at e
    change g.val (P x) - P x ∈ Q.L
    have h : g.val (P x) - P x = g.val x - x := by
      calc
        _ = (g.val x - P x) - (g.val x - g.val (P x)) := by abel
        _ = _ := by rw [e];abel
    rw [h]
    exact Submodule.span_le.mpr (fun x hx => hx.1) (L.sub_mem (integral_span Q g x hx) hx)
  rintro h inv _ ⟨x,hx,rfl⟩ w eq
  refine ⟨h.val x,integral_span Q h x hx,uniq (h.val x) w ?_⟩
  rw [eq,← map_sub]
  exact inv _ (rest x)

end PrimeMotion
namespace PrimeMotion
open Module Shortest Equiv IsCyclotomicExtension NumberField

theorem rev_18 : Perm.sign (Fin.revPerm (n:=18)) = -1 := by
  have h : (Fin.revPerm (n:=18)) =
      swap 0 17 * swap 1 16 * swap 2 15 * swap 3 14 * swap 4 13 * swap 5 12 * swap 6 11 * swap 7 10 * swap 8 9 := by
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl
  rw [h,map_mul,map_mul,map_mul,map_mul,map_mul,map_mul,map_mul,map_mul,
    Perm.sign_swap (by decide : (0:Fin 18) ≠ 17),
    Perm.sign_swap (by decide : (1:Fin 18) ≠ 16),
    Perm.sign_swap (by decide : (2:Fin 18) ≠ 15),
    Perm.sign_swap (by decide : (3:Fin 18) ≠ 14),
    Perm.sign_swap (by decide : (4:Fin 18) ≠ 13),
    Perm.sign_swap (by decide : (5:Fin 18) ≠ 12),
    Perm.sign_swap (by decide : (6:Fin 18) ≠ 11),
    Perm.sign_swap (by decide : (7:Fin 18) ≠ 10),
    Perm.sign_swap (by decide : (8:Fin 18) ≠ 9)]
  simp

theorem rev_22 : Perm.sign (Fin.revPerm (n:=22)) = -1 := by
  have h : (Fin.revPerm (n:=22)) =
      swap 0 21 * swap 1 20 * swap 2 19 * swap 3 18 * swap 4 17 * swap 5 16 * swap 6 15 * swap 7 14 * swap 8 13 * swap 9 12 * swap 10 11 := by
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl
  rw [h,map_mul,map_mul,map_mul,map_mul,map_mul,map_mul,map_mul,map_mul,map_mul,map_mul,
    Perm.sign_swap (by decide : (0:Fin 22) ≠ 21),
    Perm.sign_swap (by decide : (1:Fin 22) ≠ 20),
    Perm.sign_swap (by decide : (2:Fin 22) ≠ 19),
    Perm.sign_swap (by decide : (3:Fin 22) ≠ 18),
    Perm.sign_swap (by decide : (4:Fin 22) ≠ 17),
    Perm.sign_swap (by decide : (5:Fin 22) ≠ 16),
    Perm.sign_swap (by decide : (6:Fin 22) ≠ 15),
    Perm.sign_swap (by decide : (7:Fin 22) ≠ 14),
    Perm.sign_swap (by decide : (8:Fin 22) ≠ 13),
    Perm.sign_swap (by decide : (9:Fin 22) ≠ 12),
    Perm.sign_swap (by decide : (10:Fin 22) ≠ 11)]
  simp

variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {p : ℕ} [pr : Fact p.Prime]

theorem orbit_basis {a : V ≃ₗ[ℚ] V} (pow : a^p = 1) (dim : finrank ℚ (moved a) = p-1)
    (y : moved a) (ny : y ≠ 0) :
    ∃ (d : ℕ) (b : Basis (Fin d) ℚ (moved a)),
      d+1 = p ∧ ∀ i, (b i).val = (a^(i.val+1)) y.val := by
  let j : ℕ+ := ⟨p,pr.out.pos⟩
  let K := CyclotomicField j ℚ
  have : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension j ℚ
  have : NumberField K := IsCyclotomicExtension.numberField {p} ℚ K
  have hz := zeta_spec p ℚ K
  have : Nontrivial (moved a) := ⟨y,0,ny⟩
  obtain ⟨ρ,eq⟩ := field_representation pow hz
  have size : finrank ℚ K = p-1 :=
    (IsCyclotomicExtension.Rat.finrank p K).trans (Nat.totient_prime pr.out)
  obtain ⟨f,hf⟩ := identify ρ (by have := pr.out.two_le;omega)
  obtain ⟨t,rfl⟩ := f.surjective y
  have nt : t ≠ 0 := fun e => ny (by rw [e,map_zero])
  exact coordinate_basis hz f (fun b => by rw [hf,eq];rfl) nt

omit [FiniteDimensional ℚ V] in
theorem reflects {a : V ≃ₗ[ℚ] V} {d : ℕ}
    (pow : a^(d+1) = 1) (A : Module.End ℚ (moved a)) (y : moved a)
    (fix : A y = y) (anti : ∀ v, step a (A (step a v)) = A v)
    (b : Basis (Fin d) ℚ (moved a)) (label : ∀ i, (b i).val = (a^(i.val+1)) y.val) :
    (mirror b).toLinearMap = A := by
  have act (k : ℕ) (v : moved a) : (a^k) (A ((step a^k) v)).val = (A v).val := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ,pow_succ']
      change (a^k) (step a (A (step a ((step a^k) v)))).val = (A v).val
      rw [anti,ih]
  apply b.ext
  intro i
  change mirror b (b i) = A (b i)
  rw [mirrored]
  apply Subtype.ext
  apply (a^(i.val+1)).injective
  have h : b i = (step a^(i.val+1)) y :=
    Subtype.ext ((label i).trans (step_pow _ _ _).symm)
  rw [label,h,act,fix]
  change (a^(i.val+1) * a^(i.rev.val+1)) y.val = _
  rw [← pow_add,Fin.val_rev,show i.val+1+(d-(i.val+1)+1) = d+1 by omega,pow]
  rfl

end PrimeMotion
namespace PrimeMotion
open Module Shortest BinaryPlane IsCyclotomicExtension NumberField Polynomial
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} {n p : ℕ} [pr : Fact p.Prime]

theorem difference_det {a : V ≃ₗ[ℚ] V} (odd : p ≠ 2) (pow : a^p = 1)
    (dim : finrank ℚ (moved a) = p-1) :
    LinearMap.det (step a - 1) = (p : ℚ) := by
  let j : ℕ+ := ⟨p,pr.out.pos⟩
  let K := CyclotomicField j ℚ
  have : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension j ℚ
  have : NumberField K := IsCyclotomicExtension.numberField {p} ℚ K
  have hz := zeta_spec p ℚ K
  obtain ⟨ρ,eq⟩ := field_representation pow hz
  obtain ⟨m,d,t⟩ := SquareClass.scalar_det (a:=zeta p ℚ K - 1) ρ
  rw [IsCyclotomicExtension.Rat.finrank p K,Nat.totient_prime pr.out,dim] at d
  have pos : 0 < p-1 := by have := pr.out.two_le;omega
  have e : m = 1 := Nat.eq_of_mul_eq_mul_left pos (by rw [mul_one,d.symm])
  rw [map_sub,eq,map_one,hz.norm_sub_one_of_prime_ne_two'
    (cyclotomic.irreducible_rat pr.out.pos) odd,e,pow_one] at t
  exact t

include pr in
theorem orient (Q : Shell G n) (g : G) (odd : p ≠ 2) (pow : g.val^p = 1)
    (dim : finrank ℚ (moved g.val) = p-1)
    (J : Submodule ℤ (moved g.val)) [Module.Finite ℤ J]
    (full : Submodule.span ℚ (J : Set (moved g.val)) = ⊤)
    (stable : ∀ v ∈ J, step g.val v ∈ J)
    (T : Module.End ℚ (moved g.val)) (sq : ∀ x, T (T x) = x)
    (act : ∀ v ∈ J, T v ∈ J)
    (anti : ∀ v, step g.val (T (step g.val v)) = T v) :
    ∃ (A : Module.End ℚ (moved g.val)) (y : moved g.val), y ≠ 0 ∧ A y = y ∧
      (∀ v, step g.val (A (step g.val v)) = A v) ∧
      ∀ x ∈ J, ∃ v ∈ J, A x - x = step g.val v - v := by
  let R := step g.val
  let D : Module.End ℚ (moved g.val) := R - 1
  have inj : Function.Injective D := by
    apply (injective_iff_map_eq_zero D).mpr
    intro x hx
    have e : R x = x := sub_eq_zero.mp hx
    exact Subtype.ext (Submodule.disjoint_def.mp (perp_disjoint Q g) x.val
      (fixed_iff.mpr (congrArg Subtype.val e)) x.property)
  let F := (D.restrictScalars ℤ).restrict (p:=J) (fun x hx => J.sub_mem (stable x hx) hx)
  let B := (T.restrictScalars ℤ).restrict act
  have card := lattice_index J full D F (fun x => rfl) inj (difference_det odd pow dim)
  obtain ⟨y,ny,sg,gen⟩ := signed_generator odd F.range card B
    (fun x => Subtype.ext (sq x.val))
  have choose : ∃ A : Module.End ℚ (moved g.val), A y.val = y.val ∧
      (∀ v ∈ J, A v ∈ J) ∧ ∀ v, R (A (R v)) = A v := by
    rcases sg with pos|neg
    · exact ⟨T,congrArg Subtype.val pos,act,anti⟩
    refine ⟨-T,?_,fun v hv => J.neg_mem (act _ hv),?_⟩
    · change -(T y.val) = _
      rw [show T y.val = -y.val from congrArg Subtype.val neg,neg_neg]
    intro v
    change step g.val (-(T (step g.val v))) = -(T v)
    rw [map_neg,anti]
  obtain ⟨A,fix,pres,rev⟩ := choose
  refine ⟨A,y.val,fun h => ny (Subtype.ext h),fix,rev,?_⟩
  intro x hx
  obtain ⟨i,z,hz⟩ := gen ⟨x,hx⟩
  have eq : R z.val - z.val = x - i • y.val := congrArg Subtype.val hz
  refine ⟨-(A (R z.val)) - z.val,J.sub_mem (J.neg_mem
    (pres _ (stable _ z.property))) z.property,?_⟩
  have e : x = R z.val - z.val + i • y.val := (sub_eq_iff_eq_add.mp eq.symm)
  change A x - x = R _ - _
  rw [e,map_add,map_zsmul,fix,map_sub,map_sub,map_neg,rev]
  abel

end PrimeMotion
namespace PrimeMotion
open Module Shortest BinaryPlane
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} {n p : ℕ} [pr : Fact p.Prime]

theorem no_reversing (Q : Shell G n) (g : G) (odd : p ≠ 2) (pow : g.val^p = 1)
    (dim : finrank ℚ (moved g.val) = p-1)
    (neg : ∀ d : ℕ, d+1 = p → Equiv.Perm.sign (Fin.revPerm (n:=d)) = -1)
    (det : ∀ g ∈ G, LinearEquiv.det g = 1)
    (mx : ∀ K : Subgroup (V ≃ₗ[ℚ] V), Finite K → G ≤ K → G = K)
    (ir : ∀ U : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ U, g x ∈ U) → U = ⊥ ∨ U = ⊤)
    (J : Submodule ℤ (moved g.val)) [Module.Finite ℤ J]
    (full : Submodule.span ℚ (J : Set (moved g.val)) = ⊤)
    (stable : ∀ v ∈ J, step g.val v ∈ J)
    (proj : ∀ x ∈ Q.S, ∃ v ∈ J, x - v.val ∈ fixed g.val)
    (lift : ∀ v ∈ J, g.val v.val - v.val ∈ Q.L)
    (T : Module.End ℚ (moved g.val)) (sq : ∀ x, T (T x) = x)
    (act : ∀ v ∈ J, T v ∈ J)
    (anti : ∀ v, step g.val (T (step g.val v)) = T v) :
    False := by
  obtain ⟨A,y,ny,fix,rev,diff⟩ := orient Q g odd pow dim J full stable T sq act anti
  obtain ⟨d,b,eq,label⟩ := orbit_basis pow dim y ny
  have pg : g.val^(d+1) = 1 := by rw [eq,pow]
  have same := reflects pg A y fix rev b label
  obtain ⟨H,da,form,flat,ext⟩ := extend Q g (mirror b) (mirror_isometry Q b pg label)
  have ok : ∀ x ∈ Q.S, H x ∈ Q.L := by
    intro x hx
    obtain ⟨v,hv,h⟩ := proj x hx
    obtain ⟨z,hz,e⟩ := diff v hv
    have m := flat _ h
    rw [map_sub,ext] at m
    have bq : (mirror b v).val - v.val = g.val z.val - z.val := by
      rw [← same] at e
      exact congrArg Subtype.val e
    have t : H x = (g.val z.val - z.val) + x := by
      rw [← bq,sub_eq_iff_eq_add.mp m]
      abel
    rw [t]
    exact Q.L.add_mem (lift z hz) hx.1
  have mem := onto_symmetry Q H form ok mx ir
  exact mirror_det b (neg d eq) (da.symm.trans (det _ mem))

end PrimeMotion
namespace PrimeMotion
open Module Shortest BinaryPlane
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} {n p : ℕ} [pr : Fact p.Prime]

theorem inversion_square (Q : Shell G n) (g h : G)
    (pow : g.val^p = 1) (dim : finrank ℚ (moved g.val) = p-1)
    (stable : ∀ w ∈ moved g.val, h.val w ∈ moved g.val)
    (rev : ∀ x, g.val (h.val (g.val x)) = h.val x)
    (w : moved g.val) : h.val (h.val w.val) = w.val := by
  have act (k : ℕ) (x : V) : (g.val^k) (h.val ((g.val^k) x)) = h.val x := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ]
      change (g.val^k) (g.val (h.val ((g.val^k) (g.val x)))) = h.val x
      rw [show (g.val^k) (g.val x) = g.val ((g.val^k) x) by
        change (g.val^k * g.val) x = (g.val * g.val^k) x
        rw [← pow_succ,← pow_succ'],rev,ih]
  have self (y z : moved g.val) : Q.B (h.val y.val) z.val = Q.B y.val (h.val z.val) := by
    by_cases ny : y = 0
    · simp [ny]
    obtain ⟨d,b,_,label⟩ := orbit_basis pow dim y ny
    have a (i : Fin d) : Q.B (h.val y.val) (b i).val = Q.B y.val (h.val (b i).val) := by
      have e := Q.inv (g^(i.val+1)) (h.val (b i).val) y.val
      rw [Subgroup.coe_pow,label,act] at e
      rw [label,e,Q.symm]
    rw [← b.sum_repr z]
    simp only [map_sum,map_smul,Submodule.coe_sum,Submodule.coe_smul_of_tower,a]
  let y : moved g.val := ⟨h.val w.val,stable _ w.property⟩
  let d : moved g.val := ⟨h.val y.val,stable _ y.property⟩ - w
  have e : Q.B (h.val y.val) d.val = Q.B w.val d.val := (self y d).trans (Q.inv h _ _)
  have z : Q.B d.val d.val = 0 := by
    change Q.B (h.val y.val - w.val) d.val = 0
    rw [map_sub,LinearMap.sub_apply,e,sub_self]
  by_contra ne
  exact (Q.positive d.val (sub_ne_zero.mpr ne)).ne' z

omit [FiniteDimensional ℚ V] in
theorem inversion_invariant (g h : G) (inv : h*g*h⁻¹ = g⁻¹) :
    (∀ x, g.val (h.val (g.val x)) = h.val x) ∧
    (∀ w ∈ moved g.val, h.val w ∈ moved g.val) ∧
    (∀ u ∈ fixed g.val, h.val u ∈ fixed g.val) := by
  have e := mul_inv_eq_iff_eq_mul.mp inv
  have b : g * (h*g) = h := by rw [e,mul_inv_cancel_left]
  have rev (x : V) : g.val (h.val (g.val x)) = h.val x :=
    congrArg (fun t : G => t.val x) b
  refine ⟨rev,?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    change h.val (x - g.val x) ∈ _
    rw [map_sub]
    have t := moved_mem g.val (-(h.val (g.val x)))
    rwa [map_neg,rev,neg_sub_neg] at t
  intro u hu
  exact fixed_iff.mpr (by simpa only [fixed_iff.mp hu] using rev u)

end PrimeMotion
namespace PrimeMotion
open Module Shortest BinaryPlane LocalOrder
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} [Finite G]

theorem no_inversion_23 (dim : finrank ℚ V = 24)
    (det : ∀ g ∈ G, LinearEquiv.det g = 1)
    (mx : ∀ K : Subgroup (V ≃ₗ[ℚ] V), Finite K → G ≤ K → G = K)
    (ir : ∀ U : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ U, g x ∈ U) → U = ⊥ ∨ U = ⊤)
    (g : G) (ord : orderOf g = 23) (h : G) : h*g*h⁻¹ ≠ g⁻¹ := by
  have : Fact (Nat.Prime 23) := ⟨by decide⟩
  intro inv
  obtain ⟨pg,ng⟩ := orderOf_eq_prime_iff.mp ord
  have pow : g.val^23 = 1 := congrArg G.subtype pg
  have size := prime_rank pow (fun e => ng (Subtype.ext e)) (by omega)
  obtain ⟨Q⟩ := exists_shell dim (by decide) G
  obtain ⟨rev,mv,fx⟩ := inversion_invariant g h inv
  obtain ⟨J,fin,full,stable,proj,lift,pres⟩ := projected Q ir g
  let T := h.val.toLinearMap.restrict mv
  exact no_reversing Q g (by decide : 23 ≠ 2) pow size
    (fun d u => by rw [show d = 22 by omega];exact rev_22)
    det mx ir J full stable proj lift T
    (fun w => Subtype.ext (inversion_square Q g h pow size mv rev w))
    (fun v hv => pres h fx _ hv _ rfl) (fun v => Subtype.ext (rev v.val))

theorem rank24_without_19 (dim : finrank ℚ V = 24)
    (det : ∀ g ∈ G, LinearEquiv.det g = 1)
    (mx : ∀ K : Subgroup (V ≃ₗ[ℚ] V), Finite K → G ≤ K → G = K)
    (ir : ∀ U : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ U, g x ∈ U) → U = ⊥ ∨ U = ⊤)
    (prim : ¬ LowRank.HasBlocks G)
    (nineteen : ¬ 19 ∣ Nat.card G) : Nat.card G ≤ 2400761264475012763484160000000 :=
  rank24_arithmetic (Paired.uniform_dvd dim (by decide) G det mx ir) nineteen
    (twenty_three_test dim det mx ir prim (no_inversion_23 dim det mx ir))

end PrimeMotion
end

/- ReversiblePrimes -/
section
namespace MirrorIdeal
open NumberField Ideal IsCyclotomicExtension IsCyclotomicExtension.Rat
open UniqueFactorizationMonoid
open scoped Pointwise
variable {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {19} ℚ K]
  {q : ℕ} [pr : Fact q.Prime]
  (P : Ideal (𝓞 K)) [hp : P.IsPrime] [hl : P.LiesOver (span {(q:ℤ)})]

omit [NumberField K] [IsCyclotomicExtension {19} ℚ K] pr hp in
theorem characteristic (a : ℕ) : (a : 𝓞 K) ∈ P ↔ q ∣ a := by
  simpa [Ideal.mem_span_singleton,Int.natCast_dvd_natCast] using
    (Ideal.mem_of_liesOver P (span {(q:ℤ)}) (a:ℤ)).symm

theorem mult_one (nd : ¬ q ∣ 19) :
    Multiset.count P (normalizedFactors (span {(q:𝓞 K)})) = 1 := by
  have h := ramificationIdx_eq_of_not_dvd q K P nd
  have ne : Ideal.map (algebraMap ℤ (𝓞 K)) (span {(q:ℤ)}) ≠ ⊥ := by
    simp [Ideal.map_span,pr.out.ne_zero]
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count _ _ ne] at h
  simpa [Ideal.map_span] using h

theorem disjoint_factors (nd : ¬ q ∣ 19) {x y : 𝓞 K} (prod : x*y = q)
    (hx : x ∈ P) (hy : y ∈ P) : False := by
  have nz : x*y ≠ 0 := by rw [prod];exact Nat.cast_ne_zero.mpr pr.out.ne_zero
  have a : span {x} ≠ (⊥ : Ideal (𝓞 K)) := by
    rw [Ne,span_singleton_eq_bot]
    exact left_ne_zero_of_mul nz
  have b : span {y} ≠ (⊥ : Ideal (𝓞 K)) := by
    rw [Ne,span_singleton_eq_bot]
    exact right_ne_zero_of_mul nz
  have one := mult_one P nd
  rw [← prod,← span_singleton_mul_span_singleton,normalizedFactors_mul a b,
    Multiset.count_add] at one
  have u : 0 < Multiset.count P (normalizedFactors (span {x})) :=
    Multiset.count_pos.mpr ((Ideal.mem_normalizedFactors_iff a).mpr
      ⟨hp,(span_singleton_le_iff_mem P).mpr hx⟩)
  have v : 0 < Multiset.count P (normalizedFactors (span {y})) :=
    Multiset.count_pos.mpr ((Ideal.mem_normalizedFactors_iff b).mpr
      ⟨hp,(span_singleton_le_iff_mem P).mpr hy⟩)
  omega

theorem divide_all [IsGalois ℚ K] (nd : ¬ q ∣ 19) (x : 𝓞 K)
    (test : ∀ σ : (𝓞 K) →+* (𝓞 K), σ x ∈ P) : (q : 𝓞 K) ∣ x := by
  classical
  by_cases e : x = 0
  · rw [e];exact dvd_zero _
  have a : span {(q:𝓞 K)} ≠ (⊥ : Ideal (𝓞 K)) := by simp [pr.out.ne_zero]
  have b : span {x} ≠ (⊥ : Ideal (𝓞 K)) := by simp [e]
  let p := span {(q:ℤ)}
  have pm : p.IsMaximal :=
    (isPrime_of_prime (prime_span_singleton_iff.mpr (Nat.prime_iff_prime_int.mp pr.out))).isMaximal
      (by simp [pr.out.ne_zero])
  have ne : p ≠ ⊥ := by simp [p,pr.out.ne_zero]
  rw [← Ideal.mem_span_singleton,← Ideal.span_singleton_le_iff_mem,
    ← Ideal.dvd_iff_le,dvd_iff_normalizedFactors_le_normalizedFactors a b,
    Multiset.le_iff_count]
  intro Q
  by_cases h : Q ∈ normalizedFactors (span {(q:𝓞 K)})
  · have mem : Q ∈ p.primesOver (𝓞 K) := by
      rw [mem_primesOver_iff_mem_normalizedFactors _ ne]
      simpa [p,Ideal.map_span] using h
    obtain ⟨pq,lq⟩ := mem
    have hq : Q.LiesOver (span {(q:ℤ)}) := lq
    rw [mult_one Q nd]
    apply Multiset.count_pos.mpr
    apply (Ideal.mem_normalizedFactors_iff b).mpr
    refine ⟨pq,(span_singleton_le_iff_mem Q).mpr ?_⟩
    obtain ⟨σ,rfl⟩ := exists_smul_eq_of_isGaloisGroup (span {(q:ℤ)}) P Q (K ≃ₐ[ℚ] K)
    exact Ideal.mem_pointwise_smul_iff_inv_smul_mem.mpr
      (test (MulSemiringAction.toRingHom (K ≃ₐ[ℚ] K) (𝓞 K) σ⁻¹))
  rw [Multiset.count_eq_zero_of_notMem h]
  exact Nat.zero_le _

end MirrorIdeal
namespace MirrorIdeal
open Ideal
variable {R : Type} [CommRing R] [IsDomain R] {c : R ≃+* R} {I J : Ideal R}

def Reversible (c : R ≃+* R) (I : Ideal R) : Prop :=
  ∃ a b : R, a ≠ 0 ∧ b ≠ 0 ∧ a*c a = b*c b ∧
    span {a} * I.map c = span {b} * I

theorem on_members (cc : Function.Involutive c) {a b : R}
    (ha : a ≠ 0) (hb : b ≠ 0) (norm : a*c a = b*c b)
    (h : ∀ x ∈ I, ∃ y ∈ I, a*c x = b*y) : Reversible c I := by
  refine ⟨a,b,ha,hb,norm,le_antisymm ?_ ?_⟩
  · apply span_singleton_mul_le_iff.mpr
    intro z hz
    obtain ⟨x,hx,rfl⟩ := (mem_map_iff_of_surjective c c.surjective).mp hz
    obtain ⟨y,hy,e⟩ := h x hx
    exact mem_span_singleton_mul.mpr ⟨y,hy,e.symm⟩
  apply span_singleton_mul_le_iff.mpr
  intro x hx
  obtain ⟨y,hy,e⟩ := h x hx
  refine mem_span_singleton_mul.mpr ⟨c y,mem_map_of_mem c hy,?_⟩
  have u := congrArg c e
  rw [map_mul,map_mul,cc x] at u
  apply mul_left_cancel₀ (show c b ≠ 0 from fun h => hb (c.injective (h.trans (map_zero c).symm)))
  calc
    _ = a * (c b * c y) := by ac_rfl
    _ = a * (c a * x) := by rw [u]
    _ = _ := by rw [← mul_assoc,norm];ac_rfl

omit [IsDomain R] in
theorem Reversible.members (h : Reversible c I) :
    ∃ a b : R, a ≠ 0 ∧ b ≠ 0 ∧ a*c a = b*c b ∧
      ∀ x ∈ I, ∃ y ∈ I, a*c x = b*y := by
  obtain ⟨a,b,na,nb,n,e⟩ := h
  refine ⟨a,b,na,nb,n,?_⟩
  intro x hx
  obtain ⟨y,hy,f⟩ := mem_span_singleton_mul.mp
    (span_singleton_mul_le_iff.mp e.le (c x) (mem_map_of_mem c hx))
  exact ⟨y,hy,f.symm⟩

theorem invariant (h : I.map c = I) : Reversible c I :=
  ⟨1,1,one_ne_zero,one_ne_zero,rfl,by rw [h]⟩

theorem principal (cc : Function.Involutive c) (p : Submodule.IsPrincipal I) :
    Reversible c I := by
  obtain ⟨x,e⟩ := (Submodule.isPrincipal_iff I).mp p
  rw [Ideal.submodule_span_eq] at e
  rw [e]
  by_cases z : x = 0
  · apply invariant
    simp [z]
  refine ⟨x,c x,z,fun h => z (c.injective (h.trans (map_zero c).symm)),by rw [cc x,mul_comm],?_⟩
  rw [Ideal.map_span,Set.image_singleton,mul_comm]

theorem Reversible.mul (h : Reversible c I) (k : Reversible c J) :
    Reversible c (I*J) := by
  obtain ⟨a,b,na,nb,n,e⟩ := h
  obtain ⟨u,v,nu,nv,m,f⟩ := k
  refine ⟨a*u,b*v,mul_ne_zero na nu,mul_ne_zero nb nv,?_,?_⟩
  · rw [map_mul,map_mul,mul_mul_mul_comm a u,n,m,mul_mul_mul_comm]
  rw [Ideal.map_mul,← span_singleton_mul_span_singleton,← span_singleton_mul_span_singleton,
    mul_mul_mul_comm (span {a}),e,f,mul_mul_mul_comm]

omit [IsDomain R] in
theorem cancel [IsDedekindDomain R] (ne : I ≠ 0) (h : Reversible c I)
    (k : Reversible c (I*J)) : Reversible c J := by
  obtain ⟨a,b,na,nb,n,e⟩ := k
  obtain ⟨u,v,nu,nv,m,f⟩ := h
  refine ⟨a*v,b*u,mul_ne_zero na nv,mul_ne_zero nb nu,?_,?_⟩
  · rw [map_mul,map_mul,mul_mul_mul_comm a v,n,← m,mul_mul_mul_comm]
  rw [Ideal.map_mul] at e
  rw [← span_singleton_mul_span_singleton,← span_singleton_mul_span_singleton]
  apply mul_left_cancel₀ ne
  calc
    _ = span {a} * (span {v} * I) * J.map c := by ac_rfl
    _ = span {a} * (span {u} * I.map c) * J.map c := by rw [f]
    _ = span {u} * (span {a} * (I.map c * J.map c)) := by ac_rfl
    _ = _ := by rw [e];ac_rfl

end MirrorIdeal
namespace MirrorIdeal
open NumberField IsCyclotomicExtension IsCyclotomicExtension.Rat
open Real Module ShortCyclo

theorem bound_19 (K : Type) [Field K] [NumberField K]
    [IsCyclotomicExtension {19} ℚ K] : bound K ≤ 110000 := by
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  apply Nat.le_of_lt_succ
  change bound K < 110001
  unfold bound
  rw [Nat.floor_lt (by positivity),discr_prime 19 K,IsCyclotomicExtension.finrank (n:=19) K
    (Polynomial.cyclotomic.irreducible_rat (by decide)),nrComplexPlaces_eq_totient_div_two 19,
    Nat.totient_prime (by decide : Nat.Prime 19)]
  norm_num [Nat.factorial]
  have hs : √(5480386857784802185939 : ℝ) ≤ 75000000000 := by
    rw [Real.sqrt_le_iff];norm_num
  calc
    _ ≤ (4/(3.14:ℝ))^9 * (14889875 / 91507169819844 * 75000000000) := by
      gcongr; exact pi_gt_d2.le
    _ < 110001 := by norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem residues {q k : ℕ} (prime : q.Prime) (gt : 1 < q^k) (le : q^k ≤ 110000)
    (con : q^k % 19 = 1) :
    q^9 % 19 = 18 ∨ q % 19 = 1 ∨ q = 7 ∨ q = 11 := by
  by_cases f : q^9 % 19 = 18
  · exact Or.inl f
  right
  by_cases e : q % 19 = 1
  · exact Or.inl e
  right
  have big : 4 ≤ q := by
    by_contra! h
    have := prime.two_le
    interval_cases q <;> norm_num at f
  have low : 3 ≤ k := by
    by_contra! h
    interval_cases k
    · simp at gt
    · simp [e] at con
    have t : ∀ i : Fin 19, i.val^2 % 19 = 1 → i.val = 1 ∨ i.val^9 % 19 = 18 :=
      by decide +kernel
    have a : (q%19)^2 % 19 = 1 := by rw [← Nat.pow_mod];exact con
    have b : (q%19)^9 % 19 ≠ 18 := by rw [← Nat.pow_mod];exact f
    exact e ((t ⟨q%19,by omega⟩ a).resolve_right b)
  have sm : q < 48 := by
    by_contra! h
    have d : 48^3 ≤ q^k := by gcongr;omega
    omega
  have sk : k < 9 := by
    by_contra! h
    have d : 4^9 ≤ q^k := by gcongr;omega
    omega
  have test : ∀ x : Fin 48, ∀ i : Fin 9,
      x.val.Prime → 3 ≤ i.val → x.val^9 % 19 ≠ 18 →
      x.val % 19 ≠ 1 → x.val^i.val % 19 = 1 → x.val = 7 ∨ x.val = 11 :=
    by decide +kernel
  exact test ⟨q,sm⟩ ⟨k,sk⟩ prime low f e con

end MirrorIdeal
namespace MirrorIdeal
open NumberField Ideal ShortCyclo
open scoped nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] {c : (𝓞 K) ≃+* (𝓞 K)}

theorem all_of_small (cc : Function.Involutive c)
    (small : ∀ P : Ideal (𝓞 K), P ≠ ⊥ → P.IsPrime →
      absNorm P ≤ bound K → Reversible c P)
    (I : Ideal (𝓞 K)) : Reversible c I := by
  by_cases z : I = 0
  · apply invariant
    rw [z,Ideal.zero_eq_bot,Ideal.map_bot]
  let A : (Ideal (𝓞 K))⁰ := ⟨I,mem_nonZeroDivisors_of_ne_zero z⟩
  obtain ⟨B,eq,sz⟩ := NumberField.exists_ideal_in_class_of_norm_le (ClassGroup.mk0 A)⁻¹
  have le : absNorm B.val ≤ bound K := Nat.le_floor sz
  have nb : B.val ≠ 0 := nonZeroDivisors.coe_ne_zero B
  obtain ⟨x,_,e⟩ := ClassGroup.mk0_eq_mk0_inv_iff.mp eq
  have rev : Reversible c (B.val * I) := by
    apply principal cc
    refine (Submodule.isPrincipal_iff _).mpr ⟨x,?_⟩
    rw [Ideal.submodule_span_eq]
    exact e
  refine cancel nb ?_ rev
  have pf : ∀ P ∈ UniqueFactorizationMonoid.normalizedFactors B.val, Reversible c P := by
    intro P h
    obtain ⟨prime,sub⟩ := (Ideal.mem_normalizedFactors_iff nb).mp h
    have pn : P ≠ ⊥ := fun a => nb (bot_unique (a ▸ sub))
    apply small P pn prime
    exact (Nat.le_of_dvd (absNorm_pos_of_nonZeroDivisors B)
      (absNorm_dvd_absNorm_of_le sub)).trans le
  rw [← Ideal.prod_normalizedFactors_eq_self nb]
  generalize UniqueFactorizationMonoid.normalizedFactors B.val = t at pf ⊢
  clear eq sz le nb rev e
  induction t using Multiset.induction_on with
  | empty =>
    rw [Multiset.prod_zero]
    apply principal cc
    exact (Submodule.isPrincipal_iff _).mpr ⟨1,by rw [Ideal.submodule_span_eq];simp⟩
  | cons P l ih =>
    rw [Multiset.prod_cons]
    exact (pf P (Multiset.mem_cons_self _ _)).mul
      (ih (fun J h => pf J (Multiset.mem_cons_of_mem h)))

end MirrorIdeal
namespace MirrorIdeal
open NumberField Ideal

theorem power_label {R : Type} [CommRing R] [IsDomain R] [CharZero R]
    {z : R} (hz : IsPrimitiveRoot z 19) (σ : R →+* R) :
    ∃ i : ℕ, 0 < i ∧ i < 19 ∧ σ z = z^i := by
  obtain ⟨i,hi,e⟩ := hz.eq_pow_of_pow_eq_one (show (σ z)^19 = 1 by
    rw [← map_pow,hz.pow_eq_one,map_one])
  refine ⟨i,?_,hi,e.symm⟩
  by_contra! u
  rw [show i = 0 by omega,pow_zero] at e
  have t := congrArg σ (hz.geom_sum_eq_zero (by decide))
  simp only [map_sum,map_pow,← e,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    mul_one,map_zero] at t
  exact (by norm_num : (19 : R) ≠ 0) t

theorem reduce_pow {R : Type} [Monoid R] {z : R} (h : z^19 = 1) (j : ℕ) :
    z^j = z^(j%19) := by
  conv_lhs => rw [← Nat.mod_add_div j 19,pow_add,pow_mul,h,one_pow,mul_one]

theorem agree {R S : Type} [CommRing R] [CommRing S] {z : R}
    (gen : Algebra.adjoin ℤ ({z} : Set R) = ⊤) (f g : R →+* S) (eq : f z = g z) :
    ∀ x, f x = g x := by
  intro x
  have hx : x ∈ Algebra.adjoin ℤ ({z} : Set R) := by rw [gen];trivial
  induction hx using Algebra.adjoin_induction with
  | mem y hy => obtain rfl : y = z := hy;exact eq
  | algebraMap a => simp
  | add y w _ _ iy iw => rw [map_add,map_add,iy,iw]
  | mul y w _ _ iy iw => rw [map_mul,map_mul,iy,iw]

variable {K : Type} [Field K] {q : ℕ} [pr : Fact q.Prime]
    (P : Ideal (𝓞 K)) [hp : P.IsPrime] [hl : P.LiesOver (span {(q:ℤ)})]

omit pr hp in
theorem residue_char : CharP ((𝓞 K) ⧸ P) q := by
  refine ⟨fun a => ?_⟩
  rw [← map_natCast (Ideal.Quotient.mk P),Ideal.Quotient.eq_zero_iff_mem]
  simpa [Ideal.mem_span_singleton,Int.natCast_dvd_natCast] using
    (Ideal.mem_of_liesOver P (span {(q:ℤ)}) (a:ℤ)).symm

omit hp in
theorem frobenius_mem {z : 𝓞 K} (hz : IsPrimitiveRoot z 19)
    (gen : Algebra.adjoin ℤ ({z} : Set (𝓞 K)) = ⊤)
    (σ : (𝓞 K) →+* (𝓞 K)) (j : ℕ) (eq : σ z = z^(q^j%19))
    {x : 𝓞 K} (mem : x ∈ P) : σ x ∈ P := by
  have : CharP ((𝓞 K) ⧸ P) q := residue_char P
  let f := Ideal.Quotient.mk P
  let g := iterateFrobenius ((𝓞 K) ⧸ P) q j
  have h : f.comp σ z = g.comp f z := by
    change f (σ z) = (f z)^(q^j)
    rw [eq,← reduce_pow hz.pow_eq_one,map_pow]
  have e : f x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr mem
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change f.comp σ x = 0
  rw [agree gen _ _ h,RingHom.comp_apply,e,map_zero]

omit hp in
theorem fixed_prime {z : 𝓞 K} (hz : IsPrimitiveRoot z 19)
    (gen : Algebra.adjoin ℤ ({z} : Set (𝓞 K)) = ⊤)
    {c : (𝓞 K) ≃+* (𝓞 K)} (cc : Function.Involutive c)
    (cz : c z = z^18) (e : q^9 % 19 = 18) : Reversible c P := by
  have ok (x : 𝓞 K) (hx : x ∈ P) : c x ∈ P :=
    frobenius_mem P hz gen c.toRingHom 9 (by rw [e];exact cz) hx
  apply invariant
  apply le_antisymm
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := (mem_map_iff_of_surjective c c.surjective).mp hy
    exact ok _ hx
  intro y hy
  exact (mem_map_iff_of_surjective c c.surjective).mpr ⟨c y,ok y hy,cc y⟩

end MirrorIdeal
namespace MirrorIdeal
open NumberField Ideal ShortCyclo IsCyclotomicExtension IsCyclotomicExtension.Rat
variable {K : Type} [Field K] [NumberField K]
  {c : (𝓞 K) ≃+* (𝓞 K)}

theorem prime_below (P : Ideal (𝓞 K)) [hp : P.IsPrime] (nz : P ≠ ⊥) :
    ∃ q : ℕ, q.Prime ∧ P.LiesOver (span {(q:ℤ)}) := by
  have : P.IsMaximal := hp.isMaximal nz
  obtain ⟨q,_,_,mem,pr,_⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
  let r := absNorm (under ℤ P)
  have hr : P.LiesOver (span {(r:ℤ)}) := Int.liesOver_span_absNorm P
  have d : r ∣ q := (characteristic (q:=r) P q).mp mem
  have n : r ≠ 1 := by
    intro e
    have h := (characteristic (q:=r) P 1).mpr (by rw [e])
    rw [Nat.cast_one] at h
    exact hp.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  refine ⟨q,pr,?_⟩
  rwa [← ((Nat.dvd_prime pr).mp d).resolve_left n]

variable [IsCyclotomicExtension {19} ℚ K]

theorem small_cases (cc : Function.Involutive c)
    (self : ∀ q : ℕ, ∀ [Fact q.Prime], ∀ P : Ideal (𝓞 K),
      ∀ [P.IsPrime] [P.LiesOver (span {(q:ℤ)})], q^9%19 = 18 → Reversible c P)
    (split : ∀ q : ℕ, ∀ [Fact q.Prime], ∀ P : Ideal (𝓞 K),
      ∀ [P.IsPrime] [P.LiesOver (span {(q:ℤ)})], q%19 = 1 → Reversible c P)
    (third : ∀ q : ℕ, ∀ [Fact q.Prime], ∀ P : Ideal (𝓞 K),
      ∀ [P.IsPrime] [P.LiesOver (span {(q:ℤ)})], q = 7 ∨ q = 11 → Reversible c P)
    (I : Ideal (𝓞 K)) : Reversible c I := by
  refine all_of_small cc (fun P nz hp b => ?_) I
  obtain ⟨q,pr,hq⟩ := prime_below P nz
  have : Fact q.Prime := ⟨pr⟩
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  by_cases e : q = 19
  · subst q
    apply principal cc
    rw [eq_span_zeta_sub_one_of_liesOver' 19 K (zeta_spec 19 ℚ K) P]
    exact ⟨_,rfl⟩
  have le : q ^ (P.inertiaDeg ℤ) ≤ 110000 := by
    rw [Ideal.pow_inertiaDeg q P]
    exact b.trans (bound_19 K)
  obtain ⟨gt,h⟩ := norm_residue K P e
  rcases residues pr gt le h with u|u|u
  · exact self q P u
  · exact split q P u
  exact third q P u

end MirrorIdeal
namespace MirrorIdeal
variable {R : Type} [CommRing R]

def per (t : ℕ) (z : R) := (t:R) + (z+z^7+z^11)

def tailPer (t : ℕ) (z : R) :=
  per t (z^2) * per t (z^4) * per t (z^8) * per t (z^16) * per t (z^13)

theorem period_algebra (a b c d e f : R)
    (ad : a*d = 3+(c+f)) (be : b*e = 3+(a+d)) (cf : c*f = 3+(b+e))
    (s : (a+d)+(b+e)+(c+f) = -1)
    (p : (a+d)*(b+e)+(b+e)*(c+f)+(c+f)*(a+d) = -6)
    (t : (a+d)*(b+e)*(c+f) = 7) :
    a*(b*c*d*e*f) = 7 ∧ (1+a)*((1+b)*(1+c)*(1+d)*(1+e)*(1+f)) = 11 := by
  constructor
  · rw [show a*(b*c*d*e*f) = (a*d)*(b*e)*(c*f) from by ac_rfl,ad,be,cf]
    linear_combination 9*s + 3*p + t
  have x : (1+a)*(1+d) = 3-(b+e) := by linear_combination ad+s
  have y : (1+b)*(1+e) = 3-(c+f) := by linear_combination be+s
  have z : (1+c)*(1+f) = 3-(a+d) := by linear_combination cf+s
  rw [show (1+a)*((1+b)*(1+c)*(1+d)*(1+e)*(1+f)) =
    ((1+a)*(1+d))*((1+b)*(1+e))*((1+c)*(1+f)) from by ac_rfl,x,y,z]
  linear_combination -9*s + 3*p - t

set_option maxHeartbeats 3000000 in
theorem period_identity [IsDomain R] (z : R) (hz : IsPrimitiveRoot z 19) :
    per 0 z * tailPer 0 z = 7 ∧ per 1 z * tailPer 1 z = 11 := by
  have h := hz.geom_sum_eq_zero (by decide)
  simp only [Finset.sum_range_succ,Finset.sum_range_zero] at h
  have eq (k i : ℕ) : (z^k)^i = z^(k*i%19) := by
    rw [← pow_mul,← reduce_pow hz.pow_eq_one]
  unfold tailPer per
  simp only [Nat.cast_zero,Nat.cast_one,zero_add,eq]
  norm_num only [Nat.reduceMul,Nat.reduceMod]
  let a := z+z^7+z^11
  let b := z^2+z^14+z^3
  let c := z^4+z^9+z^6
  let d := z^8+z^18+z^12
  let e := z^16+z^17+z^5
  let f := z^13+z^15+z^10
  have aux := period_algebra a b c d e f
  have result : a*(b*c*d*e*f) = 7 ∧ (1+a)*((1+b)*(1+c)*(1+d)*(1+e)*(1+f)) = 11 := by
    apply aux <;> dsimp only [a,b,c,d,e,f]
    · linear_combination (-3+3*z-z^4+z^5-z^6+z^7-z^10+z^11) * h
    · linear_combination (-3+2*z+z^2-z^11+z^13) * h
    · linear_combination (-3+3*z-z^2+z^4-z^5+z^6) * h
    · linear_combination (1) * h
    · linear_combination (6-6*z+z^3+z^6-z^8+2*z^9+2*z^11-z^12+z^14+z^17) * h
    · linear_combination (-7+7*z+z^7+z^10-2*z^11+2*z^12+z^13+2*z^16-z^17+z^18-3*z^19+4*z^20+z^21-z^22+2*z^23+z^26+2*z^27-2*z^28+z^29+z^32) * h
  exact result

end MirrorIdeal
namespace MirrorIdeal
open NumberField Ideal IsCyclotomicExtension IsCyclotomicExtension.Rat

def Triad (k : ℕ) : Prop := k = 1 ∨ k = 7 ∨ k = 11

instance (k : ℕ) : Decidable (Triad k) := by unfold Triad;infer_instance

theorem per_fixed {R : Type} [CommRing R] (t : ℕ) {z : R}
    (hz : z^19 = 1) {k : ℕ} (h : Triad k) :
    per t (z^k) = per t z := by
  rcases h with rfl|rfl|rfl
  · rw [pow_one]
  · unfold per
    rw [← pow_mul,← pow_mul,reduce_pow hz (7*7),reduce_pow hz (7*11)]
    norm_num
    abel
  unfold per
  rw [← pow_mul,← pow_mul,reduce_pow hz (11*7),reduce_pow hz (11*11)]
  norm_num
  abel

theorem complementary_factor {R : Type} [CommRing R] (t : ℕ) {z : R}
    (hz : z^19 = 1) {j : ℕ} (pos : 0 < j) (lt : j < 19) (outside : ¬ Triad j) :
    per t z ∣ tailPer t (z^j) := by
  have test : ∀ i : Fin 19, 0 < i.val → ¬ Triad i.val →
      Triad (i.val*2%19) ∨ Triad (i.val*4%19) ∨ Triad (i.val*8%19) ∨ Triad (i.val*16%19) ∨ Triad (i.val*13%19) := by decide +kernel
  have fact (k : ℕ) (u : Triad (j*k%19)) : per t ((z^j)^k) = per t z := by
    rw [← pow_mul,reduce_pow hz (j*k),per_fixed t hz u]
  unfold tailPer
  rcases test ⟨j,lt⟩ pos outside with h|h|h|h|h
  · rw [fact 2 h]
    apply dvd_mul_of_dvd_left;apply dvd_mul_of_dvd_left;apply dvd_mul_of_dvd_left;apply dvd_mul_of_dvd_left;exact dvd_refl _
  · rw [fact 4 h]
    apply dvd_mul_of_dvd_left;apply dvd_mul_of_dvd_left;apply dvd_mul_of_dvd_left;apply dvd_mul_of_dvd_right;exact dvd_refl _
  · rw [fact 8 h]
    apply dvd_mul_of_dvd_left;apply dvd_mul_of_dvd_left;apply dvd_mul_of_dvd_right;exact dvd_refl _
  · rw [fact 16 h]
    apply dvd_mul_of_dvd_left;apply dvd_mul_of_dvd_right;exact dvd_refl _
  · rw [fact 13 h]
    apply dvd_mul_of_dvd_right;exact dvd_refl _

variable {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {19} ℚ K]
    {q : ℕ} [pr : Fact q.Prime]
    (P : Ideal (𝓞 K)) [hp : P.IsPrime] [hl : P.LiesOver (span {(q:ℤ)})]

theorem orbit_period {z : 𝓞 K} (hz : IsPrimitiveRoot z 19)
    (gen : Algebra.adjoin ℤ ({z} : Set (𝓞 K)) = ⊤)
    (q3 : q = 7 ∨ q = 11) (t : ℕ) (eq : per t z * tailPer t z = (q : 𝓞 K))
    (mem : per t z ∈ P) : Submodule.IsPrincipal P := by
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {19} ℚ K
  have nd : ¬ q ∣ 19 := by rcases q3 with rfl|rfl <;> decide
  refine (Submodule.isPrincipal_iff P).mpr ⟨per t z,?_⟩
  rw [Ideal.submodule_span_eq]
  apply le_antisymm _ ((span_singleton_le_iff_mem P).mpr mem)
  intro y hy
  apply mem_span_singleton.mpr
  have div : (q : 𝓞 K) ∣ y * tailPer t z := by
    apply divide_all P nd
    intro σ
    obtain ⟨j,pos,lt,e⟩ := power_label hz σ
    rw [map_mul]
    by_cases inside : Triad j
    · have find : ∃ i : ℕ, q^i%19 = j := by
        rcases q3 with rfl|rfl <;> rcases inside with rfl|rfl|rfl <;>
          first | exact ⟨0,by decide⟩ | exact ⟨1,by decide⟩ | exact ⟨2,by decide⟩
      obtain ⟨i,u⟩ := find
      exact P.mul_mem_right _ (frobenius_mem P hz gen σ i (by rw [u,e]) hy)
    have d : per t z ∣ σ (tailPer t z) := by
      have h : σ (tailPer t z) = tailPer t (σ z) := by simp [tailPer,per]
      rw [h,e]
      exact complementary_factor t hz.pow_eq_one pos lt inside
    obtain ⟨w,hw⟩ := d
    rw [hw]
    exact P.mul_mem_left _ (P.mul_mem_right w mem)
  obtain ⟨w,hw⟩ := div
  refine ⟨w,mul_right_cancel₀ (show tailPer t z ≠ 0 from right_ne_zero_of_mul
    (show per t z * tailPer t z ≠ 0 by rw [eq];exact Nat.cast_ne_zero.mpr pr.out.ne_zero)) ?_⟩
  rw [hw,← eq]
  ac_rfl

end MirrorIdeal
namespace MirrorIdeal
open NumberField Ideal IsCyclotomicExtension IsCyclotomicExtension.Rat
variable {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {19} ℚ K]
    {q : ℕ} [pr : Fact q.Prime]
    (P : Ideal (𝓞 K)) [hp : P.IsPrime] [hl : P.LiesOver (span {(q:ℤ)})]

theorem period_principal (q3 : q = 7 ∨ q = 11) : Submodule.IsPrincipal P := by
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  let z := zeta 19 ℚ K
  have hz : IsPrimitiveRoot z 19 := zeta_spec 19 ℚ K
  let u := hz.toInteger
  have hu : IsPrimitiveRoot u 19 := hz.toInteger_isPrimitiveRoot
  have iden : ∃ t : ℕ, ∀ x : 𝓞 K, IsPrimitiveRoot x 19 →
      per t x * tailPer t x = (q:𝓞 K) := by
    rcases q3 with rfl|rfl
    · exact ⟨0,fun x hx => by simpa using (period_identity x hx).1⟩
    exact ⟨1,fun x hx => by simpa using (period_identity x hx).2⟩
  obtain ⟨t,prod⟩ := iden
  have mem : per t u * tailPer t u ∈ P :=
    (prod _ hu).symm ▸ ((characteristic (q:=q) P q).mpr (dvd_refl _))
  have main (i : ℕ) (cop : i.Coprime 19) (a : per t (u^i) ∈ P) : Submodule.IsPrincipal P := by
    have root := hz.pow_of_coprime i cop
    have eq : root.toInteger = u^i := by
      apply NumberField.RingOfIntegers.coe_injective
      rw [map_pow]
      exact (root.coe_toInteger).trans (congrArg (· ^ i) hz.coe_toInteger.symm)
    have gen := adjoin_singleton_eq_top root
    rw [eq] at gen
    exact orbit_period P (hu.pow_of_coprime i cop) gen q3 t (prod _ (hu.pow_of_coprime i cop)) a
  unfold tailPer at mem
  simp only [hp.mul_mem_iff_mem_or_mem] at mem
  rcases mem with h|((((h|h)|h)|h)|h)
  · exact main 1 (by decide) (by simpa using h)
  · exact main 2 (by decide) h
  · exact main 4 (by decide) h
  · exact main 8 (by decide) h
  · exact main 16 (by decide) h
  · exact main 13 (by decide) h

end MirrorIdeal
end

/- JacobiReversal -/
section
namespace MirrorIdeal
variable {F R : Type} [Field F] [Fintype F] [CommRing R] [IsDomain R]
    {z : R} {m : ℕ}

def RootOrZero (x : R) : Prop := x = 0 ∨ x^19 = 1

omit [Fintype F] in
theorem unique_root (hz : IsPrimitiveRoot z 19) (f : R →+* F)
    (hf : IsPrimitiveRoot (f z) 19)
    {x y : R} (hx : RootOrZero x) (hy : RootOrZero y) (e : f x = f y) : x = y := by
  rcases hx with rfl|h
  · rcases hy with rfl|k
    · rfl
    have u := congrArg f k
    rw [map_pow,← e,map_zero,zero_pow (by decide),map_one] at u
    exact (zero_ne_one u).elim
  rcases hy with rfl|k
  · have u := congrArg f h
    rw [map_pow,e,map_zero,zero_pow (by decide),map_one] at u
    exact (zero_ne_one u).elim
  obtain ⟨i,hi,rfl⟩ := hz.eq_pow_of_pow_eq_one h
  obtain ⟨j,hj,rfl⟩ := hz.eq_pow_of_pow_eq_one k
  rw [map_pow,map_pow] at e
  rw [hf.pow_inj hi hj e]

theorem lift_character (hz : IsPrimitiveRoot z 19) (f : R →+* F)
    (hf : IsPrimitiveRoot (f z) 19) (pos : 0 < m) (card : Fintype.card F = 19*m+1) :
    ∃ χ : MulChar F R, (∀ x, RootOrZero (χ x)) ∧ ∀ x, f (χ x) = x^m := by
  classical
  have ex (x : F) : ∃ y : R, RootOrZero y ∧ f y = x^m := by
    by_cases n : x = 0
    · exact ⟨0,Or.inl rfl,by rw [n,map_zero,zero_pow pos.ne']⟩
    have h : (x^m)^19 = 1 := by
      rw [← pow_mul,mul_comm,show 19*m = Fintype.card F - 1 by omega]
      exact FiniteField.pow_card_sub_one_eq_one x n
    obtain ⟨i,_,e⟩ := hf.eq_pow_of_pow_eq_one h
    exact ⟨z^i,Or.inr (by rw [pow_right_comm,hz.pow_eq_one,one_pow]),by rw [map_pow,e]⟩
  choose a ha fa using ex
  let χ : MulChar F R :=
    { toFun := a
      map_one' := unique_root hz f hf (ha 1) (Or.inr (one_pow _))
        (by rw [fa,one_pow,map_one])
      map_mul' := by
        intro x y
        apply unique_root hz f hf (ha _)
        · rcases ha x with h|h
          · exact Or.inl (by rw [h,zero_mul])
          rcases ha y with k|k
          · exact Or.inl (by rw [k,mul_zero])
          exact Or.inr (by rw [mul_pow,h,k,one_mul])
        rw [map_mul,fa,fa,fa,mul_pow]
      map_nonunit' := by
        intro x nx
        have e : x = 0 := Classical.byContradiction fun ne => nx (isUnit_iff_ne_zero.mpr ne)
        exact unique_root hz f hf (ha _) (Or.inl rfl)
          (by rw [fa,e,zero_pow pos.ne',map_zero]) }
  exact ⟨χ,ha,fa⟩

theorem label_power (hz : IsPrimitiveRoot z 19) (σ : R →+* R)
    {i : ℕ} (pos : 0 < i) (label : σ z = z^i)
    {x : R} (h : RootOrZero x) : σ x = x^i := by
  rcases h with rfl|h
  · rw [map_zero,zero_pow pos.ne']
  obtain ⟨j,_,e⟩ := hz.eq_pow_of_pow_eq_one h
  rw [← e,map_pow,label,pow_right_comm]

end MirrorIdeal
namespace MirrorIdeal
open Finset
variable {F R : Type} [Field F] [Fintype F] [CommRing R] {m : ℕ}

theorem jacobi_zero (a b : ℕ) (h : a+b < Fintype.card F - 1) :
    ∑ x : F, x^a * (1-x)^b = 0 := by
  induction b generalizing a with
  | zero =>
    simp only [pow_zero,mul_one]
    exact FiniteField.sum_pow_lt_card_sub_one F a (by omega)
  | succ b ih =>
    have e (x : F) : x^a * (1-x)^(b+1) = x^a * (1-x)^b - x^(a+1) * (1-x)^b := by ring
    simp only [e,sum_sub_distrib]
    rw [ih a (by omega),ih (a+1) (by omega),sub_zero]

theorem power_reduce {x : R} (hx : RootOrZero x) {j : ℕ} (pos : 0 < j%19) :
    x^j = x^(j%19) := by
  rcases hx with rfl|u
  · rw [zero_pow (show j ≠ 0 by omega),zero_pow pos.ne']
  conv_lhs => rw [← Nat.mod_add_div j 19,pow_add,pow_mul,u,one_pow,mul_one]

noncomputable def J (χ : MulChar F R) (a b : ℕ) := jacobiSum (χ^a) (χ^b)

theorem local_vanish [IsDomain R] (card : Fintype.card F = 19*m+1) (positive : 0 < m)
    {z : R} (hz : IsPrimitiveRoot z 19)
    (χ : MulChar F R) (root : ∀ x, RootOrZero (χ x))
    (f : R →+* F) (val : ∀ x, f (χ x) = x^m)
    (σ : R →+* R) {i : ℕ} (pos : 0 < i) (label : σ z = z^i)
    {a b : ℕ} (ha : 0 < i*a%19) (hb : 0 < i*b%19) (lt : (i*a%19)+(i*b%19) < 19) :
    f (σ (J χ a b)) = 0 := by
  have rule (x : F) (d : ℕ) (hd : 0 < i*d%19) : f (σ ((χ^d) x)) = x^(m*(i*d%19)) := by
    rw [MulChar.pow_apply' χ (show d ≠ 0 by intro e;rw [e,mul_zero,Nat.zero_mod] at hd;omega),
      map_pow,label_power hz σ pos label (root x),← pow_mul,power_reduce (root x) hd,
      map_pow,val,pow_mul]
  unfold J jacobiSum
  rw [map_sum,map_sum]
  simp only [map_mul,rule _ a ha,rule _ b hb]
  apply jacobi_zero
  rw [card,Nat.add_sub_cancel,← Nat.left_distrib,mul_comm 19]
  exact Nat.mul_lt_mul_of_pos_left lt positive

end MirrorIdeal
namespace MirrorIdeal
open NumberField
variable {F R : Type} [Field F] [Fintype F] [CommRing R] [IsDomain R]
    {m : ℕ}

theorem character_order (card : Fintype.card F = 19*m+1) (positive : 0 < m)
    (χ : MulChar F R) (root : ∀ x, RootOrZero (χ x))
    (f : R →+* F) (val : ∀ x, f (χ x) = x^m) : orderOf χ = 19 := by
  classical
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  apply orderOf_eq_prime
  · apply MulChar.ext
    intro x
    rw [MulChar.pow_apply_coe,MulChar.one_apply_coe]
    exact (root x).resolve_left (x.isUnit.map χ).ne_zero
  intro e
  have size : m < Nat.card Fˣ := by rw [Nat.card_eq_fintype_card,Fintype.card_units,card];omega
  obtain ⟨x,nx⟩ := exists_pow_ne_one_of_isCyclic positive.ne' size
  apply nx
  apply Units.ext
  change (x:F)^m = 1
  rw [← val,e,MulChar.one_apply_coe,map_one]

omit [Fintype F] in
theorem conjugate_character {z : R} (hz : IsPrimitiveRoot z 19)
    (c : R ≃+* R) (cz : c z = z^18)
    (χ : MulChar F R) (root : ∀ x, RootOrZero (χ x)) (k : ℕ) :
    (χ^k).ringHomComp c.toRingHom = (χ^k)⁻¹ := by
  have base : χ.ringHomComp c.toRingHom = χ⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    apply MulChar.ext
    intro x
    rw [MulChar.mul_apply,MulChar.one_apply_coe,MulChar.ringHomComp_apply,
      label_power hz c.toRingHom (by decide : 0 < 18) cz (root x),← pow_succ]
    exact (root x).resolve_left (x.isUnit.map χ).ne_zero
  rw [← MulChar.ringHomComp_pow,base,inv_pow]

omit [IsDomain R] in
theorem multiply_conjugate {K : Type} [Field K] (j : R →+* K)
    (inj : Function.Injective j) (diff : ringChar K ≠ ringChar F)
    (c : R ≃+* R) (χ ψ : MulChar F R)
    (hc : χ.ringHomComp c.toRingHom = χ⁻¹) (pc : ψ.ringHomComp c.toRingHom = ψ⁻¹)
    (ne : χ ≠ 1) (pe : ψ ≠ 1) (both : χ*ψ ≠ 1) :
    jacobiSum χ ψ * c (jacobiSum χ ψ) = (Fintype.card F : R) := by
  change jacobiSum χ ψ * c.toRingHom (jacobiSum χ ψ) = _
  rw [← jacobiSum_ringHomComp,hc,pc]
  apply inj
  rw [map_mul,← jacobiSum_ringHomComp,← jacobiSum_ringHomComp,
    ← MulChar.ringHomComp_inv,← MulChar.ringHomComp_inv,map_natCast]
  apply jacobiSum_mul_jacobiSum_inv diff
    ((MulChar.ringHomComp_ne_one_iff inj).mpr ne) ((MulChar.ringHomComp_ne_one_iff inj).mpr pe)
  rw [← MulChar.ringHomComp_mul]
  exact (MulChar.ringHomComp_ne_one_iff inj).mpr both

theorem jacobi_norm {K : Type} [Field K] [CharZero K] {z : 𝓞 K} (hz : IsPrimitiveRoot z 19)
    (c : (𝓞 K) ≃+* (𝓞 K)) (cz : c z = z^18)
    (χ : MulChar F (𝓞 K)) (root : ∀ x, RootOrZero (χ x))
    (order : orderOf χ = 19) {a b : ℕ} (na : ¬ 19 ∣ a) (nb : ¬ 19 ∣ b)
    (nab : ¬ 19 ∣ a+b) : J χ a b * c (J χ a b) = (Fintype.card F : 𝓞 K) := by
  have h (i : ℕ) (d : ¬ 19 ∣ i) : χ^i ≠ 1 := by
    rw [Ne,← orderOf_dvd_iff_pow_eq_one,order]
    exact d
  have diff : ringChar K ≠ ringChar F := by
    rw [ringChar.eq_zero]
    exact (CharP.ringChar_ne_zero_of_finite F).symm
  exact multiply_conjugate (algebraMap (𝓞 K) K) RingOfIntegers.coe_injective diff
    c _ _ (conjugate_character hz c cz χ root a) (conjugate_character hz c cz χ root b)
    (h a na) (h b nb) (by rw [← pow_add];exact h _ nab)

end MirrorIdeal
namespace MirrorIdeal
open Ideal NumberField IsCyclotomicExtension IsCyclotomicExtension.Rat

def Vanishes (i a b : ℕ) : Prop :=
  0 < i*a%19 ∧ 0 < i*b%19 ∧ i*a%19+i*b%19 < 19

instance (i a b : ℕ) : Decidable (Vanishes i a b) := by unfold Vanishes;infer_instance

theorem coverage {i : ℕ} (pos : 0 < i) (lt : i < 19) :
    Vanishes i 4 8 ∨ Vanishes (i*18%19) 8 16 ∨ i = 18 := by
  have test : ∀ j : Fin 19, 0 < j.val →
      Vanishes j.val 4 8 ∨ Vanishes (j.val*18%19) 8 16 ∨ j.val = 18 :=
    by decide +kernel
  exact test ⟨i,lt⟩ pos

variable {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {19} ℚ K]
  {q m : ℕ} [pr : Fact q.Prime]
  (P : Ideal (𝓞 K)) [hp : P.IsPrime] [hl : P.LiesOver (span {(q:ℤ)})]
  {c : (𝓞 K) ≃+* (𝓞 K)}

theorem use_pair (nd : ¬ q ∣ 19)
    (cc : Function.Involutive c) (A B : 𝓞 K)
    (pa : A*c A = q) (pb : B*c B = q)
    (ma : A ∈ P) (mb : c B ∈ P)
    (test : ∀ σ : (𝓞 K) →+* (𝓞 K), σ A ∈ P ∨ σ (c B) ∈ P ∨ ∀ x, σ (c x) = x) :
    Reversible c P := by
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {19} ℚ K
  have nz : (q : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr pr.out.ne_zero
  have na : A ≠ 0 := left_ne_zero_of_mul (pa.symm ▸ nz : A*c A ≠ 0)
  have nb : B*c B ≠ 0 := by rw [pb];exact nz
  apply on_members cc na (left_ne_zero_of_mul nb) (pa.trans pb.symm)
  intro x hx
  have d : (q:𝓞 K) ∣ (A*c x) * c B := by
    apply divide_all P nd
    intro σ
    rw [map_mul,map_mul]
    rcases test σ with a|b|e
    · exact P.mul_mem_right _ (P.mul_mem_right _ a)
    · exact P.mul_mem_left _ b
    rw [e]
    exact P.mul_mem_right _ (P.mul_mem_left _ hx)
  obtain ⟨y,hy⟩ := d
  have e : A*c x = B*y := by
    apply mul_right_cancel₀ (right_ne_zero_of_mul nb)
    rw [hy,← pb]
    ac_rfl
  have yP : B*y ∈ P := by rw [← e];exact P.mul_mem_right _ ma
  exact ⟨y,(hp.mem_or_mem yP).resolve_left (fun h => disjoint_factors P nd pb h mb),e⟩

theorem split_witness {z : 𝓞 K} (hz : IsPrimitiveRoot z 19)
    (gen : Algebra.adjoin ℤ ({z} : Set (𝓞 K)) = ⊤)
    (cc : Function.Involutive c) (cz : c z = z^18)
    (nd : ¬ q ∣ 19) {F : Type} [Field F] [Fintype F]
    (card : Fintype.card F = q) (size : q = 19*m+1) (pos : 0 < m)
    (f : (𝓞 K) →+* F) (ker : ∀ y, f y = 0 ↔ y ∈ P) (hf : IsPrimitiveRoot (f z) 19) :
    Reversible c P := by
  obtain ⟨χ,root,val⟩ := lift_character hz f hf pos (card.trans size)
  have ord := character_order (card.trans size) pos χ root f val
  have n4 : J χ 4 8 * c (J χ 4 8) = q :=
    (jacobi_norm hz c cz χ root ord (by decide) (by decide) (by decide)).trans
      (congrArg Nat.cast card)
  have n8 : J χ 8 16 * c (J χ 8 16) = q :=
    (jacobi_norm hz c cz χ root ord (by decide) (by decide) (by decide)).trans
      (congrArg Nat.cast card)
  have mem (σ : (𝓞 K) →+* (𝓞 K)) {i a b : ℕ} (l : σ z = z^i)
      (h : Vanishes i a b) : σ (J χ a b) ∈ P := by
    have ip : 0 < i := Nat.pos_of_ne_zero (fun e => by
      have t := h.1
      simp [e] at t)
    exact (ker _).mp (local_vanish (card.trans size) pos hz χ root f val
      σ ip l h.1 h.2.1 h.2.2)
  refine use_pair P nd cc _ _ n4 n8
    (mem (RingHom.id _) (show RingHom.id _ z = z^1 by rw [pow_one];rfl)
      (by decide : Vanishes 1 4 8))
    (mem c.toRingHom cz (by decide : Vanishes 18 8 16)) ?_
  intro σ
  obtain ⟨i,ip,lt,l⟩ := power_label hz σ
  have l' : σ.comp c.toRingHom z = z^(i*18%19) := by
    change σ (c z) = _
    rw [cz,map_pow,l,← pow_mul,reduce_pow hz.pow_eq_one]
  rcases coverage ip lt with h|h|e
  · exact Or.inl (mem σ l h)
  · exact Or.inr (Or.inl (mem (σ.comp c.toRingHom) l' h))
  right;right
  have fix : σ.comp c.toRingHom z = RingHom.id _ z := by rw [l',e];norm_num
  exact agree gen _ _ fix

end MirrorIdeal
namespace MirrorIdeal
open NumberField Ideal IsCyclotomicExtension IsCyclotomicExtension.Rat
variable {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {19} ℚ K]
    {q : ℕ} [pr : Fact q.Prime]
    (P : Ideal (𝓞 K)) [hp : P.IsPrime] [hl : P.LiesOver (span {(q:ℤ)})]
    {c : (𝓞 K) ≃+* (𝓞 K)}

theorem split_prime {z : 𝓞 K} (hz : IsPrimitiveRoot z 19)
    (gen : Algebra.adjoin ℤ ({z} : Set (𝓞 K)) = ⊤)
    (cc : Function.Involutive c) (cz : c z = z^18) (spl : q%19 = 1) :
    Reversible c P := by
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  have nd : ¬ q ∣ 19 := by
    intro d
    have := (Nat.prime_dvd_prime_iff_eq pr.out (by decide : Nat.Prime 19)).mp d
    omega
  have deg : P.inertiaDeg ℤ = 1 := by
    have e : (q:ZMod 19) = 1 := by
      apply ZMod.val_injective
      rw [ZMod.val_natCast,ZMod.val_one,spl]
    rw [inertiaDeg_eq_of_not_dvd q K P nd,e,orderOf_one]
  have : P.IsMaximal := .of_liesOver_isMaximal P (span {(q:ℤ)})
  let F := (𝓞 K) ⧸ P
  let : Field F := Ideal.Quotient.field P
  have size : Nat.card F = q := by
    have h := Ideal.pow_inertiaDeg q P
    rw [deg,pow_one,Ideal.absNorm_apply,Submodule.cardQuot_apply] at h
    exact h.symm
  have : Finite F := Nat.finite_of_card_ne_zero (by rw [size];exact pr.out.ne_zero)
  let : Fintype F := Fintype.ofFinite F
  let f := Ideal.Quotient.mk P
  have ker (x) : f x = 0 ↔ x ∈ P := Ideal.Quotient.eq_zero_iff_mem
  have ne : f z ≠ 1 := by
    intro e
    have t := congrArg f (hz.geom_sum_eq_zero (by decide))
    simp only [map_sum,map_pow,e,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
      mul_one,map_zero] at t
    apply nd
    apply (characteristic (q:=q) P 19).mp
    apply (ker _).mp
    rw [map_natCast]
    exact t
  have ord : orderOf (f z) = 19 := orderOf_eq_prime
    (by rw [← map_pow,hz.pow_eq_one,map_one]) ne
  have hf : IsPrimitiveRoot (f z) 19 := ord ▸ IsPrimitiveRoot.orderOf (f z)
  have card : Fintype.card F = q := by rw [← Nat.card_eq_fintype_card,size]
  exact split_witness (m:=q/19) P hz gen cc cz nd card (by omega)
    (by have := pr.out.two_le;omega) f ker hf

end MirrorIdeal
namespace MirrorIdeal
open NumberField IsCyclotomicExtension IsCyclotomicExtension.Rat Ideal
variable {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {19} ℚ K]

theorem conjugation_19 :
    ∃ C : K ≃ₐ[ℚ] K, Function.Involutive C ∧ C (zeta 19 ℚ K) = zeta 19 ℚ K ^ 18 := by
  let z := zeta 19 ℚ K
  have hz := zeta_spec 19 ℚ K
  have h := hz.pow_of_coprime 18 (by decide)
  have ir := Polynomial.cyclotomic.irreducible_rat (by decide : 0 < 19)
  let C := fromZetaAut h ir
  have cz : C z = z^18 := fromZetaAut_spec h ir
  refine ⟨C,?_,cz⟩
  have fix : C.toAlgHom.comp C.toAlgHom = AlgHom.id ℚ K := by
    apply (hz.powerBasis ℚ).algHom_ext
    rw [hz.powerBasis_gen ℚ]
    change C (C z) = z
    rw [cz,map_pow,cz,← pow_mul,reduce_pow hz.pow_eq_one]
    norm_num
    rfl
  exact fun x => congrArg (fun f : K →ₐ[ℚ] K => f x) fix

theorem integer_reversal (C : K ≃ₐ[ℚ] K) (cc : Function.Involutive C)
    (cz : C (zeta 19 ℚ K) = zeta 19 ℚ K ^ 18) :
    ∃ c : (𝓞 K) ≃+* (𝓞 K), (∀ x : 𝓞 K, (c x : K) = C x) ∧
      ∀ I : Ideal (𝓞 K), Reversible c I := by
  let c := (RingOfIntegers.mapAlgEquiv C).toRingEquiv
  have lift (x : 𝓞 K) : (c x : K) = C x := rfl
  have inv : Function.Involutive c := by
    intro x
    apply RingOfIntegers.coe_injective
    change (c (c x) : K) = (x:K)
    rw [lift,lift,cc x]
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  have hz := zeta_spec 19 ℚ K
  let u := hz.toInteger
  have hu : IsPrimitiveRoot u 19 := hz.toInteger_isPrimitiveRoot
  have gen : Algebra.adjoin ℤ ({u} : Set (𝓞 K)) = ⊤ := adjoin_singleton_eq_top hz
  have act : c u = u^18 := by
    apply RingOfIntegers.coe_injective
    rw [map_pow]
    change (c u : K) = (u:K)^18
    rw [lift]
    exact cz
  refine ⟨c,lift,small_cases inv ?_ ?_ ?_⟩
  · intro q _ P _ _ e
    exact fixed_prime P hu gen inv act e
  · intro q _ P _ _ e
    exact split_prime P hu gen inv act e
  intro q _ P _ _ e
  exact principal inv (period_principal P e)

end MirrorIdeal
end

/- NineteenComparison -/
section
namespace MirrorIdeal
open NumberField Ideal
open scoped nonZeroDivisors Pointwise
variable {K : Type} [Field K]

theorem integral_form [NumberField K] (A : Submodule (𝓞 K) K) (fg : A.FG) :
    ∃ d : 𝓞 K, d ≠ 0 ∧ ∃ I : Ideal (𝓞 K),
      ∀ x : K, x ∈ A ↔ ∃ y ∈ I, (d:K)*x = (y:K) := by
  let B : FractionalIdeal (𝓞 K)⁰ K := ⟨A,FractionalIdeal.isFractional_of_fg fg⟩
  let d := B.den
  have nd : d.val ≠ 0 := nonZeroDivisors.coe_ne_zero d
  have n : (d.val:K) ≠ 0 := fun h => nd (RingOfIntegers.coe_injective h)
  refine ⟨d.val,nd,B.num,?_⟩
  intro x
  let J := Submodule.map (Algebra.linearMap (𝓞 K) K) B.num
  have e : d • A = J := B.den_mul_self_eq_num
  have eq : x ∈ A ↔ (d.val:K)*x ∈ J := by
    rw [← e]
    constructor
    · intro hx
      exact ⟨x,hx,rfl⟩
    rintro ⟨y,hy,t⟩
    have u : (d.val:K)*y = (d.val:K)*x := t
    rwa [← mul_left_cancel₀ n u]
  rw [eq]
  exact ⟨fun ⟨y,hy,t⟩ => ⟨y,hy,t.symm⟩,fun ⟨y,hy,t⟩ => ⟨y,hy,t.symm⟩⟩

variable [Algebra ℚ K]

theorem conjugate_scale (C : K ≃ₐ[ℚ] K) (cc : Function.Involutive C)
    {a b d : K} (norm : a * C a = b * C b) (nb : b ≠ 0) (nd : d ≠ 0) :
    let t := (a * C d)/(b*d)
    t * C t = 1 := by
  have n : C d ≠ 0 := fun e => nd (C.injective (e.trans (map_zero C).symm))
  have b' : C b ≠ 0 := fun e => nb (C.injective (e.trans (map_zero C).symm))
  dsimp
  rw [map_div₀,map_mul,map_mul,cc d,div_mul_div_comm,div_eq_one_iff_eq
    (mul_ne_zero (mul_ne_zero nb nd) (mul_ne_zero b' n))]
  calc
    _ = (a * C a) * (C d * d) := by ac_rfl
    _ = _ := by rw [norm];ac_rfl

theorem adjust (C : K ≃ₐ[ℚ] K) (cc : Function.Involutive C)
    (c : (𝓞 K) ≃+* (𝓞 K)) (lift : ∀ x : 𝓞 K, (c x : K) = C x)
    (A : Submodule (𝓞 K) K) (d : 𝓞 K) (nd : d ≠ 0)
    (I : Ideal (𝓞 K)) (rev : Reversible c I)
    (same : ∀ x : K, x ∈ A ↔ ∃ y ∈ I, (d:K)*x = (y:K)) :
    ∃ t : K, t * C t = 1 ∧ ∀ x ∈ A, t * C x ∈ A := by
  obtain ⟨a,b,_,nb,norm,act⟩ := rev.members
  have b' : (b:K) ≠ 0 := fun h => nb (RingOfIntegers.coe_injective h)
  have d' : (d:K) ≠ 0 := fun h => nd (RingOfIntegers.coe_injective h)
  have norm' : (a:K)*C a = (b:K)*C b := by
    rw [← lift,← lift,← map_mul,← map_mul,norm]
  let t := ((a:K) * C d) / ((b:K)*d)
  refine ⟨t,conjugate_scale C cc norm' b' d',?_⟩
  intro x hx
  obtain ⟨y,hy,e⟩ := (same x).mp hx
  obtain ⟨w,hw,r⟩ := act y hy
  refine (same _).mpr ⟨w,hw,?_⟩
  have h : (a:K)*((C d)*(C x)) = (b:K)*w := by
    rw [← map_mul,e,← lift,← map_mul,← map_mul,r]
  unfold t
  rw [div_mul_eq_mul_div,← mul_div_assoc,div_eq_iff (mul_ne_zero b' d')]
  calc
    _ = ((a:K) * (C d * C x)) * d := by ac_rfl
    _ = _ := by rw [h];ac_rfl

end MirrorIdeal
namespace PrimeMotion
open Module Shortest NumberField IsCyclotomicExtension MirrorIdeal
open scoped nonZeroDivisors
variable {V : Type} [AddCommGroup V] [Module ℚ V]
  [FiniteDimensional ℚ V]

theorem automatic_reversal {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {19} ℚ K] (a : V ≃ₗ[ℚ] V) (pow : a^19 = 1)
    (dim : finrank ℚ (moved a) = 18)
    (L : Submodule ℤ (moved a)) [Module.Finite ℤ L]
    (stable : ∀ v ∈ L, step a v ∈ L) :
    ∃ T : Module.End ℚ (moved a), (∀ x, T (T x) = x) ∧ (∀ v ∈ L, T v ∈ L) ∧
      ∀ v, step a (T (step a v)) = T v := by
  have pr : Fact (Nat.Prime 19) := ⟨by decide⟩
  have : Nontrivial (moved a) := finrank_pos_iff.mp (by omega : 0 < finrank ℚ (moved a))
  let z := zeta 19 ℚ K
  have hz : IsPrimitiveRoot z 19 := zeta_spec 19 ℚ K
  obtain ⟨ρ,hρ⟩ := field_representation pow hz
  have rk : finrank ℚ K = 19-1 := (IsCyclotomicExtension.Rat.finrank 19 K).trans
    (Nat.totient_prime pr.out)
  obtain ⟨f,hf⟩ := identify ρ (by omega)
  have step_f (x : K) : step a (f x) = f (z*x) := by rw [hf,hρ]
  have st (x : K) (hx : f x ∈ L) : f (z*x) ∈ L := by rw [← step_f];exact stable _ hx
  let A : Submodule (𝓞 K) K :=
    { carrier := {x | f x ∈ L}
      zero_mem' := by simp
      add_mem' := fun {x y} hx hy => by
        change f (x+y) ∈ L
        rw [map_add]
        exact L.add_mem hx hy
      smul_mem' := fun b {x} hx => stable_integer hz f.toLinearMap L st b x hx }
  have fg := fg_pullback f.toLinearMap f.injective L A (fun _ h => h)
  obtain ⟨C,cc,cz⟩ := conjugation_19 (K:=K)
  obtain ⟨c,lift,all⟩ := integer_reversal C cc cz
  obtain ⟨d,nd,I,same⟩ := integral_form A fg
  obtain ⟨t,norm,pres⟩ := adjust C cc c lift A d nd I (all I) same
  let T : Module.End ℚ (moved a) := f.toLinearMap.comp
    ((t • C.toLinearMap).comp f.symm.toLinearMap)
  have act (x : K) : T (f x) = f (t * C x) := by
    change f (t * C (f.symm (f x))) = _
    rw [LinearEquiv.symm_apply_apply]
  refine ⟨T,?_,?_,?_⟩
  · intro w
    obtain ⟨x,rfl⟩ := f.surjective w
    rw [act,act,map_mul C,cc x,← mul_assoc,norm,one_mul]
  · intro w hw
    obtain ⟨x,rfl⟩ := f.surjective w
    rw [act]
    exact pres _ hw
  intro w
  obtain ⟨x,rfl⟩ := f.surjective w
  rw [step_f,act,step_f,act,map_mul C]
  have one : z*C z = 1 := by
    have ze : C z = z^18 := cz
    rw [ze,← pow_succ']
    exact hz.pow_eq_one
  congr 1
  calc
    _ = (z*C z) * (t*C x) := by ac_rfl
    _ = _ := by rw [one,one_mul]

end PrimeMotion
namespace Shortest
open Module LowRank FreeJordan PrimeMotion LocalOrder
open OMA.R_oeis_a085495_R1_H2_R2
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} [Finite G]

theorem no_nineteen (dim : finrank ℚ V < 36) (pos : 0 < finrank ℚ V)
    (det : ∀ g ∈ G, LinearEquiv.det g = 1)
    (mx : ∀ K : Subgroup (V ≃ₗ[ℚ] V), Finite K → G ≤ K → G = K)
    (ir : ∀ U : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ U, g x ∈ U) → U = ⊥ ∨ U = ⊤) :
    ¬ 19 ∣ Nat.card G := by
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  intro dv
  obtain ⟨g,ord⟩ := exists_prime_orderOf_dvd_card' 19 dv
  obtain ⟨pg,ng⟩ := orderOf_eq_prime_iff.mp ord
  have pow : g.val^19 = 1 := congrArg G.subtype pg
  have size := prime_rank pow (fun e => ng (Subtype.ext e)) (by omega)
  obtain ⟨Q⟩ := exists_shell rfl pos G
  obtain ⟨L,fin,full,stable,proj,lift,_⟩ := projected Q ir g
  let K := CyclotomicField 19 ℚ
  have : IsCyclotomicExtension {19} ℚ K := CyclotomicField.isCyclotomicExtension 19 ℚ
  have : NumberField K := IsCyclotomicExtension.numberField {19} ℚ K
  obtain ⟨T,sq,act,anti⟩ := automatic_reversal (K:=K) g.val pow size L stable
  exact no_reversing Q g (by decide : 19 ≠ 2) pow size
    (fun d u => by rw [show d = 18 by omega];exact rev_18)
    det mx ir L full stable proj lift T sq act anti

theorem rank_twenty_four_bound (dim : finrank ℚ V = 24)
    (det : ∀ g ∈ G, LinearEquiv.det g = 1)
    (mx : ∀ K : Subgroup (V ≃ₗ[ℚ] V), Finite K → G ≤ K → G = K)
    (ir : ∀ U : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ U, g x ∈ U) → U = ⊥ ∨ U = ⊤)
    (prim : ¬ HasBlocks G) :
    Nat.card G ≤ 2400761264475012763484160000000 :=
  rank24_without_19 dim det mx ir prim (no_nineteen (by omega) (by omega) det mx ir)

end Shortest
end

/- DirectFour -/
section
namespace Paired
open Shortest PrimeMotion Module FreeJordan OMA.R_oeis_a085495_R1_H2_R2
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] {n : ℕ}

theorem short_dvd (dim : finrank ℚ V = n) (lo : 3 ≤ n)
    (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G] (det : ∀ g ∈ G, LinearEquiv.det g = 1)
    (mx : ∀ K : Subgroup (V ≃ₗ[ℚ] V), Finite K → G ≤ K → G = K)
    (ir : ∀ U : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ U, g x ∈ U) → U = ⊥ ∨ U = ⊤) :
    2^(n/2) * (3 * Nat.card G) ∣ minkowskiNumber n := by
  apply TraceGap.assembly (Nat.mul_pos (by positivity) (Nat.mul_pos (by decide) Nat.card_pos))
  intro p pr
  rw [Nat.factorization_mul (by positivity) (Nat.mul_pos (by decide) Nat.card_pos).ne',
    Finsupp.add_apply,Nat.factorization_mul (by decide) Nat.card_pos.ne',Finsupp.add_apply]
  by_cases even : p = 2
  · subst p
    rw [Nat.factorization_pow_self Nat.prime_two,show (Nat.factorization 3) 2 = 0 by decide +kernel,
      zero_add,← extra_two]
    exact Nat.add_le_add_left (two_part dim (by omega) (Coupled.avoid det mx ir)) _
  have ne : ¬ p ∣ 2^(n/2) := fun d => even ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp
    (pr.dvd_of_dvd_pow d))
  rw [Nat.factorization_eq_zero_of_not_dvd ne,zero_add,add_comm]
  by_cases a : p = 3
  · subst p
    rw [show (Nat.factorization 3) 3 = (Nat.factorial 3).factorization 3 by decide +kernel]
    exact TraceGap.motion_bound dim pr (by omega) (fun g pg ng =>
      third_gap g pg (no_third_plane G det mx ir g pg ng))
  rw [Nat.factorization_eq_zero_of_not_dvd (fun d => a ((Nat.prime_dvd_prime_iff_eq
    pr Nat.prime_three).mp d)),add_zero]
  exact minkowski dim (by omega) G pr

end Paired
namespace Shortest
open Module LowRank FreeJordan PrimeMotion LocalOrder BinaryPlane
open OMA.R_oeis_a085495_R1_H2_R2
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} [Finite G]

theorem lack_seven (sm : finrank ℚ V < 12)
    (det : ∀ g ∈ G, LinearEquiv.det g = 1)
    (mx : ∀ K : Subgroup (V ≃ₗ[ℚ] V), Finite K → G ≤ K → G = K)
    (ir : ∀ U : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ U, g x ∈ U) → U = ⊥ ∨ U = ⊤) :
    ¬ 7 ∣ Nat.card G := by
  have : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  intro dv
  obtain ⟨g,ord⟩ := exists_prime_orderOf_dvd_card' 7 dv
  obtain ⟨pg,ng⟩ := orderOf_eq_prime_iff.mp ord
  exact sm.not_ge ((seven_motion det mx ir g pg ng).trans (moved g.val).finrank_le)

theorem direct_four (dim : finrank ℚ V = 4)
    (det : ∀ g ∈ G, LinearEquiv.det g = 1)
    (mx : ∀ K : Subgroup (V ≃ₗ[ℚ] V), Finite K → G ≤ K → G = K)
    (ir : ∀ U : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ U, g x ∈ U) → U = ⊥ ∨ U = ⊤) :
    Nat.card G ≤ 240 := by
  have a := Paired.short_dvd dim (by decide) G det mx ir
  have d : Nat.card G ∣ 480 :=
    (Nat.dvd_div_of_mul_dvd (Nat.dvd_div_of_mul_dvd a)).trans (by decide +kernel)
  by_contra! big
  obtain ⟨k,e⟩ := d
  have lt : k < 2 := by
    by_contra! u
    have := Nat.mul_le_mul_left (Nat.card G) u
    omega
  have sz : Nat.card G = 480 := by interval_cases k <;> omega
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨u,ord⟩ := exists_prime_orderOf_dvd_card' 3 (show 3 ∣ Nat.card G by rw [sz];decide)
  obtain ⟨p,n⟩ := orderOf_eq_prime_iff.mp ord
  have free := free_of_moved dim (show 4 ≤ finrank ℚ (moved u.val) from
    Paired.third_gap u p (no_third_plane G det mx ir u p n))
  obtain ⟨v,q,f⟩ := TraceGap.force_free dim Nat.prime_five (k:=1) rfl (by decide)
    (TraceGap.zero_gap Nat.prime_five) (a:=1) (by decide +kernel) (by rw [sz];decide)
  obtain ⟨i,j,l,r,s⟩ := SquareClass.compatible dim (by decide) (by decide) (by decide)
    u v p q free f
  rw [show i = 2 by omega,show j = 1 by omega] at s
  exact (by decide +kernel : ¬ IsSquare (3^2 * 5^1 : ℕ)) s

end Shortest
end

/- DirectSix -/
section
namespace LocalOrder
open Subgroup

theorem normalizer_even_test {G : Type} [Group G] [Finite G] {p d : ℕ} [pr : Fact p.Prime]
    (even : ∃ z ∈ center G, orderOf z = 2) (odd : Odd p)
    (dv : p ∣ Nat.card G) (simple : ¬ p^2 ∣ Nat.card G)
    (control : ∀ g : G, orderOf g = p → ∀ C : Subgroup G, g ∈ C →
      (∀ x ∈ C, x * g = g * x) → Nat.card C ∣ p * d) :
    ∃ t : ℕ, t ∣ d*(p-1) ∧ 2 ∣ t ∧ Nat.card G/p ≡ t [MOD p] := by
  obtain ⟨P⟩ := Sylow.nonempty (p:=p) (G:=G)
  have e : (Nat.card G).factorization p = 1 := by
    have iff (k : ℕ) : p^k ∣ Nat.card G ↔ k ≤ (Nat.card G).factorization p := (Nat.Prime.pow_dvd_iff_le_factorization pr.out
      (Nat.card_pos (α:=G)).ne')
    have one := (iff 1).mp (by rw [pow_one];exact dv)
    have two := mt (iff 2).mpr simple
    omega
  let S : Subgroup G := P.toSubgroup
  have sz : Nat.card S = p := by rw [show Nat.card S = _ from P.card_eq_multiplicity,e,pow_one]
  let N := normalizer (S : Set G)
  let U := S.subgroupOf N
  have le : S ≤ N := le_normalizer
  have usz : Nat.card U = p := (Nat.card_congr (subgroupOfEquivOfLe le).toEquiv).trans sz
  have : U.Normal := normal_subgroupOf_of_le_normalizer le_rfl
  have : IsCyclic U := isCyclic_of_prime_card usz
  let f := MulAut.conjNormal (H:=U)
  let C := f.ker.map N.subtype
  obtain ⟨g,ord⟩ := exists_prime_orderOf_dvd_card' p (show p ∣ Nat.card U by rw [usz])
  have og : orderOf g.val.val = p := by rw [Subgroup.orderOf_coe,Subgroup.orderOf_coe,ord]
  have mem : g.val.val ∈ C := by
    refine ⟨g.val,MonoidHom.mem_ker.mpr ?_,rfl⟩
    ext h
    have t : g*h = h*g := (IsCyclic.isMulCommutative (α:=U)).is_comm.comm g h
    have m := congrArg U.subtype t
    change g.val * h.val = h.val * g.val at m
    apply congrArg Subtype.val
    change g.val * h.val * g.val⁻¹ = h.val
    rw [m,mul_inv_cancel_right]
  have comm : ∀ x ∈ C, x * g.val.val = g.val.val * x := by
    rintro _ ⟨x,hx,rfl⟩
    have h : f x = 1 := MonoidHom.mem_ker.mp hx
    have i : x*g.val*x⁻¹ = g.val := congrArg (fun t : MulAut U => (t g).val) h
    exact congrArg N.subtype (mul_inv_eq_iff_eq_mul.mp i)
  have cd := control _ og C mem comm
  rw [show Nat.card C = Nat.card f.ker from Subgroup.card_map_of_injective N.subtype_injective] at cd
  have nd : Nat.card N ∣ p * (d * (p-1)) := by
    rw [← f.ker.card_mul_index,index_ker,← mul_assoc]
    apply Nat.mul_dvd_mul cd
    have z := Subgroup.card_subgroup_dvd_card f.range
    rwa [IsCyclic.card_mulAut,usz,Nat.totient_prime pr.out] at z
  have pn : p ∣ Nat.card N := usz ▸ Subgroup.card_subgroup_dvd_card U
  obtain ⟨t,ht⟩ := pn
  refine ⟨t,(Nat.mul_dvd_mul_iff_left pr.out.pos).mp (ht ▸ nd),?_⟩
  have nt : 2 ∣ t := by
    obtain ⟨z,memz,order⟩ := even
    have zn : z ∈ N := by
      apply mem_normalizer_iff.mpr
      intro x
      rw [← mem_center_iff.mp memz x,mul_inv_cancel_right]
    have nz := N.orderOf_dvd_natCard zn
    rw [order,ht] at nz
    exact (Nat.prime_two.dvd_mul.mp nz).resolve_left (by
      rintro ⟨i,h⟩
      obtain ⟨k,hk⟩ := odd
      omega)
  refine ⟨nt,?_⟩
  have count : N.index ≡ 1 [MOD p] := by
    rw [show N.index = _ from P.card_eq_index_normalizer.symm]
    exact card_sylow_modEq_one p G
  rw [← N.card_mul_index,ht,mul_assoc,Nat.mul_div_cancel_left _ pr.out.pos]
  simpa using count.mul_left t

end LocalOrder
namespace Shortest
open Module LowRank FreeJordan PrimeMotion LocalOrder BinaryPlane Subgroup
open OMA.R_oeis_a085495_R1_H2_R2
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} [Finite G]

theorem central_negative (pos : 0 < finrank ℚ V)
    (mx : ∀ K : Subgroup (V ≃ₗ[ℚ] V), Finite K → G ≤ K → G = K)
    (ir : ∀ U : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ U, g x ∈ U) → U = ⊥ ∨ U = ⊤) :
    ∃ z ∈ center G, orderOf z = 2 := by
  obtain ⟨Q⟩ := exists_shell rfl pos G
  obtain ⟨v,hv⟩ := Q.nonempty
  let t : V ≃ₗ[ℚ] V :=
    { toFun := fun x => -x
      invFun := fun x => -x
      left_inv := neg_neg
      right_inv := neg_neg
      map_add' := fun _ _ => neg_add _ _
      map_smul' := by intros;simp }
  have mem : t ∈ G := by
    have e := full_symmetries G mx ir Q.finite ⟨v,hv,Q.ne hv⟩ (fun k _ => Q.act k)
    rw [e]
    exact symmetry Q.finite fun _ h => Q.neg_mem h
  let z : G := ⟨t,mem⟩
  refine ⟨z,mem_center_iff.mpr ?_,orderOf_eq_prime ?_ ?_⟩
  · intro g
    exact Subtype.ext (LinearEquiv.ext fun x => map_neg g.val x)
  · exact Subtype.ext (LinearEquiv.ext fun x => neg_neg x)
  intro h
  have e : -v = v := congrArg (fun a : G => a.val v) h
  have f : (2:ℚ) • v = 0 := by rw [two_smul,← neg_eq_iff_add_eq_zero];exact e
  exact Q.ne hv ((smul_eq_zero.mp f).resolve_left (by norm_num))

theorem direct_six (dim : finrank ℚ V = 6)
    (det : ∀ g ∈ G, LinearEquiv.det g = 1)
    (mx : ∀ K : Subgroup (V ≃ₗ[ℚ] V), Finite K → G ≤ K → G = K)
    (ir : ∀ U : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ U, g x ∈ U) → U = ⊥ ∨ U = ⊤)
    (prim : ¬ HasBlocks G) : Nat.card G ≤ 8640 := by
  have a := Paired.short_dvd dim (by decide) G det mx ir
  have d : Nat.card G ∣ 17280 := remove_prime Nat.prime_seven
    (lack_seven (by omega) det mx ir)
    ((Nat.dvd_div_of_mul_dvd (Nat.dvd_div_of_mul_dvd a)).trans (by decide +kernel))
  by_contra! big
  obtain ⟨k,e⟩ := d
  have lt : k < 2 := by
    by_contra! u
    have := Nat.mul_le_mul_left (Nat.card G) u
    omega
  have sz : Nat.card G = 17280 := by interval_cases k <;> omega
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨t,ht,ev,r⟩ := normalizer_even_test (p:=5) (d:=2)
    (central_negative (by omega) mx ir) (by decide)
    (by rw [sz];decide) (by rw [sz];decide)
    (plane_central (by omega) (by omega) (by decide) det mx ir prim)
  rw [sz] at r
  have lo := Nat.le_of_dvd (by decide : 0 < 2*(5-1)) ht
  have test : ∀ i : Fin 9, i.val ∣ 8 → 2 ∣ i.val → ¬ 17280/5 ≡ i.val [MOD 5] :=
    by decide +kernel
  exact test ⟨t,by omega⟩ ht ev r

end Shortest
end

/- DirectTwelve -/
section
namespace Shortest
open Module LowRank FreeJordan PrimeMotion LocalOrder BinaryPlane
open OMA.R_oeis_a085495_R1_H2_R2
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} [Finite G]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem direct_twelve (dim : finrank ℚ V = 12)
    (det : ∀ g ∈ G, LinearEquiv.det g = 1)
    (mx : ∀ K : Subgroup (V ≃ₗ[ℚ] V), Finite K → G ≤ K → G = K)
    (ir : ∀ U : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ U, g x ∈ U) → U = ⊥ ∨ U = ⊤) :
    Nat.card G ≤ 407586816000 := by
  have d : Nat.card G ∣ 1630347264000 := (Nat.dvd_div_of_mul_dvd
    (Nat.dvd_div_of_mul_dvd (Paired.uniform_dvd dim (by decide) G det mx ir))).trans
      (by decide +kernel)
  by_contra! big
  obtain ⟨k,e⟩ := d
  have lt : k < 4 := by
    by_contra! u
    have := Nat.mul_le_mul_left (Nat.card G) u
    omega
  have a : 3^6 ∣ Nat.card G ∧ 13^1 ∣ Nat.card G := by
    interval_cases k <;> omega
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 13) := ⟨(by decide : Nat.Prime 13)⟩
  have gap : TraceGap.PrimeGap G 3 3 := TraceGap.motion_gap Nat.prime_three (fun g pg ng =>
    Paired.third_gap g pg (no_third_plane G det mx ir g pg ng))
  obtain ⟨g,pg,fg⟩ := TraceGap.force_free dim Nat.prime_three (k:=6) rfl (by decide) gap
    (by decide +kernel) a.1
  obtain ⟨h,ph,fh⟩ := TraceGap.force_free dim (by decide : Nat.Prime 13) (k:=1) rfl (by decide)
    (TraceGap.zero_gap (by decide : Nat.Prime 13)) (by decide +kernel) a.2
  obtain ⟨i,j,ei,ej,s⟩ := SquareClass.compatible dim (by decide) (by decide) (by decide)
    g h pg ph fg fh
  rw [show i = 6 by omega,show j = 1 by omega] at s
  exact (by decide +kernel : ¬ IsSquare (3^6 * 13^1 : ℕ)) s

end Shortest
end

/- DirectTwenty -/
section
namespace Shortest
open Module LowRank FreeJordan PrimeMotion LocalOrder BinaryPlane
open OMA.R_oeis_a085495_R1_H2_R2
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} [Finite G]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem direct_twenty (dim : finrank ℚ V = 20)
    (det : ∀ g ∈ G, LinearEquiv.det g = 1)
    (mx : ∀ K : Subgroup (V ≃ₗ[ℚ] V), Finite K → G ≤ K → G = K)
    (ir : ∀ U : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ U, g x ∈ U) → U = ⊥ ∨ U = ⊤) :
    Nat.card G ≤ 398278863485927424000000 := by
  have a := Paired.uniform_dvd dim (by decide) G det mx ir
  have dv : Nat.card G ∣ 796557726971854848000000 := remove_prime
    (by decide : Nat.Prime 19) (no_nineteen (by omega) (by omega) det mx ir)
    ((Nat.dvd_div_of_mul_dvd (Nat.dvd_div_of_mul_dvd a)).trans (by decide +kernel))
  by_contra! big
  obtain ⟨k,e⟩ := dv
  have lt : k < 2 := by
    by_contra! u
    have := Nat.mul_le_mul_left (Nat.card G) u
    omega
  have sz : Nat.card G = 796557726971854848000000 := by interval_cases k <;> omega
  have d : 5^5 ∣ Nat.card G := by rw [sz];decide +kernel
  have z : 11 ∣ Nat.card G := by rw [sz];decide +kernel
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have : Fact (Nat.Prime 11) := ⟨Nat.prime_eleven⟩
  obtain ⟨h,pow,free⟩ := TraceGap.force_free dim Nat.prime_five (k:=5) rfl (by decide)
    (TraceGap.zero_gap Nat.prime_five) (by decide +kernel) d
  obtain ⟨g,ord⟩ := exists_prime_orderOf_dvd_card' 11 z
  have pg : g^11 = 1 := by rw [← ord,pow_orderOf_eq_one]
  have ne : g ≠ 1 := by intro e;rw [e,orderOf_one] at ord;omega
  have fg := free_of_moved dim (eleven_motion det mx ir g pg ne)
  obtain ⟨a,b,ea,eb,s⟩ := SquareClass.compatible dim (by decide) (by decide) (by decide)
    g h pg pow fg free
  rw [show a = 2 by omega,show b = 5 by omega] at s
  exact (by decide +kernel : ¬ IsSquare (11^2 * 5^5 : ℕ)) s

end Shortest
end

/- DirectPrimitive -/
section
namespace Shortest
open Module LowRank FreeJordan PrimeMotion LocalOrder BinaryPlane
open OMA.R_oeis_a085495_R1_H2_R2
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : Subgroup (V ≃ₗ[ℚ] V)} [Finite G]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem regular_case {n x : ℕ} (ev : Even n) (lo : 14 ≤ n) (hi : n ≤ 30)
    (twenty : n ≠ 20) (special : n ≠ 24)
    (a : 2^(n/2) * (231 * x) ∣ minkowskiNumber n)
    (b : ¬ 19 ∣ x) : 4 * x ≤ 2^n * n.factorial := by
  have c := Nat.dvd_div_of_mul_dvd (Nat.dvd_div_of_mul_dvd a)
  have rem (t : ℕ) (d : minkowskiNumber n / 2^(n/2) / 231 ∣ 19*t) : x ∣ t :=
    remove_prime (by decide : Nat.Prime 19) b (c.trans d)
  have cases : n=14 ∨ n=16 ∨ n=18 ∨ n=22 ∨ n=26 ∨ n=28 ∨ n=30 := by
    obtain ⟨k,h⟩ := ev
    omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have d : x ∣ 19564167168000 := c.trans (by decide +kernel)
    exact (Nat.mul_le_mul_left 4 (Nat.le_of_dvd (by decide) d)).trans (by decide +kernel)
  · have d : x ∣ 159643604090880000 := c.trans (by decide +kernel)
    exact (Nat.mul_le_mul_left 4 (Nat.le_of_dvd (by decide) d)).trans (by decide +kernel)
  · have d : x ∣ 120690564692705280000 := rem _ (by decide +kernel)
    exact (Nat.mul_le_mul_left 4 (Nat.le_of_dvd (by decide) d)).trans (by decide +kernel)
  · have d : x ∣ 219849932644231938048000000 := rem _ (by decide +kernel)
    exact (Nat.mul_le_mul_left 4 (Nat.le_of_dvd (by decide) d)).trans (by decide +kernel)
  · have d : x ∣ 172854811042200918970859520000000 := rem _ (by decide +kernel)
    exact (Nat.mul_le_mul_left 4 (Nat.le_of_dvd (by decide) d)).trans (by decide +kernel)
  · have d : x ∣ 601534742426859198018591129600000000 := rem _ (by decide +kernel)
    exact (Nat.mul_le_mul_left 4 (Nat.le_of_dvd (by decide) d)).trans (by decide +kernel)
  · have d : x ∣ 51691083486224864604133572948787200000000 := rem _ (by decide +kernel)
    exact (Nat.mul_le_mul_left 4 (Nat.le_of_dvd (by decide) d)).trans (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem direct_primitive (ev : Even (finrank ℚ V)) (lo : 4 ≤ finrank ℚ V)
    (hi : finrank ℚ V ≤ 31)
    (det : ∀ g ∈ G, LinearEquiv.det g = 1)
    (mx : ∀ K : Subgroup (V ≃ₗ[ℚ] V), Finite K → G ≤ K → G = K)
    (ir : ∀ U : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ U, g x ∈ U) → U = ⊥ ∨ U = ⊤)
    (prim : ¬ HasBlocks G) :
    ∃ K : Subgroup (V ≃ₗ[ℚ] V), Finite K ∧ 4 * Nat.card G ≤ Nat.card K := by
  by_cases four : finrank ℚ V = 4
  · obtain ⟨K,f,lb⟩ := comparison_group four
    have u := direct_four four det mx ir
    exact ⟨K,f,by omega⟩
  by_cases eight : finrank ℚ V = 8
  · obtain ⟨K,f,lb⟩ := comparison_eight eight
    have a := Paired.short_dvd eight (by decide) G det mx ir
    have d : Nat.card G ∣ 4147200 := remove_prime Nat.prime_seven
      (lack_seven (by omega) det mx ir)
      ((Nat.dvd_div_of_mul_dvd (Nat.dvd_div_of_mul_dvd a)).trans (by decide +kernel))
    have u := Nat.le_of_dvd (by decide) d
    exact ⟨K,f,by omega⟩
  obtain ⟨K,hK,sz⟩ := signed (finrank ℚ V)
  obtain ⟨E,_⟩ := coordinates (rfl : finrank ℚ V = finrank ℚ V)
  let iso := K.equivMapOfInjective E.toMonoidHom E.injective
  refine ⟨_,Finite.of_equiv _ iso.toEquiv,?_⟩
  rw [← Nat.card_congr iso.toEquiv,sz]
  by_cases six : finrank ℚ V = 6
  · rw [six]
    exact (Nat.mul_le_mul_left 4 (direct_six six det mx ir prim)).trans (by decide +kernel)
  by_cases ten : finrank ℚ V = 10
  · have a := Paired.short_dvd ten (by decide) G det mx ir
    have d : Nat.card G ∣ 547430400 := remove_prime Nat.prime_seven
      (lack_seven (by omega) det mx ir)
      ((Nat.dvd_div_of_mul_dvd (Nat.dvd_div_of_mul_dvd a)).trans (by decide +kernel))
    rw [ten]
    exact (Nat.mul_le_mul_left 4 (Nat.le_of_dvd (by decide) d)).trans (by decide +kernel)
  by_cases twelve : finrank ℚ V = 12
  · rw [twelve]
    exact (Nat.mul_le_mul_left 4 (direct_twelve twelve det mx ir)).trans (by decide +kernel)
  by_cases twenty : finrank ℚ V = 20
  · rw [twenty]
    exact (Nat.mul_le_mul_left 4 (direct_twenty twenty det mx ir)).trans (by decide +kernel)
  by_cases special : finrank ℚ V = 24
  · rw [special]
    exact (Nat.mul_le_mul_left 4 (rank_twenty_four_bound special det mx ir prim)).trans
      (by decide +kernel)
  have h : 14 ≤ finrank ℚ V ∧ finrank ℚ V ≤ 30 := by obtain ⟨k,h⟩ := ev; omega
  exact regular_case ev h.1 h.2 twenty special (Paired.uniform_dvd rfl (by omega) G det mx ir)
    (no_nineteen (by omega) (by omega) det mx ir)

end Shortest
end

/- DirectEnd -/
section
namespace LowRank
open OMA.R_oeis_a085495_R1_H2_R2

theorem direct_low_gap (d : ℕ) (hi : d ≤ 31)
    (ih : ∀ u, u < d → Doubles u)
    (V : Type) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (hd : Module.finrank ℚ V = d) (ev : Even d) (lo : 2 ≤ d)
    (G : Subgroup (V ≃ₗ[ℚ] V)) (fG : Finite G) (det : ∀ g ∈ G, LinearEquiv.det g = 1)
    (hmax : ∀ K : Subgroup (V ≃ₗ[ℚ] V), Finite K → G ≤ K → G = K) :
    ∃ K : Subgroup (V ≃ₗ[ℚ] V), Finite K ∧ 4 * Nat.card G ≤ Nat.card K := by
  by_cases two : d = 2
  · exact (rankTwo (hd.trans two) G det hmax).elim
  by_cases ir : ∀ P : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ P, g x ∈ P) → P = ⊥ ∨ P = ⊤
  · by_cases im : HasBlocks G
    · exact block_gap ih hd G det hmax ir im
    exact Shortest.direct_primitive (hd.symm ▸ ev) (by obtain ⟨k,hk⟩ := ev; omega)
      (by omega) det hmax ir im
  push Not at ir
  obtain ⟨P,hP,ne,nt⟩ := ir
  have hp := Submodule.finrank_lt nt
  refine split_case G det hmax P hP
    (ih (Module.finrank ℚ P) (by omega) P rfl (Submodule.one_le_finrank_iff.mpr ne)) ?_
  intro Q hQ
  have hdim := Submodule.finrank_add_eq_of_isCompl hQ
  have hne := Submodule.one_le_finrank_iff.mpr ne
  exact ih (Module.finrank ℚ Q) (by omega) Q rfl (by omega)

theorem direct_low_doubles (d : ℕ) (hi : d ≤ 31) : Doubles d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro V _ _ _ hd lo G fG det
    rcases Nat.even_or_odd d with ev|od
    · have hlo : 2 ≤ d := by obtain ⟨k,hk⟩ := ev; omega
      by_cases hmax : ∀ K : Subgroup (V ≃ₗ[ℚ] V), Finite K → G ≤ K → G = K
      · obtain ⟨K,hK,hc⟩ := direct_low_gap d hi (fun u h => ih u h (by omega))
          V hd ev hlo G fG det hmax
        exact ⟨K,hK,by omega⟩
      · push Not at hmax
        obtain ⟨K,hK,hsub,hne⟩ := hmax
        exact ⟨K,hK,proper_double (lt_of_le_of_ne hsub hne)⟩
    · apply from_matrix hd _ G det
      intro A hA
      obtain ⟨K,hK,e⟩ := OMA.R_oeis_a085495_R1.double od A
      exact ⟨K,hK,e.ge⟩

theorem direct_low : H1 := by
  intro V _ _ _ ev lo hi G fG det mx _
  exact direct_low_gap _ hi (fun u _ => direct_low_doubles u (by omega)) V rfl ev lo G fG det mx

end LowRank
end

theorem OMA.solution : OMA.R_oeis_a085495_R1_H2_R2.H1 := LowRank.direct_low
