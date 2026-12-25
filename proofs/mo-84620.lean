import OMAStatements.S_mo_84620

open OMA.S_mo_84620 Matrix DihedralGroup IsLocalRing

-- Counterexample: the dihedral group of order 8 in GL 2 over Z localized at 3 (universal ring) and A = Z / 9.
-- rep 0 is the integral representation and rep 1 its conjugate by the shear (1 3; 0 1), equal to rep 0 modulo 3
-- but not modulo 9, so no relative strict equivalence over A can exist.
namespace DihedralNine
noncomputable section
universe u v w x

abbrev G := ULift.{u} (DihedralGroup 4)

def mats (a : ℤ) : DihedralGroup 4 → Matrix (Fin 2) (Fin 2) ℤ
  | r i => !![-a, a ^ 2 + 1; -1, a] ^ i.val
  | sr i => !![1, -2 * a; 0, -1] * !![-a, a ^ 2 + 1; -1, a] ^ i.val

def rep (c : Fin 2) (S : Type*) [CommRing S] : G →* GL (Fin 2) S :=
  (GeneralLinearGroup.map (Int.castRingHom S)).comp ((MonoidHom.toHomUnits {
    toFun := mats (3 * c.val)
    map_one' := by decide +revert +kernel
    map_mul' := by decide +revert +kernel }).comp ⟨⟨ULift.down, rfl⟩, fun _ _ => rfl⟩)

lemma natural {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T) (c) (g : G) :
    GeneralLinearGroup.map f (rep c S g) = rep c T g := by
  ext
  exact map_intCast f _

abbrev K := ULift.{v} (ZMod 3)
abbrev A := ULift.{w} (ZMod 9)
abbrev Z := ULift.{w} ℤ

instance {T : Type*} [CommRing T] : Subsingleton (Z.{w} →+* T) :=
  ⟨fun f g => RingHom.ext fun z => (map_intCast f z.down).trans (map_intCast g z.down).symm⟩

abbrev c (T : Type*) [CommRing T] : Z.{w} →+* T := (Int.castRingHom T).comp ULift.ringEquiv.toRingHom

abbrev p := RingHom.ker (c.{w} (ZMod 3))
instance : p.IsPrime := RingHom.ker_isPrime _
abbrev R := Localization.AtPrime p.{w}

instance : IsNoetherianRing R :=
  have := isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm
  IsLocalization.isNoetherianRing p.primeCompl _ this

instance : IsLocalRing A :=
  have : Nontrivial A := ⟨0, 1, by decide⟩
  .of_isUnit_or_isUnit_one_sub_self (by simp_rw [isUnit_iff_exists_inv]; decide +kernel)

instance {T : Type*} [CommRing T] : Subsingleton (R.{w} →+* T) :=
  ⟨fun _ _ => IsLocalization.ringHom_ext p.primeCompl (Subsingleton.elim _ _)⟩

def iso {S : Type*} [CommRing S] [IsLocalRing S] (f : S →+* ZMod 3) : ResidueField S ≃+* K.{v} :=
  have h := ZMod.ringHom_surjective f
  (Ideal.quotEquivOfEq (ker_eq_maximalIdeal f h).symm).trans
    ((RingHom.quotientKerEquivOfSurjective h).trans ULift.ringEquiv.symm)

def eA : ResidueField A ≃+* K :=
  iso ((ZMod.castHom (by decide : 3 ∣ 9) _).comp ULift.ringEquiv.toRingHom)

def eR : ResidueField R ≃+* K :=
  iso (IsLocalization.lift (M := p.primeCompl) (g := c _) fun y => .mk0 _ y.2)

def toCoeff {T : Type*} [CommRing T] [IsLocalRing T] (e : ResidueField T ≃+* K.{v}) :
    R.{w} →+* T :=
  IsLocalization.lift (M := p.primeCompl) (g := c _) fun y => (residue_ne_zero_iff_isUnit _).1 fun h => y.2 <|
    (DFunLike.congr_fun (Subsingleton.elim _ ((ULift.ringEquiv.toRingHom.comp (residueToField e)).comp (c T))) y.1).trans ((congrArg (fun x => ULift.ringEquiv (e x)) h).trans (by simp))

lemma irr : AbsolutelyIrreducible (rep 0 K.{v}) := by
  intro L _ _ W h
  simp only [natural] at h
  have swap (z : Fin 2 → L) (hz : z ∈ W) : ![z 1, z 0] ∈ W := by
    convert h ⟨sr 1⟩ z hz
    ext i
    fin_cases i <;> simp [rep, mats, show (1 : ZMod 4).val = 1 from rfl]
  have key (y) (hy : y ∈ W) (h0 : y 0 ≠ 0) : W = ⊤ := by
    have h2 : (2 : L) ≠ 0 :=
      fun h => (by decide : (2 : K.{v}) ≠ 0) ((algebraMap K L).injective (by rw [map_ofNat, map_zero, h]))
    have he : ![1, 0] ∈ W := by
      convert W.smul_mem (2 * y 0)⁻¹ (W.add_mem hy (h ⟨sr 0⟩ y hy))
      ext i
      fin_cases i <;> simp [rep, mats, vecHead, vecTail]
      field_simp
      ring
    refine top_unique fun a _ => ?_
    convert W.add_mem (W.smul_mem (a 0) he) (W.smul_mem (a 1) (swap _ he)) using 1
    ext i
    fin_cases i <;> simp
  refine or_iff_not_imp_left.2 fun hn => ?_
  have ⟨z, hz, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  by_cases h0 : z 0 = 0
  · exact key _ (swap z hz) fun h1 => hne (by ext i; fin_cases i <;> assumption)
  · exact key z hz h0

lemma classify {S : Type*} [CommRing S] [IsLocalRing S] {e : ResidueField S ≃+* K.{v}}
    {σ : G →* GL (Fin 2) S} (h : IsLifting e (rep 0 K.{v}) σ) :
    StrictEquiv e σ ((GeneralLinearGroup.map (toCoeff.{v,w} e)).comp (rep 0 R)) := by
  rw [show (GeneralLinearGroup.map (toCoeff e)).comp (rep 0 R) = rep 0 S from MonoidHom.ext (natural _ _)]
  let P := ∑ g, -(σ g * (rep 0 S g)⁻¹).val
  let f := residueToField e
  have hp : f.mapMatrix P = 1 := by
    have ht (g) : f.mapMatrix (σ g * (rep 0 S g)⁻¹).val = 1 := by
      change (GeneralLinearGroup.map f (σ g * (rep 0 S g)⁻¹)).val = _
      rw [map_mul, map_inv, natural, h, mul_inv_cancel, Units.val_one]
    simp only [P, map_sum, map_neg, ht]
    decide
  have hu : IsUnit P := by
    have : IsLocalHom f := RingHom.isLocalHom_comp _ _
    exact (isUnit_iff_isUnit_det _).2 (isUnit_of_map_unit f _ (by simp [f.map_det, hp]))
  refine ⟨hu.unit, Units.ext hp, fun g => eq_mul_inv_iff_mul_eq.2 (Units.ext ?_)⟩
  simp only [Units.val_mul, IsUnit.unit_spec, P, Finset.mul_sum, Finset.sum_mul]
  exact Fintype.sum_equiv (.mulLeft g) _ _ fun a => by simp [mul_assoc]

lemma co {T : Type*} [CommRing T] [IsLocalRing T] (e : ResidueField T ≃+* K) : CoeffHom eR e (toCoeff e) :=
  DFunLike.congr_fun (Subsingleton.elim ((residueToField e).comp (toCoeff e)) (residueToField eR))

lemma li : IsLifting eA (rep 0 K) (rep 1 A) := fun g => by
  rw [natural]
  decide +revert +kernel

lemma cst (a : A) : ∃ n : ℕ, n = a := ⟨a.down.val, ULift.ext _ _ (ZMod.natCast_zmod_val _)⟩

end
end DihedralNine

open DihedralNine in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_84620.main) := by
  intro H
  let : TopologicalSpace (DihedralGroup 4) := ⊥
  let : DiscreteTopology (DihedralGroup 4) := ⟨rfl⟩
  let F : A →+* A := RingHom.ulift (.id _)
  have ⟨g, ⟨_, _, P, hP, hg⟩, _⟩ := H K 2 G (rep 0 _) (isOpen_discrete _) irr A eA _ li (top_unique fun a _ => by obtain ⟨n, rfl⟩ := cst a; exact natCast_mem _ n) R eR _
    ⟨natural _ _, fun _ _ _ _ e _ h => ⟨toCoeff e, ⟨co e, classify h⟩, fun _ _ => Subsingleton.elim _ _⟩⟩ _ (co eA) (classify li) A eA F (fun a => by obtain ⟨n, rfl⟩ := cst a; simp only [map_natCast]) (rep 1 _) li (natural _ _)
  have he := congrArg (GeneralLinearGroup.map F) (hg ⟨sr 0⟩)
  rw [map_mul, map_mul, map_inv, hP, MonoidHom.comp_apply, natural, natural, natural, one_mul, inv_one, mul_one] at he
  revert he
  decide +kernel
