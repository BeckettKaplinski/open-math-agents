import OMAStatements.S_mo_171417
import Mathlib

open OMA.S_mo_171417

-- The Lie algebra carriers become additive commutative groups, so signs are handled by abel; the adjoint map is shown to be
-- a Lie homomorphism in one step from the cocycle, mixed and Maurer-Cartan axioms; the integer witnesses go to grind.
namespace SemidirectAdjoint

variable {R : RawCommRing} {L G H : RawLieAlg R}

instance : Add L.car := ⟨L.add⟩
instance : Neg L.car := ⟨L.neg⟩
instance : Zero L.car := ⟨L.zero⟩

theorem ha (a b : L.car) : L.add a b = a + b := rfl
theorem hn (a : L.car) : L.neg a = -a := rfl
theorem hz : L.zero = 0 := rfl

abbrev ag (h : IsLieAlg L) : AddCommGroup L.car :=
  { AddGroup.ofLeftAxioms h.add_assoc h.zero_add fun a => (h.add_comm _ _).trans (h.add_neg a) with
    add_comm := h.add_comm }

theorem mapn (h : IsLieAlg L) (f : L.car → L.car)
    (hf : ∀ a b, f (L.add a b) = L.add (f a) (f b)) (a) : f (L.neg a) = L.neg (f a) :=
  let := ag h
  (AddMonoidHom.mk' f hf).map_neg a

theorem anti (h : IsLieAlg L) (a b) : L.br a b = L.neg (L.br b a) := by
  let := ag h
  have e := h.br_self (L.add a b)
  rw [h.br_add_left, h.br_add_right, h.br_add_right, h.br_self, h.br_self] at e
  simp only [ha, hz, zero_add, add_zero] at e
  exact eq_neg_of_add_eq_zero_left e

theorem lie {d : RawLieDerAction G H}
    (g : IsLieAlg G) (h : IsLieAlg H) (p : IsLieDerAction d) : IsLieAlg (semidirectLie d) := by
  let := ag h
  have h' := h
  cases g
  cases h'
  constructor <;> intros <;> apply Prod.ext <;> try solve_by_elim
  all_goals simp only [semidirectLie, lieSub, h.br_add_left, h.br_add_right, h.br_smul_left, h.br_smul_right,
      h.br_self, h.smul_add, p.act_add_left, p.act_add_right, p.act_smul_left, p.act_smul_right,
      p.act_der, p.act_br, fun a => mapn h _ (h.br_add_right a), fun a => mapn h _ (p.act_add_right a), fun a => mapn h _ (h.smul_add a)]
  iterate 3 (simp only [ha, hn, hz]; abel)
  rename_i a b c
  rw [anti h (d.act a.2 b.1), anti h (d.act b.2 c.1), anti h (d.act c.2 a.1), ← h.jacobi a.1 b.1 c.1]
  simp only [ha, hn]
  abel

theorem hom (D : RawSemidirectAdjointData) (v : IsValidAdjointData D) (a) :
    IsLieHom (semidirectLie D.dphi) (semidirectLie D.dphi) (semidirectAdMap D a) := by
  let h := v.hLie_ok
  let u := v.adH_hom a.1
  let w := v.Phi_hom a.2
  let g := v.adG_hom a.2
  let := ag h
  constructor <;> intros <;> apply Prod.ext <;>
    simp only [semidirectLie, semidirectAdMap, lieSub, u.map_add, u.map_smul,
      u.map_br, w.map_add, w.map_smul, w.map_br, g.map_add, g.map_smul, g.map_br, v.Phi_dphi_equiv, v.gamma_add, v.gamma_smul, h.smul_add, h.br_add_left,
      h.br_add_right, v.dphi_ok.act_add_right, mapn h _ u.map_add, mapn h _ w.map_add]
  · simp only [ha]; abel
  rename_i x y
  rw [anti h _ (D.gamma _ (D.adG _ y.2)), ← v.gamma_br_mixed _ _ (D.Phi _ y.1), ← v.gamma_br_mixed _ _ (D.Phi _ x.1), ← v.gamma_mc]
  simp only [lieSub, ha, hn]
  abel

theorem grp {G H : RawGrp} {φ : RawGrpAction G H}
    (g : IsGrp G) (h : IsGrp H) (p : IsGrpAction φ) : IsGrp (semidirectGrp φ) := by
  cases g; cases h; cases p
  constructor <;> intros <;> apply Prod.ext <;> grind [semidirectGrp]

theorem comp (D : RawSemidirectAdjointData) (v : IsValidAdjointData D) (p q x) :
    semidirectAdMap D ((semidirectGrp D.φ).mul p q) x =
      semidirectAdMap D p (semidirectAdMap D q x) := by
  apply Prod.ext <;> simp only [semidirectAdMap, semidirectGrp, v.adG_mul, v.adH_mul, v.Phi_mul,
    v.gamma_cocycle, v.gamma_equiv, (v.Phi_hom _).map_add, (v.adH_hom _).map_add,
    v.Phi_adH_equiv, v.hLie_ok.add_assoc]
theorem ia (a b : Int) : Int.add a b = a + b := rfl
theorem im (a b : Int) : Int.mul a b = a * b := rfl
theorem ine (a : Int) : Int.neg a = -a := rfl

end SemidirectAdjoint

open SemidirectAdjoint in
theorem OMA.solution : type_of% @OMA.S_mo_171417.main := by
  refine ⟨⟨fun _ _ _ => grp, fun _ _ _ _ _ => lie⟩, fun D v => ?_, ?_, ?_, by grind [semidirectAdMap, ia, im, ine], ⟨rfl, nofun⟩, by decide⟩
  · have c := comp D v
    have az (a) := (v.hLie_ok.add_comm a _).trans (v.hLie_ok.zero_add _)
    have i x : semidirectAdMap D (semidirectGrp D.φ).one x = x := by
      simp [semidirectAdMap, semidirectGrp, v.adG_one, v.adH_one, v.Phi_one, v.gamma_one, az]
    have h := grp v.G_ok v.H_ok v.φ_ok
    refine ⟨hom D v, i, c, fun p x => ⟨(c _ _ _).symm.trans ((congrArg (semidirectAdMap D · x) (h.mul_inv p)).trans (i x)), (c _ _ _).symm.trans ((congrArg (semidirectAdMap D · x) (h.inv_mul p)).trans (i x))⟩, fun A h k l p x => ?_, fun hp hg h g y x => by simp [semidirectAdMap, hp, hg, az]⟩
    have e : (semidirectGrp D.φ).mul (p.1, D.G.one) (D.H.one, p.2) = p := by
      simp [semidirectGrp, v.φ_ok.act_one, v.G_ok.one_mul, v.H_ok.mul_one]
    rw [← e]
    exact (h _ _ _).trans ((k _ _).trans ((congrArg _ (l _ _)).trans (c _ _ _).symm))
  all_goals constructor <;> (try constructor) <;> intros <;> (try constructor) <;> intros <;> grind [lieSub, ia, im, ine]
