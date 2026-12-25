import OMAStatements.S_mo_100636
import Mathlib

-- Problem: mo-100636
-- Upstream: https://mathoverflow.net/questions/100636
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_mo_100636

variable {K U V : Type} {F : FieldData K} {A : VSpace F U} {B : VSpace F V}

-- Transport of the vector space structure along a bijection.
def X.W (B : VSpace F V) (e : U ≃ V) : VSpace F U := by
  refine ⟨e.symm B.zero, fun x y => e.symm (B.add (e x) (e y)), fun x => e.symm (B.neg (e x)),
    fun a x => e.symm (B.smul a (e x)), ?_, ?_, ?_, ?_, fun x y => by rw [B.add_comm], ?_, ?_, ?_, ?_⟩ <;>
  simp [B.add_assoc, B.zero_add, B.add_zero, B.add_left_neg, B.one_smul, B.mul_smul, B.smul_add, B.add_smul]

-- The scalars as a vector space, so that functionals are linear maps.
def X.L (f : LinFunc B) : LinMap B (V := K) { F with
    smul := F.mul
    one_smul := F.one_mul
    mul_smul := F.mul_assoc
    smul_add := F.left_distrib
    add_smul := fun a b x => by rw [F.mul_comm, F.left_distrib, F.mul_comm x, F.mul_comm x] } :=
  ⟨f.toFun, f.map_add, f.map_smul⟩

lemma X.s (f : LinMap A B) (x y) : InKer f (A.add x (A.neg y)) ↔ f.toFun x = f.toFun y := by
  have e := f.map_add (A.add x (A.neg y)) y
  rw [A.add_assoc, A.add_left_neg, A.add_zero] at e
  rw [InKer, e]
  exact ⟨fun h => by rw [h, B.zero_add], fun h => by
    simpa [B.add_assoc, B.add_comm (f.toFun y), B.add_left_neg, B.add_zero] using congrArg (B.add · (B.neg (f.toFun y))) h⟩

lemma X.a {J : LinMap A B} {l : LinFunc B} : HasCorankOne J l → ∀ v, (InIm J v ↔ l.toFun v = F.zero) ∧
    (InIm J v ↔ ¬ Function.Surjective (augMap J v)) := fun ⟨⟨w, n⟩, h⟩ v => by
  refine ⟨h v, fun ⟨u, e⟩ s => ?_, fun s => ?_⟩
  · obtain ⟨⟨x, t⟩, r⟩ := s w
    exact n ((h w).1 ⟨A.add x (A.smul t u), by rw [J.map_add, J.map_smul, e]; exact r⟩)
  · by_contra k
    refine s fun w => ?_
    obtain ⟨u, e⟩ := (h _).2 ((X.s (X.L l) w (B.smul (F.mul (l.toFun w) (F.inv (l.toFun v))) v)).2 (by
      change _ = l.toFun _
      rw [l.map_smul, F.mul_assoc, F.mul_comm (F.inv _), F.mul_inv_cancel _ (k ∘ (h v).2), F.mul_one]; rfl))
    exact ⟨(u, _), by rw [augMap, e, B.add_assoc, B.add_left_neg, B.add_zero]⟩

theorem OMA.solution : type_of% @OMA.S_mo_100636.main := by
  refine ⟨fun f d s k => ?_, fun p f s b => ⟨fun ⟨e, h⟩ => ⟨_, h⟩, fun ⟨a, h⟩ => ?_⟩, fun f a r l i k => ?_, fun _ _ => X.a,
    fun f v J l h g => ⟨Quot.lift (fun b p => (l p).toFun ((v p).toFun b)) fun a b ⟨c, e⟩ => funext fun p =>
      (X.s (compLin (X.L (l p)) (v p)) a b).1 (((h p).2 _).1 (e ▸ g p c)), fun _ _ => rfl,
      fun b => forall_congr' fun p => (X.a (h p) _).1.symm.trans (X.a (h p) _).2⟩, ?_⟩
  · let e := Equiv.ofBijective (Quot.lift d.toFun fun a b h => (X.s d a b).1 ((k _).2 h))
      ⟨by rintro ⟨a⟩ ⟨b⟩ h; exact Quot.sound ((k _).1 ((X.s d a b).2 h)), fun t => (s t).elim fun b h => ⟨.mk _ b, h⟩⟩
    exact ⟨X.W _ e, ⟨e, fun _ _ => e.apply_symm_apply _, fun _ _ => e.apply_symm_apply _⟩, e.bijective, fun _ => rfl⟩
  · obtain ⟨e, rfl⟩ := s a
    exact ⟨e, h⟩
  · let e : _ ≃ KerSub r := .ofBijective (fun x => ⟨a.toFun (f.toFun x), (k _).1 ⟨_, rfl⟩⟩)
      ⟨fun x y h => l.1 (i (congrArg Subtype.val h)), fun ⟨t, h⟩ => by
        obtain ⟨u, rfl⟩ := (k t).2 h
        obtain ⟨x, rfl⟩ := l.2 u
        exact ⟨x, rfl⟩⟩
    exact ⟨X.W ‹_› e.symm, ⟨e, by simp [X.W], by simp [X.W]⟩, e.bijective, fun _ => rfl⟩
  · unfold HasCorankOne InIm
    decide +kernel
