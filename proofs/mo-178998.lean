import OMAStatements.S_mo_178998
import Mathlib

-- Problem: mo-178998
-- Upstream: https://mathoverflow.net/questions/178998
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

-- Natural transformations give simplicial homotopies of nerves (prism). Both counterexamples live in one 2-category
-- with two objects 0, 1: 1-cells are pairs of naturals under multiplication, first entry 0 exactly for source 0,
-- no 1-cell from 1 to 0, and 2-cells are the product order.
open OMA.S_mo_178998

variable {C D : SmallCat} {F G : CatFunctor C D}

def side (F G : CatFunctor C D) : Fin 2 → CatFunctor C D
  | 0 => F
  | 1 => G

def step (t : NatTrans F G) {x y} (f : C.Hom x y) : ∀ a b : Fin 2, a.1 ≤ b.1 → D.Hom ((side F G a).obj x) ((side F G b).obj y)
  | 0, 0, _ => F.map f
  | 1, 1, _ => G.map f
  | 0, 1, _ => D.comp (G.map f) (t.app x)

def prism (t : NatTrans F G) {n} (s : NerveSimplex C n) (u : MonoMap n 1) : NerveSimplex D n where
  vert i := (side F G (u.fn i)).obj (s.vert i)
  edge i j h := step t (s.edge i j h) _ _ (u.monotone i j h)
  edge_id i := by
    rw [s.edge_id]
    generalize_proofs h
    generalize u.fn i = a at *
    fin_cases a <;> simp [step, side, F.map_id, G.map_id]
  edge_comp i j k h l := by
    rw [← s.edge_comp i j k h l]
    generalize_proofs p q r
    revert p q r
    generalize u.fn i = a, u.fn j = b, u.fn k = c
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [step, side, F.map_comp, G.map_comp, D.assoc, ← t.naturality]

def homot (t : NatTrans F G) : SimpHomotopy (nerveMap F) (nerveMap G) :=
  ⟨⟨fun p => prism t p.1 p.2, fun _ _ => rfl⟩, fun _ => rfl, fun _ => rfl⟩

def p : SimpMap (nerve (ProdCat C D)) (SimpProd (nerve C) (nerve D)) :=
  ⟨fun s => ((nerveMap ⟨Prod.fst, Prod.fst, fun _ => rfl, fun _ _ => rfl⟩).app s, (nerveMap ⟨Prod.snd, Prod.snd, fun _ => rfl, fun _ _ => rfl⟩).app s), fun _ _ => rfl⟩

def q : SimpMap (SimpProd (nerve C) (nerve D)) (nerve (ProdCat C D)) :=
  ⟨fun s => ⟨fun i => (s.1.vert i, s.2.vert i), fun i j h => (s.1.edge i j h, s.2.edge i j h),
    fun i => Prod.ext (s.1.edge_id i) (s.2.edge_id i), fun i j k h l => Prod.ext (s.1.edge_comp i j k h l) (s.2.edge_comp i j k h l)⟩, fun _ _ => rfl⟩

lemma K {T : CatFunctor C TerminalCat} {c : CatFunctor TerminalCat C} (t : NatTrans (c.comp T) (.id C)) : IsSimpContractible (nerve C) :=
  ⟨⟨fun _ => ⟨⟩, fun _ _ => rfl⟩, ⟨fun _ => (nerveMap c).app ⟨fun _ => ⟨⟩, fun _ _ _ => ⟨⟩, fun _ => rfl, fun _ _ _ _ _ => rfl⟩, fun _ _ => rfl⟩,
    homot t, ⟨fun _ => ⟨⟩, fun _ _ => rfl⟩, fun _ => rfl, fun _ => rfl⟩

abbrev M : Strict2Cat where
  Obj := Fin 2
  Hom x y := ⟨{v : ℕ × ℕ // (v.1 = 0 ↔ x = 0) ∧ (y = 0 → x = 0)}, fun a b => PLift (a ≤ b), fun _ => ⟨le_rfl⟩, fun g f => ⟨f.1.trans g.1⟩,
    fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩
  id1 x := ⟨(x, 1), by simp [← Fin.val_eq_zero_iff]⟩
  hcompObj g f := ⟨g.1 * f.1, by have := g.2; have := f.2; simp; tauto⟩
  hcompMap g f := ⟨mul_le_mul' (α := ℕ × ℕ) g.1 f.1⟩
  hcomp_id _ _ := rfl
  hcomp_comp _ _ _ _ := rfl
  id1_hcompObj {x y} f := by
    have := f.2
    apply Subtype.ext
    fin_cases y <;> ext <;> simp_all [eq_comm]
  hcompObj_id1 {x y} f := by
    have := f.2
    apply Subtype.ext
    fin_cases x <;> ext <;> simp_all [eq_comm]
  hcompObj_assoc _ _ _ := Subtype.ext (mul_assoc ..)

lemma N : ¬ IsTwoOneCat M := fun h => by
  obtain ⟨_, i, _⟩ := @h 0 0 ⟨0, by simp⟩ ⟨(0, 1), by simp⟩ ⟨by simp⟩
  exact absurd i.1.2 (by simp)

def a (n : ℕ) : (M.Hom 1 1).Obj := ⟨(n + 1, 1), by simp⟩

theorem OMA.solution : type_of% @OMA.S_mo_178998.main := by
  refine ⟨fun C I h X => K (h X).some.unitIso.inv, fun C A B P a b h X => let ⟨e, _⟩ := h X; ⟨p.comp (nerveMap e.toFun), (nerveMap e.invFun).comp q, homot e.unitIso.inv,
      ⟨fun x => p.app ((homot e.counitIso.hom).hom.app (q.app x.1, x.2)), fun _ _ => rfl⟩, fun _ => rfl, fun _ => rfl⟩, ⟨M, N, ⟨0, fun X => ?_⟩, fun I h => ?_⟩,
    M, 1, 1, 0, a 0, a 1, N, fun X => ?_, fun h => ?_⟩
  · exact K (T := ⟨fun _ => ⟨⟩, fun _ => ⟨⟩, fun _ => rfl, fun _ _ => rfl⟩) (c := ⟨fun _ => ⟨0, by simp⟩, fun _ => ⟨le_rfl⟩, fun _ => rfl, fun _ _ => rfl⟩)
      ⟨fun v => ⟨bot_le (a := v.1)⟩, fun _ => rfl⟩
  · obtain ⟨e⟩ := h 0
    let w := e.invFun.obj ⟨⟩
    exact absurd (e.unitIso.hom.app ⟨(w.1.1, w.1.2 + 1), w.2⟩).1.2 w.1.2.not_succ_le_self
  · exact ⟨⟨fun h => ⟨⟨h.1, h.2.1, by simp⟩, ⟨by simp [a, Prod.le_def, h.2.1.2 (h.2.2 rfl)]⟩, ⟨by simp [a, Prod.le_def, h.2.1.2 (h.2.2 rfl)]⟩, rfl, rfl⟩, fun f => ⟨⟨f.1⟩, rfl⟩, fun _ => rfl, fun _ _ => rfl⟩,
      ⟨fun p => ⟨p.mor.1, p.mor.2.1, fun _ => p.mor.2.1.1 (by have := p.iso.inv.1.1; simp [a] at this; omega)⟩, fun f => ⟨f.cell.1⟩, fun _ => rfl, fun _ _ => rfl⟩,
      ⟨⟨fun _ => ⟨le_rfl⟩, fun _ => rfl⟩, ⟨fun _ => ⟨le_rfl⟩, fun _ => rfl⟩, fun _ => rfl, fun _ => rfl⟩,
      ⟨⟨fun _ => ⟨⟨le_rfl⟩, rfl⟩, fun _ => rfl⟩, ⟨fun _ => ⟨⟨le_rfl⟩, rfl⟩, fun _ => rfl⟩, fun _ => rfl, fun _ => rfl⟩⟩
  · obtain ⟨e⟩ := h 1
    exact absurd (((e.invFun.app (n := 0) ⟨⟨fun _ => M.id1 _, fun _ _ _ => ⟨le_rfl⟩, fun _ => rfl, fun _ _ _ _ _ => rfl⟩, fun _ u =>
      ⟨fun i => a (u.fn i), fun i j h => ⟨Nat.succ_le_succ (u.monotone i j h), le_rfl⟩, fun _ => rfl, fun _ _ _ _ _ => rfl⟩, 
      fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩).vert 0).2.2 rfl) (by simp)

