import OMAReductions.R_fox_trapezoidal_conjecture_alternating_knots_R1

-- Credit: @Qwert-ly
-- Credit: @para1lel
-- Credit: @TurtlesMaster1
-- Source: https://arxiv.org/abs/2504.20967
-- (Ralph H. Fox, Some problems in knot theory, Topology of 3-Manifolds and Related Topics,
-- Prentice-Hall, 1962; see also https://arxiv.org/abs/2504.20967)
-- Settled classical theorem (Seifert 1934, Torres 1953, Crowell 1959):
-- Palindromicity of the Alexander polynomial of every planar alternating knot diagram (n >= 3).

noncomputable section
open Polynomial Matrix
open OMA.S_fox_trapezoidal_conjecture_alternating_knots
  (nextSeg IsAlternatingDiagram alexanderEntry alexanderPoly)

namespace FoxFaces

private abbrev Arc (m : ℕ) := Fin (m + 1)
private abbrev Face (m : ℕ) := Fin (m + 1 + 2)
private abbrev Poly := Polynomial ℚ

variable {m : ℕ}

private def step (a : Arc m) : Arc m :=
  ⟨(a.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩

private lemma step_bij : Function.Bijective (step (m := m)) := by
  have h : Function.Injective (step (m := m)) := by
    intro a b hab
    have e := congrArg Fin.val hab
    change (a.val + 1) % (m + 1) = (b.val + 1) % (m + 1) at e
    apply Fin.ext
    have f (x : Arc m) : (x.val + 1) % (m + 1) =
        if x.val = m then 0 else x.val + 1 := by
      split
      · rename_i hx
        rw [hx, Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by omega)
    rw [f, f] at e
    split_ifs at e <;> omega
  exact ⟨h, Finite.injective_iff_surjective.mp h⟩

private lemma around (P : Arc m → Prop) (a : Arc m) (ha : P a)
    (h : ∀ b, P b → P (step b)) : ∀ b, P b := by
  have aux (k : ℕ) : P ⟨(a.val + k) % (m + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ := by
    induction k with
    | zero => simpa [Nat.mod_eq_of_lt a.isLt] using ha
    | succ k ih =>
      have eq : step (m := m) ⟨(a.val + k) % (m + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ =
          ⟨(a.val + k.succ) % (m + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ := by
        apply Fin.ext
        change ((a.val + k) % (m + 1) + 1) % (m + 1) = (a.val + k + 1) % (m + 1)
        exact Nat.mod_add_mod _ _ _
      rw [← eq]
      exact h _ ih
  intro b
  have eq : (⟨(a.val + (m + 1 + b.val - a.val)) % (m + 1),
      Nat.mod_lt _ (Nat.succ_pos _)⟩ : Arc m) = b := by
    apply Fin.ext
    change (a.val + (m + 1 + b.val - a.val)) % (m + 1) = b.val
    rw [Nat.add_sub_of_le (by omega), Nat.add_mod_left, Nat.mod_eq_of_lt b.isLt]
  rw [← eq]
  exact aux _

-- L,R are the sides of an even segment and l,r those of the following odd one.
private structure Diagram (m : ℕ) where
  i : Equiv.Perm (Arc m)
  j : Equiv.Perm (Arc m)
  s : Arc m → Bool
  L : Arc m → Face m
  R : Arc m → Face m
  l : Arc m → Face m
  r : Arc m → Face m
  cover : ∀ f, ∃ a, f = L a ∨ f = R a ∨ f = l a ∨ f = r a
  corners : ∀ c, if s c then
      r (j c) = L (i c) ∧ l (i c) = l (j c) ∧ L (step (j c)) = r (i c) ∧
      R (i c) = R (step (j c))
    else
      L (step (j c)) = L (i c) ∧ R (i c) = l (j c) ∧ r (j c) = r (i c) ∧
      l (i c) = R (step (j c))

private def Diagram.k (d : Diagram m) : Equiv.Perm (Arc m) :=
  d.j.trans (Equiv.ofBijective step step_bij)

private lemma corners' (d : Diagram m) (c : Arc m) :
    if d.s c then
      d.r (d.j c) = d.L (d.i c) ∧ d.l (d.i c) = d.l (d.j c) ∧
      d.L (d.k c) = d.r (d.i c) ∧ d.R (d.i c) = d.R (d.k c)
    else
      d.L (d.k c) = d.L (d.i c) ∧ d.R (d.i c) = d.l (d.j c) ∧
      d.r (d.j c) = d.r (d.i c) ∧ d.l (d.i c) = d.R (d.k c) :=
  d.corners c

section Flows
variable (d : Diagram m) {V : Type} [AddCommGroup V]

private def ev (f : Face m → V) (a : Arc m) := f (d.L a) - f (d.R a)
private def od (f : Face m → V) (a : Arc m) := f (d.l a) - f (d.r a)

private def Flow (e b : Arc m → V) : Prop :=
  ∀ c, b (d.i c) - e (d.i c) = b (d.j c) - e (d.k c)

private lemma face_flow (f : Face m → V) : Flow d (ev d f) (od d f) := by
  intro c
  unfold ev od
  have h := corners' d c
  split at h <;> obtain ⟨h₁,h₂,h₃,h₄⟩ := h <;> rw [h₁,h₂,h₃,h₄] <;> abel

private lemma flow_unique {e b e' b' : Arc m → V} (h : Flow d e b) (h' : Flow d e' b')
    (z : e 0 = e' 0) (w : ∀ a, b a - e a = b' a - e' a) : e = e' ∧ b = b' := by
  have he : ∀ a, e a = e' a := by
    refine around (fun a => e a = e' a) 0 z ?_
    intro a ha
    obtain ⟨c, rfl⟩ := d.j.surjective a
    have hb := w (d.j c)
    rw [ha] at hb
    have ht := w (d.i c)
    rw [h c, h' c, sub_left_inj.mp hb] at ht
    exact sub_right_inj.mp ht
  refine ⟨funext he, funext fun a => ?_⟩
  have hw := w a
  rw [he a] at hw
  exact sub_left_inj.mp hw

private lemma zero_faces (f : Face m → V) (z : f (d.L 0) = 0)
    (he : ∀ a, ev d f a = 0) (hb : ∀ a, od d f a = 0) : f = 0 := by
  have E (a) : f (d.L a) = f (d.R a) := sub_eq_zero.mp (he a)
  have B (a) : f (d.l a) = f (d.r a) := sub_eq_zero.mp (hb a)
  have link (c) : f (d.L (d.i c)) = f (d.l (d.j c)) ∧
      f (d.L (d.i c)) = f (d.L (d.k c)) ∧ f (d.L (d.i c)) = f (d.l (d.i c)) := by
    have h := corners' d c
    have ei := E (d.i c)
    have ek := E (d.k c)
    have bi := B (d.i c)
    have bj := B (d.j c)
    split at h <;> obtain ⟨h₁,h₂,h₃,h₄⟩ := h <;> grind only
  have join (a) : f (d.L a) = f (d.l a) := by
    obtain ⟨c, rfl⟩ := d.i.surjective a
    exact (link c).2.2
  have hl : ∀ a, f (d.L a) = 0 := by
    refine around (fun a => f (d.L a) = 0) 0 z ?_
    intro a ha
    obtain ⟨c, rfl⟩ := d.j.surjective a
    exact (link c).2.1.symm.trans ((link c).1.trans ((join _).symm.trans ha))
  have ho (a) : f (d.l a) = 0 := (join a).symm.trans (hl a)
  funext x
  obtain ⟨a, h | h | h | h⟩ := d.cover x
  · rw [h]; exact hl a
  · rw [h, ← E]; exact hl a
  · rw [h]; exact ho a
  · rw [h, ← B]; exact ho a

-- An initial face, an initial flux, and one jump per crossing are n+2
-- coordinates. Injectivity therefore gives integration over any rational space.
private lemma integrate_finite [Module ℚ V] [FiniteDimensional ℚ V]
    (e b : Arc m → V) (h : Flow d e b) :
    ∃ f : Face m → V, ev d f = e ∧ od d f = b := by
  let T : (Face m → V) →ₗ[ℚ] V × V × (Arc m → V) :=
    { toFun := fun f => (f (d.L 0), ev d f 0, fun a => od d f a - ev d f a)
      map_add' := by
        intro f g
        refine Prod.ext rfl (Prod.ext ?_ (funext fun a => ?_)) <;>
          simp [ev, od] <;> abel
      map_smul' := by
        intro t f
        refine Prod.ext rfl (Prod.ext ?_ (funext fun a => ?_)) <;>
          simp [ev, od, smul_sub] }
  have inj : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).2
    intro f hf
    have z : f (d.L 0) = 0 := congrArg Prod.fst hf
    have e0 : ev d f 0 = 0 := congrArg (fun v => v.2.1) hf
    have j : ∀ a, od d f a - ev d f a = 0 :=
      fun a => congrArg (fun v => v.2.2 a) hf
    obtain ⟨he,hb⟩ := flow_unique d (face_flow d f)
      (e' := fun _ => 0) (b' := fun _ => 0) (by intro c; rfl) e0
      (fun a => by rw [j, sub_zero])
    exact zero_faces d f z (congrFun he) (congrFun hb)
  have dim : Module.finrank ℚ (Face m → V) =
      Module.finrank ℚ (V × V × (Arc m → V)) := by
    (simp [Module.finrank_prod, Module.finrank_pi_fintype, Face, Arc]; ring)
  obtain ⟨f,hf⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj
    (0, e 0, fun a => b a - e a)
  exact ⟨f, flow_unique d (face_flow d f) h (congrArg (fun v => v.2.1) hf)
    (fun a => congrArg (fun v => v.2.2 a) hf)⟩

private lemma integrate [Module ℚ V] (e b : Arc m → V) (h : Flow d e b) :
    ∃ f : Face m → V, ev d f = e ∧ od d f = b := by
  let S := Submodule.span ℚ (Set.range (Sum.elim e b))
  let : FiniteDimensional ℚ S := Module.Finite.span_of_finite ℚ (Set.finite_range _)
  let E : Arc m → S := fun a => ⟨e a, Submodule.subset_span ⟨Sum.inl a, rfl⟩⟩
  let B : Arc m → S := fun a => ⟨b a, Submodule.subset_span ⟨Sum.inr a, rfl⟩⟩
  have H : Flow d E B := fun c => Subtype.ext (h c)
  obtain ⟨f,he,hb⟩ := integrate_finite d E B H
  exact ⟨fun a => (f a).val, funext fun a => congrArg Subtype.val (congrFun he a),
    funext fun a => congrArg Subtype.val (congrFun hb a)⟩

end Flows

-- The reciprocal matrix has coefficients X-1, 1, -X at a positive
-- crossing. At a negative crossing the last two are interchanged.
private def entry {R : Type} [CommRing R] (d : Diagram m) (t : R) (c a : Arc m) : R :=
  (if a = d.i c then 1 - t else 0) +
    ((if a = d.j c then (if d.s c then t else -1) else 0) +
     (if a = d.k c then (if d.s c then -1 else t) else 0))

private def minor {R : Type} [CommRing R] (d : Diagram m) (t : R) :
    Matrix (Fin m) (Fin m) R :=
  Matrix.of fun c a => entry d t c.succ a.succ

private def dual (d : Diagram m) : Matrix (Fin m) (Fin m) Poly :=
  ((minor d (X : Poly)).map (reflect 1))ᵀ

private lemma reflected (d : Diagram m) (c a : Arc m) :
    reflect 1 (entry d (X : Poly) c a) =
    (if a = d.i c then X - 1 else 0) +
      ((if a = d.j c then (if d.s c then 1 else -X) else 0) +
       (if a = d.k c then (if d.s c then -X else 1) else 0)) := by
  unfold entry
  simp only [reflect_add, apply_ite (reflect 1), reflect_sub, reflect_one, pow_one,
    reflect_one_X, reflect_zero, reflect_neg]

private lemma fill {V : Type} [AddCommGroup V] (z : Arc m → V)
    (hz : ∑ a, z a = 0) (hs : ∀ a : Fin m, z a.succ = 0) : ∀ a, z a = 0 := by
  rw [Fin.sum_univ_succ] at hz
  simp only [hs, Finset.sum_const_zero, add_zero] at hz
  intro a
  cases a using Fin.cases with
  | zero => exact hz
  | succ b => exact hs b

private lemma sum_delta {V : Type} [AddCommGroup V] (p : Equiv.Perm (Arc m))
    (a : Arc m) (f : Arc m → V) :
    (∑ c, if a = p c then f c else 0) = f (p.symm a) := by
  simp only [← p.symm_apply_eq, Finset.sum_ite_eq, Finset.mem_univ, if_true]

section Duality

variable (d : Diagram m) {V : Type} [AddCommGroup V] [Module Poly V]

private def incoming (y : Arc m → V) (c : Arc m) :=
  if d.s c then y c else -((X : Poly) • y c)

private def outgoing (y : Arc m → V) (c : Arc m) :=
  if d.s c then (X : Poly) • y c else -y c

private lemma balance (y : Arc m → V) (c : Arc m) :
    incoming d y c - outgoing d y c = y c - (X : Poly) • y c := by
  unfold incoming outgoing
  split <;> abel

private lemma column_sum (y : Arc m → V) (a : Arc m) :
    (∑ c, reflect 1 (entry d (X : Poly) c a) • y c) =
    ((X : Poly) • y (d.i.symm a) - y (d.i.symm a)) +
      (incoming d y (d.j.symm a) - outgoing d y (d.k.symm a)) := by
  have aux (c : Arc m) :
      reflect 1 (entry d (X : Poly) c a) • y c =
      (if a = d.i c then (X : Poly) • y c - y c else 0) +
      ((if a = d.j c then incoming d y c else 0) -
       (if a = d.k c then outgoing d y c else 0)) := by
    rw [reflected]
    by_cases hk : a = d.k c <;> cases h : d.s c <;>
      (simp [incoming, outgoing, h, hk, add_smul, sub_smul, ite_smul]; try abel)
  simp only [aux, Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_delta]

private lemma dual_flow (y : Arc m → V) (y0 : y 0 = 0)
    (hy : ∀ a : Fin m, ∑ c : Fin m, dual d a c • y c.succ = 0) :
    Flow d (fun a => outgoing d y (d.k.symm a)) (fun a => incoming d y (d.j.symm a)) := by
  let z (a : Arc m) := ∑ c, reflect 1 (entry d (X : Poly) c a) • y c
  have hz : ∑ a, z a = 0 := by
    unfold z
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro c _
    rw [← Finset.sum_smul]
    simp only [reflected, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
    have t : (X : Poly) - 1 + ((if d.s c then 1 else -X) +
        (if d.s c then -X else 1)) = 0 := by
      cases d.s c <;> (simp; try ring)
    rw [t, zero_smul]
  have hs (a : Fin m) : z a.succ = 0 := by
    unfold z
    rw [Fin.sum_univ_succ, y0, smul_zero, zero_add]
    exact hy a
  intro c
  have h := fill z hz hs (d.i c)
  unfold z at h
  rw [column_sum, Equiv.symm_apply_apply] at h
  change incoming d y (d.j.symm (d.i c)) - outgoing d y (d.k.symm (d.i c)) =
    incoming d y (d.j.symm (d.j c)) - outgoing d y (d.k.symm (d.k c))
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, balance]
  exact (eq_neg_of_add_eq_zero_right h).trans (neg_sub _ _)

private def color (f : Face m → V) (a : Arc m) :=
  (X : Poly) • f (d.L a) - f (d.R a)

private def other (f : Face m → V) (a : Arc m) :=
  (X : Poly) • f (d.l a) - f (d.r a)

private lemma same_color (f : Face m → V) (y : Arc m → V)
    (hi : ∀ c, od d f (d.j c) = incoming d y c)
    (ho : ∀ c, ev d f (d.k c) = outgoing d y c) :
    ∀ a, color d f a = other d f a := by
  intro a
  obtain ⟨c,rfl⟩ := d.i.surjective a
  have h := corners' d c
  apply sub_eq_zero.mp
  split at h
  · rename_i hs
    have rel : color d f (d.i c) - other d f (d.i c) =
        ev d f (d.k c) - (X : Poly) • od d f (d.j c) := by
      obtain ⟨h₁,h₂,h₃,h₄⟩ := h
      unfold color other ev od
      rw [h₁,h₂,h₃,h₄,smul_sub]
      abel
    rw [rel, hi, ho]
    simp [incoming, outgoing, hs]
  · rename_i hs
    have rel : color d f (d.i c) - other d f (d.i c) =
        (X : Poly) • ev d f (d.k c) - od d f (d.j c) := by
      obtain ⟨h₁,h₂,h₃,h₄⟩ := h
      unfold color other ev od
      rw [h₁,h₂,h₃,h₄,smul_sub]
      abel
    rw [rel, hi, ho]
    simp [incoming, outgoing, hs]

private lemma coloring (f : Face m → V) (hc : ∀ a, color d f a = other d f a)
    (c : Fin m) :
    ∑ a : Fin m, minor d (X : Poly) c a •
      (color d f a.succ - color d f 0) = 0 := by
  let x (a) := color d f a - color d f 0
  have hall : ∑ a, entry d (X : Poly) c.succ a • x a = 0 := by
    simp only [entry, add_smul, ite_smul, zero_smul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have h := corners' d c.succ
    split at h
    · rename_i hs
      have rel : color d f (d.i c.succ) - (X : Poly) • other d f (d.i c.succ) +
          ((X : Poly) • other d f (d.j c.succ) - color d f (d.k c.succ)) = 0 := by
        obtain ⟨h₁,h₂,h₃,h₄⟩ := h
        unfold color other
        rw [h₁,h₂,h₃,h₄]
        simp only [smul_sub]
        abel
      rw [← hc, ← hc] at rel
      simp only [if_pos hs, x, sub_smul, one_smul, neg_smul, smul_sub]
      exact Eq.trans (by abel) rel
    · rename_i hs
      have rel : other d f (d.i c.succ) - (X : Poly) • color d f (d.i c.succ) +
          (-other d f (d.j c.succ) + (X : Poly) • color d f (d.k c.succ)) = 0 := by
        obtain ⟨h₁,h₂,h₃,h₄⟩ := h
        unfold color other
        rw [h₁,h₂,h₃,h₄]
        simp only [smul_sub]
        abel
      rw [← hc, ← hc] at rel
      simp only [if_neg hs, x, sub_smul, one_smul, neg_smul, smul_sub]
      exact Eq.trans (by abel) rel
  rw [Fin.sum_univ_succ, show x 0 = 0 from sub_self _, smul_zero, zero_add] at hall
  exact hall

-- Work modulo the span of the normalized colors. Vanishing of a flux
-- propagates around the knot after multiplication by a power of X.
private def Good (S : Submodule Poly V) (v : V) : Prop :=
  ∃ n : ℕ, (X : Poly) ^ n • v ∈ S

private lemma shift {S : Submodule Poly V} {v w : V} (hv : Good S v)
    (h : v - (X : Poly) • w ∈ S ∨ w - (X : Poly) • v ∈ S) : Good S w := by
  obtain ⟨n,hn⟩ := hv
  rcases h with h | h
  · refine ⟨n + 1, ?_⟩
    have t := S.smul_mem ((X : Poly) ^ n) h
    rw [smul_sub, ← mul_smul, ← pow_succ] at t
    simpa only [sub_sub_cancel] using S.sub_mem hn t
  · refine ⟨n, ?_⟩
    have t := S.smul_mem ((X : Poly) ^ n) h
    rw [smul_sub, smul_comm ((X : Poly) ^ n) (X : Poly) v] at t
    simpa only [sub_add_cancel] using S.add_mem t (S.smul_mem X hn)

private lemma recover (f : Face m → V) (y : Arc m → V) (y0 : y 0 = 0)
    (hi : ∀ c, od d f (d.j c) = incoming d y c)
    (ho : ∀ c, ev d f (d.k c) = outgoing d y c)
    (hc : ∀ a, color d f a = other d f a)
    (S : Submodule Poly V) (hx : ∀ a, color d f a - color d f 0 ∈ S) :
    ∀ c, Good S (y c) := by
  have hup (a) (ha : Good S (ev d f a)) : Good S (od d f a) := by
    apply shift ha
    obtain ⟨c,rfl⟩ := d.i.surjective a
    have h := corners' d c
    split at h
    · left
      have t := S.sub_mem (hx (d.k c)) (hx (d.j c))
      rw [sub_sub_sub_cancel_right, hc (d.j c)] at t
      obtain ⟨h₁,h₂,h₃,h₄⟩ := h
      unfold color other at t
      unfold ev od
      rw [h₁,h₃] at t
      rw [h₂,h₄,smul_sub]
      convert! t using 1
      abel
    · right
      have t := S.sub_mem (hx (d.j c)) (hx (d.k c))
      rw [sub_sub_sub_cancel_right, hc (d.j c)] at t
      obtain ⟨h₁,h₂,h₃,h₄⟩ := h
      unfold color other at t
      unfold ev od
      rw [h₁,h₃] at t
      rw [h₂,h₄,smul_sub]
      convert! t using 1
      abel
  have hdown (a) (ha : Good S (od d f a)) : Good S (ev d f (step a)) := by
    obtain ⟨c,rfl⟩ := d.j.surjective a
    apply shift ha
    change od d f (d.j c) - (X : Poly) • ev d f (d.k c) ∈ S ∨
      ev d f (d.k c) - (X : Poly) • od d f (d.j c) ∈ S
    rw [hi,ho]
    cases h : d.s c <;> simp [incoming, outgoing, h]
  have start : Good S (ev d f (d.k 0)) := by
    refine ⟨0, ?_⟩
    rw [ho]
    simp [outgoing, y0]
  have allE := around (fun a => Good S (ev d f a)) _ start
    (fun a ha => hdown a (hup a ha))
  intro c
  have t := hup (d.j c) (allE _)
  have u := allE (d.k c)
  rw [hi] at t
  rw [ho] at u
  cases h : d.s c
  · obtain ⟨n,hn⟩ := u
    exact ⟨n, by simpa [outgoing, h] using hn⟩
  · simpa [incoming, h] using t

private lemma transform [Module ℚ V] (y : Fin m → V)
    (hy : ∀ a, ∑ c, dual d a c • y c = 0) :
    ∃ x : Fin m → V, (∀ c, ∑ a, minor d (X : Poly) c a • x a = 0) ∧
      ∀ c, Good (Submodule.span Poly (Set.range x)) (y c) := by
  let Y : Arc m → V := Fin.cons (α := fun _ => V) 0 y
  have y0 : Y 0 = 0 := by simp [Y]
  have hY (a) : ∑ c : Fin m, dual d a c • Y c.succ = 0 := by
    simpa only [Y, Fin.cons_succ] using hy a
  obtain ⟨f,he,hb⟩ := integrate d _ _ (dual_flow d Y y0 hY)
  have hi (c) : od d f (d.j c) = incoming d Y c := by
    rw [hb]
    simp only [Equiv.symm_apply_apply]
  have ho (c) : ev d f (d.k c) = outgoing d Y c := by
    rw [he]
    simp only [Equiv.symm_apply_apply]
  have hc := same_color d f Y hi ho
  let x (a : Fin m) := color d f a.succ - color d f 0
  refine ⟨x, coloring d f hc, ?_⟩
  let S := Submodule.span Poly (Set.range x)
  have hx (a) : color d f a - color d f 0 ∈ S := by
    cases a using Fin.cases with
    | zero => rw [sub_self]; exact S.zero_mem
    | succ a => exact Submodule.subset_span ⟨a, rfl⟩
  intro c
  simpa only [Y, Fin.cons_succ] using recover d f Y y0 hi ho hc S hx c.succ

end Duality

section Presentation
private abbrev Sq (m : ℕ) := Matrix (Fin m) (Fin m) Poly

private lemma row_comb (A B : Sq m) (i : Fin m) :
    ∑ j, A i j • B j = (A * B) i := by
  funext k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply]

private lemma factor_rows (Q A : Sq m)
    (h : ∀ i, (Submodule.span Poly (Set.range (fun i => Q i))).mkQ (A i) = 0) :
    ∃ B : Sq m, A = B * Q := by
  have hrow (i) : ∃ b : Fin m → Poly, ∑ j, b j • Q j = A i := by
    apply (Submodule.mem_span_range_iff_exists_fun Poly).mp
    rw [← Submodule.ker_mkQ (Submodule.span Poly (Set.range (fun i => Q i)))]
    exact h i
  choose b hb using hrow
  refine ⟨Matrix.of b, ?_⟩
  apply Matrix.ext
  intro i k
  exact congrFun ((hb i).symm.trans (row_comb (Matrix.of b) Q i)) k

private lemma common_power {V : Type} [AddCommGroup V] [Module Poly V]
    (x y : Fin m → V) (h : ∀ i, Good (Submodule.span Poly (Set.range x)) (y i)) :
    ∃ n : ℕ, ∃ B : Sq m, ∀ i, ∑ j, B i j • x j = (X : Poly) ^ n • y i := by
  let S := Submodule.span Poly (Set.range x)
  unfold Good at h
  choose k hk using h
  let n := ∑ i, k i
  have hrow (i) : ∃ b : Fin m → Poly, ∑ j, b j • x j = (X : Poly) ^ n • y i := by
    apply (Submodule.mem_span_range_iff_exists_fun Poly).mp
    have le : k i ≤ n := Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
    have t := S.smul_mem ((X : Poly) ^ (n - k i)) (hk i)
    rw [← mul_smul, ← pow_add, Nat.sub_add_cancel le] at t
    exact t
  choose b hb using hrow
  exact ⟨n, Matrix.of b, hb⟩

-- Present the universal solution of Qy = 0 by generators and relations.
-- The two factorizations give a triangular block determinant identity.
private lemma divisibility (d : Diagram m) :
    ∃ k : ℕ, (dual d).det ∣ (minor d (X : Poly)).det * X ^ k := by
  let P := minor d (X : Poly)
  let Q := dual d
  let S := Submodule.span Poly (Set.range (fun i => Q i))
  let q := S.mkQ
  let I : Sq m := 1
  let y := fun i => q (I i)
  have hy (a) : ∑ c, Q a c • y c = 0 := by
    unfold y
    simp only [← map_smul, ← map_sum, row_comb]
    have t : Q a ∈ LinearMap.ker q := by
      change Q a ∈ LinearMap.ker S.mkQ
      rw [Submodule.ker_mkQ]
      exact Submodule.subset_span ⟨a, rfl⟩
    rw [show Q * I = Q from Matrix.mul_one Q]
    exact t
  obtain ⟨x,hx,gen⟩ := transform d y hy
  obtain ⟨n,B,hB⟩ := common_power x y gen
  choose rows hr using fun i => S.mkQ_surjective (x i)
  let A : Sq m := Matrix.of rows
  have ha (i) : q (A i) = x i := hr i
  have hPA (i) : q ((P * A) i) = 0 := by
    rw [← row_comb, map_sum]
    simp only [map_smul, ha]
    exact hx i
  obtain ⟨C,hC⟩ := factor_rows Q (P * A) hPA
  let D : Sq m := (X : Poly) ^ n • I
  have hBA (i) : q ((D - B * A) i) = 0 := by
    change q ((X : Poly) ^ n • I i - (B * A) i) = 0
    rw [map_sub, map_smul, ← row_comb, map_sum]
    simp only [map_smul, ha, hB]
    exact sub_self _
  obtain ⟨U,hU⟩ := factor_rows Q (D - B * A) hBA
  have block : fromBlocks P (-C) B U * fromBlocks I A 0 Q =
      fromBlocks P 0 B D := by
    rw [fromBlocks_multiply, ← hU, show P * I = P from Matrix.mul_one _,
      show B * I = B from Matrix.mul_one _, Matrix.neg_mul C Q, hC]
    simp
  have detEq := congrArg Matrix.det block
  rw [Matrix.det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂] at detEq
  have hD : D.det = (X : Poly) ^ (n * m) := by
    simp [D, I, pow_mul]
  rw [hD, show I.det = 1 from Matrix.det_one, one_mul, mul_comm] at detEq
  exact ⟨n * m, _, detEq.symm⟩

end Presentation

private lemma minor_map {R S : Type} [CommRing R] [CommRing S]
    (d : Diagram m) (t : R) (g : R →+* S) :
    g (minor d t).det = (minor d (g t)).det := by
  rw [RingHom.map_det]
  apply congrArg Matrix.det
  apply Matrix.ext
  intro i j
  change g (entry d t i.succ j.succ) = entry d (g t) i.succ j.succ
  simp [entry, apply_ite g]

private lemma eval_one_ne (d : Diagram m) :
    (minor d (X : Poly)).det.eval 1 ≠ 0 := by
  change evalRingHom (1 : ℚ) (minor d (X : Poly)).det ≠ 0
  rw [minor_map, coe_evalRingHom, eval_X]
  intro h
  obtain ⟨v,hv,h0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  let w : Arc m → ℚ := Fin.cons (α := fun _ => ℚ) 0 v
  have w0 : w 0 = 0 := by simp [w]
  have ws (a : Fin m) : w a.succ = v a := by simp [w]
  let z (c) := w (d.j c) - w (d.k c)
  have hz : ∑ c, z c = 0 := by
    unfold z
    rw [Finset.sum_sub_distrib, Equiv.sum_comp d.j w, Equiv.sum_comp d.k w, sub_self]
  have hs (c : Fin m) : z c.succ = 0 := by
    have e : ∑ a, entry d (1 : ℚ) c.succ a * w a = 0 := by
      rw [Fin.sum_univ_succ, w0, mul_zero, zero_add]
      simp only [ws]
      exact congrFun h0 c
    simp only [entry, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] at e
    unfold z
    cases hsign : d.s c.succ <;> simp [hsign] at e <;> linarith only [e]
  have hw : ∀ a, w a = 0 := by
    refine around (fun a => w a = 0) 0 w0 ?_
    intro a ha
    obtain ⟨c,rfl⟩ := d.j.surjective a
    have he : w (d.j c) = w (d.k c) := sub_eq_zero.mp (fill z hz hs c)
    exact he.symm.trans ha
  exact hv (funext fun a => (ws a).symm.trans (hw a.succ))

private lemma reflect_product (s : Finset (Fin m)) (f : Fin m → Poly)
    (h : ∀ i, (f i).natDegree ≤ 1) :
    (∏ i ∈ s, f i).natDegree ≤ s.card ∧
    reflect s.card (∏ i ∈ s, f i) = ∏ i ∈ s, reflect 1 (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [reflect_one]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi,
      Nat.add_comm s.card]
    exact ⟨natDegree_mul_le_of_le (h i) ih.1,
      (reflect_mul _ _ (h i) ih.1).trans (by rw [ih.2])⟩

private lemma reflect_sum {ι : Type} (s : Finset ι) (f : ι → Poly) :
    reflect m (∑ i ∈ s, f i) = ∑ i ∈ s, reflect m (f i) := by
  ext k
  simp only [Polynomial.finsetSum_coeff, coeff_reflect]

private lemma reflection (d : Diagram m) :
    (minor d (X : Poly)).det.natDegree ≤ m ∧
    reflect m (minor d (X : Poly)).det = (dual d).det := by
  let A := minor d (X : Poly)
  have hA (i j) : (A i j).natDegree ≤ 1 := by
    change (entry d (X : Poly) i.succ j.succ).natDegree ≤ 1
    unfold entry
    apply natDegree_add_le_of_degree_le
    · split
      · exact natDegree_sub_le_of_le (m := 1) (n := 1) (by simp) (by simp)
      · simp
    · apply natDegree_add_le_of_degree_le <;> split_ifs <;> simp
  have term (σ : Equiv.Perm (Fin m)) :
      (Equiv.Perm.sign σ • ∏ i, A (σ i) i).natDegree ≤ m ∧
      reflect m (Equiv.Perm.sign σ • ∏ i, A (σ i) i) =
        Equiv.Perm.sign σ • ∏ i, reflect 1 (A (σ i) i) := by
    have t := reflect_product Finset.univ (fun i => A (σ i) i) (fun i => hA _ _)
    rw [Finset.card_univ, Fintype.card_fin] at t
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
      simpa [h, Units.smul_def, reflect_neg] using t
  unfold dual
  rw [det_transpose, Matrix.det_apply, Matrix.det_apply, reflect_sum]
  constructor
  · apply natDegree_sum_le_of_forall_le
    exact fun σ _ => (term σ).1
  · exact Finset.sum_congr rfl fun σ _ => (term σ).2

private lemma eval_rev (p : Poly) : p.reverse.eval 1 = p.eval 1 := by
  let : Invertible (1 : ℚ) := invertibleOne
  simpa using eval₂_reverse_mul_pow (RingHom.id ℚ) 1 p

private lemma reciprocal (d : Diagram m) :
    (minor d (X : Poly)).det.reverse.reverse = (minor d (X : Poly)).det.reverse := by
  let p := (minor d (X : Poly)).det
  have hp : p.eval 1 ≠ 0 := eval_one_ne d
  obtain ⟨hdeg,hd⟩ := reflection d
  have fact : reflect m p = p.reverse * X ^ (m - p.natDegree) := by
    have e := reflect_mul p (1 : Poly) (le_refl p.natDegree)
      (show (1 : Poly).natDegree ≤ m - p.natDegree by simp)
    rw [Nat.add_sub_of_le hdeg, mul_one, reflect_one] at e
    exact e
  obtain ⟨k,g,hg⟩ := divisibility d
  rw [← hd, fact] at hg
  have e : p.reverse = p.reverse.reverse * g.reverse := by
    have t := congrArg Polynomial.reverse hg
    rw [reverse_mul_X_pow, reverse_mul_of_domain, reverse_mul_X_pow] at t
    exact t
  have h1 : p.eval 1 = p.eval 1 * g.reverse.eval 1 := by
    simpa only [eval_mul, eval_rev] using congrArg (Polynomial.eval 1) e
  have hg1 : g.reverse.eval 1 = 1 := mul_left_cancel₀ hp (h1.symm.trans (mul_one _).symm)
  have hne : p.reverse.reverse ≠ 0 := by
    intro h
    apply hp
    rw [← eval_rev, ← eval_rev p.reverse, h, eval_zero]
  have hgn : g.reverse ≠ 0 := by
    intro h
    rw [h, eval_zero] at hg1
    exact zero_ne_one hg1
  have hgd : g.reverse.natDegree = 0 := by
    have h := congrArg Polynomial.natDegree e
    rw [natDegree_mul hne hgn, reverse_natDegree (p.reverse), natTrailingDegree_reverse,
      Nat.sub_zero] at h
    exact (Nat.add_left_cancel (h.symm.trans (Nat.add_zero _).symm))
  have gc := eq_C_of_natDegree_eq_zero hgd
  rw [gc, eval_C] at hg1
  rw [gc, hg1, map_one, mul_one] at e
  exact e.symm

-- Pass from the segment indexing in the statement to the two sides of each arc.
private abbrev Seg (m : ℕ) := Fin (2 * (m + 1))

private def evenSeg (a : Arc m) : Seg m := ⟨2 * a.val, by omega⟩
private def oddSeg (a : Arc m) : Seg m := ⟨2 * a.val + 1, by omega⟩
private def half (e : Seg m) : Arc m := ⟨e.val / 2, by omega⟩

private lemma after_even (hn : 1 ≤ m + 1) (a : Arc m) :
    nextSeg hn (evenSeg a) = oddSeg a := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt (oddSeg a).isLt

private lemma after_odd (hn : 1 ≤ m + 1) (a : Arc m) :
    nextSeg hn (oddSeg a) = evenSeg (step a) := by
  apply Fin.ext
  change (2 * a.val + 1 + 1) % (2 * (m + 1)) = 2 * ((a.val + 1) % (m + 1))
  rw [show 2 * a.val + 1 + 1 = 2 * (a.val + 1) by omega, Nat.mul_mod_mul_left]

private lemma arcs_perm (p : Arc m → Seg m) (hp : Function.Injective p)
    (f : Arc m → Seg m) (hf : ∀ c, f (half (p c)) = p c) :
    Function.Bijective (fun c => half (p c)) := by
  have hi : Function.Injective (fun c => half (p c)) := by
    intro c b h
    apply hp
    exact (hf c).symm.trans ((congrArg f h).trans (hf b))
  exact ⟨hi, Finite.injective_iff_surjective.mp hi⟩

private lemma build (hn : 1 ≤ m + 1) (o u : Arc m → Seg m) (pos : Arc m → Bool)
    (h : IsAlternatingDiagram hn o u pos) :
    ∃ d : Diagram m, alexanderPoly o u pos = (minor d (X : Polynomial ℤ)).det := by
  obtain ⟨hbij,ho,hu,face,sur,rot⟩ := h
  have he (c) : evenSeg (half (o c)) = o c := by
    obtain ⟨t,ht⟩ := ho c
    apply Fin.ext
    change 2 * ((o c).val / 2) = (o c).val
    omega
  have hb (c) : oddSeg (half (u c)) = u c := by
    obtain ⟨t,ht⟩ := hu c
    apply Fin.ext
    change 2 * ((u c).val / 2) + 1 = (u c).val
    omega
  have oi : Function.Injective o := by
    intro a b e
    exact Sum.inl.inj (hbij.1 (show Sum.elim o u (.inl a) = Sum.elim o u (.inl b) from e))
  have ui : Function.Injective u := by
    intro a b e
    exact Sum.inr.inj (hbij.1 (show Sum.elim o u (.inr a) = Sum.elim o u (.inr b) from e))
  let i := Equiv.ofBijective _ (arcs_perm o oi evenSeg he)
  let j := Equiv.ofBijective _ (arcs_perm u ui oddSeg hb)
  have hcorner (c) :
      if pos c then
        face (oddSeg (j c), true) = face (evenSeg (i c), false) ∧
        face (oddSeg (i c), false) = face (oddSeg (j c), false) ∧
        face (evenSeg (step (j c)), false) = face (oddSeg (i c), true) ∧
        face (evenSeg (i c), true) = face (evenSeg (step (j c)), true)
      else
        face (evenSeg (step (j c)), false) = face (evenSeg (i c), false) ∧
        face (evenSeg (i c), true) = face (oddSeg (j c), false) ∧
        face (oddSeg (j c), true) = face (oddSeg (i c), true) ∧
        face (oddSeg (i c), false) = face (evenSeg (step (j c)), true) := by
    rw [← after_even hn (i c), ← after_odd hn (j c),
      show evenSeg (i c) = o c from he c, show oddSeg (j c) = u c from hb c]
    exact rot c
  have cov (x : Face m) : ∃ a : Arc m,
      x = face (evenSeg a,false) ∨ x = face (evenSeg a,true) ∨
      x = face (oddSeg a,false) ∨ x = face (oddSeg a,true) := by
    obtain ⟨⟨e,b⟩,rfl⟩ := sur x
    obtain ⟨c,rfl⟩ := hbij.2 e
    cases c with
    | inl c =>
      refine ⟨half (o c), ?_⟩
      rw [he]
      cases b <;> simp
    | inr c =>
      refine ⟨half (u c), ?_⟩
      rw [hb]
      cases b <;> simp
  let d : Diagram m := ⟨i,j,pos,fun a => face (evenSeg a,false),fun a => face (evenSeg a,true),
    fun a => face (oddSeg a,false),fun a => face (oddSeg a,true),cov,hcorner⟩
  refine ⟨d, ?_⟩
  unfold alexanderPoly
  apply congrArg Matrix.det
  apply Matrix.ext
  intro r a
  change alexanderEntry o u pos r.succ a.succ = entry d (X : Polynomial ℤ) r.succ a.succ
  have hi : a.succ = d.i r.succ ↔ a.succ.val = (o r.succ).val / 2 :=
    ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
  have hj : a.succ = d.j r.succ ↔ a.succ.val = (u r.succ).val / 2 :=
    ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
  have hk : a.succ = d.k r.succ ↔ a.succ.val = ((u r.succ).val / 2 + 1) % (m + 1) :=
    ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
  unfold entry alexanderEntry
  rw [show d.s r.succ = pos r.succ from rfl]
  cases pos r.succ <;> simp only [hi, hj, hk, Bool.false_eq_true, ↓reduceIte]

private lemma solve (hn : 1 ≤ m + 1) (o u : Arc m → Seg m) (pos : Arc m → Bool)
    (h : IsAlternatingDiagram hn o u pos) :
    let p := alexanderPoly o u pos
    ∀ k, k ≤ p.natDegree - p.natTrailingDegree →
      p.coeff (p.natTrailingDegree + k) = p.coeff (p.natDegree - k) := by
  intro p
  obtain ⟨d,hd⟩ := build hn o u pos h
  let g := Int.castRingHom ℚ
  have inj : Function.Injective g := Int.cast_injective
  have rev (q : Polynomial ℤ) : (q.map g).reverse = q.reverse.map g := by
    unfold Polynomial.reverse
    rw [natDegree_map_eq_of_injective inj, reflect_map]
  have mp : p.map g = (minor d (X : Poly)).det := by
    change mapRingHom g (alexanderPoly o u pos) = _
    rw [hd, minor_map, coe_mapRingHom, map_X]
  have sym : p.reverse.reverse = p.reverse := by
    apply Polynomial.map_injective g inj
    simp only [← rev, mp]
    exact reciprocal d
  intro k hk
  have le := p.natTrailingDegree_le_natDegree
  have t := congrArg (fun q : Polynomial ℤ => q.coeff k) sym
  change p.reverse.reverse.coeff k = p.reverse.coeff k at t
  have h₁ : p.natDegree - p.natTrailingDegree - k ≤ p.natDegree := by omega
  have h₂ : k ≤ p.natDegree := by omega
  rw [coeff_reverse, reverse_natDegree, revAt_le hk, coeff_reverse, revAt_le h₁,
    coeff_reverse, revAt_le h₂] at t
  rwa [show p.natDegree - (p.natDegree - p.natTrailingDegree - k) =
    p.natTrailingDegree + k by omega] at t

end FoxFaces
end

theorem OMA.solution : OMA.R_fox_trapezoidal_conjecture_alternating_knots_R1.H1 := by
  intro n hn o u pos _ h
  cases n with
  | zero => omega
  | succ m => exact FoxFaces.solve hn o u pos h

