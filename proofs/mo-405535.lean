import OMAStatements.S_mo_405535
import Mathlib

-- Unit and cancellation laws of a groupoid and of its actions become simp lemmas, so all four triangle identities
-- are one-line simplifications. For the last part G is the product of countably many copies of the two-element group.
open OMA.S_mo_405535

variable {G : SmallGroupoid} {Y : GAction G}

@[simp] lemma cr (g a h) : G.comp g (G.id a) h = g := by
  cases h.trans (G.d₁_id a)
  exact G.comp_id_right g
@[simp] lemma cl (g a h) : G.comp (G.id a) g h = g := by
  cases h.symm.trans (G.d₀_id a)
  exact G.comp_id_left g
@[simp] lemma ai (a x h) : Y.act (G.id a) x h = x := by
  cases h.trans (G.d₀_id a)
  exact Y.act_id x
@[simp] lemma ii (g) : G.inv (G.inv g) = g := by
  simpa [G.comp_inv_left] using (G.comp_assoc _ _ g (G.d₀_inv (G.inv g)) (G.d₀_inv g)).symm
@[simp] lemma gi (g x h k) : Y.act (G.inv g) (Y.act g x h) k = x := by
  simp [← Y.act_comp, G.d₀_inv, G.comp_inv_left]

lemma sx {X : BundleOver G.G₀} {p q : (piLowerStar G X).carrier} (e : p.1 = q.1) (h : ∀ g i j, p.2.1 ⟨g, i⟩ = q.2.1 ⟨g, j⟩) : p = q := by
  cases p; cases q; cases e; congr; exact Subtype.ext (funext fun g => h _ g.2 g.2)

theorem OMA.solution : type_of% @OMA.S_mo_405535.main := by
  refine ⟨fun G => ⟨⟨fun X Y => ⟨fun F => ⟨fun x => F.toFun ⟨(G.id (X.proj x), x), (G.d₀_id _).symm⟩, fun x => (F.proj_comp _).trans (G.d₁_id _)⟩,
    fun f => ⟨⟨fun p => Y.act p.1.1 (f.toFun p.1.2) ((f.proj_comp _).trans p.2), fun p => Y.proj_act ..⟩, fun g p h => Y.act_comp g _ _ h.symm _⟩,
    fun ⟨⟨F, a⟩, b⟩ => by
      dsimp
      congr
      funext ⟨⟨g, x⟩, h⟩
      exact (b g ⟨(_, x), _⟩ ((G.d₁_id _).trans h)).symm.trans (by simp [piLowerShriek]),
    fun f => by dsimp; congr; funext; apply ai⟩, fun u _ _ _ => by simp [u.proj_comp]; rfl, by intros; rfl⟩, 
        fun Y X => ⟨fun F => ⟨fun y => (F.toFun y).2.1 ⟨G.id _, G.d₁_id _⟩, fun y => ((F.toFun y).2.2 _).trans ((G.d₀_id _).trans (F.proj_comp y))⟩,
    fun f => ⟨⟨fun y => ⟨Y.proj y, fun g => f.toFun (Y.act (G.inv g) y (g.2.symm.trans (G.d₀_inv g).symm)),
      fun g => (f.proj_comp _).trans ((Y.proj_act ..).trans (G.d₁_inv _))⟩, fun y => rfl⟩, fun h y e => sx (Y.proj_act h y e) fun k i j => congrArg f.toFun (by 
         have q : ∀ {g x z h}, Y.act g z h = x → ∀ k, z = Y.act (G.inv g) x k := by rintro _ _ _ _ rfl _; simp
         have := gi (Y := Y) (G.inv k)
         have := gi (Y := Y) h
         apply q <;> simp_all [Y.act_comp, G.d₀_inv, Y.proj_act, G.d₁_inv, G.d₀_comp])⟩,
    fun ⟨⟨F, a⟩, b⟩ => by
      dsimp
      congr
      funext y
      refine sx (a y).symm fun k i j => (congrArg (fun p : Sigma _ => p.2.1 ⟨G.id p.1, G.d₁_id _⟩) (b _ y (i.symm.trans (G.d₀_inv k).symm))).trans ?_
      simp [piLowerStar],
    fun f => by 
      dsimp
      congr
      funext y
      have a := G.comp_inv_left (G.id (Y.proj y))
      simp only [cr, G.d₀_id] at a
      simp only [a]
      exact congrArg f.1 (ai ..)⟩, by
        intros; rfl, by intros; rfl⟩, 
        fun G _ _ _ => ⟨fun Y X => ⟨fun F y => (F.toFun y).1 1, fun f => ⟨fun y => ⟨fun g => f (Y.smul g⁻¹ y), by
          convert (Y.isOpen_stab y).mul_left (s := {h | ∀ g : G, f (Y.smul (h⁻¹ * g)⁻¹ y) = f (Y.smul g⁻¹ y)})
          ext h
          refine ⟨fun k => ⟨h, k, 1, Y.one_smul y, mul_one h⟩, ?_⟩
          rintro ⟨a, b, c, d, rfl⟩
          simp_all [Y.mul_smul]⟩, fun g y => by simp [piLowerStarTop, Y.mul_smul]⟩, 
          fun ⟨F, b⟩ => by
            dsimp
            congr
            ext
            simp [b, piLowerStarTop], fun f => by
            ext y
            simp
            exact congrArg f (Y.one_smul y)⟩, by intros; rfl, by intros; rfl⟩, 
            ℕ → ℤˣ, inferInstance, inferInstance, inferInstance, fun ⟨L, h⟩ => ?_⟩
  obtain ⟨x⟩ : Nonempty (L Unit).carrier := by
    by_contra n
    exact ((h _ ⟨Empty, fun _ x => x, fun _ => rfl, fun _ _ _ => rfl, nofun⟩).some ⟨fun x => (n ⟨x⟩).elim, fun _ x => (n ⟨x⟩).elim⟩ ()).elim
  obtain ⟨I, u, i, s⟩ := isOpen_pi_iff.1 ((L _).isOpen_stab x) 1 ((L _).one_smul x)
  obtain ⟨n, m⟩ := I.exists_notMem
  have := ((h _ ⟨ℤˣ, fun g a => g n * a, one_mul, fun _ _ _ => mul_assoc .., fun y => (isOpen_discrete {t : ℤˣ | t * y = y}).preimage (f := fun g : ℕ → ℤˣ => g n) (by fun_prop)⟩).some.symm fun _ => (1 : ℤˣ)).map_smul (fun i => if i ∈ I then 1 else -1) x
  rw [s fun j k => by simp_all] at this
  simp [m] at this
