import OMAStatements.S_mo_232871_c2
open CategoryTheory AlgebraicGeometry OMA.S_mo_232871_c2 Function

namespace PowerProof
variable {A : Type} {r : ℕ}

def Good (c : A → Fin 3) (f : A → A) : Prop :=
  (∃ b, ∀ x, f x = b) ∨ (Surjective f ∧ ∀ x, c (f x) = c x)

lemma rectangle {c : A → Fin 3} (hc : Surjective c) (F : A → A → A)
    (row : ∀ y, Good c (F y)) (col : ∀ x, Good c (fun y => F y x))
    (a : A) (ha : Surjective (F a)) (b x : A) : F b x = F a x := by
  have good : ∀ y z, c (F y z) = c z := by
    intro y z
    rcases row y with ⟨d, hd⟩ | h
    · obtain ⟨k, h₁, h₂⟩ := (show ∀ i j : Fin 3, ∃ k, k ≠ i ∧ k ≠ j by decide) (c a) (c d)
      obtain ⟨v, hv⟩ := hc k
      obtain ⟨t, ht⟩ := ha v
      rcases col t with ⟨e, he⟩ | h
      · exact (h₂ (hv.symm.trans (congrArg c
          (ht.symm.trans ((he a).trans ((he y).symm.trans (hd t))))))).elim
      · exact (h₁ (hv.symm.trans ((congrArg c ht.symm).trans (h.2 a)))).elim
    · exact h.2 z
  rcases col x with ⟨e, he⟩ | h
  · exact (he b).trans (he a).symm
  · obtain ⟨y, hy⟩ := hc (c x + 1)
    have e : c x + 1 = c x := hy.symm.trans ((h.2 y).symm.trans (good y x))
    exact ((show ∀ i : Fin 3, i + 1 ≠ i by decide) _ e).elim

lemma propagate (R : (Fin r → A) → Prop) (x : Fin r → A) (hx : R x)
    (step : ∀ y, R y → ∀ i a, R (update y i a)) (z : Fin r → A) : R z := by
  classical
  suffices ∀ s : Finset (Fin r), R (fun i => if i ∈ s then z i else x i) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert i s hi ih =>
    convert step _ ih i (z i) using 1
    funext j
    by_cases h : j = i <;> simp [h]

lemma oneCoord {c : A → Fin 3} (hc : Surjective c) (f : (Fin r → A) → A)
    (hf : Surjective f) (lines : ∀ x i, Good c (fun t => f (update x i t))) :
    ∃ (x : Fin r → A) (i : Fin r), Surjective (fun t => f (update x i t)) ∧
      ∀ y, f y = f (update x i (y i)) := by
  have ex : ∃ (x : Fin r → A) (i : Fin r), Surjective (fun t => f (update x i t)) := by
    by_contra! hn
    obtain ⟨a, ha⟩ := hc 0
    obtain ⟨b, hb⟩ := hc 1
    obtain ⟨x, hx⟩ := hf a
    obtain ⟨y, hy⟩ := hf b
    have eq : f y = a := by
      apply propagate (fun z => f z = a) x hx _ y
      intro z hz i t
      rcases lines z i with ⟨d, hd⟩ | h
      · have e := hd (z i)
        simp at e
        exact (hd t).trans (e.symm.trans hz)
      · exact (hn z i h.1).elim
    exact (zero_ne_one (α := Fin 3)) (ha.symm.trans ((congrArg c (eq.symm.trans hy)).trans hb))
  obtain ⟨x, i, hs⟩ := ex
  refine ⟨x, i, hs, ?_⟩
  intro y
  have e : ∀ t, f (update y i t) = f (update x i t) := by
    apply propagate (fun z => ∀ t, f (update z i t) = f (update x i t)) x (fun _ => rfl) _ y
    intro z hz j b t
    by_cases h : j = i
    · subst j
      rw [update_idem, hz]
    let F := fun (a u : A) => f (update (update z j a) i u)
    have hF : F (z j) = fun u => f (update x i u) := by
      funext u
      simp [F, hz]
    change F b t = _
    rw [← show F (z j) t = f (update x i t) from congrFun hF t]
    apply rectangle hc F (fun a => lines _ _) _ (z j) (hF.symm ▸ hs)
    intro u
    simp only [F, update_comm h]
    exact lines _ _
  simpa using e (y i)

variable {S : Scheme.{0}} {X P : Over S} (p : Power X P r)

lemma evalCoord (T : Over S) (x : Fin r → (T ⟶ X)) (g : P ≅ P) (i : Fin r) :
    onTuples p g T x i = (p.coord T).symm x ≫ p.coord P g.hom i :=
  p.natural _ _ _

lemma onto (g : P ≅ P) (T : Over S) : Surjective (onTuples p g T) := by
  intro x
  refine ⟨onTuples p g.symm T x, ?_⟩
  simp [onTuples]

def line (x : Fin r → (pt S ⟶ X)) (j : Fin r) : X ⟶ P :=
  (p.coord X).symm (update (fun i => (Over.homMk X.hom : X ⟶ pt S) ≫ x i) j (𝟙 X))

lemma evalLine (x : Fin r → (pt S ⟶ X)) (j : Fin r) (t : pt S ⟶ X) :
    (p.coord (pt S)).symm (update x j t) = t ≫ line p x j := by
  have e : t ≫ (Over.homMk X.hom : X ⟶ pt S) = 𝟙 _ := by
    ext
    exact Over.w t
  apply (p.coord _).injective
  funext k
  rw [Equiv.apply_symm_apply, p.natural, line, Equiv.apply_symm_apply]
  by_cases h : k = j
  · simp [h]
  · simp [h, ← Category.assoc, e]

lemma splitCoord (g : P ≅ P)
    (endo : ∀ f : X ⟶ X, (∃ d : pt S ⟶ X, ∀ t : pt S ⟶ X, t ≫ f = d) ∨ IsIso f)
    (c : (pt S ⟶ X) → Fin 3) (hc : Surjective c)
    (inv : ∀ (a : X ≅ X) (x : pt S ⟶ X), c (x ≫ a.hom) = c x)
    (sep : ∀ f h : P ⟶ X, (∀ x : pt S ⟶ P, x ≫ f = x ≫ h) → f = h)
    (i : Fin r) : ∃ (j : Fin r) (a : X ≅ X), ∀ T x,
      onTuples p g T x i = x j ≫ a.hom := by
  let f := fun x => onTuples p g (pt S) x i
  have hf : Surjective f := by
    intro y
    obtain ⟨x, hx⟩ := onto p g (pt S) (fun _ => y)
    exact ⟨x, congrFun hx i⟩
  let L := fun x j => line p x j ≫ p.coord P g.hom i
  have ev : ∀ x j t, f (update x j t) = t ≫ L x j := by
    intro x j t
    dsimp only [f, L]
    rw [evalCoord, evalLine, Category.assoc]
  have lines : ∀ x j, Good c (fun t => f (update x j t)) := by
    intro x j
    simp only [ev]
    rcases endo (L x j) with h | h
    · exact Or.inl h
    · refine Or.inr ⟨?_, inv (asIso (L x j))⟩
      intro t
      exact ⟨t ≫ CategoryTheory.inv (L x j), by simp⟩
  obtain ⟨x, j, hs, he⟩ := oneCoord hc f hf lines
  have iso : IsIso (L x j) := by
    rcases endo (L x j) with ⟨d, hd⟩ | h
    · have all : ∀ k, k = c d := by
        intro k
        obtain ⟨v, hv⟩ := hc k
        obtain ⟨t, ht⟩ := hs v
        exact hv.symm.trans (congrArg c (ht.symm.trans ((ev x j t).trans (hd t))))
      exact (zero_ne_one (α := Fin 3) ((all 0).trans (all 1).symm)).elim
    · exact h
  have eq : p.coord P g.hom i = p.coord P (𝟙 P) j ≫ L x j := by
    apply sep
    intro t
    have e := (he (p.coord _ t)).trans (ev x j _)
    dsimp only [f] at e
    rw [evalCoord, Equiv.symm_apply_apply] at e
    rw [← Category.assoc t (p.coord P (𝟙 P) j), ← p.natural t (𝟙 P), Category.comp_id, e]
  refine ⟨j, asIso (L x j), ?_⟩
  intro T y
  rw [evalCoord, eq, ← Category.assoc, ← p.natural, Category.comp_id, Equiv.apply_symm_apply]
  rfl

lemma standard_mem (g : P ≅ P) (hg : g ∈ standard p) : g ∈ AutDelta p := by
  obtain ⟨σ, a, h⟩ := hg
  intro m q hq
  refine ⟨q ∘ σ, hq.comp σ.surjective, ?_⟩
  intro T x
  constructor
  · intro d i j e
    rw [h, h, d _ _ e]
  · intro d i j e
    have he := d (σ.symm i) (σ.symm j) (by simpa using e)
    rw [h, h, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at he
    exact (cancel_mono a.hom).mp he

end PowerProof

open PowerProof

theorem OMA.solution : type_of% @OMA.S_mo_232871_c2.main := by
  intro K _ _ X P _ _ _ r hr p endo colors sep
  obtain ⟨c, hc, inv⟩ := colors
  apply Set.Subset.antisymm _ (fun g h => standard_mem p g h)
  intro g hg
  choose s a ha using splitCoord p g endo c hc inv sep
  let k : Fin r := ⟨0, by omega⟩
  obtain ⟨q, _, hq⟩ := hg 1 (fun _ => 0) (fun i => ⟨k, Subsingleton.elim _ _⟩)
  have same : ∀ i, (a i).hom = (a k).hom := by
    intro i
    have e := (hq X (fun _ => 𝟙 X)).mp (fun _ _ _ => rfl) i k (Subsingleton.elim _ _)
    simpa only [ha, Category.id_comp] using e
  have inj : Function.Injective s := by
    intro i j e
    by_contra ne
    obtain ⟨u, hu⟩ := hc 0
    obtain ⟨v, hv⟩ := hc 1
    obtain ⟨x, hx⟩ := onto p g (pt _) (update (fun _ => u) i v)
    have eq : onTuples p g _ x i = onTuples p g _ x j := by
      rw [ha, ha, e, same i, same j]
    rw [hx] at eq
    have vu : v = u := by simpa [Ne.symm ne] using eq
    exact (zero_ne_one (α := Fin 3)) (hu.symm.trans ((congrArg c vu.symm).trans hv))
  refine ⟨Equiv.ofBijective s ⟨inj, Finite.injective_iff_surjective.mp inj⟩, a k, ?_⟩
  intro T x i
  rw [ha, same i]
  rfl
