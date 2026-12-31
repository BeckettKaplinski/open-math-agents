import OMAStatements.S_mo_295285_c2

-- Credit: @scottypotty62-sketch
-- Source: https://mathoverflow.net/questions/295285
-- AI-assisted alternative proof. The corrected statement supplies the formula and the invariant-coloring strategy.

open Equiv Equiv.Perm Finset Polynomial OMA.S_mo_295285_c2
namespace OrbitCount
noncomputable section

variable {n m : ℕ}

-- Name the nontrivial cycles and the singleton cycles separately.
abbrev Tag (π : Perm (Fin n)) :=
  ↥π.cycleFactorsFinset ⊕ { x // x ∉ π.support }

def tag (π : Perm (Fin n)) (x : Fin n) : Tag π :=
  if h : x ∈ π.support then .inl ⟨π.cycleOf x,cycleOf_mem_cycleFactorsFinset_iff.mpr h⟩
  else .inr ⟨x,h⟩

def size (π : Perm (Fin n)) : Tag π → ℕ :=
  Sum.elim (fun c => c.val.support.card) (fun _ => 1)

theorem tag_left (π : Perm (Fin n)) (x : Fin n) (c : ↥π.cycleFactorsFinset) :
    tag π x = .inl c ↔ x ∈ c.val.support := by
  rw [← π.eq_cycleOf_of_mem_cycleFactorsFinset_iff _ c.property, tag]
  split_ifs with h
  · simp [Subtype.ext_iff, eq_comm]
  · simp only [false_iff]
    intro hc
    exact h (cycleOf_mem_cycleFactorsFinset_iff.mp (hc ▸ c.property))

theorem tag_right (π : Perm (Fin n)) (x : Fin n) (y : { x // x ∉ π.support }) :
    tag π x = .inr y ↔ x = y.val := by
  rw [tag]
  split_ifs with h
  · simp only [false_iff]
    exact fun e => y.property (e ▸ h)
  · simp [Subtype.ext_iff]

theorem tag_rel (π : Perm (Fin n)) (x y : Fin n) :
    tag π x = tag π y ↔ π.SameCycle x y := by
  by_cases h : y ∈ π.support
  · have e : tag π y = .inl ⟨π.cycleOf y,cycleOf_mem_cycleFactorsFinset_iff.mpr h⟩ :=
      dif_pos h
    rw [e,tag_left,mem_support_cycleOf_iff]
    exact ⟨fun a => a.1.symm,fun a => ⟨a.symm,h⟩⟩
  · have e : tag π y = .inr ⟨y,h⟩ := dif_neg h
    rw [e,tag_right]
    exact ⟨fun a => a ▸ SameCycle.rfl,fun a => a.eq_of_right (notMem_support.mp h)⟩

theorem tag_onto (π : Perm (Fin n)) : Function.Surjective (tag π) := by
  rintro (c | y)
  · obtain ⟨x,h⟩ := (mem_cycleFactorsFinset_iff.mp c.property).1.nonempty_support
    exact ⟨x,(tag_left π x c).mpr h⟩
  · exact ⟨y.val,(tag_right π _ _).mpr rfl⟩

theorem tag_size (π : Perm (Fin n)) (i : Tag π) :
    #{x | tag π x = i} = size π i := by
  cases i with
  | inl c =>
    change _ = c.val.support.card
    congr 1
    ext x
    simp [tag_left]
  | inr y =>
    simp only [tag_right,← Fintype.card_subtype,Fintype.card_subtype_eq]; rfl

theorem tag_count (π : Perm (Fin n)) (q : ℕ) :
    Fintype.card {i : Tag π // size π i = q} = π.partition.parts.count q := by
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_sum_type,
    parts_partition, Multiset.count_add, Multiset.count_replicate, CycleType.count_def,
    Fintype.card_subtype, Finset.card_filter]
  apply congrArg₂ Nat.add
  · rfl
  · change (∑ _ : {x // x ∉ π.support}, if 1 = q then 1 else 0) = _
    rw [sum_const, card_univ, Fintype.card_subtype_compl, Fintype.card_coe]
    split_ifs <;> simp

theorem namedCycles (π : Perm (Fin n)) (l : Fin m → ℕ)
    (hl : univ.val.map l = π.partition.parts) :
    ∃ p : Fin n → Fin m, Function.Surjective p ∧
      (∀ x y, p x = p y ↔ π.SameCycle x y) ∧
        ∀ i, #{x | p x = i} = l i := by
  have counts (q : ℕ) : Fintype.card {i : Tag π // size π i = q} =
      Fintype.card {i : Fin m // l i = q} := by
    rw [tag_count, ← hl, Multiset.count_map, Fintype.card_subtype]
    simp only [Finset.card, Finset.filter_val, eq_comm]
  let e := Equiv.ofFiberEquiv (fun q => Fintype.equivOfCardEq (counts q))
  have he (i : Tag π) : l (e i) = size π i :=
    Equiv.ofFiberEquiv_map (fun q => Fintype.equivOfCardEq (counts q)) i
  refine ⟨e ∘ tag π, e.surjective.comp (tag_onto π), ?_, ?_⟩
  · intro x y
    exact e.injective.eq_iff.trans (tag_rel π x y)
  · intro i
    obtain ⟨a,rfl⟩ := e.surjective i
    simp only [Function.comp_apply, Equiv.apply_eq_iff_eq,
      he, tag_size]

theorem orbitColors (π a : Perm (Fin n)) (p : Fin n → Fin m)
    (hp : Function.Surjective p) (h : ∀ x y, p x = p y ↔ π.SameCycle x y) (z : ℕ) :
    z ^ numOrbits a (a⁻¹ * π) =
      Fintype.card {d : Fin m → Fin z // ∀ x, d (p (a x)) = d (p x)} := by
  classical
  let G := Subgroup.closure ({a,a⁻¹ * π} : Set (Perm (Fin n)))
  let Q := MulAction.orbitRel.Quotient G (Fin n)
  let q : Fin n → Q := Quotient.mk _
  have ha : a ∈ G := Subgroup.subset_closure (by simp)
  have hπ : π ∈ G := by
    simpa using G.mul_mem ha (show a⁻¹ * π ∈ G from Subgroup.subset_closure (by simp))
  have go (b : Perm (Fin n)) (hb : b ∈ G) (x : Fin n) : q (b x) = q x :=
    Quotient.sound ⟨⟨b,hb⟩,rfl⟩
  obtain ⟨s,hs⟩ := hp.hasRightInverse
  have fac (x : Fin n) : q (s (p x)) = q x := by
    obtain ⟨i,hi⟩ := (h x _).mp (hs (p x)).symm
    rw [← hi]
    exact go _ (G.zpow_mem hπ _) x
  let f : (Q → Fin z) → {d : Fin m → Fin z // ∀ x, d (p (a x)) = d (p x)} :=
    fun g => ⟨fun i => g (q (s i)),fun x => congrArg g (by rw [fac,go _ ha,fac])⟩
  have hf : Function.Bijective f := by
    constructor
    · intro g g' he
      funext u
      induction u using Quotient.inductionOn with
      | _ x =>
        have hl : g (q (s (p x))) = g' (q (s (p x))) := congrFun (congrArg Subtype.val he) (p x)
        rwa [fac] at hl
    · rintro ⟨d,hd⟩
      have inv (b : Perm (Fin n)) (hb : b ∈ G) : ∀ x, d (p (b x)) = d (p x) := by
        induction hb using Subgroup.closure_induction with
        | mem b h' =>
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h'
          rcases h' with rfl | rfl
          · exact hd
          · intro x
            rw [Perm.mul_apply, ← hd (a⁻¹ (π x)), ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply,
              (h _ _).mpr (SameCycle.refl π x).apply_left]
        | one => exact fun x => rfl
        | mul b c _ _ hb hc => exact fun x => (hb _).trans (hc x)
        | inv b _ hb => exact fun x => by simpa using (hb (b⁻¹ x)).symm
      have hi : ∀ x y, MulAction.orbitRel G (Fin n) x y → d (p x) = d (p y) := by
        rintro _ y ⟨b,rfl⟩
        exact inv _ b.property y
      refine ⟨Quotient.lift (fun x => d (p x)) hi, Subtype.ext ?_⟩
      exact funext fun i => congrArg d (hs i)
  rw [← Nat.card_eq_fintype_card, ← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_fun,
    Nat.card_eq_fintype_card (α := Fin z), Fintype.card_fin]
  rfl

-- Fiber-preserving permutations are independent permutations on the fibers.
theorem rows {I : Type} [Fintype I] [DecidableEq I] (g : Fin n → I) :
    Fintype.card {a : Perm (Fin n) // ∀ x, g (a x) = g x} =
      ∏ i, (#{x | g x = i}).factorial := by
  let e : {a : Perm (Fin n) // ∀ x, g (a x) = g x} ≃ (∀ i : I, Perm {x // g x = i}) :=
    { toFun := fun a i => a.val.subtypePerm (fun x => by simp only [a.property x])
      invFun := fun f => ⟨ofFiberEquiv f, ofFiberEquiv_map f⟩
      left_inv := fun a => Subtype.ext (Perm.ext fun x => rfl)
      right_inv := fun f => funext fun i => Perm.ext fun ⟨x,hx⟩ => by subst i; rfl }
  rw [Fintype.card_congr e,Fintype.card_pi]
  simp only [Fintype.card_perm,Fintype.card_subtype]

abbrev Part (m : ℕ) := Finpartition (univ : Finset (Fin m))
def blk (Q : Part m) (i : Fin m) : Q.parts := ⟨Q.part i,Q.part_mem.mpr (mem_univ _)⟩

theorem blocks (Q : Part m) : Function.Surjective (blk Q) := by
  rintro ⟨B,h⟩
  obtain ⟨x,hx⟩ := Q.nonempty_of_mem_parts h
  exact ⟨x,Subtype.ext (Q.part_eq_of_mem h hx)⟩

theorem rowSize (Q : Part m) (B : Q.parts) (p : Fin n → Fin m) (l : Fin m → ℕ)
    (hl : ∀ i, #{x | p x = i} = l i) :
    #{x | blk Q (p x) = B} = ∑ i ∈ B.val, l i := by
  rw [card_eq_sum_card_fiberwise (f := p) (t := B.val) (by
    intro x hx
    exact (Q.part_eq_iff_mem B.property).mp
      (congrArg Subtype.val (mem_filter.mp hx).2))]
  refine sum_congr rfl fun i hi => ?_
  rw [← hl]
  congr 1
  ext x
  simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
  intro h
  exact Subtype.ext ((Q.part_eq_iff_mem B.property).mpr (h ▸ hi))

def paint {z : ℕ} : (Σ Q : Part m, Q.parts ↪ Fin z) → (Fin m → Fin z) :=
  fun u i => u.2 (blk u.1 i)

theorem grouping {z : ℕ} : Function.Bijective (paint (m := m) (z := z)) := by
  classical
  have rel (Q : Part m) (i j : Fin m) :
      i ∈ Q.part j ↔ blk Q i = blk Q j := by
    rw [Q.mem_part_iff_part_eq_part (mem_univ _) (mem_univ _)]
    exact ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩
  constructor
  · rintro ⟨P,f⟩ ⟨Q,g⟩ h
    change (fun i => f (blk P i)) = (fun i => g (blk Q i)) at h
    have he (j : Fin m) : P.part j = Q.part j := by
      ext i
      rw [rel P,rel Q, ← f.injective.eq_iff, ← g.injective.eq_iff]
      exact iff_of_eq (by rw [show f (blk P i) = _ from congrFun h i,
        show f (blk P j) = _ from congrFun h j])
    have hp (R : Part m) (B : Finset (Fin m)) : B ∈ R.parts ↔ ∃ i, R.part i = B := by
      constructor
      · intro hb
        obtain ⟨i,hi⟩ := R.nonempty_of_mem_parts hb
        exact ⟨i,R.part_eq_of_mem hb hi⟩
      · rintro ⟨i,rfl⟩
        exact R.part_mem.mpr (mem_univ i)
    have hPQ : P = Q := Finpartition.ext (by ext B : 1; simp only [hp,he])
    subst Q
    have eq : f = g := by
      ext b : 1
      obtain ⟨x,rfl⟩ := blocks P b
      exact congrFun h x
    subst g
    rfl
  · intro d
    let Q : Part m := Finpartition.ofSetoid (Setoid.ker d)
    have hh (i j : Fin m) : blk Q i = blk Q j ↔ d i = d j := by
      rw [← rel Q]
      exact Finpartition.mem_part_ofSetoid_iff_rel.trans (eq_comm)
    obtain ⟨s,hs⟩ := (blocks Q).hasRightInverse
    let f : Q.parts ↪ Fin z :=
      ⟨d ∘ s,fun x y e => (hs x).symm.trans (((hh _ _).mpr e).trans (hs y))⟩
    exact ⟨⟨Q,f⟩,funext fun i => (hh _ _).mp (hs _)⟩

theorem doubleCount (π : Perm (Fin n)) (l : Fin m → ℕ)
    (hl : univ.val.map l = π.partition.parts) (z : ℕ) :
    ∑ a : Perm (Fin n), z ^ numOrbits a (a⁻¹ * π) =
      ∑ Q : Part m, z.descFactorial Q.parts.card * ∏ B ∈ Q.parts, (∑ i ∈ B, l i).factorial := by
  classical
  obtain ⟨p,hp,h,hs⟩ := namedCycles π l hl
  simp_rw [fun a => orbitColors π a p hp h z,Fintype.card_subtype,Finset.card_filter]
  rw [sum_comm, ← (Equiv.ofBijective paint (grouping (m := m) (z := z))).sum_comp,
      Fintype.sum_sigma]
  refine sum_congr rfl fun Q _ => ?_
  have hc : Fintype.card (Q.parts ↪ Fin z) = z.descFactorial Q.parts.card := by
    rw [Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_coe]
  rw [← hc, ← card_univ, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun f _ => ?_
  change (∑ a : Perm (Fin n), if ∀ x, f (blk Q (p (a x))) = f (blk Q (p x)) then 1 else 0) = _
  simp only [f.injective.eq_iff]
  rw [← Finset.card_filter, ← Fintype.card_subtype, rows (fun x => blk Q (p x)), univ_eq_attach,
      ← prod_attach Q.parts]
  exact prod_congr rfl fun B _ => congrArg Nat.factorial (rowSize Q B p l hs)

theorem signedCoefficient (q k : ℕ) :
    (descPochhammer ℤ q).coeff k = (-1 : ℤ)^(q+k) * ↑(Nat.stirlingFirst q k) := by
  induction q generalizing k with
  | zero => cases k <;> simp [coeff_one]
  | succ q ih =>
    rw [descPochhammer_succ_right, mul_sub, coeff_sub, coeff_mul_natCast, ih]
    cases k with
    | zero => cases q <;> simp
    | succ k =>
      rw [coeff_mul_X,ih,Nat.stirlingFirst_succ_succ,Nat.cast_add,Nat.cast_mul,
        Nat.succ_add, ← add_assoc q k 1, pow_succ, pow_succ]
      ring

theorem countCoefficient (π : Perm (Fin n)) (k : ℕ) :
    (∑ a : Perm (Fin n), (X : ℤ[X]) ^ numOrbits a (a⁻¹ * π)).coeff k =
      (factorizationCount π k : ℤ) := by
  classical
  let e : {a : Perm (Fin n) // numOrbits a (a⁻¹ * π) = k} ≃
      {s : Perm (Fin n) × Perm (Fin n) // s.1 * s.2 = π ∧ numOrbits s.1 s.2 = k} :=
    { toFun := fun a => ⟨(a.val,a.val⁻¹ * π),mul_inv_cancel_left _ _,a.property⟩
      invFun := fun s => ⟨s.val.1,by rw [inv_mul_eq_iff_eq_mul.mpr s.property.1.symm]; exact s.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun s => Subtype.ext (Prod.ext rfl (by
        change s.val.1⁻¹ * π = s.val.2
        exact inv_mul_eq_iff_eq_mul.mpr s.property.1.symm)) }
  rw [factorizationCount, ← Nat.card_congr e, Nat.card_eq_fintype_card,
    Fintype.card_subtype,finsetSum_coeff]
  simp only [coeff_X_pow,eq_comm (a := k),sum_boole]

end
end OrbitCount

open OrbitCount

theorem OMA.solution : type_of% @OMA.S_mo_295285_c2.main := by
  classical
  intro n π m l hl k
  have eq : ∑ a : Perm (Fin n), (X : ℤ[X]) ^ numOrbits a (a⁻¹ * π) =
      ∑ Q : Part m, descPochhammer ℤ Q.parts.card *
        ((∏ B ∈ Q.parts, (∑ i ∈ B, l i).factorial : ℕ) : ℤ[X]) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℤ))).mono
    rintro _ ⟨z,rfl⟩
    simp only [Set.mem_ofPred_eq,eval_finsetSum,eval_mul,eval_natCast,eval_pow,eval_X,
      descPochhammer_eval_eq_descFactorial]
    exact_mod_cast doubleCount π l hl z
  rw [← countCoefficient,eq,finsetSum_coeff]
  simp only [coeff_mul_natCast,signedCoefficient]
  simp only [Nat.cast_prod]
