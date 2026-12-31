import OMAStatements.S_tc0_vs_nc1

-- Reduction tc0-vs-nc1.R1 of Is TC0 strictly weaker than NC1?
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_tc0_vs_nc1_R1

open OMA.S_tc0_vs_nc1

/-
  Write T_h for a complete NAND tree on 2^h distinct bits. Leaves in the
  two branches have even and odd indices. Thus a cut at height a from the
  root gives one lower tree per residue class mod 2^a.

  The size amplification follows the self-reduction idea of E. Allender
  and M. Koucký (ECCC TR08-038), using geometric block sizes in the
  spirit of L. Chen and R. Tell (ECCC TR18-199).
  All simulations below use this problem's gate list and wire charges.

  In the two open estimates, m = 2^a and a = 2h. A formula may send an
  internal value to only one parent, but it may send it there repeatedly.
  Count distinct predecessors per gate for the near-linear formula bound.
  Also bound the full size by k*m^4, to keep integer weights polynomial.
  The large input circuit pays for every occurrence throughout.
-/

/-- Block simulation. Given a sparse circuit on m^2 bits computing a
    monotone outer function on m disjoint copies of T_a, find a formula
    for the outer function. Only outer functions admitting a pair of
    complementary true inputs and a pair of complementary false inputs
    need to be considered. -/
def H1 : Prop :=
  let T : ℕ → (ℕ → Bool) → Bool :=
    Nat.rec (motive := fun _ => (ℕ → Bool) → Bool) (fun x => x 0)
      (fun _ f x => !(f (fun i => x (2*i)) && f (fun i => x (2*i+1))))
  ∀ d : ℕ, 2 ≤ d → ∀ c : ℕ, ∃ k h₀ : ℕ, ∀ h : ℕ, h₀ ≤ h →
    let a := 2*h
    ∀ g : (Fin (2^a) → Bool) → Bool, Monotone g →
      (∃ x y, g x = true ∧ g (fun i => !x i) = true ∧
        g y = false ∧ g (fun i => !y i) = false) →
    ∀ C : Circuit, C.Valid (2^(a+a)) → C.depth (2^(a+a)) ≤ d →
      C.size ≤ c * 2^(a+a + (a+a) / d^4 + 1) →
      (∀ u : Fin (2^(a+a)) → Bool, C.eval (List.ofFn u) =
        g (fun j => T a (fun i => (List.ofFn u).getD (2^a*i+j.val) false))) →
    ∃ D : Circuit,
      D.Valid (2^a) ∧ D.depth (2^a) ≤ d ∧ D.size ≤ k * 2^(4*a) ∧
      (∀ i : ℕ, 2^a + 2 ≤ i → ((D.gates.map fun g => g.wires.dedup).flatten.count i) ≤ 1) ∧
      (D.gates.map fun g => 1 + g.wires.dedup.length).sum ≤ k * 2^(a + a / d^2 + 1) ∧
      ∀ x : Fin (2^a) → Bool, D.eval (List.ofFn x) = g x

/-- Formula lower bound. At arbitrarily large even heights, the NAND
    tree evades formulas of depth d with O(m^(1+1/d^2)) distinct
    connections plus gates and polynomially bounded total size as above. -/
def H2 : Prop :=
  let T : ℕ → (ℕ → Bool) → Bool :=
    Nat.rec (motive := fun _ => (ℕ → Bool) → Bool) (fun x => x 0)
      (fun _ f x => !(f (fun i => x (2*i)) && f (fun i => x (2*i+1))))
  ∀ d : ℕ, 2 ≤ d → ∀ k h₀ : ℕ, ∃ h : ℕ, h₀ ≤ h ∧
    let a := 2*h
    ¬ ∃ D : Circuit,
      D.Valid (2^a) ∧ D.depth (2^a) ≤ d ∧ D.size ≤ k * 2^(4*a) ∧
      (∀ i : ℕ, 2^a + 2 ≤ i → ((D.gates.map fun g => g.wires.dedup).flatten.count i) ≤ 1) ∧
      (D.gates.map fun g => 1 + g.wires.dedup.length).sum ≤ k * 2^(a + a / d^2 + 1) ∧
      ∀ x : Fin (2^a) → Bool,
        D.eval (List.ofFn x) = T a (fun i => (List.ofFn x).getD i false)


section

variable (T : ℕ → (ℕ → Bool) → Bool)
  (z : ∀ x, T 0 x = x 0)
  (s : ∀ h x, T (h+1) x = !(T h (fun i => x (2*i)) && T h (fun i => x (2*i+1))))

include z s in
/-- A cut preserves the order of the bits within each stride. -/
lemma tree_cut (a b : ℕ) (x : ℕ → Bool) :
    T (a+b) x = T a (fun j => T b (fun i => x (2^a*i+j))) := by
  induction a generalizing x with
  | zero => simp [z]
  | succ a ih =>
    rw [Nat.succ_add, s, s, ih, ih]
    simp only [pow_succ, Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm,
      Nat.add_assoc]

include z s in
/-- Allow arbitrary variable names, interpreting an absent variable as false. -/
lemma tree_formula {n : ℕ} (h : ℕ) (p : ℕ → ℕ) :
    ∃ F : Formula (Fin n), F.size + 2 = 3 * 2^h ∧
      ∀ x : Fin n → Bool, F.eval x = T h (fun i => (List.ofFn x).getD (p i) false) := by
  induction h generalizing p with
  | zero =>
    by_cases e : p 0 < n
    · refine ⟨.var ⟨p 0,e⟩, rfl, ?_⟩
      intro x
      simp [Formula.eval, z, List.getD, e]
    · refine ⟨.const false, rfl, ?_⟩
      intro x
      simp [Formula.eval, z, List.getD, e]
  | succ h ih =>
    obtain ⟨F, hf, ef⟩ := ih (fun i => p (2*i))
    obtain ⟨G, hg, eg⟩ := ih (fun i => p (2*i+1))
    refine ⟨.not (.and F G), ?_, ?_⟩
    · simp only [Formula.size, pow_succ]
      omega
    · intro x
      rw [Formula.eval, Formula.eval, ef, eg, s]

include z s in
lemma tree_family :
    InNC1 (fun n x => T (Nat.log 2 n) (fun i => (List.ofFn x).getD i false)) := by
  refine ⟨3, 1, fun n => ?_⟩
  obtain ⟨F, hf, ef⟩ := tree_formula T z s (n := n) (Nat.log 2 n) id
  refine ⟨F, ?_, ef⟩
  rw [pow_one]
  by_cases hn : n = 0
  · subst n
    simp at hf
    omega
  have ht := Nat.pow_log_le_self 2 hn
  omega

end


/-- Reindexing preserves the full list of incoming wires, including multiplicity. -/
lemma mapped_gate (g : Gate) (r : ℕ → ℕ) :
    ∃ g' : Gate, g'.wires = g.wires.map r ∧
      ∀ v v' : List Bool, (∀ i ∈ g.wires, v'.getD (r i) false = v.getD i false) →
        g'.eval v' = g.eval v := by
  cases g with
  | not i =>
    refine ⟨.not (r i), rfl, fun v v' h => ?_⟩
    simp only [Gate.eval, h i (by simp [Gate.wires])]
  | and l =>
    refine ⟨.and (l.map r), rfl, fun v v' h => ?_⟩
    simp only [Gate.wires] at h
    rw [Bool.eq_iff_iff]
    simp only [Gate.eval, List.all_map, List.all_eq_true, Function.comp_apply]
    exact ⟨fun u i hi => (h i hi) ▸ u i hi, fun u i hi => by rw [h i hi]; exact u i hi⟩
  | or l =>
    refine ⟨.or (l.map r), rfl, fun v v' h => ?_⟩
    simp only [Gate.wires] at h
    rw [Bool.eq_iff_iff]
    simp only [Gate.eval, List.any_map, List.any_eq_true, Function.comp_apply]
    constructor
    · rintro ⟨i, hi, e⟩
      exact ⟨i, hi, (h i hi).symm.trans e⟩
    · rintro ⟨i, hi, e⟩
      exact ⟨i, hi, (h i hi).trans e⟩
  | maj l =>
    refine ⟨.maj (l.map r), rfl, fun v v' h => ?_⟩
    simp only [Gate.wires] at h
    simp only [Gate.eval, List.length_map, List.countP_map]
    rw [List.countP_congr (l := l) (q := fun i => v.getD i false)
      (fun i hi => by simp only [Function.comp_apply, h i hi])]

lemma mapped_depth (ws : List ℕ) (r : ℕ → ℕ) (u u' : ℕ → ℕ) (D : ℕ)
    (h : ∀ i ∈ ws, u' (r i) ≤ D + u i) :
    ((ws.map r).map u').foldr max 0 ≤
      D + (ws.map u).foldr max 0 := by
  induction ws with
  | nil => simp
  | cons i l ih =>
    have a := h i (by simp)
    have b := ih (fun j hj => h j (by simp [hj]))
    simp only [List.map_cons, List.foldr_cons]
    omega

lemma state_length {α : Type} (gs : List Gate) (init : List α) (op : List α → Gate → α) :
    (gs.foldl (fun v g => v ++ [op v g]) init).length = init.length + gs.length := by
  induction gs generalizing init with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    simp [Nat.add_comm, Nat.add_left_comm]

lemma preserve_wire {α : Type} (gs ts : List Gate) (init : List α)
    (op : List α → Gate → α) (i : ℕ) (hi : i < init.length + gs.length) (d : α) :
    ((gs ++ ts).foldl (fun v g => v ++ [op v g]) init).getD i d =
      (gs.foldl (fun v g => v ++ [op v g]) init).getD i d := by
  induction ts using List.reverseRecOn with
  | nil => simp
  | append_singleton ts g ih =>
    rw [← List.append_assoc, List.foldl_append (l' := [g]), List.foldl_cons, List.foldl_nil,
      List.getD_eq_getElem?_getD, List.getElem?_append_left, ← List.getD_eq_getElem?_getD, ih]
    rw [state_length, List.length_append]
    omega

lemma last_wire {α : Type} (v : List α) (a d : α) (i : ℕ) (h : i = v.length) :
    (v ++ [a]).getD i d = a := by
  subst i
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self]
  rfl

lemma valid_snoc (n : ℕ) (gs : List Gate) (g : Gate) :
    (Circuit.mk (gs ++ [g]) 0).Valid n ↔ (Circuit.mk gs 0).Valid n ∧
      ∀ i ∈ g.wires, i < n + 2 + gs.length := by
  simp only [Circuit.Valid, Fin.forall_iff, Fin.getElem_fin, List.length_append, List.length_singleton]
  constructor
  · rintro ⟨h, _⟩
    refine ⟨⟨fun j hj => ?_, by omega⟩, ?_⟩
    · simpa only [List.getElem_append_left hj] using h j (by omega)
    · simpa only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
        using h gs.length (by omega)
  · rintro ⟨⟨h, _⟩, e⟩
    refine ⟨fun j hj => ?_, by omega⟩
    by_cases q : j < gs.length
    · rw [List.getElem_append_left q]
      exact h j q
    · have : j = gs.length := by omega
      subst j
      simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
      exact e


lemma eval_keep {n i : ℕ} {gs : List Gate} (ts : List Gate) (x : Fin n → Bool)
    (hi : i < n+2+gs.length) :
    (Circuit.mk (gs ++ ts) i).eval (List.ofFn x) = (Circuit.mk gs i).eval (List.ofFn x) := by
  apply preserve_wire gs ts _ (fun v g => g.eval v)
  simpa using hi

lemma depth_keep {n i : ℕ} {gs : List Gate} (ts : List Gate)
    (hi : i < n+2+gs.length) :
    (Circuit.mk (gs ++ ts) i).depth n = (Circuit.mk gs i).depth n := by
  apply preserve_wire gs ts _
    (fun v g => (g.wires.map fun w => v.getD w 0).foldr max 0 + 1)
  simpa using hi

lemma eval_new {n : ℕ} (gs : List Gate) (g : Gate) (x : Fin n → Bool) :
    (Circuit.mk (gs ++ [g]) (n + 2 + gs.length)).eval (List.ofFn x) =
      g.eval (gs.foldl (fun v a => v ++ [a.eval v]) (List.ofFn x ++ [false,true])) := by
  simp only [Circuit.eval, List.foldl_append, List.foldl_cons, List.foldl_nil]
  apply last_wire
  rw [state_length]
  simp

lemma depth_new (n : ℕ) (gs : List Gate) (g : Gate) :
    (Circuit.mk (gs ++ [g]) (n + 2 + gs.length)).depth n =
      (g.wires.map (fun w => (Circuit.mk gs w).depth n)).foldr max 0 + 1 := by
  simp only [Circuit.depth, List.foldl_append, List.foldl_cons, List.foldl_nil]
  apply last_wire
  rw [state_length]
  simp

lemma size_app (gs ts : List Gate) (i j k : ℕ) :
    (Circuit.mk (gs ++ ts) i).size = (Circuit.mk gs j).size + (Circuit.mk ts k).size := by
  simp [Circuit.size]


/-- Embed the wires of a small circuit after an existing circuit, retaining all
    input port values and adding at most the input depth to each wire depth. -/
lemma append_sim {m n D : ℕ} (pre : List Gate) (y : (Fin n → Bool) → (Fin m → Bool))
    (hp : (Circuit.mk pre 0).Valid n)
    (r₀ : ℕ → ℕ)
    (h₀ : ∀ i, i < m+2 →
      r₀ i < n+2+pre.length ∧
      (∀ x, (Circuit.mk pre (r₀ i)).eval (List.ofFn x) =
        (Circuit.mk [] i).eval (List.ofFn (y x))) ∧
      (Circuit.mk pre (r₀ i)).depth n ≤ D)
    (gs : List Gate) (hg : (Circuit.mk gs 0).Valid m) :
    ∃ (ts : List Gate) (r : ℕ → ℕ),
      (Circuit.mk (pre ++ ts) 0).Valid n ∧
      (Circuit.mk ts 0).size = (Circuit.mk gs 0).size ∧
      ∀ i, i < m+2+gs.length →
        r i < n+2+(pre ++ ts).length ∧
        (∀ x, (Circuit.mk (pre ++ ts) (r i)).eval (List.ofFn x) =
          (Circuit.mk gs i).eval (List.ofFn (y x))) ∧
        (Circuit.mk (pre ++ ts) (r i)).depth n ≤ D + (Circuit.mk gs i).depth m := by
  induction gs using List.reverseRecOn with
  | nil =>
    refine ⟨[], r₀, by simpa using hp, rfl, fun i hi => ?_⟩
    rw [List.append_nil]
    obtain ⟨a,b,c⟩ := h₀ i hi
    exact ⟨a,b,le_trans c (Nat.le_add_right _ _)⟩
  | append_singleton gs g ih =>
    obtain ⟨hs, hw⟩ := (valid_snoc m gs g).mp hg
    obtain ⟨ts,r,hv,he,hr⟩ := ih hs
    obtain ⟨g',hg',hi⟩ := mapped_gate g r
    let p := m+2+gs.length
    let q := n+2+(pre ++ ts).length
    refine ⟨ts ++ [g'], fun i => if i < p then r i else q, ?_, ?_, ?_⟩
    · rw [← List.append_assoc, valid_snoc, hg']
      refine ⟨hv, fun j hj => ?_⟩
      obtain ⟨i, hgi, rfl⟩ := List.mem_map.mp hj
      exact (hr i (hw i hgi)).1
    · rw [size_app ts [g'] 0 0 0, size_app gs [g] 0 0 0, he]
      simp [Circuit.size, hg']
    · intro i h
      rw [← List.append_assoc]
      simp only [List.length_append, List.length_singleton] at h
      by_cases hj : i < p
      · simp only [if_pos hj]
        obtain ⟨ha,hb,hc⟩ := hr i hj
        refine ⟨by simp only [List.length_append, List.length_singleton] at *; omega, ?_, ?_⟩
        · intro x
          rw [eval_keep _ _ ha, eval_keep (gs := gs) _ _ hj, hb]
        · rw [depth_keep _ ha, depth_keep (n := m) (gs := gs) _ hj]
          exact hc
      · have hEq : i = p := by unfold p at *; omega
        simp only [if_neg hj]
        rw [hEq]
        refine ⟨by unfold q; simp only [List.length_append, List.length_singleton]; omega, ?_, ?_⟩
        · intro x
          unfold p q
          rw [eval_new, eval_new]
          exact hi _ _ (fun j hj' => (hr j (hw j hj')).2.1 x)
        · unfold p q
          rw [depth_new, depth_new, hg', ← Nat.add_assoc]
          exact Nat.add_le_add_right (mapped_depth g.wires r _ _ D
            (fun j hj' => (hr j (hw j hj')).2.2)) 1


lemma read_input {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    (Circuit.mk [] i.val).eval (List.ofFn x) = x i := by
  simp only [Circuit.eval, List.foldl_nil, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simp)]
  simp

lemma read_const {n : ℕ} (x : Fin n → Bool) (i : ℕ) :
    (Circuit.mk [] (n+i)).eval (List.ofFn x) = [false,true].getD i false := by
  simp only [Circuit.eval, List.foldl_nil, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp)]
  simp

lemma zero_depth (n i : ℕ) : (Circuit.mk [] i).depth n = 0 := by
  simp [Circuit.depth, List.getD, List.getElem?_replicate]
  split <;> rfl

lemma plug {m n D : ℕ} (pre : List Gate) (hp : (Circuit.mk pre 0).Valid n)
    (C : Circuit) (hv : C.Valid m)
    (p : Fin m → ℕ) (y : (Fin n → Bool) → (Fin m → Bool))
    (ports : ∀ j, p j < n+2+pre.length ∧
      (∀ x, (Circuit.mk pre (p j)).eval (List.ofFn x) = y x j) ∧
      (Circuit.mk pre (p j)).depth n ≤ D) :
    ∃ (ts : List Gate) (i : ℕ),
      (Circuit.mk (pre ++ ts) i).Valid n ∧
      (Circuit.mk ts 0).size = C.size ∧
      (∀ x, (Circuit.mk (pre ++ ts) i).eval (List.ofFn x) = C.eval (List.ofFn (y x))) ∧
      (Circuit.mk (pre ++ ts) i).depth n ≤ D + C.depth m := by
  let r : ℕ → ℕ := fun i => if e : i < m then p ⟨i,e⟩ else n + (i-m)
  have h : ∀ i, i < m+2 → r i < n+2+pre.length ∧
      (∀ x, (Circuit.mk pre (r i)).eval (List.ofFn x) =
        (Circuit.mk [] i).eval (List.ofFn (y x))) ∧
      (Circuit.mk pre (r i)).depth n ≤ D := by
    intro i hi
    by_cases e : i < m
    · simp only [r, dif_pos e]
      obtain ⟨a,b,c⟩ := ports ⟨i,e⟩
      exact ⟨a, fun x => (b x).trans (read_input (y x) ⟨i,e⟩).symm, c⟩
    · simp only [r, dif_neg e]
      have hl : n + (i-m) < n+2+([] : List Gate).length := by omega
      refine ⟨by omega, ?_, ?_⟩
      · intro x
        have hq := eval_keep pre x hl
        rw [List.nil_append, read_const] at hq
        exact hq.trans (by simpa only [show m+(i-m) = i by omega] using
          (read_const (y x) (i-m)).symm)
      · have hq := depth_keep pre hl
        rw [List.nil_append, zero_depth] at hq
        omega
  have hC : (Circuit.mk C.gates 0).Valid m := ⟨hv.1, by simp⟩
  obtain ⟨ts,r',a,b,c⟩ := append_sim pre y hp r h C.gates hC
  obtain ⟨hi,he,hd⟩ := c C.out hv.2
  exact ⟨ts,r' C.out,⟨a.1,hi⟩,b,he,hd⟩


/-- Install independent copies in parallel without charging sequential depth. -/
lemma parallel {n m : ℕ} (B : Circuit) (hb : B.Valid m)
    (r : ℕ → Fin m → Fin n) (u : ℕ) :
    ∃ (gs : List Gate) (p : ℕ → ℕ), (Circuit.mk gs 0).Valid n ∧
      (Circuit.mk gs 0).size = u * B.size ∧
      ∀ i, i < u → p i < n+2+gs.length ∧
        (∀ x : Fin n → Bool, (Circuit.mk gs (p i)).eval (List.ofFn x) =
          B.eval (List.ofFn (x ∘ r i))) ∧ (Circuit.mk gs (p i)).depth n ≤ B.depth m := by
  induction u with
  | zero =>
    exact ⟨[], fun _ => 0, by simp [Circuit.Valid], by simp [Circuit.size], by simp⟩
  | succ u ih =>
    obtain ⟨gs,p,hv,hs,he⟩ := ih
    have hp : ∀ j : Fin m, (r u j).val < n+2+gs.length ∧
        (∀ x : Fin n → Bool, (Circuit.mk gs (r u j).val).eval (List.ofFn x) = x (r u j)) ∧
        (Circuit.mk gs (r u j).val).depth n ≤ 0 := by
      intro j
      have hl : (r u j).val < n+2+([] : List Gate).length := by omega
      refine ⟨by omega, fun x => ?_, ?_⟩
      · simpa only [List.nil_append, read_input] using eval_keep gs x hl
      · have hd := depth_keep gs hl
        rw [List.nil_append, zero_depth] at hd
        exact hd.le
    obtain ⟨ts,t,hv',hs',he',hd'⟩ := plug gs hv B hb (fun j => (r u j).val)
      (fun x => x ∘ r u) hp
    refine ⟨gs ++ ts, fun i => if i < u then p i else t, ⟨hv'.1, by simp⟩, ?_, ?_⟩
    · rw [size_app gs ts 0 0 0, hs, hs', Nat.succ_mul]
    · intro i hi
      by_cases hi' : i < u
      · simp only [if_pos hi']
        obtain ⟨a,b,c⟩ := he i hi'
        refine ⟨by rw [List.length_append]; omega, fun x => ?_, ?_⟩
        · rw [eval_keep _ _ a, b]
        · rw [depth_keep _ a]
          exact c
      · simp only [if_neg hi']
        rw [show i = u by omega]
        exact ⟨hv'.2, he', by simpa using hd'⟩

lemma circuit_blocks {n m l : ℕ} {A B : Circuit} (ha : A.Valid l) (hb : B.Valid m)
    (r : ℕ → Fin m → Fin n) :
    ∃ C : Circuit, C.Valid n ∧ C.size = l * B.size + A.size ∧
      C.depth n ≤ B.depth m + A.depth l ∧
      ∀ x : Fin n → Bool, C.eval (List.ofFn x) =
        A.eval (List.ofFn (fun j : Fin l => B.eval (List.ofFn (x ∘ r j.val)))) := by
  obtain ⟨gs,p,hv,hs,he⟩ := parallel B hb r l
  obtain ⟨ts,t,hv',hs',he',hd'⟩ := plug gs hv A ha (fun j => p j.val)
    (fun x j => B.eval (List.ofFn (x ∘ r j.val))) (D := B.depth m)
    (fun j => he j.val j.isLt)
  exact ⟨⟨gs ++ ts,t⟩,hv',by rw [size_app gs ts t 0 0, hs, hs'],hd',he'⟩


section

variable (T : ℕ → (ℕ → Bool) → Bool)
  (z : ∀ x, T 0 x = x 0)
  (s : ∀ h x, T (h+1) x = !(T h (fun i => x (2*i)) && T h (fun i => x (2*i+1))))

include z s

lemma tree_ext (h : ℕ) {x y : ℕ → Bool} (e : ∀ i, i < 2^h → x i = y i) :
    T h x = T h y := by
  induction h generalizing x y with
  | zero => rw [z, z, e 0 (by simp)]
  | succ h ih =>
    rw [pow_succ] at e
    rw [s, s, ih (x := fun i => x (2*i)) (y := fun i => y (2*i)) (fun i hi => e _ (by omega)),
      ih (x := fun i => x (2*i+1)) (y := fun i => y (2*i+1)) (fun i hi => e _ (by omega))]

lemma tree_comp {a b : ℕ} {A B : Circuit}
    (ha : A.Valid (2^a))
    (ea : ∀ x : Fin (2^a) → Bool,
      A.eval (List.ofFn x) = T a (fun i => (List.ofFn x).getD i false))
    (hb : B.Valid (2^b))
    (eb : ∀ x : Fin (2^b) → Bool,
      B.eval (List.ofFn x) = T b (fun i => (List.ofFn x).getD i false)) :
    ∃ C : Circuit, C.Valid (2^(a+b)) ∧ C.size = 2^a * B.size + A.size ∧
      C.depth (2^(a+b)) ≤ B.depth (2^b) + A.depth (2^a) ∧
      ∀ x : Fin (2^(a+b)) → Bool,
        C.eval (List.ofFn x) = T (a+b) (fun i => (List.ofFn x).getD i false) := by
  have hindex (j : ℕ) (hj : j < 2^a) (i : Fin (2^b)) : 2^a*i.val+j < 2^(a+b) := by
    rw [pow_add]
    have h := Nat.mul_le_mul_left (2^a) i.isLt
    rw [Nat.mul_succ] at h
    omega
  let r : ℕ → Fin (2^b) → Fin (2^(a+b)) :=
    fun j i => if e : j < 2^a then ⟨2^a*i.val+j, hindex j e i⟩ else ⟨0,by positivity⟩
  obtain ⟨C,hv,hs,hd,he⟩ := circuit_blocks ha hb r
  refine ⟨C,hv,hs,hd,fun x => ?_⟩
  rw [he, ea, tree_cut T z s]
  apply tree_ext T z s
  intro j hj
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hj, Option.getD_some, eb]
  apply tree_ext T z s
  intro i hi
  have hi' : 2^a*i+j < 2^(a+b) := hindex j hj ⟨i,hi⟩
  simp [hi, r, hj, hi']


/- At scale r a height up to r*t costs at most a constant times 2^(h+t).
    The depth bound d and the constant must work at every height. -/
variable (E : ℕ → ℕ → Prop)
  (eE : E = fun d r : ℕ =>
    ∃ c : ℕ, ∀ h t : ℕ, h ≤ r*t →
      ∃ C : Circuit, C.Valid (2^h) ∧ C.depth (2^h) ≤ d ∧ C.size ≤ c * 2^(h+t) ∧
        ∀ x : Fin (2^h) → Bool,
          C.eval (List.ofFn x) = T h (fun i => (List.ofFn x).getD i false))

include eE

omit z s in
lemma trade_mono {d r d' r' : ℕ} (hd : d ≤ d') (hr : r' ≤ r) (p : E d r) : E d' r' := by
  rw [eE] at p ⊢
  obtain ⟨c,hc⟩ := p
  refine ⟨c, fun h t ht => ?_⟩
  obtain ⟨C,hv,hd',hs,he⟩ := hc h t (ht.trans (Nat.mul_le_mul_right t hr))
  exact ⟨C,hv,hd'.trans hd,hs,he⟩

/-- A second block is allowed to spend the whole saving from the first.
    Thus one plus the scale multiplies, while the depths add. -/
lemma trade_mul {d e r q : ℕ} (p : E d r) (u : E e q) :
    E (d+e) (r + q*(r+1)) := by
  rw [eE] at p u ⊢
  obtain ⟨c,hc⟩ := p
  obtain ⟨k,hk⟩ := u
  refine ⟨c+k, fun h t ht => ?_⟩
  let b := min h (r*t)
  let a := h-b
  have hab : a+b=h := Nat.sub_add_cancel (min_le_left _ _)
  have ha : a ≤ q*(b+t) := by
    rcases le_total h (r*t) with h' | h'
    · simp [a,b,min_eq_left h']
    · rw [Nat.add_mul, Nat.mul_assoc, Nat.add_mul, one_mul] at ht
      simp only [a,b,min_eq_right h']
      omega
  obtain ⟨B,hb,db,sb,eb⟩ := hc b t (min_le_right _ _)
  obtain ⟨A,hv,da,sa,ea⟩ := hk a (b+t) ha
  obtain ⟨C,vc,sc,dc,ec⟩ := tree_comp T z s hv ea hb eb
  rw [← hab]
  refine ⟨C,vc,dc.trans (Nat.add_le_add db da),?_,ec⟩
  rw [sc, Nat.add_mul, Nat.add_assoc a b t]
  refine Nat.add_le_add ?_ sa
  rw [pow_add _ a, ← Nat.mul_assoc c, Nat.mul_comm c, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ sb


omit eE z s in
lemma power_slices
    (hp : InTC0 (fun n x => T (Nat.log 2 n) (fun i => (List.ofFn x).getD i false))) :
    ∃ d c k : ℕ, ∀ h : ℕ, ∃ C : Circuit,
      C.Valid (2^h) ∧ C.depth (2^h) ≤ d ∧ C.size ≤ c * 2^(k*h) ∧
      ∀ x : Fin (2^h) → Bool,
        C.eval (List.ofFn x) = T h (fun i => (List.ofFn x).getD i false) := by
  obtain ⟨d,c,k,hc⟩ := hp
  refine ⟨d,c*2^k,k,fun h => ?_⟩
  obtain ⟨C,hv,hd,hs,he⟩ := hc (2^h)
  refine ⟨C,hv,hd,hs.trans ?_,?_⟩
  · have hpos : 0 < (2:ℕ)^h := by positivity
    have hsize : 2^h+1 ≤ 2*2^h := by omega
    rw [Nat.mul_assoc c, Nat.mul_comm k h, pow_mul, ← mul_pow]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left hsize k)
  · simpa only [Nat.log_pow (by decide : 1 < 2)] using he

omit eE in
/-- Use i blocks of height at most t. The bottom inputs are variables, so
    at height zero the circuit needs no gates. -/
lemma equal_blocks {d c k : ℕ}
    (hc : ∀ h : ℕ, ∃ C : Circuit, C.Valid (2^h) ∧ C.depth (2^h) ≤ d ∧
      C.size ≤ c * 2^(k*h) ∧ ∀ x : Fin (2^h) → Bool,
        C.eval (List.ofFn x) = T h (fun i => (List.ofFn x).getD i false))
    (t i h : ℕ) (hi : h ≤ i*t) :
    ∃ C : Circuit, C.Valid (2^h) ∧ C.depth (2^h) ≤ i*d ∧
      C.size ≤ i*c * 2^(h+k*t) ∧ ∀ x : Fin (2^h) → Bool,
        C.eval (List.ofFn x) = T h (fun j => (List.ofFn x).getD j false) := by
  induction i generalizing h with
  | zero =>
    have : h = 0 := by simpa using hi
    subst h
    refine ⟨⟨[],0⟩, by simp [Circuit.Valid], by simp [zero_depth], by simp [Circuit.size], ?_⟩
    intro x
    rw [z]
    exact (read_input x ⟨0,by simp⟩).trans (by simp [List.getD])
  | succ i ih =>
    let b := min h (i*t)
    let a := h-b
    have hab : a+b=h := Nat.sub_add_cancel (min_le_left _ _)
    have ha : a ≤ t := by
      rw [Nat.succ_mul] at hi
      unfold a b
      omega
    obtain ⟨B,hb,db,sb,eb⟩ := ih b (min_le_right _ _)
    obtain ⟨A,hv,da,sa,ea⟩ := hc a
    obtain ⟨C,vc,sc,dc,ec⟩ := tree_comp T z s hv ea hb eb
    rw [← hab, Nat.succ_mul, Nat.succ_mul]
    refine ⟨C,vc,dc.trans (Nat.add_le_add db da),?_,ec⟩
    rw [sc, Nat.add_mul, Nat.add_assoc a b (k*t)]
    refine Nat.add_le_add ?_ (sa.trans ?_)
    · rw [pow_add _ a, ← Nat.mul_assoc (i*c), Nat.mul_comm (i*c), Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ sb
    · have h' := Nat.mul_le_mul_left k ha
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

/-- A fixed number of blocks (one more than the polynomial degree)
    suffices to bring the total size down to a quadratic bound. -/
lemma quadratic
    (hp : InTC0 (fun n x => T (Nat.log 2 n) (fun i => (List.ofFn x).getD i false))) :
    ∃ d, E d 1 := by
  obtain ⟨d,c,k,hc⟩ := power_slices T hp
  rw [eE]
  refine ⟨(k+1)*d, (k+1)*c*2^k, fun h t ht => ?_⟩
  let b := t/(k+1)+1
  have hb : h ≤ (k+1)*b := by
    have hm := Nat.mod_add_div t (k+1)
    have hl := Nat.mod_lt t (show 0 < k+1 by omega)
    unfold b
    rw [Nat.mul_add, Nat.mul_one]
    omega
  obtain ⟨C,hv,hd,hs,he⟩ := equal_blocks T z s hc b (k+1) h hb
  refine ⟨C,hv,hd,hs.trans ?_,he⟩
  have ht' : k*b ≤ t+k := by
    have hq := Nat.mul_div_le t (k+1)
    unfold b
    rw [Nat.mul_succ]
    exact Nat.add_le_add_right (le_trans (Nat.mul_le_mul_right _ (Nat.le_succ k)) hq) _
  rw [Nat.mul_assoc ((k+1)*c), ← pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))


/-- Each added depth-d block doubles one plus the scale. -/
lemma amplification {d : ℕ} (u : E d 1) (i : ℕ) : E ((i+1)*d) (2^(i+1)-1) := by
  induction i with
  | zero => simpa
  | succ i ih =>
    rw [Nat.succ_mul, pow_succ]
    have h : 2^(i+1)-1 + 1*(2^(i+1)-1+1) = 2^(i+1)*2-1 := by
      have : 0 < (2:ℕ)^(i+1) := by positivity
      omega
    rw [← h]
    exact trade_mul T z s E eE ih u


/-- It suffices to confront circuits at one depth on the scale d^4.
    The fixed starting depth can be arbitrarily large. -/
lemma sparse
    (hp : InTC0 (fun n x => T (Nat.log 2 n) (fun i => (List.ofFn x).getD i false))) :
    ∃ d, 2 ≤ d ∧ E d (d^4) := by
  obtain ⟨u,hu⟩ := quadratic T z s E eE hp
  let l := u+1
  have hl : 1 ≤ l := by unfold l; omega
  have hstart : E l 1 := trade_mono T E eE (Nat.le_succ u) le_rfl hu
  have h := amplification T z s E eE hstart (32*l-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 32*l)] at h
  have hbound : 32*l*l ≤ 2^(7*l) := by
    calc
      32*l*l ≤ 2^5 * 2^l * 2^l :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ l.lt_two_pow_self.le) l.lt_two_pow_self.le
      _ ≤ 2^(7*l) := by
        rw [← pow_add, ← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
  have he : (32*l*l)^4 < 2^(32*l) := by
    refine (Nat.pow_le_pow_left hbound 4).trans_lt ?_
    rw [← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  refine ⟨32*l*l, ?_, trade_mono T E eE le_rfl (by omega) h⟩
  exact le_trans (by omega : 2 ≤ 32*l) (by simpa using Nat.mul_le_mul_left (32*l) hl)

end

section

variable (T : ℕ → (ℕ → Bool) → Bool)
  (z : ∀ x, T 0 x = x 0)
  (s : ∀ h x, T (h+1) x = !(T h (fun i => x (2*i)) && T h (fun i => x (2*i+1))))

include z s

lemma even_mono (h : ℕ) : Monotone (T (2*h)) := by
  induction h with
  | zero =>
    intro x y hxy
    simpa only [Nat.mul_zero,z] using (show x 0 ≤ y 0 from hxy 0)
  | succ h ih =>
    intro x y hxy
    have hstep (i j : ℕ) :
        T (2*h) (fun k => x (2*(2*k+i)+j)) ≤ T (2*h) (fun k => y (2*(2*k+i)+j)) :=
      ih (fun k => hxy _)
    have hb : ∀ a b c d : Bool, a ≤ c → b ≤ d → (!(c && d)) ≤ (!(a && b)) := by decide
    rw [Nat.mul_succ, s _ x, s _ y]
    apply hb
    · rw [s (2*h), s (2*h)]
      exact hb _ _ _ _ (hstep 0 0) (hstep 1 0)
    · rw [s (2*h), s (2*h)]
      exact hb _ _ _ _ (hstep 0 1) (hstep 1 1)

lemma input_mono (h : ℕ) :
    Monotone (fun x : Fin (2^(2*h)) → Bool =>
      T (2*h) (fun i => (List.ofFn x).getD i false)) := by
  intro x y hxy
  apply even_mono T z s h
  intro i
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  split
  · exact hxy _
  · exact le_rfl


lemma tree_const (h : ℕ) (b : Bool) : T (2*h) (fun _ => b) = b := by
  induction h with
  | zero => exact z _
  | succ h ih =>
    rw [Nat.mul_succ, s (2*h+1), s (2*h), ih]
    cases b <;> rfl

/-- Lifting a four-bit pattern by constant subtrees preserves its value. -/
lemma period_four (h : ℕ) (p : ℕ → Bool) :
    T (2*(h+1)) (fun i => p (i%4)) = T 2 (fun i => p (i%4)) := by
  rw [show 2*(h+1)=2+2*h by omega, tree_cut T z s]
  apply congrArg (T 2)
  funext j
  have hf : (fun i : ℕ => p ((2^2*i+j)%4)) = (fun _ : ℕ => p (j%4)) := by
    funext i
    congr 1
    omega
  rw [hf, tree_const T z s]

lemma tree_pattern (h : ℕ) (p : ℕ → Bool) :
    let x : Fin (2^(2*(h+1))) → Bool := fun i => p (i.val%4)
    T (2*(h+1)) (fun i => (List.ofFn x).getD i false) = T 2 (fun i => p (i%4)) := by
  intro x
  refine Eq.trans ?_ (period_four T z s h p)
  apply tree_ext T z s
  intro i hi
  simp [List.getD, x, hi]

/-- Two complementary accepting inputs and two complementary rejecting
    inputs have the same coordinate sums, precluding a single halfspace. -/
lemma tree_trade (h : ℕ) (hh : 1 ≤ h) :
    let a := 2*h
    let g := fun x : Fin (2^a) → Bool => T a (fun i => (List.ofFn x).getD i false)
    ∃ x y, g x = true ∧ g (fun i => !x i) = true ∧
      g y = false ∧ g (fun i => !y i) = false := by
  cases h with
  | zero => omega
  | succ h =>
    let p := fun i : ℕ => decide (i%2 = 0)
    let q := fun i : ℕ => decide (i < 2)
    refine ⟨fun i => p (i.val%4), fun i => q (i.val%4), ?_, ?_, ?_, ?_⟩
    · refine (tree_pattern T z s h p).trans ?_
      simp [s, z, p]
    · refine (tree_pattern T z s h (fun i => !p i)).trans ?_
      simp [s, z, p]
    · refine (tree_pattern T z s h q).trans ?_
      simp [s, z, q]
    · refine (tree_pattern T z s h (fun i => !q i)).trans ?_
      simp [s, z, q]

lemma tree_labels (a : ℕ) (u : Fin (2^(a+a)) → Bool) :
    let x := fun i => (List.ofFn u).getD i false
    let v : Fin (2^a) → Bool := fun j => T a (fun i => x (2^a*i+j.val))
    T (a+a) x = T a (fun i => (List.ofFn v).getD i false) := by
  intro x v
  rw [tree_cut T z s]
  apply tree_ext T z s
  intro i hi
  simp [List.getD, hi, v]

end

/-- Composition forces the outer tree to have a small formula, contradicting
    the formula bound at a height chosen after the constants are fixed. -/
theorem main : H1 → H2 → type_of% @OMA.S_tc0_vs_nc1.main := by
  intro proj hard
  let T : ℕ → (ℕ → Bool) → Bool :=
    Nat.rec (motive := fun _ => (ℕ → Bool) → Bool) (fun x => x 0)
      (fun _ f x => !(f (fun i => x (2*i)) && f (fun i => x (2*i+1))))
  have z : ∀ x, T 0 x = x 0 := by intro x; rfl
  have s : ∀ h x, T (h+1) x = !(T h (fun i => x (2*i)) && T h (fun i => x (2*i+1))) :=
    by intro h x; rfl
  refine ⟨_,tree_family T z s,fun hp => ?_⟩
  let E := fun d r : ℕ =>
    ∃ c : ℕ, ∀ h t : ℕ, h ≤ r*t →
      ∃ C : Circuit, C.Valid (2^h) ∧ C.depth (2^h) ≤ d ∧ C.size ≤ c * 2^(h+t) ∧
        ∀ x : Fin (2^h) → Bool,
          C.eval (List.ofFn x) = T h (fun i => (List.ofFn x).getD i false)
  obtain ⟨d,hd,hs⟩ := sparse T z s E rfl hp
  obtain ⟨c,hc⟩ := hs
  obtain ⟨k,h₀,hk⟩ := proj d hd c
  obtain ⟨h,hh,he⟩ := hard d hd k (max h₀ 1)
  let a := 2*h
  have hd' : 0 < d^4 := by positivity
  have hsize : a+a ≤ d^4*((a+a)/d^4+1) := by
    have hu := Nat.mod_add_div (a+a) (d^4)
    have hv := Nat.mod_lt (a+a) hd'
    rw [Nat.mul_succ]
    omega
  obtain ⟨C,vc,dc,sc,ec⟩ := hc (a+a) ((a+a)/d^4+1) hsize
  rw [← Nat.add_assoc (a+a)] at sc
  let g := fun x : Fin (2^a) → Bool => T a (fun i => (List.ofFn x).getD i false)
  apply he
  exact hk h (le_trans (le_max_left _ _) hh) g (input_mono T z s h)
    (tree_trade T z s h (le_trans (le_max_right _ _) hh))
    C vc dc sc (fun u => (ec u).trans (tree_labels T z s a u))

end OMA.R_tc0_vs_nc1_R1
