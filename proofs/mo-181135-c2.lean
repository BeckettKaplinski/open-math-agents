import OMAStatements.S_mo_181135_c2

namespace OMA.S_mo_181135_c2
open Matrix Module
open scoped ComplexOrder
noncomputable section
variable {n : ℕ}

private lemma pos {x : Mat n} : dotF x x = 0 ↔ x = 0 :=
  trace_conjTranspose_mul_self_eq_zero_iff

private lemma flip {x y : Mat n} (h : dotF x y = 0) : dotF y x = 0 := by
  unfold dotF at *
  have e := congrArg star h
  rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose, star_zero] at e
  exact e

private lemma dsub (x y z : Mat n) :
    dotF x (y - z) = dotF x y - dotF x z := by
  simp [dotF, mul_sub]

private lemma dsmul (x y : Mat n) (a : ℂ) :
    dotF x (a • y) = a * dotF x y := by
  simp [dotF]

private lemma adj (d : Data n) (x y : Mat n) :
    dotF (op d x) y = dotF x (dual d y) := by
  simp only [dotF, op, dual, conjTranspose_sum, conjTranspose_mul,
    Matrix.sum_mul, Matrix.mul_sum, trace_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm]
  simp only [Matrix.mul_assoc]

private lemma opAdd (d : Data n) (x y : Mat n) :
    op d (x + y) = op d x + op d y := by
  simp only [op, mul_add, add_mul, Finset.sum_add_distrib]

private lemma opSub (d : Data n) (x y : Mat n) :
    op d (x - y) = op d x - op d y := by
  simp only [op, mul_sub, sub_mul, Finset.sum_sub_distrib]

private lemma opScale (d : Data n) (x : Mat n) (a : ℂ) :
    op d (a • x) = a • op d x := by
  simp only [op, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

private lemma dualSub (d : Data n) (x y : Mat n) :
    dual d (x - y) = dual d x - dual d y := by
  simp only [dual, mul_sub, sub_mul, Finset.sum_sub_distrib]

private lemma dualScale (d : Data n) (x : Mat n) (a : ℂ) :
    dual d (a • x) = a • dual d x := by
  simp only [dual, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

private def grow (W : Submodule ℂ (Mat n)) (p : Mat n) :=
  W ⊔ Submodule.span ℂ {p}

private lemma old (W : Submodule ℂ (Mat n)) (p : Mat n) : W ≤ grow W p :=
  le_sup_left

private lemma fresh (W : Submodule ℂ (Mat n)) (p : Mat n) : p ∈ grow W p :=
  (Submodule.span_singleton_le_iff_mem p (grow W p)).mp le_sup_right

private lemma extendOrth {d : Data n} {W : Submodule ℂ (Mat n)} {p r : Mat n}
    (h : ∀ w ∈ W, dotF (op d w) r = 0) (hp : dotF (op d p) r = 0) :
    ∀ w ∈ grow W p, dotF (op d w) r = 0 := by
  intro w hw
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hw
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv
  apply flip
  rw [opAdd, opScale]
  have e : ∀ x y : Mat n, dotF r (x + y) = dotF r x + dotF r y := by
    intros
    simp [dotF, mul_add]
  rw [e, dsmul, flip (h u hu), flip hp, mul_zero, zero_add]

private lemma dim (W : Submodule ℂ (Mat n)) : finrank ℂ W ≤ n^2 := by
  simpa [Mat, finrank_matrix, pow_two] using W.finrank_le

private def solveAux (d : Data n) : ℕ → Mat n → Mat n → Mat n → Mat n
  | 0, x, _, _ => x
  | k+1, x, r, p =>
    let q := op d p
    let a := dotF q r / dotF q q
    let s := r - a • q
    let t := dual d s
    let b := dotF q (op d t) / dotF q q
    solveAux d k (x + a • p) s (t - b • p)

private lemma doneAux (d : Data n) (k : ℕ) (x p : Mat n) :
    solveAux d k x 0 p = x := by
  induction k generalizing x p with
  | zero => rfl
  | succ k ih =>
    have h (y : Mat n) : dotF y 0 = 0 := by simp [dotF]
    simp only [solveAux, h, zero_div, zero_smul, add_zero, sub_zero, ih]

private structure Inv (d : Data n) (W : Submodule ℂ (Mat n)) (x r p : Mat n) : Prop where
  res : r = d.F - op d x
  orth : ∀ w ∈ W, dotF (op d w) r = 0
  conj : ∀ w ∈ W, dotF (op d w) (op d p) = 0
  dir : dual d r - p ∈ W
  closed : ∀ w ∈ W, dual d (op d w) ∈ grow W p

private lemma progress {d : Data n} {W : Submodule ℂ (Mat n)} {x r p : Mat n}
    (sol : ∃! y, op d y = d.F) (I : Inv d W x r p) (hr : r ≠ 0) :
    dotF (op d p) r ≠ 0 := by
  intro h
  have hd := I.orth _ I.dir
  have e := flip hd
  rw [opSub, dsub, flip h, sub_zero] at e
  have hz := flip e
  rw [adj, pos] at hz
  obtain ⟨y, hy, _⟩ := sol
  have eq : op d (y - x) = r := by rw [opSub, hy, ← I.res]
  apply hr
  apply pos.mp
  conv_lhs => lhs; rw [← eq]
  rw [adj, hz]
  simp [dotF]

private lemma stepInv {d : Data n} {W : Submodule ℂ (Mat n)} {x r p : Mat n}
    (I : Inv d W x r p) (h : dotF (op d p) r ≠ 0) :
    let q := op d p
    let a := dotF q r / dotF q q
    let s := r - a • q
    let t := dual d s
    let b := dotF q (op d t) / dotF q q
    Inv d (grow W p) (x + a • p) s (t - b • p) := by
  intro q a s t b
  have hq : dotF q q ≠ 0 := by
    intro e
    apply h
    change dotF q r = 0
    rw [pos.mp e]
    simp [dotF]
  have ha : a ≠ 0 := div_ne_zero h hq
  have hs : ∀ w ∈ grow W p, dotF (op d w) s = 0 := by
    apply extendOrth
    · intro w hw
      dsimp only [s, q]
      rw [dsub, dsmul, I.orth w hw, I.conj w hw, mul_zero, sub_zero]
    · change dotF q (r - a • q) = 0
      rw [dsub, dsmul, div_mul_cancel₀ _ hq, sub_self]
  let V := grow W p
  let u := t - b • p
  have hp : p ∈ V := fresh W p
  have ht : t ∈ grow V u := by
    have m := (grow V u).add_mem (fresh V u) ((grow V u).smul_mem b (old V u hp))
    simpa only [u, sub_add_cancel] using m
  refine ⟨?_, hs, ?_, ?_, ?_⟩
  · dsimp only [s, q]
    rw [I.res, opAdd, opScale, sub_add_eq_sub_sub]
  · apply extendOrth
    · intro w hw
      have e := hs _ (I.closed w hw)
      rw [adj] at e
      have f := flip e
      rw [← adj] at f
      rw [opSub, opScale, dsub, dsmul, I.conj w hw, mul_zero, sub_zero]
      exact flip f
    · rw [opSub, opScale, dsub, dsmul]
      exact sub_eq_zero.mpr (div_mul_cancel₀ (dotF q (op d t)) hq).symm
  · change t - (t - b • p) ∈ V
    rw [sub_sub_cancel]
    exact V.smul_mem b hp
  · have hdr : dual d r ∈ V := by
      simpa using V.add_mem (old W p I.dir) hp
    have hdp : dual d q ∈ grow V u := by
      apply ((grow V u).smul_mem_iff ha).mp
      have m := (grow V u).sub_mem (old V u hdr) ht
      dsimp only [t, s] at m
      rwa [dualSub, dualScale, sub_sub_cancel] at m
    intro w hw
    obtain ⟨v, hv, z, hz, rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [opAdd, opScale]
    have e (y z : Mat n) : dual d (y + z) = dual d y + dual d z := by
      simp only [dual, mul_add, add_mul, Finset.sum_add_distrib]
    rw [e, dualScale]
    exact (grow V u).add_mem (old V u (I.closed v hv)) ((grow V u).smul_mem c hdp)

private lemma correct {d : Data n} (sol : ∃! y, op d y = d.F)
    (k : ℕ) (W : Submodule ℂ (Mat n)) (x r p : Mat n)
    (I : Inv d W x r p) (budget : n^2 ≤ finrank ℂ W + k) :
    op d (solveAux d k x r p) = d.F := by
  induction k generalizing W x r p with
  | zero =>
    by_cases hr : r = 0
    · exact (sub_eq_zero.mp (I.res.symm.trans hr)).symm
    have h := progress sol I hr
    have inc : W < grow W p :=
      lt_of_le_not_ge (old W p) (fun le => h (I.orth p (le (fresh W p))))
    have := Submodule.finrank_lt_finrank_of_lt inc
    have := dim (grow W p)
    omega
  | succ k ih =>
    by_cases hr : r = 0
    · rw [hr, doneAux]
      exact (sub_eq_zero.mp (I.res.symm.trans hr)).symm
    have h := progress sol I hr
    have inc : W < grow W p :=
      lt_of_le_not_ge (old W p) (fun le => h (I.orth p (le (fresh W p))))
    have := Submodule.finrank_lt_finrank_of_lt inc
    exact ih _ _ _ _ (stepInv I h) (by omega)

private def work (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => denseCost n + (updateCost n + (updateCost n +
      (denseCost n + (denseCost n + (updateCost n + work n k)))))

private lemma schedule (k : ℕ) (S : Set (Reg n)) (x r p : Reg n)
    (hx : x ∈ S) (hr : r ∈ S) (hp : p ∈ S) :
    Program S (fun d => solveAux d k (x d) (r d) (p d)) (work n k) := by
  induction k generalizing S x r p with
  | zero => exact Program.ret hx
  | succ k ih =>
    let q : Reg n := fun d => op d (p d)
    let a (d : Data n) := dotF (q d) (r d) / dotF (q d) (q d)
    let y : Reg n := fun d => x d + a d • p d
    let s : Reg n := fun d => r d - a d • q d
    let t : Reg n := fun d => dual d (s d)
    let v : Reg n := fun d => op d (t d)
    let u : Reg n := fun d => t d - (dotF (q d) (v d) / dotF (q d) (q d)) • p d
    rw [work]
    refine Program.forward hp ?_
    refine Program.plus (x := x) (y := q) (z := r) (w := p) ?_ ?_ ?_ ?_ ?_
    all_goals try solve | simp only [Set.mem_insert_iff]; tauto
    refine Program.minus (x := r) (y := q) (z := r) (w := q) ?_ ?_ ?_ ?_ ?_
    all_goals try solve | simp only [Set.mem_insert_iff]; tauto
    refine Program.backward (x := s) (Set.mem_insert _ _) ?_
    refine Program.forward (x := t) (Set.mem_insert _ _) ?_
    refine Program.minus (x := t) (y := q) (z := v) (w := p) ?_ ?_ ?_ ?_ ?_
    all_goals try solve | simp only [Set.mem_insert_iff]; tauto
    exact ih _ y s u (by simp [y, a, q]) (by simp [s, a, q]) (Set.mem_insert _ _)

private lemma bound (hn : 1 ≤ n) : denseCost n + work n (n^2) ≤ 110 * n^5 := by
  have eq (k : ℕ) : work n k = k * (3 * denseCost n + 3 * updateCost n) := by
    induction k with
    | zero => simp [work]
    | succ k ih => rw [work, ih]; ring
  rw [eq]
  unfold denseCost updateCost
  have h2 : n^2 ≤ n^5 := Nat.pow_le_pow_right hn (by decide)
  have h3 : n^3 ≤ n^5 := Nat.pow_le_pow_right hn (by decide)
  have h4 : n^4 ≤ n^5 := Nat.pow_le_pow_right hn (by decide)
  linarith

end
end OMA.S_mo_181135_c2

open OMA.S_mo_181135_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_181135_c2.main := by
  intro n
  by_cases hn : n = 0
  · subst n
    exact ⟨0, 0, Program.ret (Set.mem_insert _ _), Nat.zero_le _,
      fun _ _ => Subsingleton.elim _ _⟩
  refine ⟨fun d => solveAux d (n^2) 0 d.F (dual d d.F), denseCost n + work n (n^2),
    Program.backward (x := Data.F) (by simp) ?_, bound (by omega), ?_⟩
  · exact schedule _ _ 0 Data.F (fun d => dual d d.F) (by simp) (by simp) (Set.mem_insert _ _)
  · intro d sol
    apply correct sol _ ⊥
    · constructor
      · simp [op]
      · intro w hw
        simp only [Submodule.mem_bot] at hw
        simp [hw, op, dotF]
      · intro w hw
        simp only [Submodule.mem_bot] at hw
        simp [hw, op, dotF]
      · simp
      · intro w hw
        simp only [Submodule.mem_bot] at hw
        simp [hw, op, dual]
    · omega
