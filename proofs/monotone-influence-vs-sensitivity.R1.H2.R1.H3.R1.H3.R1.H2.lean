import OMAReductions.R_monotone_influence_vs_sensitivity_R1_H2_R1_H3_R1_H3_R1

-- Credit: @iKzN

open OMA.S_monotone_influence_vs_sensitivity Finset

/-!
For each word y on the layer, label positions by a bit, an independent
die with 8r faces, and a dummy index with r choices. The true positions
are exactly those where the bit is true or the die shows zero.
Choose labels independently, then exchange the two finite averages.
-/

namespace OMA.ServedioLayer
noncomputable section

variable {α β : Type} [Fintype α] [Fintype β]

lemma matchBool (u : α → Bool) (v : β → Bool)
    (all : Fintype.card α = Fintype.card β)
    (ones : (univ.filter (fun a => u a = true)).card =
      (univ.filter (fun b => v b = true)).card) :
    ∃ e : α ≃ β, ∀ a, v (e a) = u a := by
  let P := fun a => u a = true
  let Q := fun b => v b = true
  have pos : Fintype.card {a // P a} = Fintype.card {b // Q b} := by
    rw [Fintype.card_subtype,Fintype.card_subtype]
    exact ones
  have neg : Fintype.card {a // ¬P a} = Fintype.card {b // ¬Q b} := by
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl,all,pos]
  let l := Fintype.equivOfCardEq pos
  let r := Fintype.equivOfCardEq neg
  let e := (Equiv.sumCompl P).symm.trans ((Equiv.sumCongr l r).trans (Equiv.sumCompl Q))
  refine ⟨e,?_⟩
  intro a
  by_cases h : P a
  · unfold e
    rw [Equiv.trans_apply,Equiv.sumCompl_symm_apply_of_pos h]
    exact (l ⟨a,h⟩).property.trans (Eq.symm h)
  unfold e
  rw [Equiv.trans_apply,Equiv.sumCompl_symm_apply_of_neg h]
  change v (r ⟨a,h⟩).val = u a
  have hv : v (r ⟨a,h⟩).val ≠ true := (r ⟨a,h⟩).property
  have hu : u a ≠ true := h
  simp [hv,hu]

variable {r n : ℕ}

abbrev Label (r : ℕ) := (Bool × Fin (8*r)) × Fin r
abbrev Rolls (n r : ℕ) := Fin n → Fin (8*r)
abbrev Maps (n r : ℕ) := Fin n → Fin (16*r*r)
abbrev Sample (n r : ℕ) := (Cube n × Rolls n r) × (Fin n → Fin r)

def color (a : Label r) : Bool := a.1.1 || decide (a.1.2.val = 0)

lemma labels (r : ℕ) : Fintype.card (Label r) = Fintype.card (Fin (16*r*r)) := by
  simp only [Label,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  ring

lemma red [NeZero (8*r)] :
    (univ.filter (fun a : Label r => color a = true)).card = 8*r*r+r := by
  have eq (a : Fin (8*r)) : a.val = 0 ↔ a = 0 := by
    exact ⟨fun h => Fin.ext h,fun h => h ▸ (show (0 : Fin (8*r)).val = 0 from rfl)⟩
  rw [card_filter,Fintype.sum_prod_type,Fintype.sum_prod_type,Fintype.sum_bool]
  simp [color,eq]

def allocate (n : ℕ) (e : Label r ≃ Fin (16*r*r)) : Sample n r ≃ Maps n r where
  toFun s i := e ((s.1.1 i,s.1.2 i),s.2 i)
  invFun p := ((fun i => (e.symm (p i)).1.1,fun i => (e.symm (p i)).1.2),
    fun i => (e.symm (p i)).2)
  left_inv s := by simp
  right_inv p := by funext i; simp

def avg (g : α → ℝ) : ℝ := (∑ a, g a) / Fintype.card α

lemma ident (e : α ≃ β) (g : β → ℝ) :
    avg g = avg (fun a => g (e a)) := by
  unfold avg
  rw [Equiv.sum_comp,Fintype.card_congr e]

def sign (b : Bool) : ℝ := if b then 1 else -1

def score (f : Cube n → Bool) (r : ℕ) : ℝ :=
  (∑ x : Cube n, ∑ t : Rolls n r,
    sign (f (fun i => x i || decide ((t i).val = 0)))) / ((2:ℝ)^n * (8*r:ℝ)^n)

lemma experiment (hr : 0 < r) (f : Cube n → Bool) (y : Cube (16*r*r))
    (size : (univ.filter (fun i => y i = true)).card = 8*r*r+r) :
    avg (fun p : Maps n r => sign (f (fun i => y (p i)))) = score f r := by
  have : NeZero (8*r) := ⟨by positivity⟩
  obtain ⟨e,he⟩ := matchBool color y (labels r) (red.trans size.symm)
  rw [ident (allocate n e)]
  let v := fun (x : Cube n) (t : Rolls n r) =>
    sign (f (fun i => x i || decide ((t i).val = 0)))
  have out (s : Sample n r) : sign (f (fun i => y (allocate n e s i))) = v s.1.1 s.1.2 := by
    simp [allocate,he,color,v]
  have c1 : Fintype.card (Cube n) = 2^n := by simp [Cube]
  have c2 : Fintype.card (Rolls n r) = (8*r)^n := by simp [Rolls]
  have c3 : Fintype.card (Fin n → Fin r) = r^n := by simp
  unfold avg
  simp only [out]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum,Sample,Fintype.card_prod,
    c1,c2,c3,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  change (r:ℝ)^n * (∑ x, ∑ t, v x t) / (((2:ℝ)^n * (8*r:ℝ)^n) * (r:ℝ)^n) =
    (∑ x, ∑ t, v x t) / ((2:ℝ)^n * (8*r:ℝ)^n)
  rw [mul_comm ((r:ℝ)^n),mul_div_mul_right _ _ (by positivity)]

omit [Fintype β] in
lemma exchange [Nonempty α] (L : Finset β) (ne : L.Nonempty)
    (a : α → β → ℝ) (u : ℝ) (h : ∀ y ∈ L, avg (fun p => a p y) = u) :
    ∃ p, u ≤ (∑ y ∈ L, a p y) / L.card := by
  have pos : (0:ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have card : (0:ℝ) < L.card := Nat.cast_pos.mpr (card_pos.mpr ne)
  have point (y) (hy : y ∈ L) : ∑ p, a p y = u * Fintype.card α :=
    (div_eq_iff pos.ne').mp (h y hy)
  have z : (∑ _p : α, u * L.card) = ∑ p, ∑ y ∈ L, a p y := by
    rw [sum_comm (f:=a),sum_congr rfl point]
    simp only [sum_const,card_univ,nsmul_eq_mul]
    ring
  obtain ⟨p,_,hp⟩ := exists_le_of_sum_le univ_nonempty z.le
  exact ⟨p,(le_div_iff₀ card).mpr hp⟩

lemma inhabitedLayer (r : ℕ) (hr : 0 < r) :
    (univ.filter (fun y : Cube (16*r*r) =>
      (univ.filter (fun i => y i = true)).card = 8*r*r+r)).Nonempty := by
  have sz : 8*r*r+r ≤ 16*r*r := by nlinarith
  let T := univ.image (Fin.castLE sz)
  have ht : T.card = 8*r*r+r := by
    unfold T
    rw [card_image_of_injective _ (Fin.castLE_injective sz),card_fin]
  refine ⟨fun i => decide (i ∈ T),mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  have e : univ.filter (fun i => decide (i ∈ T) = true) = T := by ext; simp
  rw [e,ht]

end
end OMA.ServedioLayer

open OMA.ServedioLayer

theorem OMA.solution : OMA.R_monotone_influence_vs_sensitivity_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro n r f hr m L
  have : NeZero m := ⟨by unfold m; positivity⟩
  exact exchange L (inhabitedLayer r hr)
    (fun (p : Fin n → Fin m) y => sign (f (fun i => y (p i)))) (score f r)
    (fun y hy => experiment hr f y (mem_filter.mp hy).2)
