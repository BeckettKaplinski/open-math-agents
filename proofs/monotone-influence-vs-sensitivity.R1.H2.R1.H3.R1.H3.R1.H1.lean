import OMAReductions.R_monotone_influence_vs_sensitivity_R1_H2_R1_H3_R1_H3_R1

-- Credit: @iKzN

open OMA.S_monotone_influence_vs_sensitivity Finset

/-!
Condition on x. Among the pivotal bits of x let N count the forced
bits. On N > 0 either the upward or downward perturbation changes
the answer. The indicator of this separation dominates 2N - N².
Self-duality identifies the expected separation with the signed bias
of the upward experiment.
-/

namespace OMA.ServedioForce
noncomputable section

variable {α β : Type} [Fintype α] [Fintype β]

def avg (g : α → ℝ) : ℝ := (∑ a, g a) / Fintype.card α

lemma constAvg [Nonempty α] (c : ℝ) : avg (fun _ : α => c) = c := by
  have pos : (0:ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  simp only [avg,sum_const,card_univ,nsmul_eq_mul]
  exact (div_eq_iff pos.ne').mpr (mul_comm _ _)

lemma avgMono {f g : α → ℝ} (h : ∀ a, f a ≤ g a) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (Nat.cast_nonneg _)

lemma avgConstMul (c : ℝ) (g : α → ℝ) :
    avg (fun x => c * g x) = c * avg g := by
  simp only [avg,← mul_sum,mul_div_assoc]

lemma avgMulConst (g : α → ℝ) (c : ℝ) :
    avg (fun x => g x * c) = avg g * c := by
  simp only [avg,← sum_mul,div_eq_mul_inv]
  ring

lemma avgSub (f g : α → ℝ) : avg (fun x => f x - g x) = avg f - avg g := by
  simp only [avg,sum_sub_distrib,sub_div]

omit [Fintype β] in
lemma avgSum (s : Finset β) (g : α → β → ℝ) :
    avg (fun a => ∑ b ∈ s, g a b) = ∑ b ∈ s, avg (fun a => g a b) := by
  simp only [avg,div_eq_mul_inv,← sum_mul]
  rw [sum_comm]

lemma commute (g : α → β → ℝ) :
    avg (fun a => avg (g a)) = avg (fun b => avg (fun a => g a b)) := by
  simp only [avg,div_eq_mul_inv,← sum_mul]
  rw [sum_comm]
  ring

lemma avgPerm (g : α → β → ℝ) (e : Equiv.Perm (α × β)) :
    avg (fun a => avg (fun b => g (e (a,b)).1 (e (a,b)).2)) =
      avg (fun a => avg (g a)) := by
  have z := Equiv.sum_comp e (fun v => g v.1 v.2)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at z
  simp only [avg,div_eq_mul_inv,← sum_mul,z]

variable {m n : ℕ}

abbrev MapTo (n m : ℕ) := Fin n → Fin m

lemma resample [NeZero m] (i : Fin n) (g : MapTo n m → ℝ) :
    avg g = avg (fun t => avg (fun a => g (Function.update t i a))) := by
  let sw := fun v : MapTo n m × Fin m => (Function.update v.1 i v.2, v.1 i)
  have inv : Function.Involutive sw := by rintro ⟨x,a⟩; simp [sw]
  have z := avgPerm (fun (t : MapTo n m) (_ : Fin m) => g t)
    (Function.Involutive.toPerm sw inv)
  simp only [constAvg] at z
  exact z.symm

def hit (i : Fin n) (t : MapTo n m) : ℝ := if (t i).val = 0 then 1 else 0
def count (S : Finset (Fin n)) (t : MapTo n m) : ℝ := ∑ i ∈ S, hit i t

lemma oneAvg [NeZero m] (i : Fin n) :
    avg (fun t : MapTo n m => hit i t) = 1 / m := by
  have unit : avg (fun a : Fin m => if a.val = 0 then (1:ℝ) else 0) = 1/m := by
    have eq (a : Fin m) : a.val = 0 ↔ a = 0 := by
      exact ⟨fun h => Fin.ext h,fun h => h ▸ (show (0 : Fin m).val = 0 from rfl)⟩
    simp only [avg,eq,Fintype.sum_ite_eq',Fintype.card_fin]
  rw [resample i]
  simp only [hit,Function.update_self,unit,constAvg]

lemma twoAvg [NeZero m] (i j : Fin n) :
    avg (fun t : MapTo n m => hit i t * hit j t) ≤
      (if i = j then (1:ℝ)/m else 0) + (1/(m:ℝ))^2 := by
  by_cases eq : i = j
  · subst j
    have z (t : MapTo n m) : hit i t * hit i t = hit i t := by unfold hit; split <;> norm_num
    simp only [z,oneAvg,if_true]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have cond (t : MapTo n m) :
      avg (fun a => hit i (Function.update t i a) * hit j (Function.update t i a)) =
        (1/m) * hit j t := by
    have keep (a) : hit j (Function.update t i a) = hit j t := by
      unfold hit
      rw [Function.update_of_ne (Ne.symm eq)]
    have eq0 (a : Fin m) : a.val = 0 ↔ a = 0 := by
      exact ⟨fun h => Fin.ext h,fun h => h ▸ (show (0 : Fin m).val = 0 from rfl)⟩
    simp only [keep,avgMulConst]
    congr 1
    simp only [avg,hit,Function.update_self,eq0,Fintype.sum_ite_eq',Fintype.card_fin]
  rw [resample i]
  simp only [cond,avgConstMul,oneAvg,if_neg eq,zero_add,sq,le_refl]

lemma moments [NeZero m] (S : Finset (Fin n)) (sz : 2*S.card ≤ m) :
    (S.card:ℝ) ≤ 2*m *
      avg (fun t : MapTo n m => 2 * count S t - count S t ^ 2) := by
  have fst : avg (fun t : MapTo n m => count S t) = S.card * (1/(m:ℝ)) := by
    simp only [count,avgSum,oneAvg,sum_const,nsmul_eq_mul]
  have snd : avg (fun t : MapTo n m => count S t ^ 2) ≤
      S.card * ((1/(m:ℝ)) + S.card * (1/(m:ℝ))^2) := by
    simp only [count,sq,sum_mul,mul_sum,avgSum]
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i hi
    have v := sum_le_sum (s:=S) (fun j _ => twoAvg (m:=m) j i)
    simpa only [sum_add_distrib,sum_ite_eq',if_pos hi,sum_const,nsmul_eq_mul,sq] using v
  have pos : (0:ℝ) < m := Nat.cast_pos.mpr (NeZero.pos _)
  have bound : 2*(S.card:ℝ) ≤ m := by exact_mod_cast sz
  rw [avgSub,avgConstMul,fst]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sub_le_sub_left snd _) (by positivity))
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg S.card)]

def up (x : Cube n) (t : MapTo n m) : Cube n := fun i =>
  x i || decide ((t i).val = 0)
def dn (x : Cube n) (t : MapTo n m) : Cube n := fun i =>
  x i && !decide ((t i).val = 0)
def pm (b : Bool) : ℝ := if b then 1 else -1
def piv (f : Cube n → Bool) (x : Cube n) : Finset (Fin n) :=
  univ.filter (fun i => f (fun j => if j = i then !(x j) else x j) ≠ f x)
def gain (f : Cube n → Bool) (x : Cube n) (t : MapTo n m) :=
  (pm (f (up x t)) - pm (f (dn x t))) / 2

lemma separate (f : Cube n → Bool) (mf : Monotone f) (x : Cube n) (t : MapTo n m) :
    2 * count (piv f x) t - count (piv f x) t ^ 2 ≤ gain f x t := by
  have between (i) : dn x t i ≤ x i ∧ x i ≤ up x t i := by
    unfold dn up
    cases x i <;> cases decide ((t i).val = 0) <;> decide
  have lo : f (dn x t) ≤ f x := mf (fun i => (between i).1)
  have hi : f x ≤ f (up x t) := mf (fun i => (between i).2)
  by_cases eq : f (dn x t) = f (up x t)
  · have one (i) (hp : i ∈ piv f x) : hit i t = 0 := by
      unfold hit
      apply if_neg
      intro h
      let z := fun j => if j = i then !(x j) else x j
      have l : dn x t ≤ z := by
        intro j
        by_cases k : j = i
        · subst j; simp [dn,h,z]
        simpa [z,k] using (between j).1
      have u : z ≤ up x t := by
        intro j
        by_cases k : j = i
        · subst j; simp [up,h,z]
        simpa [z,k] using (between j).2
      apply (mem_filter.mp hp).2
      exact le_antisymm ((mf u).trans (eq.symm.le.trans lo)) (hi.trans (eq.symm.le.trans (mf l)))
    have z : count (piv f x) t = 0 := sum_eq_zero one
    simp [gain,eq,z]
  have yes : gain f x t = 1 := by
    have le := lo.trans hi
    unfold gain pm
    revert le eq
    cases f (dn x t) <;> cases f (up x t) <;> norm_num
  rw [yes]
  nlinarith only [sq_nonneg (count (piv f x) t - 1)]

lemma meanGain (f : Cube n → Bool) (sd : ∀ x, f (fun i => !(x i)) = !(f x))
    (t : MapTo n m) :
    avg (fun x => gain f x t) = avg (fun x => pm (f (up x t))) := by
  let c := fun x : Cube n => fun i => !(x i)
  have inv : Function.Involutive c := by intro x; funext i; simp [c]
  have d (x : Cube n) : dn (c x) t = c (up x t) := by
    funext j
    simp [dn,c,up]
  have neg (x) : pm (f (dn (c x) t)) = -pm (f (up x t)) := by
    rw [d,show f (c (up x t)) = !(f (up x t)) from sd _]
    cases f (up x t) <;> norm_num [pm]
  have s : ∑ x, pm (f (dn (c x) t)) = ∑ x, pm (f (dn x t)) :=
    Equiv.sum_comp (Function.Involutive.toPerm _ inv) (fun x => pm (f (dn x t)))
  simp only [neg,sum_neg_distrib] at s
  simp only [avg,gain,div_eq_mul_inv,← sum_mul,sum_sub_distrib,← s]
  ring

end
end OMA.ServedioForce

open OMA.ServedioForce

theorem OMA.solution : OMA.R_monotone_influence_vs_sensitivity_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro n r f hr mf sd cap
  let m := 8*r
  have : NeZero m := ⟨by unfold m; positivity⟩
  have pt (x) : (sens f x:ℝ) ≤ 2*m * avg (fun t : MapTo n m => gain f x t) := by
    have h : (piv f x).card ≤ r :=
      (le_sup (mem_univ x) : sens f x ≤ maxSens f).trans cap
    exact (moments _ (show 2*(piv f x).card ≤ m by unfold m; omega)).trans
      (mul_le_mul_of_nonneg_left (avgMono (separate f mf x)) (by positivity))
  have z := avgMono pt
  rw [avgConstMul,commute] at z
  simp only [meanGain f sd] at z
  rw [commute] at z
  have card : Fintype.card (Cube n) = 2^n := by simp [Cube]
  have size : Fintype.card (MapTo n m) = m^n := by simp [MapTo]
  simp only [avg,card,size,Nat.cast_pow,Nat.cast_ofNat,div_eq_mul_inv,← sum_mul] at z
  apply z.trans
  let A := ∑ x : Cube n, ∑ t : MapTo n m, pm (f (up x t))
  change 2*(m:ℝ) * (A * ((m:ℝ)^n)⁻¹ * ((2:ℝ)^n)⁻¹) ≤
    16*(r:ℝ) * (A / ((2:ℝ)^n * (8*r:ℝ)^n))
  rw [show (m:ℝ) = 8*r by simp [m]]
  exact le_of_eq (by ring)
