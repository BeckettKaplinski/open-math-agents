import OMAStatements.S_mo_209080_c2
open OMA.S_mo_209080_c2

namespace Fit209080
noncomputable section
variable {n d : ℕ}

def push (a : ℝ) (x : PathR n) : PathR (n+1) :=
  Fin.cons (α := fun _ => ℝ) a x

@[simp] lemma head_push (a : ℝ) (x : PathR n) : push a x 0 = a := by
  exact Fin.cons_zero _ _

@[simp] lemma rest_push (a : ℝ) (x : PathR n) : rest (push a x) = x := by
  funext i
  exact Fin.cons_succ (α := fun _ => ℝ) a x i

lemma elim₁ (z w y a : ℝ) (hw : 0 ≤ w) :
    (a-z)^2 + w*(a-y)^2 = w/(1+w)*(z-y)^2 +
      (1+w)*(a-(z+w*y)/(1+w))^2 := by
  have h : 0 < 1+w := by linarith
  field_simp
  ring

lemma elim₂ (w c a b : ℝ) (hw : 0 ≤ w) :
    (1+w)*(a-c)^2 + (a-b)^2 = (1+w)/(2+w)*(b-c)^2 +
      (2+w)*(a-((1+w)*c+b)/(2+w))^2 := by
  have h : 0 < 2+w := by linarith
  field_simp
  ring

lemma smooth_spec (z : PathR n) (w y : ℝ) (hw : 0 ≤ w) :
    (∃ x : PathR n, cost z x + w*(x 0-y)^2 = smooth z w y) ∧
    ∀ x : PathR n, smooth z w y ≤ cost z x + w*(x 0-y)^2 := by
  induction n generalizing w y with
  | zero =>
    constructor
    · refine ⟨fun _ => (z 0+w*y)/(1+w), ?_⟩
      rw [cost, smooth, elim₁ _ _ _ _ hw]
      simp
    · intro x
      rw [cost, smooth, elim₁ _ _ _ _ hw]
      exact le_add_of_nonneg_right (by positivity)
  | succ n ih =>
    let c := (z 0+w*y)/(1+w)
    let v := (1+w)/(2+w)
    have eq (x : PathR (n+1)) :
        cost z x + w*(x 0-y)^2 = w/(1+w)*(z 0-y)^2 +
          (cost (rest z) (rest x) + v*(rest x 0-c)^2) +
          (2+w)*(x 0-((1+w)*c+rest x 0)/(2+w))^2 := by
      rw [cost]
      dsimp only [v]
      linear_combination elim₁ (z 0) w y (x 0) hw + elim₂ w c (x 0) (rest x 0) hw
    obtain ⟨⟨r,hr⟩,hl⟩ := ih (rest z) v c (by unfold v; positivity)
    rw [smooth]
    constructor
    · refine ⟨push (((1+w)*c+r 0)/(2+w)) r, ?_⟩
      rw [eq, rest_push, head_push, hr, sub_self]
      simp [v,c]
    · intro x
      rw [eq]
      exact le_trans (add_le_add le_rfl (hl (rest x))) (le_add_of_nonneg_right (by positivity))

def model (z : PathR n) (k : ℕ) (s t : ℝ) :=
  cost z 0 + ((n:ℝ)+1+4*k)*t^2 - 2*t*corr z k s

lemma baseModel (z : PathR 0) (k : ℕ) (s t : ℝ) (hs : s^2 = 1) :
    model z k s t = (s*t-z 0)^2 + 4*k*t^2 := by
  simp only [model, cost, corr, Pi.zero_apply, Nat.cast_zero]
  linear_combination -t^2 * hs

lemma stepModel (z : PathR (n+1)) (k l : ℕ) (s r t : ℝ)
    (hs : s^2 = 1) (hk : (4:ℝ)*k = 4*l + (s-r)^2) :
    model z k s t = (s*t-z 0)^2 + (s*t-r*t)^2 + model (rest z) l r t -
      2*t*(corr z k s - (s*z 0 + corr (rest z) l r)) := by
  have h0 : rest (0 : PathR (n+1)) = 0 := rfl
  unfold model
  rw [cost, h0, Pi.zero_apply, Pi.zero_apply, Nat.cast_succ]
  linear_combination t^2 * hk - t^2 * hs

lemma branch (z : PathR (n+1)) (k : ℕ) (s : ℝ) (hs : s^2 = 1) :
    ∃ l r, r^2 = (1:ℝ) ∧ (4:ℝ)*k = 4*(l:ℕ) + (s-r)^2 ∧
      corr z k s = s*z 0 + corr (rest z) l r := by
  cases k with
  | zero => exact ⟨0,s,hs,by simp,by rw [corr]⟩
  | succ k =>
    rw [corr]
    rcases le_total (corr (rest z) k (-s)) (corr (rest z) (k+1) s) with h|h
    · exact ⟨k+1,s,hs,by simp,by rw [max_eq_left h]⟩
    · refine ⟨k,-s,by simpa using hs,?_,by rw [max_eq_right h]⟩
      rw [Nat.cast_succ]
      linear_combination -4 * hs

lemma realize (z : PathR n) (k : ℕ) (s t : ℝ) (hs : s^2 = 1) :
    ∃ x : PathR n, x 0 = s*t ∧ (∀ i, x i ^ 2 = t^2) ∧ cost z x ≤ model z k s t := by
  induction n generalizing k s with
  | zero =>
    refine ⟨fun _ => s*t,rfl,fun i => by rw [mul_pow,hs,one_mul],?_⟩
    rw [cost,baseModel z k s t hs]
    exact le_add_of_nonneg_right (by positivity)
  | succ n ih =>
    obtain ⟨l,r,hr,hk,hc⟩ := branch z k s hs
    obtain ⟨x,hx,ha,he⟩ := ih (rest z) l r hr
    refine ⟨push (s*t) x,head_push _ _,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => rw [head_push,mul_pow,hs,one_mul]
      | succ i => change rest (push (s*t) x) i ^ 2 = _
                  rw [rest_push,ha]
    · rw [cost,rest_push,head_push,hx,stepModel z k l s r t hs hk,hc,sub_self,mul_zero,sub_zero]
      exact add_le_add le_rfl he

lemma cover (z x : PathR n) (s t : ℝ) (hs : s^2 = 1) (ht : 0 ≤ t)
    (hx : x 0 = s*t) (ha : ∀ i, x i ^ 2 = t^2) :
    ∃ k : ℕ, k ≤ n ∧ model z k s t ≤ cost z x := by
  induction n generalizing s with
  | zero =>
    refine ⟨0,le_rfl,?_⟩
    rw [baseModel _ _ _ _ hs,cost,hx]
    simp
  | succ n ih =>
    have hh : rest x 0 ^ 2 = (s*t)^2 := by
      rw [mul_pow,hs,one_mul]
      exact ha _
    have aux (r : ℝ) (hr : r^2 = 1) (hrx : rest x 0 = r*t)
        (f : ℕ → ℕ) (hf : ∀ l, f l ≤ l+1)
        (hk : ∀ l, (4:ℝ)*(f l) = 4*l+(s-r)^2)
        (hc : ∀ l, s*z 0 + corr (rest z) l r ≤ corr z (f l) s) :
        ∃ k : ℕ, k ≤ n+1 ∧ model z k s t ≤ cost z x := by
      obtain ⟨l,hl,he⟩ := ih (rest z) (rest x) r hr hrx (fun i => ha i.succ)
      refine ⟨f l, (hf l).trans (Nat.succ_le_succ hl), ?_⟩
      rw [stepModel z _ l s r t hs (hk l),cost,hx,hrx]
      exact (sub_le_self _ (mul_nonneg (by positivity) (sub_nonneg.mpr (hc l)))).trans
        (add_le_add le_rfl he)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with h|h
    · apply aux s hs h id (fun l => Nat.le_succ l) (by intro l; simp)
      intro l
      cases l with
      | zero => rw [id,corr]
      | succ l => rw [id,corr]; exact add_le_add le_rfl (le_max_left _ _)
    · apply aux (-s) (by simpa using hs) (by rw [neg_mul,h]) Nat.succ (fun _ => le_rfl)
      · intro l
        rw [Nat.cast_succ]
        linear_combination -4 * hs
      · intro l
        rw [corr]
        exact add_le_add le_rfl (le_max_right _ _)

lemma completeSq (z : PathR n) (k : ℕ) (s t : ℝ) :
    model z k s t = trial z k +
      ((n:ℝ)+1+4*k)*(t-peak z k/((n:ℝ)+1+4*k))^2 +
      2*t*(peak z k - corr z k s) := by
  have h : 0 < (n:ℝ)+1+4*k := by positivity
  unfold model trial
  field_simp
  ring

lemma bound (z x : PathR n) (h : ∀ i j, x i ^ 2 = x j ^ 2) :
    constrained z ≤ cost z x := by
  obtain ⟨s,hs,hx⟩ : ∃ s : ℝ, s^2 = 1 ∧ x 0 = s*|x 0| := by
    rcases le_total 0 (x 0) with hp|hp
    · exact ⟨1,by norm_num,by rw [one_mul,abs_of_nonneg hp]⟩
    · exact ⟨-1,by norm_num,by rw [neg_one_mul,abs_of_nonpos hp,neg_neg]⟩
  obtain ⟨k,hk,he⟩ := cover z x s |x 0| hs (abs_nonneg _) hx
    (fun i => by rw [sq_abs]; exact h i 0)
  have hm : corr z k s ≤ peak z k := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show s^2 = (1:ℝ)^2 by simpa using hs) with r|r
    · rw [r]; exact le_max_left _ _
    · rw [r]; exact le_max_right _ _
  apply le_trans _ he
  rw [completeSq]
  have hmin : constrained z ≤ trial z k :=
    Finset.inf'_le (fun i : Fin (n+1) => trial z i.val)
      (Finset.mem_univ (⟨k,Nat.lt_succ_of_le hk⟩ : Fin (n+1)))
  exact (hmin.trans (le_add_of_nonneg_right (by positivity))).trans
    (le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr hm)))

lemma attain (z : PathR n) :
    ∃ x : PathR n, (∀ i j, x i ^ 2 = x j ^ 2) ∧ cost z x = constrained z := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i : Fin (n+1) => trial z i.val)
  let k := i.val
  obtain ⟨s,hs,hp⟩ : ∃ s : ℝ, s^2 = 1 ∧ peak z k = corr z k s := by
    rcases le_total (corr z k 1) (corr z k (-1)) with h|h
    · exact ⟨-1,by norm_num,max_eq_right h⟩
    · exact ⟨1,by norm_num,max_eq_left h⟩
  obtain ⟨x,_,ha,he⟩ := realize z k s (peak z k/((n:ℝ)+1+4*k)) hs
  have hx := fun a b => (ha a).trans (ha b).symm
  refine ⟨x,hx,le_antisymm ?_ (bound z x hx)⟩
  rw [completeSq,sub_self,hp] at he
  change constrained z = trial z k at hi
  rw [hi]
  simpa using he

lemma pairCost (z w x y : PathR n) :
    cost w y + cost z x = (cost (z+w) (x+y) + cost (z-w) (x-y))/2 := by
  induction n with
  | zero =>
    simp only [cost, Pi.add_apply, Pi.sub_apply]
    ring
  | succ n ih =>
    have plus (a b : PathR (n+1)) : rest (a+b) = rest a + rest b := rfl
    have minus (a b : PathR (n+1)) : rest (a-b) = rest a - rest b := rfl
    rw [cost,cost,cost,cost]
    simp only [plus,minus,Pi.add_apply,Pi.sub_apply]
    linear_combination ih (rest z) (rest w) (rest x) (rest y)

def core (Z X : Data n d) : ℝ := ∑ a, cost (Z a) (X a)

lemma splitCost (Z X : Data n d) :
    core Z X =
      (∑ b : Bool, (cost (total Z b) (total X b) + cost (gap Z b) (gap X b))/2) +
      ∑ j : Fin (d+1), cost (Z (.inr j)) (X (.inr j)) := by
  unfold core
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  rw [Fintype.sum_bool]
  exact pairCost (Z (.inl (b,false))) (Z (.inl (b,true)))
    (X (.inl (b,false))) (X (.inl (b,true)))

lemma free_spec (z : PathR n) :
    (∃ x, cost z x = smooth z 0 0) ∧ ∀ x, smooth z 0 0 ≤ cost z x := by
  simpa using smooth_spec z 0 0 le_rfl

lemma lower (Z X : Data n d) (u : Coord d → ℝ) (h : feasible X) :
    optimum Z ≤ objective Z X u := by
  apply le_trans (b := core Z X)
  · rw [splitCost, optimum]
    apply add_le_add
    · apply Finset.sum_le_sum
      intro b _
      exact div_le_div_of_nonneg_right
        (add_le_add ((free_spec _).2 _) (bound _ _ (h b))) (by norm_num)
    · exact Finset.sum_le_sum (fun _ _ => (free_spec _).2 _)
  · exact Finset.sum_le_sum (fun _ _ => le_add_of_nonneg_right (sq_nonneg _))

lemma upper (Z : Data n d) :
    ∃ X u, feasible X ∧ objective Z X u = optimum Z := by
  choose A hA using fun b => (free_spec (total Z b)).1
  choose B hB eB using fun b => attain (gap Z b)
  choose C hC using fun j => (free_spec (Z (.inr j))).1
  let X : Data n d := Matrix.of fun a i => match a with
    | .inl (b,false) => (A b i + B b i)/2
    | .inl (b,true) => (A b i - B b i)/2
    | .inr j => C j i
  have ht (b : Bool) : total X b = A b := by
    funext i
    simp only [total, X, Pi.add_apply, Matrix.of_apply]
    ring
  have hg (b : Bool) : gap X b = B b := by
    funext i
    simp only [gap, X, Pi.sub_apply, Matrix.of_apply]
    ring
  refine ⟨X,fun a => X a (Fin.last n),?_,?_⟩
  · intro b i j
    rw [hg]
    exact hB b i j
  · have hcore : objective Z X (fun a => X a (Fin.last n)) = core Z X := by
      simp [objective,core]
    rw [hcore,splitCost,optimum]
    apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl
      intro b _
      rw [ht,hg,hA,eB]
    · exact Finset.sum_congr rfl (fun j _ => hC j)

end
end Fit209080

theorem OMA.solution : type_of% @OMA.S_mo_209080_c2.main := by
  intro n d Z _hfull
  exact ⟨Fit209080.upper Z, Fit209080.lower Z⟩
