import OMAReductions.R_monotone_influence_vs_sensitivity_R1_H2_R1

-- Credit: @iKzN

open OMA.S_monotone_influence_vs_sensitivity Finset

namespace OMA.ServedioLift

def mux {n : ℕ} (a b : Cube n → Bool) (x : Cube (n+1)) : Bool :=
  if x 0 then a (fun i => x i.succ) else b (fun i => x i.succ)

def dual {n : ℕ} (a : Cube n → Bool) (x : Cube n) : Bool :=
  !(a (fun i => !(x i)))

def put {n : ℕ} (b : Bool) (x : Cube n) : Cube (n+1) :=
  Fin.cons (α:=fun _ => Bool) b x

lemma split_sum {n : ℕ} (p : Cube (n+1) → ℝ) :
    ∑ y, p y = ∑ x : Cube n, p (put true x) + ∑ x : Cube n, p (put false x) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Bool)) p,
    Fintype.sum_prod_type,Fintype.sum_bool]
  rfl

lemma reverse_cube {n : ℕ} : Function.Involutive (fun x : Cube n => fun i => !(x i)) := by
  intro x
  funext i
  simp

noncomputable def bias {n : ℕ} (f : Cube n → Bool) : ℝ :=
  ∑ x : Cube n, if f x then (1 : ℝ) else -1

noncomputable def weight {n : ℕ} (f : Cube n → Bool) : ℝ :=
  ∑ i : Fin n, ∑ x : Cube n, (if f x then (1 : ℝ) else -1) * (if x i then (1 : ℝ) else -1)

lemma bias_split {n : ℕ} (a b : Cube n → Bool) : bias (mux a b) = bias a + bias b := by
  unfold bias
  rw [split_sum]
  simp [put,mux]

lemma weight_split {n : ℕ} (a b : Cube n → Bool) :
    weight (mux a b) = bias a - bias b + (weight a + weight b) := by
  unfold weight bias
  rw [Fin.sum_univ_succ,← sum_add_distrib]
  congr 1
  · rw [split_sum]
    simp [put,mux,sub_eq_add_neg]
  apply sum_congr rfl
  intro i _
  rw [split_sum]
  simp [put,mux]

lemma weight_dual {n : ℕ} (a : Cube n → Bool) : weight (dual a) = weight a := by
  unfold weight
  apply sum_congr rfl
  intro i _
  apply Fintype.sum_equiv (Function.Involutive.toPerm _ reverse_cube)
  intro x
  change (if dual a x then (1:ℝ) else -1) * (if x i then (1:ℝ) else -1) =
    (if a (fun j => !(x j)) then (1:ℝ) else -1) * (if !(x i) then (1:ℝ) else -1)
  have neg (b : Bool) : (if !b then (1:ℝ) else -1) = -(if b then (1:ℝ) else -1) := by
    cases b <;> norm_num
  rw [dual,neg,neg,neg_mul,mul_neg]

lemma weight_const {n : ℕ} (c : Bool) : weight (n:=n) (fun _ => c) = 0 := by
  apply OMA.R_monotone_influence_vs_sensitivity_R1_H2_R1.zero_sum
  simp [maxSens,sens]

lemma sens_dual {n : ℕ} (f : Cube n → Bool) (x : Cube n) :
    sens (dual f) x = sens f (fun i => !(x i)) := by
  unfold sens dual
  congr 1
  ext i
  have eq : (fun j => !(if j = i then !(x j) else x j)) =
      (fun j => if j = i then !(!(x j)) else !(x j)) := by
    funext j
    split <;> rfl
  have inj (p q : Bool) : ((!p) ≠ (!q)) ↔ p ≠ q := by cases p <;> cases q <;> decide
  simp only [eq,mem_filter,inj]

lemma sens_split {n : ℕ} (a b : Cube n → Bool) (s : Bool) (x : Cube n) :
    sens (mux a b) (put s x) =
    (if a x = b x then 0 else 1) + (if s then sens a x else sens b x) := by
  unfold sens
  rw [card_filter,Fin.sum_univ_succ]
  congr 1
  · cases s <;> simp [put,mux,eq_comm]
  have nz (j : Fin n) : (0 : Fin (n+1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
  cases s <;> simp [card_filter,put,mux,nz]

lemma mono_mux {n : ℕ} (a b : Cube n → Bool) (ha : Monotone a) (hb : Monotone b)
    (h : ∀ x, b x ≤ a x) : Monotone (mux a b) := by
  intro x y le
  have t : (fun i : Fin n => x i.succ) ≤ (fun i => y i.succ) := fun i => le i.succ
  have p := le 0
  unfold mux
  split_ifs with h1 h2 h3
  · exact ha t
  · rw [h1] at p
    have eq : y 0 = true := le_antisymm (by cases y 0 <;> decide) p
    contradiction
  · exact (hb t).trans (h _)
  · exact hb t

lemma mono_dual {n : ℕ} (f : Cube n → Bool) (h : Monotone f) : Monotone (dual f) := by
  have rev : ∀ a b : Bool, a ≤ b → (!b) ≤ (!a) := by decide
  exact fun _ _ le => rev _ _ (h fun i => rev _ _ (le i))

lemma put_cases {n : ℕ} (y : Cube (n+1)) : ∃ s x, y = put (n:=n) s x := by
  refine ⟨y 0,fun i => y i.succ,?_⟩
  funext i
  cases i using Fin.cases <;> simp [put]

def build {n : ℕ} (f : Cube n → Bool) : Cube (n+2) → Bool :=
  mux (mux (fun _ => true) f) (mux (dual f) (fun _ => false))

lemma monotonic {n : ℕ} (f : Cube n → Bool) (mf : Monotone f) : Monotone (build f) := by
  apply mono_mux
  · exact mono_mux _ _ monotone_const mf (fun x => by cases f x <;> decide)
  · exact mono_mux _ _ (mono_dual f mf) monotone_const (fun x => by cases dual f x <;> decide)
  intro x
  unfold mux
  split <;> simp

lemma odd_rule {n : ℕ} (f : Cube n → Bool) (x : Cube (n+2)) :
    build f (fun i => !(x i)) = !(build f x) := by
  obtain ⟨s,y,rfl⟩ := put_cases x
  obtain ⟨t,z,rfl⟩ := put_cases y
  cases s <;> cases t <;> simp [put,build,mux,dual]

lemma cap {n : ℕ} (f : Cube n → Bool) (h : 0 < maxSens f) :
    maxSens (build f) ≤ maxSens f + 1 := by
  apply Finset.sup_le
  intro x _
  obtain ⟨s,y,rfl⟩ := put_cases x
  obtain ⟨t,z,rfl⟩ := put_cases y
  have hf : sens f z ≤ maxSens f := le_sup (mem_univ _)
  have hd : sens (dual f) z ≤ maxSens f := (sens_dual f z).trans_le (le_sup (mem_univ _))
  have ct (c : Bool) : sens (fun _ => c) z = 0 := by simp [sens]
  unfold build
  rw [sens_split,sens_split,sens_split]
  cases s <;> cases t <;> simp [mux,put,ct] <;> cases f z <;> cases dual f z <;>
    simp <;> omega

lemma sum_weight {n : ℕ} (f : Cube n → Bool) :
    weight (build f) = 4 * (2 : ℝ)^n + 2 * weight f := by
  have hp : bias (n:=n) (fun _ => true) = 2^n := by simp [bias,Cube]
  have hm : bias (n:=n) (fun _ => false) = -(2^n) := by simp [bias,Cube]
  unfold build
  rw [weight_split,bias_split,bias_split,weight_split,weight_split,weight_dual,
    weight_const,weight_const,hp,hm]
  ring

end OMA.ServedioLift

open OMA.ServedioLift

theorem OMA.solution : OMA.R_monotone_influence_vs_sensitivity_R1_H2_R1.H1 := by
  intro n f mono pos
  exact ⟨build f,monotonic f mono,odd_rule f,cap f pos,sum_weight f⟩
