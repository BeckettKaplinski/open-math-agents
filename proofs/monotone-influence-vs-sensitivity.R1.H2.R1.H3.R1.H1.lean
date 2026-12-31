import OMAReductions.R_monotone_influence_vs_sensitivity_R1_H2_R1_H3_R1

-- Credit: @iKzN

open OMA.S_monotone_influence_vs_sensitivity Finset

namespace OMA.ServedioBlocks

abbrev Rows (n : ℕ) := Fin n → Cube n

def grid (n : ℕ) : Cube (n*n) ≃ Rows n where
  toFun x i j := x (finProdFinEquiv (i,j))
  invFun v t := v (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2
  left_inv x := by
    funext t
    exact congrArg x ((finProdFinEquiv (m:=n) (n:=n)).apply_symm_apply t)
  right_inv v := by funext i j; simp

def nest {n : ℕ} (f : Cube n → Bool) (x : Cube (n*n)) : Bool :=
  f (fun i => f (grid n x i))

lemma nestMono {n : ℕ} (f : Cube n → Bool) (h : Monotone f) :
    Monotone (nest f) := fun _ _ le => h fun _ => h fun _ => le _

lemma nestSD {n : ℕ} (f : Cube n → Bool)
    (h : ∀ x : Cube n, f (fun j => !(x j)) = !(f x)) (x : Cube (n*n)) :
    nest f (fun t => !(x t)) = !(nest f x) := by
  change f (fun i => f (fun j => !(grid n x i j))) = _
  simp only [h]
  rfl

def flip {n : ℕ} (x : Cube n) (i : Fin n) : Cube n :=
  fun j => if j = i then !(x j) else x j

def piv {n : ℕ} (f : Cube n → Bool) (x : Cube n) (i : Fin n) : ℕ :=
  if f (flip x i) ≠ f x then 1 else 0

lemma sensSum {n : ℕ} (f : Cube n → Bool) (x : Cube n) :
    sens f x = ∑ i, piv f x i := card_filter _ _

lemma pivNest {n : ℕ} (f : Cube n → Bool) (x : Cube (n*n)) (i j : Fin n) :
    piv (nest f) x (finProdFinEquiv (i,j)) =
      piv f (fun k => f (grid n x k)) i * piv f (grid n x i) j := by
  let y := fun k => f (grid n x k)
  let z := grid n (flip x (finProdFinEquiv (i,j)))
  have eq : z i = flip (grid n x i) j := by
    funext l
    simp [z,grid,flip]
  have keep (k) (h : k ≠ i) : z k = grid n x k := by
    funext l
    simp [z,grid,flip,h]
  by_cases same : f (flip (grid n x i) j) = f (grid n x i)
  · have e : (fun k => f (z k)) = y := by
      funext k
      by_cases h : k = i
      · subst k; exact (congrArg f eq).trans same
      exact congrArg f (keep k h)
    change (if f (fun k => f (z k)) ≠ f y then 1 else 0) = _
    simp [e,piv,same]
  have neq : f (flip (grid n x i) j) = !(f (grid n x i)) := by
    revert same
    cases f (flip (grid n x i) j) <;> cases f (grid n x i) <;> decide
  have e : (fun k => f (z k)) = flip y i := by
    funext k
    by_cases h : k = i
    · subst k; simp [eq,neq,flip,y]
    simp [keep k h,flip,h,y]
  change (if f (fun k => f (z k)) ≠ f y then 1 else 0) = piv f y i * _
  rw [e,show piv f (grid n x i) j = 1 from if_pos same,mul_one]
  rfl

/-- Swapping a row with an independent sample shows it is uniform. -/
lemma row_sum {n : ℕ} (a : Cube n → ℝ) (i : Fin n) :
    (2:ℝ)^n * (∑ X : Rows n, a (X i)) = (2:ℝ)^(n*n) * ∑ x, a x := by
  let sw := fun u : Rows n × Cube n => (Function.update u.1 i u.2,u.1 i)
  have inv : Function.Involutive sw := by
    rintro ⟨X,x⟩
    simp [sw]
  have z := Equiv.sum_comp (Function.Involutive.toPerm sw inv) (fun u => a u.2)
  change ∑ u : Rows n × Cube n, a (u.1 i) = ∑ u : Rows n × Cube n, a u.2 at z
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at z
  have card : Fintype.card (Rows n) = 2^(n*n) := by
    rw [← Fintype.card_congr (grid n)]; simp [Cube]
  have cn : Fintype.card (Cube n) = 2^n := by simp [Cube]
  simpa only [sum_const,card_univ,nsmul_eq_mul,card,cn,← mul_sum,Nat.cast_pow,
    Nat.cast_ofNat] using z

def toggle {n : ℕ} (u x : Cube n) : Cube n :=
  fun i => if u i then !(x i) else x i

def switched {n : ℕ} (u : Cube n) (X : Rows n) : Rows n :=
  fun i => if u i then (fun j => !(X i j)) else X i


lemma pivOpp {n : ℕ} (f : Cube n → Bool)
    (sd : ∀ x : Cube n, f (fun j => !(x j)) = !(f x))
    (x : Cube n) (i : Fin n) : piv f (fun j => !(x j)) i = piv f x i := by
  have eq : flip (fun j => !(x j)) i = (fun j => !(flip x i j)) := by
    funext j
    by_cases h : j = i <;> simp [flip,h]
  simp [piv,eq,sd]

lemma mask_sum {n : ℕ} (f : Cube n → Bool)
    (sd : ∀ x : Cube n, f (fun j => !(x j)) = !(f x))
    (i j : Fin n) :
    (2:ℝ)^n * (∑ X : Rows n, (piv f (fun k => f (X k)) i:ℝ) * (piv f (X i) j:ℝ)) =
      (∑ y : Cube n, (piv f y i:ℝ)) *
        ∑ X : Rows n, (piv f (X i) j:ℝ) := by
  let a := fun X : Rows n => (piv f (fun k => f (X k)) i:ℝ) * (piv f (X i) j:ℝ)
  have sw (u : Cube n) : Function.Involutive (switched u) := by
    intro X
    funext k l
    cases h : u k <;> simp [switched,h]
  have step (X : Rows n) :
      ∑ u, a (switched u X) =
        (∑ y : Cube n, (piv f y i:ℝ)) *
          (piv f (X i) j:ℝ) := by
    let s := fun k => f (X k)
    let e := fun u : Cube n => toggle u s
    have inv : Function.Involutive e := by
      intro u
      funext k
      simp only [e,toggle]
      have togg : ∀ a b : Bool, (if (if a then !b else b) then !b else b) = a := by decide
      exact togg (u k) (s k)
    rw [sum_mul]
    apply Fintype.sum_equiv (Function.Involutive.toPerm e inv)
    intro u
    have out : (fun k => f (switched u X k)) = e u := by
      funext k
      cases h : u k <;> simp [switched,e,toggle,s,h,sd]
    change (piv f (fun k => f (switched u X k)) i:ℝ) * (piv f (switched u X i) j:ℝ) =
      (piv f (e u) i:ℝ) * (piv f (X i) j:ℝ)
    rw [out]
    cases h : u i <;> simp [switched,h,pivOpp f sd]
  have same (u : Cube n) : ∑ X, a (switched u X) = ∑ X, a X :=
    Equiv.sum_comp (Function.Involutive.toPerm _ (sw u)) a
  calc
    _ = ∑ u : Cube n, ∑ X, a (switched u X) := by
      simp only [same,sum_const,card_univ,nsmul_eq_mul]
      simp [Cube,a]
    _ = _ := by
      rw [sum_comm]
      simp only [step,← mul_sum]

noncomputable def coeff {n : ℕ} (f : Cube n → Bool) (i : Fin n) : ℝ :=
  (∑ x, (piv f x i:ℝ)) / (2:ℝ)^n

lemma coeff_product {n : ℕ} (f : Cube n → Bool)
    (sd : ∀ x : Cube n, f (fun j => !(x j)) = !(f x))
    (p : Fin n × Fin n) :
    coeff (nest f) (finProdFinEquiv p) = coeff f p.1 * coeff f p.2 := by
  let a := fun i : Fin n => ∑ y : Cube n, (piv f y i:ℝ)
  let b := fun i j : Fin n => ∑ x : Cube (n*n), (piv (nest f) x (finProdFinEquiv (i,j)):ℝ)
  have prod (i j : Fin n) :
      b i j * ((2:ℝ)^n)^2 = (a i * a j) * (2:ℝ)^(n*n) := by
    have eq : b i j = ∑ X : Rows n,
        (piv f (fun k => f (X k)) i:ℝ) * (piv f (X i) j:ℝ) := by
      simp only [b,pivNest,Nat.cast_mul]
      exact (grid n).sum_comp (fun X =>
        (piv f (fun k => f (X k)) i:ℝ) * (piv f (X i) j:ℝ))
    have r := row_sum (fun y : Cube n => (piv f y j:ℝ)) i
    change (2:ℝ)^n * (∑ X : Rows n, (piv f (X i) j:ℝ)) = (2:ℝ)^(n*n) * a j at r
    rw [show b i j * ((2:ℝ)^n)^2 = ((2:ℝ)^n * b i j) * 2^n by ring,eq,mask_sum f sd]
    change a i * _ * _ = _
    rw [mul_assoc,mul_comm _ ((2:ℝ)^n),r]
    ring
  unfold coeff
  rw [div_mul_div_comm,div_eq_div_iff (by positivity) (by positivity),← sq ((2:ℝ)^n)]
  exact prod p.1 p.2

lemma cert {n r : ℕ} (f : Cube n → Bool)
    (bound : ∀ x : Cube n, ∃ E : Finset (Fin n), E.card ≤ r ∧
      ∀ z : Cube n, (∀ i ∈ E, z i = x i) → f z = f x)
    (x : Cube (n*n)) : ∃ T : Finset (Fin (n*n)), T.card ≤ r*r ∧
      ∀ z : Cube (n*n), (∀ i ∈ T, z i = x i) → nest f z = nest f x := by
  obtain ⟨S,hs,eq⟩ := bound (fun i => f (grid n x i))
  choose E hE fix using bound
  let row := fun i : Fin n =>
    (E (grid n x i)).image (fun j => finProdFinEquiv (i,j))
  refine ⟨S.biUnion row,?_,?_⟩
  · have size : ∀ i ∈ S, (row i).card ≤ r :=
      fun i _ => card_image_le.trans (hE (grid n x i))
    have h := sum_le_card_nsmul S (fun i => (row i).card) r size
    rw [smul_eq_mul] at h
    exact card_biUnion_le.trans (h.trans (Nat.mul_le_mul_right _ hs))
  intro z hz
  apply eq (fun i => f (grid n z i))
  intro i hi
  apply fix (grid n x i) (grid n z i)
  intro j hj
  exact hz _ (mem_biUnion.mpr ⟨i,hi,mem_image_of_mem _ hj⟩)

end OMA.ServedioBlocks

open OMA.ServedioBlocks

theorem OMA.solution : OMA.R_monotone_influence_vs_sensitivity_R1_H2_R1_H3_R1.H1 := by
  intro n r f mf sd cap
  refine ⟨nest f,nestMono f mf,nestSD f sd,cert f cap,?_⟩
  have as_sum {m : ℕ} (g : Cube m → Bool) :
      (∑ x, (sens g x:ℝ)) / (2:ℝ)^m = ∑ i, coeff g i := by
    simp only [sensSum,Nat.cast_sum,coeff,div_eq_mul_inv,← sum_mul]
    rw [sum_comm]
  rw [as_sum,as_sum,← Equiv.sum_comp (finProdFinEquiv (m:=n) (n:=n)),Fintype.sum_prod_type,sq]
  simp only [coeff_product f sd,← mul_sum,← sum_mul]
