import OMAReductions.R_monotone_influence_vs_sensitivity_R1_H2_R1_H3_R1

-- Credit: @iKzN

open OMA.S_monotone_influence_vs_sensitivity Finset

/-!
Couple a uniform x with a uniform identification p into m coordinates
at a fixed input y. Match opposite bits of y as far as possible.
Choosing t or its matched position gets the bit x wants, except
on the unmatched positions. A pivotal i survives at p(i) if both
endpoint certificates are read correctly and their other entries
avoid p(i). The surviving pivots have distinct images.
-/

namespace OMA.ServedioHash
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

lemma avgAdd (f g : α → ℝ) : avg (fun x => f x + g x) = avg f + avg g := by
  simp only [avg,sum_add_distrib,add_div]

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

def pm (b : Bool) : ℝ := if b then 1 else -1
def weight (y : Cube m) := ∑ k, pm (y k)

lemma coord {n : ℕ} (i j : Fin n) : ∑ x : Cube n, pm (x i) * pm (x j) =
    if i = j then (2:ℝ)^n else 0 := by
  by_cases eq : i = j
  · subst j
    have unit (b : Bool) : pm b * pm b = 1 := by cases b <;> norm_num [pm]
    simp [unit,Cube]
  rw [if_neg eq]
  let e := fun x : Cube n => (fun j => if j = i then !(x j) else x j)
  have inv : Function.Involutive e := by
    intro x
    funext k
    by_cases h : k = i <;> simp [e,h]
  let a := fun x : Cube n => pm (x i) * pm (x j)
  have change_sign (x) : a (e x) = -a x := by
    have h (b : Bool) : pm (!b) = -pm b := by cases b <;> norm_num [pm]
    simp [a,e,Ne.symm eq,h]
  have s : ∑ x, a (e x) = ∑ x, a x :=
    Equiv.sum_comp (Function.Involutive.toPerm _ inv) a
  change ∑ x, a x = 0
  simp only [change_sign,sum_neg_distrib] at s
  linarith

lemma variance (m : ℕ) : avg (fun y : Cube m => weight y ^ 2) = m := by
  have step (i j : Fin m) :
      avg (fun y : Cube m => pm (y i) * pm (y j)) = if i = j then 1 else 0 := by
    unfold avg
    rw [coord]
    by_cases h : i = j <;> simp [Cube,h]
  simp only [weight,sq,sum_mul,mul_sum,avgSum,step]
  simp

lemma imbalance {r : ℕ} (hr : 0 < r) (size : m = 64*r*r) :
    avg (fun y : Cube m => |weight y|) ≤ 8*r := by
  have dm : (m:ℝ) = 64*r*r := by exact_mod_cast size
  have pt (y : Cube m) :
      (16*r:ℝ) * |weight y| ≤ weight y ^ 2 + m := by
    have d := sq_nonneg (|weight y| - (8:ℝ)*r)
    rw [dm]
    nlinarith only [d,sq_abs (weight y)]
  have l := avgMono pt
  rw [avgConstMul,avgAdd,variance,constAvg,dm] at l
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 16*r by positivity)
  linarith

def miss (y : Cube m) (e : Equiv.Perm (Fin m)) (a : Fin m) : ℝ :=
  if y a = y (e a) then 1 else 0

lemma matching (y : Cube m) :
    ∃ e : Equiv.Perm (Fin m), (∑ a, miss y e a) = |weight y| := by
  classical
  let : Fintype (Equiv.Perm (Fin m)) := Fintype.ofInjective
    (fun p : Equiv.Perm (Fin m) => (fun i => p i)) (by
      intro p q eq
      exact Equiv.ext (congrFun eq))
  obtain ⟨e,_,h⟩ := exists_min_image (univ : Finset (Equiv.Perm (Fin m)))
    (fun p => ∑ a, miss y p a) univ_nonempty
  have no (a b) (ha : y a = y (e a)) (hb : y b = y (e b)) (ne : y a ≠ y b) : False := by
    let d : Equiv.Perm (Fin m) := (Equiv.swap a b).trans e
    have z : (∑ i, miss y d i) < ∑ i, miss y e i := by
      have zero : miss y d a = 0 := by simp [miss,d,← hb,ne]
      have one : miss y e a = 1 := if_pos ha
      apply sum_lt_sum _ ⟨a,mem_univ _,by rw [zero,one]; norm_num⟩
      intro i _
      by_cases u : i = a
      · subst i; rw [zero,one]; norm_num
      by_cases v : i = b
      · subst i; simp [miss,d,hb]; split <;> norm_num
      simp [miss,d,Equiv.swap_apply_of_ne_of_ne u v]
    exact (h d (mem_univ d)).not_gt z
  have alt : ∃ b, ∀ i, y i = y (e i) → y i = b := by
    by_cases t : ∃ i, y i = y (e i)
    · obtain ⟨i,hi⟩ := t
      exact ⟨y i,fun j hj => by_contra fun ne => no j i hj hi ne⟩
    exact ⟨false,fun j hj => (t ⟨j,hj⟩).elim⟩
  obtain ⟨b,hb⟩ := alt
  have pt (i) : pm (y i) + pm (y (e i)) = (2 * pm b) * miss y e i := by
    by_cases he : y i = y (e i)
    · rw [← he,hb i he,show miss y e i = 1 from if_pos he]
      ring
    rw [show miss y e i = 0 from if_neg he]
    revert he
    cases y i <;> cases y (e i) <;> norm_num [pm]
  have z := sum_congr (s₁:=univ) rfl (fun i _ => pt i)
  have sw := Equiv.sum_comp e (fun i => pm (y i))
  rw [sum_add_distrib,sw,← mul_sum] at z
  refine ⟨e,?_⟩
  have nn : 0 ≤ ∑ a, miss y e a := sum_nonneg fun i _ => by unfold miss; split <;> norm_num
  unfold weight pm
  cases b <;> norm_num [pm] at z
  · rw [abs_of_nonpos (by linarith)]
    linarith
  rw [abs_of_nonneg (by linarith)]
  linarith

def pick (y : Cube m) (e : Equiv.Perm (Fin m)) (b : Bool) (a : Fin m) :=
  if b = y a then a else e a

def label (y : Cube m) (e : Equiv.Perm (Fin m)) (x : Cube n) (t : MapTo n m) :=
  fun i => pick y e (x i) (t i)

/-- The extra bit tells us whether we applied e. -/
def joint (y : Cube m) (e : Equiv.Perm (Fin m)) :
    Equiv.Perm (Cube n × MapTo n m) where
  toFun v := (fun i => decide (v.1 i ≠ y (v.2 i)), label y e v.1 v.2)
  invFun v := (fun i => if v.1 i then !(y (e.symm (v.2 i))) else y (v.2 i),
    fun i => if v.1 i then e.symm (v.2 i) else v.2 i)
  left_inv v := by
    refine Prod.ext ?_ ?_ <;> funext i
    · by_cases h : v.1 i = y (v.2 i)
      · simp [label,pick,h]
      have h' : v.1 i = !(y (v.2 i)) := by
        revert h
        cases v.1 i <;> cases y (v.2 i) <;> decide
      simp [label,pick,h]
      simp [h']
    by_cases h : v.1 i = y (v.2 i) <;> simp [label,pick,h]
  right_inv v := by
    refine Prod.ext ?_ ?_ <;> funext i <;> cases h : v.1 i <;> simp [h,label,pick]

lemma uniform (y : Cube m) (e : Equiv.Perm (Fin m)) (a : MapTo n m → ℝ) :
    avg (fun x : Cube n => avg (fun t => a (label y e x t))) = avg a := by
  have eq := avgPerm (fun (_ : Cube n) t => a t) (joint y e)
  rw [constAvg] at eq
  exact eq

def loss (y : Cube m) (e : Equiv.Perm (Fin m)) (x : Cube n)
    (i k : Fin n) (t : MapTo n m) : ℝ :=
  miss y e (t k) +
    if k ≠ i ∧ label y e x t k = label y e x t i then 1 else 0

lemma lossNN (y : Cube m) (e : Equiv.Perm (Fin m)) (x : Cube n) (i k : Fin n)
    (t : MapTo n m) : 0 ≤ loss y e x i k t := by
  unfold loss miss
  split <;> split <;> norm_num

lemma lossAvg [NeZero m] (y : Cube m) (e : Equiv.Perm (Fin m))
    (small : (∑ a, miss y e a) = |weight y|) (x : Cube n) (i k : Fin n) :
    avg (loss y e x i k) ≤ (|weight y| + 2) / m := by
  rw [resample k,← constAvg (α:=MapTo n m) ((|weight y| + 2) / m)]
  apply avgMono
  intro t
  let j := label y e x t i
  have pt (a : Fin m) :
      loss y e x i k (Function.update t k a) ≤
        miss y e a + (if a = j then 1 else 0) + (if a = e.symm j then 1 else 0) := by
    have eq : label y e x (Function.update t k a) k = pick y e (x k) a := by simp [label]
    unfold loss
    rw [eq,Function.update_self]
    split
    next z =>
        have same : label y e x (Function.update t k a) i = j := by
          simp [label,j,Ne.symm z.1]
        have v := z.2.trans same
        unfold pick at v
        split at v
        · rw [if_pos v]
          split <;> linarith
        have h : a = e.symm j := by rw [← v,e.symm_apply_apply]
        rw [if_pos h]
        split <;> linarith
    split <;> split <;> linarith
  unfold avg
  rw [Fintype.card_fin]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have w := sum_le_sum (s:=univ) (fun a _ => pt a)
  simp only [sum_add_distrib,small,Fintype.sum_ite_eq'] at w
  linarith

def flip (x : Cube n) (i : Fin n) : Cube n :=
  fun j => if j = i then !(x j) else x j

def pivots (f : Cube n → Bool) (x : Cube n) :=
  univ.filter (fun i => f (flip x i) ≠ f x)

def minor (f : Cube n → Bool) (p : MapTo n m) (y : Cube m) :=
  f (fun i => y (p i))

def cover (W : Cube n → Finset (Fin n)) (x : Cube n) (i : Fin n) :=
  W x ∪ W (flip x i)

lemma transmit (f : Cube n → Bool) (W : Cube n → Finset (Fin n))
    (force : ∀ x z, (∀ i ∈ W x, z i = x i) → f z = f x)
    (x : Cube n) (y : Cube m) (e : Equiv.Perm (Fin m)) (t : MapTo n m) :
    (sens f x:ℝ) ≤ (sens (minor f (label y e x t)) y:ℝ) +
      ∑ i ∈ pivots f x, ∑ k ∈ cover W x i, loss y e x i k t := by
  let p := label y e x t
  let cost := fun i => ∑ k ∈ cover W x i, loss y e x i k t
  let keep := (pivots f x).filter (fun i => cost i < 1)
  have incl (i) (hi : i ∈ pivots f x) : i ∈ W x := by
    by_contra ne
    apply (mem_filter.mp hi).2
    exact force x (flip x i) (fun k hk => by
      have h : k ≠ i := fun e => ne (e ▸ hk)
      simp [flip,h])
  have good (i) (hi : i ∈ keep) (k) (hk : k ∈ cover W x i) :
      y (p k) = x k ∧ (k ≠ i → p k ≠ p i) := by
    have l : loss y e x i k t < 1 :=
      lt_of_le_of_lt (single_le_sum (f:=fun a => loss y e x i a t)
        (fun a _ => lossNN y e x i a t) hk) (mem_filter.mp hi).2
    have dis : ¬(k ≠ i ∧ p k = p i) := by
      intro c
      unfold loss at l
      rw [if_pos c] at l
      unfold miss at l
      split at l <;> linarith
    have diff : y (t k) ≠ y (e (t k)) := by
      intro he
      unfold loss miss at l
      rw [if_pos he] at l
      split at l <;> linarith
    refine ⟨?_,fun h a => dis ⟨h,a⟩⟩
    change y (pick y e (x k) (t k)) = x k
    unfold pick
    split
    · exact Eq.symm (by assumption)
    next ne =>
      revert diff ne
      cases y (t k) <;> cases y (e (t k)) <;> cases x k <;> decide
  have move : keep.card ≤ sens (minor f p) y := by
    change keep.card ≤ (pivots (minor f p) y).card
    apply card_le_card_of_injOn p
    · intro i hi
      have pivot := (mem_filter.mp (mem_filter.mp hi).1).2
      have before : minor f p y = f x :=
        force x _ (fun k hk => (good i hi k (mem_union_left _ hk)).1)
      have after : minor f p (flip y (p i)) = f (flip x i) := by
        apply force (flip x i) (fun k => flip y (p i) (p k))
        intro k hk
        have d := good i hi k (mem_union_right _ hk)
        by_cases h : k = i
        · subst k; simp [flip,d.1]
        simp [flip,h,d.1,d.2 h]
      exact mem_filter.mpr ⟨mem_univ _,fun eq => pivot (after.symm.trans (eq.trans before))⟩
    intro i hi j hj eq
    by_contra ne
    exact (good j hj i (mem_union_left _ (incl i (mem_filter.mp hi).1))).2 ne eq
  have bound (i : Fin n) : (1:ℝ) ≤ (if cost i < 1 then 1 else 0) + cost i := by
    have hn : 0 ≤ cost i := sum_nonneg (fun a _ => lossNN y e x i a t)
    split <;> linarith
  have h := sum_le_sum (s:=pivots f x) (fun i _ => bound i)
  rw [sum_add_distrib,sum_boole,sum_const,nsmul_eq_mul,mul_one] at h
  exact h.trans (add_le_add (by exact_mod_cast move) le_rfl)

def rate (r : ℕ) (y : Cube m) := (2*r:ℝ) * ((|weight y| + 2) / m)

lemma retain [NeZero m] {r : ℕ}
    (f : Cube n → Bool) (W : Cube n → Finset (Fin n))
    (size : ∀ x, (W x).card ≤ r)
    (force : ∀ x z, (∀ i ∈ W x, z i = x i) → f z = f x)
    (y : Cube m) :
    (1 - rate r y) * avg (fun x => (sens f x:ℝ)) ≤
      avg (fun p : MapTo n m => (sens (minor f p) y:ℝ)) := by
  obtain ⟨e,he⟩ := matching y
  let c := (|weight y| + 2) / m
  have pn : 0 ≤ c := by unfold c; positivity
  have localRate (x : Cube n) (i : Fin n) :
      (∑ k ∈ cover W x i, avg (loss y e x i k)) ≤ rate r y := by
    have card : (cover W x i).card ≤ 2*r :=
      (card_union_le _ _).trans (by rw [two_mul]; exact Nat.add_le_add (size _) (size _))
    calc
      _ ≤ ∑ _k ∈ cover W x i, c := sum_le_sum fun k _ => lossAvg y e he x i k
      _ = ((cover W x i).card:ℝ) * c := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card) pn
  let score := fun p : MapTo n m => (sens (minor f p) y:ℝ)
  have cond (x : Cube n) : (1 - rate r y) * (sens f x:ℝ) ≤
      avg (fun t => score (label y e x t)) := by
    have l := avgMono (transmit f W force x y e)
    rw [constAvg,avgAdd] at l
    simp only [avgSum] at l
    have b := sum_le_sum (s:=pivots f x) (fun i _ => localRate x i)
    rw [sum_const,nsmul_eq_mul] at b
    change (∑ i ∈ pivots f x, ∑ k ∈ cover W x i, avg (loss y e x i k)) ≤
      (sens f x:ℝ) * rate r y at b
    unfold score
    linarith only [l,b]
  have z := avgMono cond
  rw [avgConstMul,uniform] at z
  exact z

lemma lossHalf {r : ℕ} (hr : 0 < r) (size : m = 64*r*r) :
    avg (fun y : Cube m => rate r y) ≤ 1/2 := by
  have dm : (m:ℝ) = 64*r*r := by exact_mod_cast size
  have a : (1:ℝ) ≤ r := by exact_mod_cast hr
  have pos : (0:ℝ) < m := by rw [dm]; positivity
  simp only [rate,div_eq_mul_inv]
  rw [avgConstMul,avgMulConst,avgAdd,constAvg,← div_eq_mul_inv,← mul_div_assoc,
    div_le_iff₀ pos,dm]
  nlinarith only [mul_le_mul_of_nonneg_left (imbalance hr size) (Nat.cast_nonneg r),
    mul_le_mul_of_nonneg_right a (Nat.cast_nonneg r)]

lemma select [Nonempty α] {x : ℝ} (g : α → ℝ) (h : x ≤ avg g) : ∃ a, x ≤ g a := by
  have pos : (0:ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have b : ∑ _ : α, x ≤ ∑ a, g a := by
    rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]
    exact (le_div_iff₀ pos).mp h
  obtain ⟨a,_,ha⟩ := exists_le_of_sum_le univ_nonempty b
  exact ⟨a,ha⟩

end
end OMA.ServedioHash

open OMA.ServedioHash

theorem OMA.solution : OMA.R_monotone_influence_vs_sensitivity_R1_H2_R1_H3_R1.H2 := by
  intro n r f hr cert
  let m := 64*r*r
  have : NeZero m := ⟨by unfold m; positivity⟩
  choose W size force using cert
  have z := avgMono (retain (m:=m) f W size force)
  rw [avgMulConst,avgSub,constAvg,commute] at z
  have nn : 0 ≤ avg (fun x => (sens f x:ℝ)) :=
    div_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have bd : (1/2:ℝ) ≤ 1 - avg (fun y : Cube m => rate r y) := by
    linarith only [lossHalf (m:=m) hr rfl]
  obtain ⟨p,hp⟩ := select (fun p : MapTo n m => avg (fun y => (sens (minor f p) y:ℝ)))
    ((mul_le_mul_of_nonneg_right bd nn).trans z)
  refine ⟨p,?_⟩
  have card (s : ℕ) : Fintype.card (Cube s) = 2^s := by simp [Cube]
  simp only [avg,card,Nat.cast_pow,Nat.cast_ofNat] at hp
  change (∑ x, (sens f x:ℝ)) / (2:ℝ)^n ≤
    2 * ((∑ y, (sens (minor f p) y:ℝ)) / (2:ℝ)^m)
  linarith only [hp]
