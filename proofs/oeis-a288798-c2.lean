import OMAStatements.S_oeis_a288798_c2

open Finset Filter OMA.S_oeis_a288798_c2
namespace A288798
noncomputable section

def bad (N : ℕ) := (Icc 1 N).filter fun d => d.primeFactors.card < 5
def hit (p n : ℕ) : ℝ := if p ∣ n then 1 else 0

lemma hits (p N : ℕ) (hp : 0 < p) :
    ∑ n ∈ Icc 1 N, hit p n = ((N / p : ℕ) : ℝ) := by
  have h : #(Icc 1 (N / p)) = #((Icc 1 N).filter fun n => p ∣ n) := by
    apply card_bij (fun i _ => i * p)
    · intro i hi
      obtain ⟨h1,h2⟩ := mem_Icc.mp hi
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos h1 hp, (Nat.le_div_iff_mul_le hp).mp h2⟩,
        dvd_mul_left _ _⟩
    · intro i _ j _ h
      exact Nat.eq_of_mul_eq_mul_right hp h
    · intro n hn
      obtain ⟨hn, k, rfl⟩ := mem_filter.mp hn
      rw [mul_comm] at hn ⊢
      obtain ⟨hl,hu⟩ := mem_Icc.mp hn
      exact ⟨k, mem_Icc.mpr ⟨by by_contra! e; simp [show k = 0 by omega] at hl,
        (Nat.le_div_iff_mul_le hp).mpr hu⟩, rfl⟩
  simp only [hit, sum_boole, ← h, Nat.card_Icc, Nat.add_sub_cancel]

lemma bounds (p N : ℕ) (hp : 0 < p) :
    (N : ℝ) * (1 / p) - 1 ≤ ∑ n ∈ Icc 1 N, hit p n ∧
    ∑ n ∈ Icc 1 N, hit p n ≤ (N : ℝ) * (1 / p) := by
  rw [hits p N hp, ← mul_div_assoc, mul_one]
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  constructor
  · rw [sub_le_iff_le_add, div_le_iff₀ hp']
    exact_mod_cast (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (N / p)) |>.le
  · rw [le_div_iff₀ hp']
    exact_mod_cast Nat.div_mul_le_self N p

def score (P : Finset ℕ) (n : ℕ) := ∑ p ∈ P, hit p n
def mean (P : Finset ℕ) : ℝ := ∑ p ∈ P, (1 : ℝ) / p

lemma large (B : ℝ) : ∃ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p) ∧ B < mean P := by
  by_contra! h
  apply Nat.Primes.not_summable_one_div
  apply summable_of_sum_le (c := B) (by intro p; positivity)
  intro S
  have e := h (S.image (fun p : Nat.Primes => (p : ℕ))) (by
    intro p hp
    obtain ⟨q,_,rfl⟩ := mem_image.mp hp
    exact q.property)
  unfold mean at e
  rw [sum_image (by intro x _ y _ hxy; exact Subtype.ext hxy)] at e
  exact e

lemma variance (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) (N : ℕ) :
    ∑ n ∈ Icc 1 N, (score P n - mean P)^2 ≤
      N * mean P + 2 * mean P * P.card := by
  have hm : 0 ≤ mean P := by unfold mean; positivity
  have first : N * mean P - (P.card : ℝ) ≤ ∑ n ∈ Icc 1 N, score P n := by
    unfold score mean
    rw [sum_comm, mul_sum]
    have hc : (P.card : ℝ) = ∑ _p ∈ P, (1 : ℝ) := by simp
    rw [hc, ← sum_sub_distrib]
    exact sum_le_sum fun p h => (bounds p N (hp p h).pos).1
  have second : ∑ n ∈ Icc 1 N, (score P n)^2 ≤
      N * mean P + N * mean P * mean P := by
    unfold score
    simp only [sq, sum_mul, mul_sum]
    rw [sum_comm]
    conv_rhs =>
      arg 1
      rw [mean, mul_sum]
    conv_rhs =>
      arg 2
      rw [mean, mul_sum]
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro p hP
    rw [sum_comm, mul_sum, sum_mul]
    have he : (N : ℝ) * (1 / p) =
        ∑ q ∈ P, if p = q then (N : ℝ) * (1 / p) else 0 := by simp [hP]
    conv_rhs => arg 1; rw [he]
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro q hQ
    by_cases e : p = q
    · subst q
      rw [if_pos rfl]
      have hh : ∀ n, hit p n * hit p n = hit p n := by
        intro n; unfold hit; split <;> simp
      simp only [hh]
      exact (bounds p N (hp p hP).pos).2.trans (le_add_of_nonneg_right (by positivity))
    · rw [if_neg e, zero_add]
      have hh : ∀ n, hit q n * hit p n = hit (p*q) n := by
        intro n
        have iff : p*q ∣ n ↔ p ∣ n ∧ q ∣ n :=
          ⟨fun h => ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩,
           fun h => ((Nat.coprime_primes (hp p hP) (hp q hQ)).mpr e).mul_dvd_of_dvd_of_dvd h.1 h.2⟩
        unfold hit
        simp only [iff]
        by_cases a : p ∣ n <;> by_cases b : q ∣ n <;> simp [a,b]
      simp only [hh]
      apply (bounds (p*q) N (Nat.mul_pos (hp p hP).pos (hp q hQ).pos)).2.trans
      simp [one_div, mul_comm, mul_left_comm]
  simp_rw [show ∀ x : ℝ, (x - mean P)^2 = x^2 - 2 * mean P * x + (mean P)^2 by
    intro x; ring]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul,
    Nat.card_Icc, Nat.add_sub_cancel]
  linarith [mul_le_mul_of_nonneg_left first hm]

lemma sparse (δ : ℝ) (hd : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, ((bad N).card : ℝ) ≤ δ * N + C := by
  obtain ⟨P,hp,h⟩ := large (max 10 (4 / δ))
  obtain ⟨hm,hdm⟩ := max_lt_iff.mp h
  have hm0 : 0 < mean P := by linarith
  have hd4 := (div_lt_iff₀ hd).mp hdm
  refine ⟨δ * (2 * P.card), by positivity, fun N => ?_⟩
  have small : ∀ n ∈ bad N, score P n ≤ 5 := by
    intro n hn
    obtain ⟨hn,hb⟩ := mem_filter.mp hn
    have hn0 : n ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hn).1
    unfold score hit
    rw [sum_boole]
    have hsub : (P.filter fun p => p ∣ n) ⊆ n.primeFactors := by
      intro p h
      obtain ⟨h1,h2⟩ := mem_filter.mp h
      exact Nat.mem_primeFactors.mpr ⟨hp p h1,h2,hn0⟩
    exact_mod_cast (card_le_card hsub).trans hb.le
  have t : ((bad N).card : ℝ) * (mean P / 2)^2 ≤
      (N : ℝ) * mean P + 2 * mean P * P.card := by
    calc
      _ = ∑ _n ∈ bad N, (mean P / 2)^2 := by simp
      _ ≤ ∑ n ∈ bad N, (score P n - mean P)^2 := by
        apply sum_le_sum
        intro n hn
        nlinarith [small n hn]
      _ ≤ ∑ n ∈ Icc 1 N, (score P n - mean P)^2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
      _ ≤ _ := variance P hp N
  have u : ((bad N).card : ℝ) * mean P ≤ 4 * ((N : ℝ) + 2 * P.card) := by
    apply le_of_mul_le_mul_right _ hm0
    linarith
  apply le_of_mul_le_mul_right _ hm0
  linarith [mul_le_mul_of_nonneg_right hd4.le
    (show 0 ≤ (N : ℝ) + 2 * P.card by positivity)]

def holes (x N : ℕ) :=
  insert x (((bad N).image (fun d => x + d)) ∪ ((bad N).image (fun d => x - d)))

lemma holes_size (x N : ℕ) : (holes x N).card ≤ 2 * (bad N).card + 1 := by
  unfold holes
  apply (card_insert_le _ _).trans
  apply Nat.add_le_add_right
  apply (card_union_le _ _).trans
  rw [two_mul]
  exact Nat.add_le_add card_image_le card_image_le

lemma hole {x y N : ℕ} (hx : x ≤ N) (hy : y ≤ N)
    (h : (Nat.dist x y).primeFactors.card < 5) : y ∈ holes x N := by
  unfold holes
  by_cases e : y = x
  · exact mem_insert.mpr (.inl e)
  have hd : Nat.dist x y ∈ bad N := by
    apply mem_filter.mpr
    exact ⟨mem_Icc.mpr (by unfold Nat.dist; omega),h⟩
  apply mem_insert.mpr
  right
  apply mem_union.mpr
  rcases le_total x y with h'|h'
  · exact .inl (mem_image.mpr ⟨_,hd, by unfold Nat.dist; omega⟩)
  · exact .inr (mem_image.mpr ⟨_,hd, by unfold Nat.dist; omega⟩)

def options (n : ℕ) := {k : ℕ | 1 ≤ k ∧ k ∉ pre n ∧
   5 ≤ (Nat.dist (a n) k).primeFactors.card}

lemma step (n : ℕ) (hn : 1 ≤ n) : a (n+1) = sInf (options n) := by
  cases n with
  | zero => omega
  | succ n => simp [a, pre, options]

lemma valid (n : ℕ) (hn : 1 ≤ n) : a (n+1) ∈ options n := by
  rw [step n hn]
  apply Nat.sInf_mem
  obtain ⟨b,hb⟩ := (pre n).toFinset.finite_toSet.bddAbove
  let d := 2310 * (b+1)
  have hd : b < d := by unfold d; omega
  refine ⟨a n + d, by omega, ?_, ?_⟩
  · intro h
    have e : a n + d ≤ b := hb (List.mem_toFinset.mpr h)
    omega
  · rw [Nat.dist_eq_sub_of_le (by omega), Nat.add_sub_cancel_left]
    have sub : ({2,3,5,7,11} : Finset ℕ) ⊆ d.primeFactors := by
      intro p h
      have hBoth : Nat.Prime p ∧ p ∣ 2310 := by
        simp only [mem_insert, mem_singleton] at h
        rcases h with rfl|rfl|rfl|rfl|rfl <;> decide
      obtain ⟨h1,h2⟩ := hBoth
      exact Nat.mem_primeFactors.mpr ⟨h1, dvd_trans h2 (dvd_mul_right _ _), by omega⟩
    exact le_trans (by decide : 5 ≤ ({2,3,5,7,11} : Finset ℕ).card) (card_le_card sub)

lemma append_a (n : ℕ) : pre (n+1) = pre n ++ [a (n+1)] := by
  cases n with
  | zero => simp [pre,a]
  | succ n => rw [step _ (by omega)]; rfl

lemma occurs (k n : ℕ) : k ∈ pre n ↔ ∃ i, 1 ≤ i ∧ i ≤ n ∧ a i = k := by
  induction n with
  | zero => simp [pre]
  | succ n ih =>
    rw [append_a, List.mem_append, ih, List.mem_singleton]
    constructor
    · rintro (⟨i,h1,h2,h3⟩|h)
      · exact ⟨i,h1,by omega,h3⟩
      · exact ⟨_,by omega,le_rfl,h.symm⟩
    · rintro ⟨i,h1,h2,h3⟩
      by_cases e : i = n+1
      · subst i; exact .inr h3.symm
      · exact .inl ⟨i,h1,by omega,h3⟩

lemma pos (n : ℕ) (h : 1 ≤ n) : 1 ≤ a n := by
  rcases n with _|_|n
  · omega
  · simp [a,pre]
  · exact (valid (n+1) (by omega)).1

lemma uniq (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) (h : a i = a j) : i = j := by
  wlog e : i ≤ j generalizing i j
  · exact (this j i hj hi h.symm (by omega)).symm
  by_contra ne
  cases j with
  | zero => omega
  | succ j => exact (valid j (by omega)).2.1 ((occurs _ _).mpr ⟨i,hi,by omega,h⟩)

lemma skip_bad {i y : ℕ} (hi : 1 ≤ i) (hy : 1 ≤ y) (hu : y ∉ pre i)
    (hlt : y < a (i+1)) : (Nat.dist (a i) y).primeFactors.card < 5 := by
  by_contra! h
  rw [step i hi] at hlt
  exact hlt.not_ge (Nat.sInf_le (show y ∈ options i from ⟨hy,hu,h⟩))

lemma upper_count (n : ℕ) (hn : 1 ≤ n) (h : a n ≤ a (n+1)) :
    a (n+1) ≤ n+1 + (holes (a n) (a (n+1))).card := by
  have sub : Icc 1 (a (n+1)) ⊆ (pre (n+1)).toFinset ∪ holes (a n) (a (n+1)) := by
    intro y hy
    obtain ⟨h1,h2⟩ := mem_Icc.mp hy
    rw [mem_union, List.mem_toFinset, append_a, List.mem_append, List.mem_singleton]
    by_cases hu : y ∈ pre n ∨ y = a (n+1)
    · exact .inl hu
    push Not at hu
    exact .inr (hole h h2 (skip_bad hn h1 hu.1 (lt_of_le_of_ne h2 hu.2)))
  have len : ∀ k, (pre k).length = k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [append_a]; simp [ih]
  have e := (card_le_card sub).trans (card_union_le _ _)
  rw [Nat.card_Icc, Nat.add_sub_cancel] at e
  exact e.trans (Nat.add_le_add_right ((List.toFinset_card_le _).trans (len _).le) _)

lemma lower_count (n m M : ℕ) (hm : 1 ≤ m) (hu : m ∉ pre n)
    (hM : m ≤ M) (hb : ∀ i ∈ Icc 1 n, a i ≤ M) :
    n ≤ m + (holes m M).card := by
  let s := Icc 1 n
  let f := fun i => a (i+1) ≤ m
  have h1 : (s.filter f).card ≤ (Icc 1 m).card := by
    apply card_le_card_of_injOn (fun i => a (i+1))
    · intro i hi
      exact mem_Icc.mpr ⟨pos _ (by omega), (mem_filter.mp hi).2⟩
    · intro i _ j _ e
      exact Nat.succ.inj (uniq _ _ (by omega) (by omega) e)
  have h2 : (s.filter fun i => ¬ f i).card ≤ (holes m M).card := by
    apply card_le_card_of_injOn a
    · intro i hi
      obtain ⟨hi,he⟩ := mem_filter.mp hi
      obtain ⟨hl,hr⟩ := mem_Icc.mp hi
      apply hole hM (hb i hi)
      rw [Nat.dist_comm]
      apply skip_bad hl hm _ (lt_of_not_ge he)
      intro h
      obtain ⟨j,hj,hji,e⟩ := (occurs _ _).mp h
      exact hu ((occurs _ _).mpr ⟨j,hj,hji.trans hr,e⟩)
    · intro i hi j hj e
      exact uniq i j (mem_Icc.mp (mem_filter.mp hi).1).1
        (mem_Icc.mp (mem_filter.mp hj).1).1 e
  have e := Nat.add_le_add h1 h2
  rw [card_filter_add_card_filter_not, Nat.card_Icc, Nat.add_sub_cancel] at e
  simpa [s, Nat.card_Icc] using e

lemma thin (δ : ℝ) (hd : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x N : ℕ, ((holes x N).card : ℝ) ≤ δ * N + C := by
  obtain ⟨C,hC,H⟩ := sparse (δ/2) (by positivity)
  refine ⟨2*C+1,by positivity,fun x N => ?_⟩
  have e : ((holes x N).card : ℝ) ≤ 2 * (bad N).card + 1 := by
    exact_mod_cast holes_size x N
  linarith [H N]

variable {δ C : ℝ}

lemma upper (hd : 0 < δ) (hd' : δ ≤ 1/2) (hc : 0 ≤ C)
    (H : ∀ x N : ℕ, ((holes x N).card : ℝ) ≤ δ * N + C)
    (n : ℕ) (hn : 1 ≤ n) : (1-δ) * a n ≤ (n : ℝ) + C := by
  induction n, hn using Nat.le_induction with
  | base => simp [a,pre]; linarith
  | succ n hn ih =>
    push_cast
    rcases le_total (a n) (a (n+1)) with h|h
    · have e : (a (n+1) : ℝ) ≤ (n : ℝ) + 1 + (holes (a n) (a (n+1))).card := by
        exact_mod_cast upper_count n hn h
      linarith [H (a n) (a (n+1))]
    · have e : (a (n+1) : ℝ) ≤ a n := by exact_mod_cast h
      linarith [mul_le_mul_of_nonneg_left e (show 0 ≤ 1-δ by linarith)]

lemma estimates (hd : 0 < δ) (hd' : δ ≤ 1/2) (hc : 0 ≤ C)
    (H : ∀ x N : ℕ, ((holes x N).card : ℝ) ≤ δ * N + C)
    (n : ℕ) (hn : 1 ≤ n) :
    (a n : ℝ) ≤ n + 2*δ*n + 2*C ∧
    ∀ m : ℕ, 1 ≤ m → m ∉ pre n → (n : ℝ) ≤ m + 2*δ*n + 2*C := by
  have coarse (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) : (a i : ℝ) ≤ 2*n + 2*C := by
    have e : (i : ℝ) ≤ n := by exact_mod_cast hin
    nlinarith [upper hd hd' hc H i hi, show (0 : ℝ) ≤ a i by positivity]
  have aux (M : ℕ) (h : (M : ℝ) ≤ 2*n + 2*C) : δ*M + C ≤ 2*δ*n + 2*C := by
    linarith [mul_le_mul_of_nonneg_left h hd.le, mul_le_mul_of_nonneg_right hd' hc]
  constructor
  · linarith [upper hd hd' hc H n hn, aux _ (coarse n hn le_rfl)]
  intro m hm hu
  rcases le_total n m with e|e
  · exact le_trans (by exact_mod_cast e : (n : ℝ) ≤ m) (by
      have : 0 ≤ 2*δ*(n : ℝ) := by positivity
      linarith)
  obtain ⟨i,hi,hmax⟩ := exists_max_image (Icc 1 n) a ⟨n,mem_Icc.mpr ⟨hn,le_rfl⟩⟩
  let M := max m (a i)
  have hM : (M : ℝ) ≤ 2*n + 2*C := by
    unfold M
    rw [Nat.cast_max]
    apply max_le
    · have : (m : ℝ) ≤ n := by exact_mod_cast e
      linarith
    · exact coarse i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2
  have t : (n : ℝ) ≤ m + ((holes m M).card : ℝ) := by
    exact_mod_cast lower_count n m M hm hu (le_max_left _ _)
      (fun j hj => (hmax j hj).trans (le_max_right _ _))
  linarith [H m M, aux M hM]

lemma onto (m : ℕ) (hm : 1 ≤ m) : ∃ n, 1 ≤ n ∧ a n = m := by
  obtain ⟨C,hc,H⟩ := thin (1/4) (by norm_num)
  obtain ⟨n,hn⟩ := exists_nat_gt (2*(m : ℝ) + 4*C)
  have hn' : 1 ≤ n := by
    have : (0 : ℝ) < n := by linarith
    exact_mod_cast (show 0 < n by exact_mod_cast this)
  by_cases h : m ∈ pre n
  · obtain ⟨i,hi,_,e⟩ := (occurs _ _).mp h
    exact ⟨i,hi,e⟩
  linarith [(estimates (by norm_num) (by norm_num) hc H n hn').2 m hm h]

lemma asymptotic :
    Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (nhds 1) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  let d := min (1/4 : ℝ) (ε/4)
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ 1/2 := by unfold d; exact (min_le_left _ _).trans (by norm_num)
  have he' : 4*d ≤ ε := by linarith [show d ≤ ε/4 from min_le_right _ _]
  obtain ⟨C,hc,H⟩ := thin d hd
  obtain ⟨K,hK⟩ := exists_nat_gt ((2*C+1)/d)
  filter_upwards [eventually_ge_atTop K, eventually_ge_atTop 2] with n hn hn2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hbig := (div_lt_iff₀ hd).mp (hK.trans_le (by exact_mod_cast hn : (K : ℝ) ≤ n))
  have heu := mul_le_mul_of_nonneg_right he' hn0.le
  have high := (estimates hd hd' hc H n (by omega)).1
  have hu : a n ∉ pre (n-1) := by
    intro h
    obtain ⟨j,hj,hjn,e⟩ := (occurs _ _).mp h
    have := uniq j n hj (by omega) e
    omega
  have low := (estimates hd hd' hc H (n-1) (by omega)).2 _ (pos n (by omega)) hu
  rw [Nat.cast_sub (by omega), Nat.cast_one] at low
  rw [Real.dist_eq, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add,
    lt_div_iff₀ hn0, div_lt_iff₀ hn0]
  constructor <;> linarith

end
end A288798

theorem OMA.solution : type_of% @OMA.S_oeis_a288798_c2.main :=
  ⟨A288798.pos, A288798.uniq, A288798.onto, A288798.asymptotic⟩
