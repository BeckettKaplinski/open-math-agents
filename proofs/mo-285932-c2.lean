import OMAStatements.S_mo_285932_c2

open Finset MeasureTheory ProbabilityTheory

namespace CyclicTail

noncomputable section

variable {n k : ℕ} [NeZero n]

/- 每次展开 Z 都选取一条边 (i, i+d)。在两个顶点集上分别记录已经出现的下标。
   从每侧删去至多 s 个下标后，留下的长度 k 的窗口两两不交。 -/
def zone (k : ℕ) (x : ZMod n) : Finset (ZMod n) :=
  ((range k).image fun d : ℕ => x + (d : ZMod n)) ∪
  ((range k).image fun d : ℕ => x - (d : ZMod n))

def hood (k : ℕ) (A : Finset (ZMod n)) := A.biUnion (zone k)

omit [NeZero n] in
lemma hood_card (A : Finset (ZMod n)) :
    (hood k A).card ≤ A.card * (2 * k) := by
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _x ∈ A, 2 * k := by
      refine sum_le_sum fun x _ => ?_
      unfold zone
      apply (card_union_le _ _).trans
      simpa [two_mul] using Nat.add_le_add
        (card_image_le (s := range k) (f := fun d => x + (d : ZMod n)))
        (card_image_le (s := range k) (f := fun d => x - (d : ZMod n)))
    _ = _ := by simp

def Apart (k : ℕ) (G : Finset (ZMod n)) : Prop :=
  ∀ x ∈ G, ∀ y ∈ G, ∀ d ∈ range k, ∀ e ∈ range k,
    x + (d : ZMod n) = y + (e : ZMod n) → d = e

def Sparse (k s : ℕ) (A : Finset (ZMod n)) : Prop :=
  ∃ G ⊆ A, (A \ G).card ≤ s ∧ Apart k G

omit [NeZero n] in
lemma close_of_overlap {x y : ZMod n} {d e : ℕ} (hd : d ∈ range k) (he : e ∈ range k)
    (h : x + (d : ZMod n) = y + (e : ZMod n)) : x ∈ zone k y := by
  rw [mem_range] at hd he
  apply mem_union.mpr
  rcases le_total d e with hde | hed
  · left
    refine mem_image.mpr ⟨e - d, mem_range.mpr (by omega), ?_⟩
    rw [Nat.cast_sub hde, ← add_sub_assoc, ← h, add_sub_cancel_right]
  · right
    refine mem_image.mpr ⟨d - e, mem_range.mpr (by omega), ?_⟩
    rw [Nat.cast_sub hed, sub_sub_eq_add_sub, ← h, add_sub_cancel_right]

def bump (k : ℕ) (A B : Finset (ZMod n)) (i j : ZMod n) : ℕ :=
  if (i ∉ A ∧ i ∈ hood k A) ∨ (j ∉ B ∧ j ∈ hood k B) then 1 else 0

omit [NeZero n] in
lemma sparse_insert {s z : ℕ} {A : Finset (ZMod n)} {i : ZMod n}
    (h : Sparse k s A) (hk : k ≤ n) (hz : i ∉ A → i ∈ hood k A → z = 1) :
    Sparse k (s + z) (insert i A) := by
  obtain ⟨G, hG, hc, ha⟩ := h
  by_cases hi : i ∈ A
  · rw [insert_eq_of_mem hi]
    exact ⟨G, hG, by omega, ha⟩
  by_cases hn : i ∈ hood k A
  · refine ⟨G, hG.trans (subset_insert _ _), ?_, ha⟩
    have hs : insert i A \ G ⊆ insert i (A \ G) := by
      intro x hx
      simp only [mem_sdiff, mem_insert] at hx ⊢
      tauto
    rw [hz hi hn]
    exact (card_le_card hs).trans ((card_insert_le _ _).trans (by omega))
  refine ⟨insert i G, insert_subset_insert i hG, ?_, ?_⟩
  · have hs : insert i A \ insert i G ⊆ A \ G := by
      intro x hx
      simp only [mem_sdiff, mem_insert] at hx ⊢
      tauto
    exact (card_le_card hs).trans (by omega)
  intro x hx y hy d hd e he hxy
  rcases mem_insert.mp hx with rfl | hxg <;> rcases mem_insert.mp hy with rfl | hyg
  · have heq := congrArg ZMod.val (add_left_cancel hxy)
    rwa [ZMod.val_natCast_of_lt ((mem_range.mp hd).trans_le hk),
      ZMod.val_natCast_of_lt ((mem_range.mp he).trans_le hk)] at heq
  · exact (hn (mem_biUnion.mpr ⟨y, hG hyg, close_of_overlap hd he hxy⟩)).elim
  · exact (hn (mem_biUnion.mpr ⟨x, hG hxg, close_of_overlap he hd hxy.symm⟩)).elim
  · exact ha x hxg y hyg d hd e he hxy

def mark (A : Finset (ZMod n)) (i : ZMod n) : ℝ := if i ∈ A then 1 else 0

omit [NeZero n] in
lemma mark_nn (A : Finset (ZMod n)) (i : ZMod n) : 0 ≤ mark A i := by
  unfold mark
  split <;> norm_num

lemma sum_mark (A : Finset (ZMod n)) : ∑ i, mark A i = (A.card : ℝ) := by
  simp [mark]

omit [NeZero n] in
lemma sum_sparse {G : Finset (ZMod n)} (f : ℕ → ZMod n)
    (h : ∀ d ∈ range k, ∀ e ∈ range k, f d ∈ G → f e ∈ G → d = e) :
    ∑ d ∈ range k, mark G (f d) ≤ 1 := by
  by_cases he : ∃ d ∈ range k, f d ∈ G
  · obtain ⟨d, hd, hg⟩ := he
    rw [sum_eq_single_of_mem (f := fun x => mark G (f x)) d hd (fun e he hne =>
      if_neg (show f e ∉ G from fun hm => hne (h e he d hd hm hg)))]
    simp [mark, hg]
  · push Not at he
    rw [sum_eq_zero (fun d hd => show mark G (f d) = 0 from if_neg (he d hd))]
    norm_num

def edges (k : ℕ) (f : ZMod n → ZMod n → ℝ) : ℝ :=
  ∑ i, ∑ d ∈ range k, f i (i + (d : ZMod n))

lemma edges_swap (f : ZMod n → ZMod n → ℝ) :
    edges k f = ∑ j, ∑ d ∈ range k, f (j - (d : ZMod n)) j := by
  unfold edges
  rw [sum_comm, sum_comm (s := (univ : Finset (ZMod n))) (t := range k)]
  refine sum_congr rfl fun d _ => ?_
  exact Fintype.sum_equiv (Equiv.addRight (d : ZMod n)) _ _ fun i => by simp

lemma edges_mono {f g : ZMod n → ZMod n → ℝ} (h : ∀ i j, f i j ≤ g i j) :
    edges k f ≤ edges k g :=
  sum_le_sum fun i _ => sum_le_sum fun _ _ => h i _

lemma edges_add (f g : ZMod n → ZMod n → ℝ) :
    edges k (fun i j => f i j + g i j) = edges k f + edges k g := by
  simp only [edges, sum_add_distrib]

lemma edges_mul (a : ℝ) (f : ZMod n → ZMod n → ℝ) :
    edges k (fun i j => a * f i j) = a * edges k f := by
  simp only [edges, mul_sum]

lemma edges_left (A : Finset (ZMod n)) :
    edges k (fun i _ => mark A i) = (k : ℝ) * A.card := by
  simp [edges, ← mul_sum, sum_mark]

lemma edges_right (A : Finset (ZMod n)) :
    edges k (fun _ j => mark A j) = (k : ℝ) * A.card := by
  rw [edges_swap]
  simp [← mul_sum, sum_mark]

omit [NeZero n] in
lemma window_inj (hk : k ≤ n) (i : ZMod n) :
    Set.InjOn (fun d : ℕ => i + (d : ZMod n)) ↑(range k) := by
  intro d hd e he h
  have heq := congrArg ZMod.val (add_left_cancel h)
  rwa [ZMod.val_natCast_of_lt ((mem_range.mp hd).trans_le hk),
    ZMod.val_natCast_of_lt ((mem_range.mp he).trans_le hk)] at heq

lemma rect_le (A B : Finset (ZMod n)) (hk : k ≤ n) :
    edges k (fun i j => mark A i * mark B j) ≤ (A.card : ℝ) * B.card := by
  unfold edges
  rw [← sum_mark A, sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (mark_nn A i)
  rw [← sum_image (f := mark B) (window_inj hk i), ← sum_mark B]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => mark_nn B j

lemma rect_left {G : Finset (ZMod n)} (h : Apart k G) (B : Finset (ZMod n)) :
    edges k (fun i j => mark G i * mark B j) ≤ (B.card : ℝ) := by
  rw [edges_swap, ← sum_mark B]
  refine sum_le_sum fun j _ => ?_
  rw [← sum_mul]
  apply mul_le_of_le_one_left (mark_nn B j)
  refine sum_sparse (fun d : ℕ => j - (d : ZMod n)) fun d hd e he hx hy => ?_
  exact h _ hx _ hy d hd e he (by simp)

lemma rect_right {H : Finset (ZMod n)} (h : Apart k H) (A : Finset (ZMod n)) :
    edges k (fun i j => mark A i * mark H j) ≤ (A.card : ℝ) := by
  unfold edges
  rw [← sum_mark A]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sum]
  apply mul_le_of_le_one_right (mark_nn A i)
  refine sum_sparse (fun d : ℕ => i + (d : ZMod n)) fun d hd e he hx hy => ?_
  exact h _ hy _ hx d hd e he (by abel)

lemma old_edges {r b : ℕ} {A B : Finset (ZMod n)} (hk : k ≤ n)
    (ca : A.card ≤ r) (cb : B.card ≤ r) (sa : Sparse k b A) (sb : Sparse k b B) :
    edges k (fun i j => mark A i * mark B j) ≤ 2 * r + (b : ℝ)^2 := by
  obtain ⟨G, _, cg, hg⟩ := sa
  obtain ⟨H, _, ch, hh⟩ := sb
  calc
    _ ≤ edges k (fun i j => mark G i * mark B j + mark A i * mark H j +
          mark (A \ G) i * mark (B \ H) j) := by
      apply edges_mono
      intro i j
      by_cases hi : i ∈ A <;> by_cases hj : j ∈ B <;>
        by_cases hx : i ∈ G <;> by_cases hy : j ∈ H <;>
        norm_num [mark, hi, hj, hx, hy]
    _ ≤ (B.card : ℝ) + A.card + ((A \ G).card : ℝ) * (B \ H).card := by
      rw [edges_add, edges_add]
      exact add_le_add (add_le_add (rect_left hg B) (rect_right hh A)) (rect_le _ _ hk)
    _ ≤ _ := by
      rw [two_mul, sq]
      gcongr


/- 已知 A、B 中的变量都取 1 时，新边需要额外满足的概率为 cost。
   如果新下标靠近同侧已选下标，就给这一步乘上权重 L。 -/
def cost (p : ℝ) (A B : Finset (ZMod n)) (i j : ZMod n) : ℝ :=
  (if i ∈ A then 1 else p) * (if j ∈ B then 1 else p)

omit [NeZero n] in
lemma cost_le {p L : ℝ} (hp : 0 ≤ p) (hL : 1 ≤ L) (A B : Finset (ZMod n))
    (i j : ZMod n) :
    cost p A B i j * L ^ bump k A B i j ≤
      p^2 + L * p * (mark A i + mark B j) +
        L * p^2 * (mark (hood k A) i + mark (hood k B) j) + mark A i * mark B j := by
  have hL0 : 0 ≤ L := by linarith
  by_cases hi : i ∈ A <;> by_cases hj : j ∈ B <;>
    by_cases hu : i ∈ hood k A <;> by_cases hv : j ∈ hood k B <;>
    simp [cost, bump, mark, hi, hj, hu, hv] <;>
    nlinarith only [sq_nonneg p, hp, mul_nonneg hL0 hp, mul_nonneg hL0 (sq_nonneg p),
      mul_le_mul_of_nonneg_right hL hp]

lemma edges_const (p : ℝ) :
    edges (n := n) k (fun _ _ => p) = (n : ℝ) * (k * p) := by
  simp [edges, ZMod.card]

lemma weighted {r b : ℕ} {A B : Finset (ZMod n)} (hk : k ≤ n) (hk0 : 0 < k)
    (ca : A.card ≤ r) (cb : B.card ≤ r) (sa : Sparse k b A) (sb : Sparse k b B)
    {L : ℝ} (hL : 1 ≤ L) :
    edges k (fun i j => cost (1 / k) A B i j * L ^ bump k A B i j) ≤
      (n : ℝ) / k + 2 * r + (b : ℝ)^2 + 6 * r * L := by
  let p : ℝ := 1 / k
  have hp : 0 ≤ p := by unfold p; positivity
  have hL0 : 0 ≤ L := by linarith
  have ha : ((hood k A).card : ℝ) ≤ (r : ℝ) * (2 * k) := by
    exact_mod_cast (hood_card A).trans (Nat.mul_le_mul_right _ ca)
  have hb : ((hood k B).card : ℝ) ≤ (r : ℝ) * (2 * k) := by
    exact_mod_cast (hood_card B).trans (Nat.mul_le_mul_right _ cb)
  apply (edges_mono (k := k) (cost_le (k := k) hp hL A B)).trans
  rw [edges_add, edges_add, edges_add, edges_const, edges_mul, edges_add,
    edges_left, edges_right, edges_mul, edges_add, edges_left, edges_right]
  calc
    _ ≤ (n : ℝ) * (k * p^2) + L * p * (k * (r : ℝ) + k * (r : ℝ)) +
        L * p^2 * (k * ((r : ℝ) * (2 * k)) + k * ((r : ℝ) * (2 * k))) +
        (2 * r + (b : ℝ)^2) := by
      apply add_le_add _ (old_edges hk ca cb sa sb)
      gcongr
    _ = _ := by
      have hk' : (0 : ℝ) < k := by exact_mod_cast hk0
      unfold p
      field_simp
      ring


variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X Y : ZMod n → Ω → ℝ} {t : ℝ}

def hit (X Y : ZMod n → Ω → ℝ) (A B : Finset (ZMod n)) : Set Ω :=
  {ω | (∀ i ∈ A, X i ω = 1) ∧ (∀ j ∈ B, Y j ω = 1)}

def large (k : ℕ) (X Y : ZMod n → Ω → ℝ) (t : ℝ) : Set Ω :=
  {ω | t ≤ ∑ i, X i ω * ∑ d ∈ range k, Y (i + (d : ZMod n)) ω}

omit [NeZero n] [MeasurableSpace Ω] in
lemma hit_eq (A B : Finset (ZMod n)) :
    hit X Y A B = ⋂ u ∈ A.disjSum B, (Sum.elim X Y u) ⁻¹' {1} := by
  ext ω
  simp only [hit, Set.mem_ofPred_eq, Set.mem_iInter]
  constructor
  · rintro ⟨hx, hy⟩ (i | j) hu
    · exact hx i (inl_mem_disjSum.mp hu)
    · exact hy j (inr_mem_disjSum.mp hu)
  · exact fun h => ⟨fun i hi => h (.inl i) (inl_mem_disjSum.mpr hi),
      fun j hj => h (.inr j) (inr_mem_disjSum.mpr hj)⟩

omit [NeZero n] in
lemma hit_meas (mx : ∀ i, Measurable (X i)) (my : ∀ j, Measurable (Y j))
    (A B : Finset (ZMod n)) : MeasurableSet (hit X Y A B) := by
  rw [hit_eq]
  refine MeasurableSet.biInter (A.disjSum B).countable_toSet ?_
  rintro (i | j) _
  · exact mx i (measurableSet_singleton _)
  · exact my j (measurableSet_singleton _)

omit [NeZero n] [IsProbabilityMeasure P] in
lemma hit_prob {p : ℝ} (hp : 0 ≤ p)
    (px : ∀ i, P (X i ⁻¹' {1}) = ENNReal.ofReal p)
    (py : ∀ j, P (Y j ⁻¹' {1}) = ENNReal.ofReal p)
    (hi : iIndepFun (fun u : ZMod n ⊕ ZMod n => Sum.elim X Y u) P)
    (A B : Finset (ZMod n)) :
    P.real (hit X Y A B) = p^(A.card + B.card) := by
  have h : ∀ u : ZMod n ⊕ ZMod n, P (Sum.elim X Y u ⁻¹' {1}) = ENNReal.ofReal p := by
    rintro (i | j)
    · exact px i
    · exact py j
  rw [measureReal_def, hit_eq, hi.measure_inter_preimage_eq_mul (A.disjSum B)
    (sets := fun _ => {1}) (fun _ _ => measurableSet_singleton _)]
  simp [h, ENNReal.toReal_ofReal hp]

omit [NeZero n] [IsProbabilityMeasure P] in
lemma hit_more {p : ℝ}
    (law : ∀ A B, P.real (hit X Y A B) = p^(A.card + B.card))
    (A B : Finset (ZMod n)) (i j : ZMod n) :
    P.real (hit X Y (insert i A) (insert j B)) =
      P.real (hit X Y A B) * cost p A B i j := by
  rw [law, law]
  by_cases hx : i ∈ A <;> by_cases hy : j ∈ B <;>
    simp [cost, hx, hy, pow_add] <;> ring

lemma large_meas (mx : ∀ i, Measurable (X i)) (my : ∀ j, Measurable (Y j)) :
    MeasurableSet (large k X Y t) := by
  unfold large
  exact measurableSet_le measurable_const (by fun_prop)

omit [MeasurableSpace Ω] in
lemma expand_point (bx : ∀ i ω, X i ω = 0 ∨ X i ω = 1)
    (by' : ∀ j ω, Y j ω = 0 ∨ Y j ω = 1)
    (A B : Finset (ZMod n)) (ω : Ω) :
    (large k X Y t ∩ hit X Y A B).indicator (fun _ => t) ω ≤
      ∑ i, ∑ d ∈ range k,
        (large k X Y t ∩ hit X Y (insert i A) (insert (i + (d : ZMod n)) B)).indicator
          (fun _ => (1 : ℝ)) ω := by
  by_cases h : ω ∈ large k X Y t ∩ hit X Y A B
  · rw [Set.indicator_of_mem h]
    obtain ⟨ht, ha, hb⟩ := h
    apply le_trans (show t ≤ ∑ i, X i ω * ∑ d ∈ range k, Y (i + (d : ZMod n)) ω from ht)
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun d _ => ?_
    generalize i + (d : ZMod n) = j
    rcases bx i ω with hx | hx <;> rcases by' j ω with hy | hy <;>
      simp [Set.indicator, ht, hit, hx, hy]
    rw [if_pos ⟨ha, hb⟩]
  · rw [Set.indicator_of_notMem h]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      Set.indicator_nonneg (fun _ _ => zero_le_one) _


lemma expand_prob (P : Measure Ω) [IsProbabilityMeasure P]
    (mx : ∀ i, Measurable (X i)) (my : ∀ j, Measurable (Y j))
    (bx : ∀ i ω, X i ω = 0 ∨ X i ω = 1) (by' : ∀ j ω, Y j ω = 0 ∨ Y j ω = 1)
    (A B : Finset (ZMod n)) :
    t * P.real (large k X Y t ∩ hit X Y A B) ≤
      edges k (fun i j => P.real (large k X Y t ∩ hit X Y (insert i A) (insert j B))) := by
  let S := fun C D => large k X Y t ∩ hit X Y C D
  have ms : ∀ C D, MeasurableSet (S C D) :=
    fun C D => (large_meas mx my).inter (hit_meas mx my C D)
  let f := fun (i : ZMod n) (d : ℕ) =>
    (S (insert i A) (insert (i + (d : ZMod n)) B)).indicator (fun _ => (1 : ℝ))
  have hf (i : ZMod n) (d : ℕ) : Integrable (f i d) P :=
    (integrable_const _).indicator (ms _ _)
  have hg (i : ZMod n) : Integrable (fun ω => ∑ d ∈ range k, f i d ω) P :=
    integrable_finsetSum _ fun d _ => hf i d
  calc
    _ = ∫ ω, (S A B).indicator (fun _ => t) ω ∂P := by
      rw [integral_indicator_const t (ms A B), smul_eq_mul, mul_comm]
    _ ≤ ∫ ω, ∑ i, ∑ d ∈ range k, f i d ω ∂P :=
      integral_mono ((integrable_const _).indicator (ms A B))
        (integrable_finsetSum _ fun i _ => hg i) (expand_point bx by' A B)
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ => hg i)]
      refine sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ (fun d _ => hf i d)]
      refine sum_congr rfl fun d _ => ?_
      unfold f
      rw [integral_indicator_const _ (ms _ _), smul_eq_mul, mul_one]

/- 递推的两个系数分别来自不加权和加权的计数。第二项在累计 b 次靠近
   时达到 1，可以停止展开。 -/
lemma combine {r b : ℕ} (hk : k ≤ n) (hk0 : 0 < k) {L : ℝ} (hL : 1 ≤ L)
    (ht : 0 < t) (budget : (n : ℝ) / k + 2 * r + (b : ℝ)^2 + 6 * r * L ≤ t)
    {A B : Finset (ZMod n)} (ca : A.card ≤ r) (cb : B.card ≤ r)
    (sa : Sparse k b A) (sb : Sparse k b B)
    (w u v : ℝ) (hw : 0 ≤ w) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    edges k (fun i j => w * cost (1 / k) A B i j * (u + v * L ^ bump k A B i j)) ≤
      t * (w * (u * (((n : ℝ) / k + 8 * r + (b : ℝ)^2) / t) + v)) := by
  have plain : edges k (cost (1 / k) A B) ≤ (n : ℝ) / k + 8 * r + (b : ℝ)^2 := by
    have h := weighted hk hk0 ca cb sa sb (L := 1) le_rfl
    simp only [one_pow, mul_one] at h
    linarith
  have tilted := (weighted hk hk0 ca cb sa sb hL).trans budget
  calc
    _ = edges k (fun i j => (w * u) * cost (1 / k) A B i j +
          (w * v) * (cost (1 / k) A B i j * L ^ bump k A B i j)) := by
      congr 1
      funext i j
      ring
    _ ≤ w * u * ((n : ℝ) / k + 8 * r + (b : ℝ)^2) + w * v * t := by
      rw [edges_add, edges_mul, edges_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left plain (mul_nonneg hw hu))
        (mul_le_mul_of_nonneg_left tilted (mul_nonneg hw hv))
    _ = _ := by field_simp


omit [NeZero n] in
lemma sparse_mono {s b : ℕ} {A : Finset (ZMod n)} (h : Sparse k s A) (hs : s ≤ b) :
    Sparse k b A := by
  obtain ⟨G, hg, hc, ha⟩ := h
  exact ⟨G, hg, hc.trans hs, ha⟩

lemma iterate_bound {r b : ℕ} (hk : k ≤ n) (hk0 : 0 < k) {L : ℝ} (hL : 1 ≤ L)
    (ht : 0 < t) (budget : (n : ℝ) / k + 2 * r + (b : ℝ)^2 + 6 * r * L ≤ t)
    (F W : Finset (ZMod n) → Finset (ZMod n) → ℝ)
    (nw : ∀ A B, 0 ≤ W A B) (sub : ∀ A B, F A B ≤ W A B)
    (step : ∀ A B, t * F A B ≤ edges k (fun i j => F (insert i A) (insert j B)))
    (more : ∀ A B i j, W (insert i A) (insert j B) = W A B * cost (1 / k) A B i j) :
    let q := ((n : ℝ) / k + 8 * r + (b : ℝ)^2) / t
    ∀ (d s : ℕ) (A B : Finset (ZMod n)), A.card + d ≤ r → B.card + d ≤ r →
      Sparse k s A → Sparse k s B → F A B ≤ W A B * (q^d + L^s / L^b) := by
  intro q
  have hL0 : 0 < L := by linarith
  have hq : 0 ≤ q := by unfold q; positivity
  intro d
  induction d with
  | zero =>
    intro s A B _ _ _ _
    apply (sub A B).trans
    rw [pow_zero]
    exact le_mul_of_one_le_right (nw A B) (le_add_of_nonneg_right (by positivity))
  | succ d ih =>
    intro s A B ca cb sa sb
    by_cases hs : b ≤ s
    · apply (sub A B).trans
      apply le_mul_of_one_le_right (nw A B)
      apply le_add_of_nonneg_of_le (by positivity)
      exact (one_le_div (by positivity : 0 < L^b)).mpr (pow_le_pow_right₀ hL hs)
    have ha := sparse_mono sa (le_of_not_ge hs)
    have hb := sparse_mono sb (le_of_not_ge hs)
    apply le_of_mul_le_mul_left _ ht
    rw [pow_succ]
    apply (step A B).trans
    refine le_trans ?_ (combine hk hk0 hL ht budget (by omega) (by omega) ha hb
      (W A B) (q^d) (L^s / L^b) (nw A B) (by positivity) (by positivity))
    apply edges_mono
    intro i j
    have ha' : Sparse k (s + bump k A B i j) (insert i A) := by
      apply sparse_insert sa hk
      exact fun h₁ h₂ => if_pos (Or.inl ⟨h₁, h₂⟩)
    have hb' : Sparse k (s + bump k A B i j) (insert j B) := by
      apply sparse_insert sb hk
      exact fun h₁ h₂ => if_pos (Or.inr ⟨h₁, h₂⟩)
    apply (ih _ _ _ (by have := card_insert_le i A; omega)
      (by have := card_insert_le j B; omega) ha' hb').trans
    rw [more, pow_add, mul_div_right_comm]

lemma upper (mx : ∀ i, Measurable (X i)) (my : ∀ j, Measurable (Y j))
    (bx : ∀ i ω, X i ω = 0 ∨ X i ω = 1) (by' : ∀ j ω, Y j ω = 0 ∨ Y j ω = 1)
    (law : ∀ A B, P.real (hit X Y A B) = (1 / (k : ℝ))^(A.card + B.card))
    (hk : k ≤ n) (hk0 : 0 < k) (ht : 0 < t)
    (r b : ℕ) (L : ℝ) (hL : 1 ≤ L)
    (budget : (n : ℝ) / k + 2 * r + (b : ℝ)^2 + 6 * r * L ≤ t) :
    P.real (large k X Y t) ≤
      (((n : ℝ) / k + 8 * r + (b : ℝ)^2) / t)^r + (1 / L)^b := by
  have empty : Sparse (n := n) k 0 ∅ := ⟨∅, by simp [Apart]⟩
  have h := iterate_bound hk hk0 hL ht budget
    (fun A B => P.real (large k X Y t ∩ hit X Y A B))
    (fun A B => P.real (hit X Y A B)) (fun _ _ => measureReal_nonneg)
    (fun _ _ => measureReal_mono Set.inter_subset_right)
    (expand_prob P mx my bx by') (hit_more law)
    r 0 ∅ ∅ (by simp) (by simp) empty empty
  simpa [hit, div_pow] using h


/- 下界取 X 的 [0,a) 和 Y 的 [a,2a)。每一个所选的 X 窗口都覆盖整段 Y。 -/
omit [NeZero n] in
lemma cast_card (S : Finset ℕ) (h : ∀ d ∈ S, d < n) :
    (S.image fun d : ℕ => (d : ZMod n)).card = S.card := by
  apply card_image_of_injOn
  intro d hd e he hde
  have heq := congrArg ZMod.val hde
  rwa [ZMod.val_natCast_of_lt (h d hd), ZMod.val_natCast_of_lt (h e he)] at heq

lemma lower (bx : ∀ i ω, X i ω = 0 ∨ X i ω = 1) (by' : ∀ j ω, Y j ω = 0 ∨ Y j ω = 1)
    (law : ∀ A B, P.real (hit X Y A B) = (1 / (k : ℝ))^(A.card + B.card))
    (hk : k ≤ n) (a : ℕ) (ha : 2 * a ≤ k) (ht : t ≤ (a : ℝ)^2) :
    (1 / (k : ℝ))^(2 * a) ≤ P.real (large k X Y t) := by
  let A := (range a).image fun d : ℕ => (d : ZMod n)
  let B := (Ico a (a + a)).image fun d : ℕ => (d : ZMod n)
  have ca : A.card = a := by
    unfold A
    rw [cast_card _ (by intro d hd; rw [mem_range] at hd; omega), card_range]
  have cb : B.card = a := by
    unfold B
    rw [cast_card _ (by intro d hd; rw [mem_Ico] at hd; omega), Nat.card_Ico]
    omega
  have cover (i : ZMod n) (hi : i ∈ A) :
      B ⊆ (range k).image (fun d : ℕ => i + (d : ZMod n)) := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
    intro j hj
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hj
    rw [mem_range] at hx
    rw [mem_Ico] at hy
    refine mem_image.mpr ⟨y - x, mem_range.mpr (by omega), ?_⟩
    rw [← Nat.cast_add, Nat.add_sub_of_le (by omega)]
  have hab : P.real (hit X Y A B) = (1 / (k : ℝ))^(2 * a) := by
    rw [law, ca, cb, two_mul]
  rw [← hab]
  refine measureReal_mono ?_
  rintro ω ⟨hx, hy⟩
  have nx (i) : 0 ≤ X i ω := by rcases bx i ω with h | h <;> simp [h]
  have ny (j) : 0 ≤ Y j ω := by rcases by' j ω with h | h <;> simp [h]
  change t ≤ ∑ i, X i ω * ∑ d ∈ range k, Y (i + (d : ZMod n)) ω
  calc
    t ≤ (a : ℝ)^2 := ht
    _ = ∑ _i ∈ A, (a : ℝ) := by simp [ca, sq]
    _ ≤ ∑ i ∈ A, X i ω * ∑ d ∈ range k, Y (i + (d : ZMod n)) ω := by
      refine sum_le_sum fun i hi => ?_
      rw [hx i hi, one_mul, ← sum_image (f := fun j => Y j ω) (window_inj hk i)]
      have hsum : ∑ j ∈ B, Y j ω = (a : ℝ) := by
        rw [sum_congr rfl (fun j hj => hy j hj)]
        simp [cb]
      rw [← hsum]
      exact sum_le_sum_of_subset_of_nonneg (cover i hi) fun j _ _ => ny j
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
      mul_nonneg (nx i) (sum_nonneg fun _ _ => ny _)

end

end CyclicTail

open CyclicTail

theorem OMA.solution : type_of% @OMA.S_mo_285932_c2.main := by
  intro Ω m P hP n k hn hk0 hk X Y mx my bx by' px py hi ε hε
  have hn0 : 0 < n := hk0.trans_le hk
  have ht : 0 < (1 + ε) * ((n : ℝ) / k) := by positivity
  have law := hit_prob (p := 1 / (k : ℝ)) (by positivity) px py hi
  exact ⟨upper mx my bx by' law hk hk0 ht, lower bx by' law hk⟩

