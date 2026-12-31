import OMAStatements.S_oeis_a122722_c2

open OMA.S_oeis_a122722_c2

namespace ProductExample

/-- 每个三元组依次列出生成树三个行顶点的邻居。 -/
def trees : List (Cell 6) :=
  [ ![{1}, {2}, {0,1,2,3,4,5}],
    ![{1}, {2,5}, {0,1,3,4,5}],
    ![{1}, {2,4,5}, {0,1,3,4}],
    ![{1}, {1,2,4,5}, {0,1,3}],
    ![{1,2}, {2}, {0,2,3,4,5}],
    ![{1,2}, {2,5}, {0,3,4,5}],
    ![{1,2}, {2,4,5}, {0,3,4}],
    ![{1,2,5}, {5}, {0,3,4,5}],
    ![{0}, {0,1,2,4,5}, {0,3}],
    ![{0}, {0,1,2,3,4,5}, {3}],
    ![{0,1}, {1,2,4,5}, {0,3}],
    ![{0,1}, {1,2,3,4,5}, {3}],
    ![{0,1,2}, {4,5}, {0,3,4}],
    ![{0,1,2}, {2,4,5}, {0,3}],
    ![{0,1,2}, {2,3,4,5}, {3}],
    ![{0,1,2,5}, {5}, {0,3,4}],
    ![{0,1,2,3}, {4,5}, {3,4}],
    ![{0,1,2,3}, {3,4,5}, {3}],
    ![{0,1,2,3,5}, {5}, {3,4}],
    ![{0,1,2,3,4}, {4,5}, {4}],
    ![{0,1,2,3,4,5}, {5}, {4}] ]

def triangulation : Finset (Cell 6) := trees.toFinset

private instance {n : ℕ} (T : Cell n) : Decidable (IsTree T) := by
  unfold IsTree
  infer_instance

private instance {n : ℕ} (T U : Cell n) (i j : Fin 3) :
    Decidable (circuit4 T U i j) := by
  unfold circuit4
  infer_instance

private instance {n : ℕ} (T U : Cell n) (i j k : Fin 3) :
    Decidable (circuit6 T U i j k) := by
  unfold circuit6
  infer_instance

private instance {n : ℕ} (T U : Cell n) : Decidable (Compatible T U) := by
  unfold Compatible
  infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem valid : IsTriangulation triangulation := by
  unfold IsTriangulation triangulation
  simp only [List.mem_toFinset]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.toFinset_card_of_nodup (by decide +kernel : trees.Nodup)]
    rfl
  · have ht : trees.all (fun t => decide (IsTree t)) = true := by decide +kernel
    simpa only [List.all_eq_true, decide_eq_true_eq] using ht
  · have hc : trees.all (fun t => trees.all (fun u => decide (Compatible t u))) = true := by
      decide +kernel
    simpa only [List.all_eq_true, decide_eq_true_eq] using hc

/-- 在某个下表面上，矩形的一条对角线的两个端点都出现，
而另一条对角线至少缺少指定的这个端点。 -/
abbrev Diagonal (i j : Fin 3) (a b : Fin 6) : Prop :=
  ∃ T ∈ trees, a ∈ T i ∧ b ∈ T j ∧ b ∉ T i

set_option maxHeartbeats 1000000 in
theorem nonregular : ¬ IsRegular triangulation := by
  rintro ⟨h, lower⟩
  have cmp (i j : Fin 3) (a b : Fin 6) (d : Diagonal i j a b) :
      h i a - h j a < h i b - h j b := by
    obtain ⟨T, hT, ha, hb, hm⟩ := d
    obtain ⟨x, y, hs⟩ := lower T (List.mem_toFinset.mpr hT)
    have hlt : x i + y b < h i b :=
      lt_of_le_of_ne (hs i b).1 (fun he => hm ((hs i b).2.mp he))
    linarith only [hlt, (hs i a).2.mpr ha, (hs j b).2.mpr hb, (hs j a).1]
  -- 每对行用三个比较，左侧遍历偶数列，右侧遍历奇数列。
  -- 沿三行循环相加后，每一列的高度差之和都为零。
  linarith only [
    cmp 0 1 0 1 (by decide +kernel), cmp 0 1 2 3 (by decide +kernel),
    cmp 0 1 4 5 (by decide +kernel), cmp 1 2 2 5 (by decide +kernel),
    cmp 1 2 4 1 (by decide +kernel), cmp 1 2 0 3 (by decide +kernel),
    cmp 2 0 4 3 (by decide +kernel), cmp 2 0 0 5 (by decide +kernel),
    cmp 2 0 2 1 (by decide +kernel)]

/-- 正则剖分构成真子集，无需枚举所有剖分。 -/
theorem strict_count : A011555 5 < A122722 6 := by
  unfold A011555 A122722
  apply Set.ncard_lt_ncard
  · refine ⟨fun _ h => h.1, ?_⟩
    intro incl
    have hmem : triangulation ∈ {S : Finset (Cell 6) | IsTriangulation S} := valid
    exact nonregular (incl hmem).2
  · exact Set.toFinite _

/-- 第一式印出的下标也有独立的反例。边长 1 时，没有向下的单位三角形。 -/
theorem first_fails : ¬ (∀ n : ℕ, 1 ≤ n →
    A122722 n = n.factorial * A273464 n (n * (n + 1) / 2)) := by
  have hz : A273464 1 1 = 0 := by
    have hempty : {L : Finset (Pos 1 × Pos 1) | IsTiling 1 L} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro L hL
      obtain ⟨hc, hl, _⟩ := hL
      obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < L.card by omega)
      have bad := (hl e he).1
      omega
    unfold A273464
    rw [hempty, Set.ncard_empty]
  have hp : 0 < A122722 1 := by
    unfold A122722
    apply (Set.ncard_pos (Set.toFinite _)).mpr
    refine ⟨{![{0}, {0}, {0}]}, ?_⟩
    change IsTriangulation ({![{0}, {0}, {0}]} : Finset (Cell 1))
    unfold IsTriangulation
    decide +kernel
  intro h
  have h1 : A122722 1 = 1 * A273464 1 1 := h 1 le_rfl
  rw [hz, mul_zero] at h1
  exact hp.ne' h1

end ProductExample

/-- 第二式在 n = 6 失败。即使把第一式的下标改为行末列，这个反证仍成立。 -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a122722_c2.main) := by
  intro h
  exact ProductExample.strict_count.ne (h.2 6 (by decide)).symm
