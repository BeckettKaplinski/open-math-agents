import OMAStatements.S_arxiv_2505_05329_c2

namespace OMA.S_arxiv_2505_05329_c2

open Finset

variable {k : ℕ}

lemma image_sumset {G H : Type} [AddCommMonoid G] [AddCommMonoid H]
    [DecidableEq G] [DecidableEq H] (f : G →+ H) (V : Finset G) (h : ℕ) :
    (sumset V h).image f = sumset (V.image f) h := by
  induction h with
  | zero => simp [sumset]
  | succ h ih =>
    rw [sumset, sumset, ← ih]
    ext t
    simp only [mem_image, Prod.exists, mem_product]
    constructor
    · rintro ⟨_, ⟨x, y, ⟨hx, hy⟩, rfl⟩, rfl⟩
      exact ⟨f x, f y, ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩, (map_add f x y).symm⟩
    · rintro ⟨_, _, ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩, rfl⟩
      exact ⟨x + y, ⟨x, y, ⟨hx, hy⟩, rfl⟩, map_add f x y⟩

def projHom (d : LatticePoint k) (i : Fin k) : LatticePoint k →+ LatticePoint k where
  toFun := project d i
  map_zero' := by simp [project]
  map_add' x y := by
    simp only [project, Pi.add_apply, smul_add, add_smul]
    abel

lemma image_project (V : Finset (LatticePoint k)) (h : ℕ) (d : LatticePoint k) (i : Fin k) :
    (sumset V h).image (project d i) = sumset (V.image (project d i)) h :=
  image_sumset (projHom d i) V h

/- 在有限多个非零向量上同时取非零值的整数线性函数。
   增加一个向量时，选取它的一个非零坐标，再加上原函数的 t 倍。
   已处理的每个向量至多排除一个 t。 -/
lemma avoid_zero (S : Finset (LatticePoint k)) (hS : (0 : LatticePoint k) ∉ S) :
    ∃ f : LatticePoint k →+ ℤ, ∀ x ∈ S, f x ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert x S _ ih =>
    obtain ⟨f, hf⟩ := ih (fun h => hS (mem_insert_of_mem h))
    by_cases hx : f x ≠ 0
    · exact ⟨f, by simpa only [forall_mem_insert] using And.intro hx hf⟩
    have hnx : x ≠ 0 := fun e => hS (e ▸ mem_insert_self x S)
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra! h
      exact hnx (funext h)
    have hbad : (⋃ y ∈ (↑S : Set (LatticePoint k)), {t : ℤ | y i + t * f y = 0}).Finite := by
      refine S.finite_toSet.biUnion fun y hy => Set.Subsingleton.finite ?_
      intro a ha b hb
      change y i + a * f y = 0 at ha
      change y i + b * f y = 0 at hb
      exact mul_right_cancel₀ (hf y hy) (add_left_cancel (ha.trans hb.symm))
    obtain ⟨t, ht⟩ := hbad.exists_notMem
    let g : LatticePoint k →+ ℤ :=
      { toFun := fun y => y i + t * f y
        map_zero' := by simp
        map_add' := by intros; simp only [Pi.add_apply, map_add, mul_add]; abel }
    refine ⟨g, ?_⟩
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · change y i + t * f y ≠ 0
      simpa [not_ne_iff.mp hx] using hi
    · exact fun h => ht (Set.mem_iUnion₂.mpr ⟨y, hy, h⟩)

lemma separate (S : Finset (LatticePoint k)) :
    ∃ f : LatticePoint k →+ ℤ, Set.InjOn f (↑S : Set (LatticePoint k)) := by
  let D := (S ×ˢ S).image fun p => p.1 - p.2
  obtain ⟨f, hf⟩ := avoid_zero (D.erase 0) (notMem_erase _ _)
  refine ⟨f, ?_⟩
  intro x hx y hy he
  by_contra hxy
  have hm : x - y ∈ D := mem_image.mpr ⟨(x, y), mem_product.mpr ⟨hx, hy⟩, rfl⟩
  exact hf (x - y) (mem_erase.mpr ⟨sub_ne_zero.mpr hxy, hm⟩) (by rw [map_sub, he, sub_self])

lemma realize (V : Finset (LatticePoint k)) (hv : V.card = k) (h : ℕ) :
    ∃ A : Finset ℤ, A.card = k ∧ (sumset A h).card = (sumset V h).card := by
  obtain ⟨f, hf⟩ := separate (V ∪ sumset V h)
  refine ⟨V.image f, ?_, ?_⟩
  · exact (card_image_of_injOn (f := f) (s := V)
      (hf.mono (fun _ hx => mem_union_left _ hx))).trans hv
  · rw [← image_sumset]
    exact card_image_of_injOn (hf.mono (fun _ hx => mem_union_right _ hx))

lemma sound (h n : ℕ) (V : Finset (LatticePoint k)) {m : ℕ}
    (hm : m ∈ counts n V (sumset V h)) :
    ∃ A : Finset ℤ, A.card = k ∧ (sumset A h).card = m := by
  induction n generalizing V with
  | zero =>
    rw [counts] at hm
    split at hm
    · rename_i hv
      rw [mem_singleton] at hm
      exact hm.symm ▸ realize V hv h
    · exact (notMem_empty _ hm).elim
  | succ n ih =>
    rw [counts] at hm
    split at hm
    · rename_i hv
      rcases mem_insert.mp hm with rfl | hm
      · exact realize V hv h
      · obtain ⟨⟨d, i⟩, _, hp⟩ := mem_biUnion.mp hm
        rw [image_project] at hp
        exact ih _ hp
    · exact (notMem_empty _ hm).elim

/- 每次投影都消去一个坐标，并保持所有顶点的坐标总和相同。
   若顶点仍互异，则至少需要两个坐标。 -/
def inPlane (S : Finset (Fin k)) (c : ℤ) (V : Finset (LatticePoint k)) : Prop :=
  ∀ x ∈ V, (∀ j, j ∉ S → x j = 0) ∧ ∑ j, x j = c

lemma plane_sums {V : Finset (LatticePoint k)} {S : Finset (Fin k)} {c : ℤ}
    (hv : inPlane S c V) (h : ℕ) :
    inPlane S (h * c) (sumset V h) := by
  induction h with
  | zero =>
    intro x hx
    simp only [sumset, mem_singleton] at hx
    simp [hx]
  | succ h ih =>
    intro z hz
    rw [sumset] at hz
    obtain ⟨⟨x, y⟩, hm, rfl⟩ := mem_image.mp hz
    obtain ⟨hx, hy⟩ := mem_product.mp hm
    obtain ⟨hxs, hxc⟩ := hv x hx
    obtain ⟨hys, hyc⟩ := ih y hy
    constructor
    · intro j hj
      simp [hxs j hj, hys j hj]
    · simp only [Pi.add_apply, sum_add_distrib, hxc, hyc, Nat.cast_succ]
      ring

lemma plane_project {V : Finset (LatticePoint k)} {S : Finset (Fin k)} {c : ℤ}
    (hv : inPlane S c V) {d : LatticePoint k} (hs : ∀ j, j ∉ S → d j = 0)
    (hc : ∑ j, d j = 0) (i : Fin k) :
    inPlane (S.erase i) (d i * c) (V.image (project d i)) := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  obtain ⟨hxs, hxc⟩ := hv x hx
  constructor
  · intro j hj
    by_cases hji : j = i
    · simp [hji, project, zsmul_eq_mul, mul_comm]
    · have hj' : j ∉ S := fun h => hj (mem_erase.mpr ⟨hji, h⟩)
      simp [project, hxs j hj', hs j hj']
  · simp only [project, Pi.sub_apply, Pi.smul_apply]
    simp only [zsmul_eq_mul, Int.cast_id, sum_sub_distrib, ← mul_sum, hxc, hc, mul_zero, sub_zero]

lemma two_coords {V : Finset (LatticePoint k)} {S : Finset (Fin k)} {c : ℤ}
    (hv : inPlane S c V) (hV : 1 < V.card) : 2 ≤ S.card := by
  by_contra! h
  have hsub := Finset.card_le_one.mp (show S.card ≤ 1 by omega)
  obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp hV
  apply hne
  funext i
  by_cases hi : i ∈ S
  · have aux (z : LatticePoint k) (hz : z ∈ V) : z i = c := by
      rw [← (hv z hz).2]
      symm
      apply sum_eq_single_of_mem i (mem_univ _)
      intro j _ hji
      exact (hv z hz).1 j (fun hj => hji (hsub j hj i hi))
    exact (aux x hx).trans (aux y hy).symm
  · exact ((hv x hx).1 i hi).trans ((hv y hy).1 i hi).symm

/-- 若方向 d 在 f 的核中，投影后所有读数只乘以同一个非零整数。 -/
lemma project_card (f : LatticePoint k →+ ℤ) {d : LatticePoint k} {i : Fin k}
    (hd : f d = 0) (hi : d i ≠ 0) (X : Finset (LatticePoint k)) :
    ((X.image (project d i)).image f).card = (X.image f).card := by
  have he : (X.image (project d i)).image f =
      (X.image f).image (fun z => d i * z) := by
    rw [image_image, image_image]
    apply image_congr
    intro x _
    simp only [Function.comp_apply, project, map_sub, map_zsmul, hd]
    simp
  rw [he]
  exact card_image_of_injective _ (fun _ _ h => mul_left_cancel₀ hi h)

lemma current_count {V : Finset (LatticePoint k)} (hv : V.card = k)
    (X : Finset (LatticePoint k)) (n : ℕ) : X.card ∈ counts n V X := by
  cases n <;> simp [counts, hv]

/- 对任意目标读数 f，若它还合并了两个不同的和，就沿它们的差投影。
   这一步保持目标基数，并使剩余坐标数严格下降。 -/
lemma complete_counts (hk : 3 ≤ k) (h : ℕ) (f : LatticePoint k →+ ℤ)
    (n : ℕ) {S : Finset (Fin k)} {c : ℤ} {V : Finset (LatticePoint k)}
    (hp : inPlane S c V) (hv : V.card = k) (hf : (V.image f).card = k)
    (hs : S.card ≤ n + 2) :
    ((sumset V h).image f).card ∈ counts n V (sumset V h) := by
  induction n using Nat.strong_induction_on generalizing V S c with
  | h n ih =>
    by_cases hinj : Set.InjOn f (↑(sumset V h) : Set (LatticePoint k))
    · rw [card_image_of_injOn hinj]
      exact current_count hv _ _
    unfold Set.InjOn at hinj
    push Not at hinj
    obtain ⟨x, hx, y, hy, he, hne⟩ := hinj
    let d := x - y
    obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
      by_contra! hz
      exact hne (sub_eq_zero.mp (show x - y = 0 from funext hz))
    have hd : f d = 0 := by rw [show d = x - y from rfl, map_sub, he, sub_self]
    have hP : (d, i) ∈ pivots (sumset V h) := by
      exact mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_image.mpr ⟨(x, y), mem_product.mpr ⟨hx, hy⟩, rfl⟩, mem_univ i⟩, hi⟩
    obtain ⟨hxs, hxc⟩ := plane_sums hp h x hx
    obtain ⟨hys, hyc⟩ := plane_sums hp h y hy
    have hds : ∀ j, j ∉ S → d j = 0 := by
      intro j hj
      simp [d, hxs j hj, hys j hj]
    have hdc : ∑ j, d j = 0 := by
      simp only [d, Pi.sub_apply, sum_sub_distrib, hxc, hyc, sub_self]
    have hiS : i ∈ S := by
      by_contra hnot
      exact hi (hds i hnot)
    have hp' := plane_project hp hds hdc i
    have hf' := (project_card f hd hi V).trans hf
    have hv' : (V.image (project d i)).card = k :=
      le_antisymm (card_image_le.trans hv.le) (hf'.symm.le.trans card_image_le)
    have hmin := two_coords hp' (by omega)
    have herase := card_erase_of_mem hiS
    have hn : 0 < n := by omega
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have hrec := ih r (Nat.lt_succ_self _) hp' hv' hf' (by omega)
    rw [← image_project, project_card f hd hi] at hrec
    rw [counts, if_pos hv]
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨(d, i), hP, hrec⟩)

/-- 将第 i 个顶点送到给定整数 a i。 -/
def evaluateAt (a : Fin k → ℤ) : LatticePoint k →+ ℤ where
  toFun x := ∑ j, x j * a j
  map_zero' := by simp
  map_add' := by intros; simp [add_mul, sum_add_distrib]

lemma vertices_image (a : Fin k → ℤ) :
    (vertices k).image (evaluateAt a) = univ.image a := by
  rw [vertices, image_image]
  apply image_congr
  intro i _
  change (∑ j : Fin k, (if j = i then (1 : ℤ) else 0) * a j) = a i
  simp

lemma enumerate_set (A : Finset ℤ) (ha : A.card = k) :
    ∃ f : LatticePoint k →+ ℤ, (vertices k).image f = A := by
  let e : Fin k ≃ ↥A := (Fintype.equivFinOfCardEq (α := ↥A) (by simpa using ha)).symm
  refine ⟨evaluateAt (fun i => (e i : ℤ)), ?_⟩
  rw [vertices_image]
  ext x
  constructor
  · intro hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact (e i).property
  · intro hx
    exact mem_image.mpr ⟨e.symm ⟨x, hx⟩, mem_univ _, by simp⟩

lemma full_range (h k : ℕ) (hk : 3 ≤ k) (A : Finset ℤ) (ha : A.card = k) :
    (sumset A h).card ∈ counts (k - 2) (vertices k) (sumset (vertices k) h) := by
  obtain ⟨f, he⟩ := enumerate_set A ha
  have hf : ((vertices k).image f).card = k := by rw [he, ha]
  have hv : (vertices k).card = k := by
    refine le_antisymm ?_ (hf.symm.le.trans card_image_le)
    unfold vertices
    exact card_image_le.trans (by simp)
  have hp : inPlane univ 1 (vertices k) := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    simp
  have ht := complete_counts hk h f (k - 2) hp hv hf (by simp; omega)
  rwa [image_sumset, he] at ht

end OMA.S_arxiv_2505_05329_c2

open OMA.S_arxiv_2505_05329_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2505_05329_c2.main := by
  intro h k _ hk
  ext t
  constructor
  · rintro ⟨A, ha, rfl⟩
    exact full_range h k hk A ha
  · exact sound h (k - 2) (vertices k)
