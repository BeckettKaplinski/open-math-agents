import OMAStatements.S_mo_389328_c2

open OMA.S_mo_389328_c2 Matrix

private def padded {n : ℕ} {m : ℕ → ℕ} (v : Idx n m → ℝ) :
    ∀ i, Fin (m i) → ℝ
  | 0 => 0
  | i+1 => if h : i < n then fun r => v ⟨⟨i,h⟩,r⟩ else 0

private lemma sum_block {n : ℕ} {m : ℕ → ℕ} (v : Idx n m → ℝ)
    (j : ℕ) (a : Fin (m j) → ℝ) :
    (∑ q : Idx n m, inBlock m j a q * v q) = a ⬝ᵥ padded v j := by
  rw [Fintype.sum_sigma]
  cases j with
  | zero => simp [inBlock, padded]
  | succ j =>
    by_cases h : j < n
    · rw [Fintype.sum_eq_single (⟨j,h⟩ : Fin n)]
      · simp [inBlock, padded, h, dotProduct]
      · intro i hi
        have hn : i.val ≠ j := fun he => hi (Fin.ext he)
        simp [inBlock, hn]
    · have hn : ∀ i : Fin n, i.val ≠ j := fun i he => h (he ▸ i.isLt)
      simp [inBlock, padded, h, hn]

section
variable {n : ℕ} {m : ℕ → ℕ}
    {B : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℝ}
    {A : ∀ i, Matrix (Fin (m (i+1))) (Fin (m i)) ℝ}
    {C : ∀ i, Matrix (Fin (m i)) (Fin (m (i+1))) ℝ}

/-- 在两端补零，矩阵的第 i+1 行块就给出三项递推。 -/
private lemma row_eq {v : Idx n m → ℝ} (hv : blockTridiag n m B A C *ᵥ v = 0)
    (i : ℕ) (hi : i < n) :
    A i *ᵥ padded v i + B (i+1) *ᵥ padded v (i+1) + C (i+1) *ᵥ padded v (i+2) = 0 := by
  funext r
  have e := congrFun hv (⟨⟨i,hi⟩,r⟩ : Idx n m)
  simp only [mulVec, dotProduct, blockTridiag, Matrix.of_apply, add_mul,
    Finset.sum_add_distrib, sum_block] at e
  exact e

/-- 设末端数据相等。局部秩条件排除了向左传递一步时的歧义。 -/
private lemma backward
    (hb : ∀ i < n, IsUnit (B (i+1)).det)
    (hr : ∀ i < n, ∀ y, A (i+1) *ᵥ ((B (i+1))⁻¹ *ᵥ (A i *ᵥ y)) = 0 → A i *ᵥ y = 0)
    (w : ∀ i, Fin (m i) → ℝ)
    (hw : ∀ i < n, A i *ᵥ w i + B (i+1) *ᵥ w (i+1) + C (i+1) *ᵥ w (i+2) = 0)
    (ha : A n *ᵥ w n = 0) (hz : w (n+1) = 0)
    (i : ℕ) (hi : i ≤ n) : A i *ᵥ w i = 0 ∧ w (i+1) = 0 := by
  induction hi using Nat.decreasingInduction with
  | self => exact ⟨ha, hz⟩
  | of_succ i hi ih =>
    have h := hw i hi
    rw [ih.2, mulVec_zero, add_zero] at h
    have he : (B (i+1))⁻¹ *ᵥ (A i *ᵥ w i) = -w (i+1) := by
      rw [eq_neg_of_add_eq_zero_left h, mulVec_neg, mulVec_mulVec,
        nonsing_inv_mul _ (hb i hi), one_mulVec]
    have h0 := hr i hi (w i) (by rw [he, mulVec_neg, ih.1, neg_zero])
    rw [h0, mulVec_zero] at he
    exact ⟨h0, neg_eq_zero.mp he.symm⟩

private lemma criterion (hb : ∀ i < n, IsUnit (B (i+1)).det)
    (hs : shooting n m B A C) : IsUnit (blockTridiag n m B A C).det := by
  obtain ⟨hr, p, _, X, hz, hx, spanRight, injLeft⟩ := hs
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro u v huv
  let z := u - v
  have hzv : blockTridiag n m B A C *ᵥ z = 0 := by
    rw [show z = u - v from rfl, mulVec_sub, huv, sub_self]
  obtain ⟨t, ht⟩ := spanRight (padded z n)
  let w := fun i => padded z i - X i *ᵥ t
  have hw : ∀ i < n, A i *ᵥ w i + B (i+1) *ᵥ w (i+1) + C (i+1) *ᵥ w (i+2) = 0 := by
    intro i hi
    have he := congrArg (fun D => D *ᵥ t) (hx i hi)
    simp only [add_mulVec, ← mulVec_mulVec, zero_mulVec] at he
    dsimp only [w]
    rw [mulVec_sub, mulVec_sub, mulVec_sub, sub_add_sub_comm, sub_add_sub_comm,
      row_eq hzv i hi, he, sub_self]
  have hback := backward hb hr w hw
    (by dsimp only [w]; rw [mulVec_sub, ht, sub_self])
    (by simp [w, padded, hz])
  have hl := (hback 0 (Nat.zero_le _)).1
  have ht0 : t = 0 := by
    apply injLeft
    simpa only [w, padded, zero_sub, mulVec_neg, neg_eq_zero] using hl
  apply sub_eq_zero.mp
  change z = 0
  funext q
  obtain ⟨⟨i,hi⟩,r⟩ := q
  have h := (hback i hi.le).2
  simpa [w, ht0, padded, hi] using congrFun h r
end

/-- 常系数情形用 k = n+1-i 表示到右端零边界的距离。 -/
private lemma polynomial_shooting {p : ℕ} (hp : 0 < p)
    {A C : Matrix (Fin 4) (Fin 4) ℝ} (P : ℝ → Matrix (Fin 4) (Fin p) ℝ)
    (hr : ∀ y, A *ᵥ (A *ᵥ y) = 0 → A *ᵥ y = 0)
    (hz : P 0 = 0)
    (hrec : ∀ k, A * P (k+1) + P k + C * P (k-1) = 0)
    (hspan : ∀ y, ∃ t, A *ᵥ y = A *ᵥ (P 1 *ᵥ t))
    (hleft : ∀ k : ℝ, 0 < k → ∀ t, A *ᵥ (P k *ᵥ t) = 0 → t = 0)
    (n : ℕ) : shooting n (fun _ => 4) (fun _ => 1) (fun _ => A) (fun _ => C) := by
  refine ⟨?_, p, hp, fun i => P ((n : ℝ) + 1 - i), ?_, ?_, ?_, ?_⟩
  · intro i _ y hy
    apply hr
    simpa using hy
  · simp [hz]
  · intro i _
    push_cast
    rw [Matrix.one_mul, show (n : ℝ) + 1 - i = (n - i : ℝ) + 1 by ring,
      show (n : ℝ) + 1 - (i + 1 : ℝ) = n - (i : ℝ) by ring,
      show (n : ℝ) + 1 - (i + 2 : ℝ) = n - (i : ℝ) - 1 by ring]
    exact hrec _
  · dsimp only
    rw [show (n : ℝ) + 1 - n = 1 by ring]
    exact hspan
  · apply hleft
    simp
    positivity

private noncomputable def P₁ (k : ℝ) : Matrix (Fin 4) (Fin 1) ℝ :=
  !![k^3; k^3; k^2 * (k+1); k * (k+1)^2]

private noncomputable def P₂ (k : ℝ) : Matrix (Fin 4) (Fin 2) ℝ :=
  !![k^2 * (k+1), -k * (3*k^2 - 2);
     k^3, -3*k^2 * (k-1);
     k^3, -3*k^2 * (k-1);
     k^2 * (k-1), -k * (3*k^2 - 6*k + 2)]

private lemma rec₁ (k : ℝ) : A₁ * P₁ (k+1) + P₁ k + C₁ * P₁ (k-1) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [A₁, C₁, P₁] <;> ring

set_option maxHeartbeats 800000 in
private lemma rec₂ (k : ℝ) : A₂ * P₂ (k+1) + P₂ k + C₂ * P₂ (k-1) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [A₂, C₂, P₂] <;> ring

private lemma ker₁ (y : Fin 4 → ℝ) : A₁ *ᵥ y = 0 ↔ y 0 = 0 := by
  constructor
  · intro h
    have e := congrFun h 0
    simp [A₁, mulVec, dotProduct, Fin.sum_univ_four] at e
    linarith
  · intro h
    funext i
    fin_cases i <;> simp [A₁, mulVec, dotProduct, Fin.sum_univ_four, h]

private lemma ker₂ (y : Fin 4 → ℝ) : A₂ *ᵥ y = 0 ↔ y 2 = 0 ∧ y 3 = 0 := by
  constructor
  · intro h
    have e := congrFun h 0
    have f := congrFun h 1
    simp [A₂, mulVec, dotProduct, Fin.sum_univ_four] at e f
    constructor <;> linarith
  · rintro ⟨h, g⟩
    funext i
    fin_cases i <;> simp [A₂, mulVec, dotProduct, Fin.sum_univ_four, h, g]

private lemma first_family (n : ℕ) :
    shooting n (fun _ => 4) (fun _ => 1) (fun _ => A₁) (fun _ => C₁) := by
  apply polynomial_shooting (by decide : 0 < 1) P₁ _ _ rec₁ _ _ n
  · intro y h
    rw [ker₁] at h ⊢
    simp [A₁, mulVec, dotProduct, Fin.sum_univ_four] at h
    linarith
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [P₁]
  · intro y
    refine ⟨![y 0], ?_⟩
    rw [← sub_eq_zero, ← mulVec_sub, ker₁]
    simp [P₁]
  · intro k hk t h
    rw [ker₁] at h
    have e : k^3 * t 0 = 0 := by simpa [P₁, mulVec, dotProduct] using h
    funext i
    fin_cases i
    exact (mul_eq_zero.mp e).resolve_left (by positivity)

/-- P₂ 的末两行给出一个行列式为 k⁴ 的二阶矩阵。 -/
private lemma left₂ (k : ℝ) (hk : 0 < k) (t : Fin 2 → ℝ)
    (h : A₂ *ᵥ (P₂ k *ᵥ t) = 0) : t = 0 := by
  obtain ⟨e, f⟩ := (ker₂ _).mp h
  simp [P₂, mulVec, dotProduct, Fin.sum_univ_two] at e f
  have h0 : k^4 * t 0 = 0 := by
    linear_combination (-k * (3*k^2 - 6*k + 2)) * e + (3*k^2 * (k-1)) * f
  have h1 : k^4 * t 1 = 0 := by
    linear_combination (-k^2 * (k-1)) * e + k^3 * f
  funext i
  fin_cases i
  · exact (mul_eq_zero.mp h0).resolve_left (by positivity)
  · exact (mul_eq_zero.mp h1).resolve_left (by positivity)

private lemma second_family (n : ℕ) :
    shooting n (fun _ => 4) (fun _ => 1) (fun _ => A₂) (fun _ => C₂) := by
  apply polynomial_shooting (by decide : 0 < 2) P₂ _ _ rec₂ _ left₂ n
  · intro y h
    rw [ker₂] at h ⊢
    simp [A₂, mulVec, dotProduct, Fin.sum_univ_four] at h
    obtain ⟨e, f⟩ := h
    constructor <;> linarith
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [P₂]
  · intro y
    refine ⟨![y 2, y 3], ?_⟩
    rw [← sub_eq_zero, ← mulVec_sub, ker₂]
    simp only [Pi.sub_apply, mulVec, dotProduct, Fin.sum_univ_two]
    change y 2 - (1^3 * y 2 + (-3 * 1^2 * (1-1)) * y 3) = 0 ∧
      y 3 - (1^2 * (1-1) * y 2 + (-1 * (3*1^2 - 6*1 + 2)) * y 3) = 0
    norm_num

theorem OMA.solution : type_of% @OMA.S_mo_389328_c2.main := by
  refine ⟨fun _ _ _ _ _ hb hs => criterion hb hs, ?_, ?_⟩
  · intro n
    exact ⟨first_family n, criterion (by intros; simp) (first_family n)⟩
  · intro n
    exact ⟨second_family n, criterion (by intros; simp) (second_family n)⟩
