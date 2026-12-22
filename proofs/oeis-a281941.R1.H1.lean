import OMAReductions.R_oeis_a281941_R1

open OMA.S_oeis_a281941

private lemma set_P_finite (n : ℕ) : {t : ℤ × ℤ × ℤ × ℤ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
  set B : ℤ := (n : ℤ)
  set S : Finset ℤ := Finset.Icc (-B) B
  refine ((S ×ˢ (S ×ˢ (S ×ˢ S))).finite_toSet).subset (fun ⟨w, x, y, z⟩ hP => ?_)
  rcases hP with ⟨hsum, _, _, _, _⟩
  have hw2 : w ^ 2 ≤ (n : ℤ) := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
  have hx2 : x ^ 2 ≤ (n : ℤ) := by nlinarith [sq_nonneg w, sq_nonneg y, sq_nonneg z]
  have hy2 : y ^ 2 ≤ (n : ℤ) := by nlinarith [sq_nonneg w, sq_nonneg x, sq_nonneg z]
  have hz2 : z ^ 2 ≤ (n : ℤ) := by nlinarith [sq_nonneg w, sq_nonneg x, sq_nonneg y]
  have hbd : ∀ u : ℤ, u ^ 2 ≤ (n : ℤ) → u ∈ S := by
    intro u hu
    simp only [S, B, Finset.mem_Icc]
    constructor <;> nlinarith [sq_nonneg (u - 1), sq_nonneg (u + 1)]
  simp only [Finset.mem_coe, Finset.mem_product]
  exact ⟨hbd w hw2, hbd x hx2, hbd y hy2, hbd z hz2⟩

private lemma a_pos_of {n : ℕ} {w x y z : ℤ} (h : P n w x y z) : 0 < a n :=
  Set.Nonempty.ncard_pos (set_P_finite n) ⟨(w, x, y, z), h⟩

private lemma p_cert {n : ℕ} {w x y z r s : ℤ}
    (hsum : w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ))
    (hxy : |x| ≤ |y|) (hyz : |y| ≤ |z|)
    (hr : w = r * r) (hs : w + x + y + z = s * s) : P n w x y z :=
  ⟨hsum, hxy, hyz, ⟨r, hr⟩, ⟨s, hs⟩⟩

theorem OMA.solution : OMA.R_oeis_a281941_R1.H1 := by
  refine ⟨fun k => ?_, fun n hn12 => ?_⟩
  · refine a_pos_of (p_cert (w := (k : ℤ) ^ 2) (x := 0) (y := 0) (z := 0) (r := k) (s := k) ?_ ?_ ?_ ?_ ?_)
    · push_cast; ring
    · norm_num
    · norm_num
    · ring
    · ring
  · have hc : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨
        n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact a_pos_of (p_cert (w := 0) (x := 0) (y := 0) (z := 0) (r := 0) (s := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    · exact a_pos_of (p_cert (w := 0) (x := 0) (y := 0) (z := 1) (r := 0) (s := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    · exact a_pos_of (p_cert (w := 0) (x := 0) (y := 1) (z := -1) (r := 0) (s := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    · exact a_pos_of (p_cert (w := 0) (x := 1) (y := 1) (z := -1) (r := 0) (s := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    · exact a_pos_of (p_cert (w := 1) (x := 1) (y := -1) (z := -1) (r := 1) (s := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    · exact a_pos_of (p_cert (w := 0) (x := 0) (y := -1) (z := 2) (r := 0) (s := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    · exact a_pos_of (p_cert (w := 0) (x := 1) (y := 1) (z := -2) (r := 0) (s := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    · exact a_pos_of (p_cert (w := 1) (x := 1) (y := 1) (z := -2) (r := 1) (s := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    · exact a_pos_of (p_cert (w := 0) (x := 0) (y := 2) (z := -2) (r := 0) (s := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    · exact a_pos_of (p_cert (w := 0) (x := 1) (y := 2) (z := -2) (r := 0) (s := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    · exact a_pos_of (p_cert (w := 0) (x := 0) (y := 1) (z := 3) (r := 0) (s := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    · exact a_pos_of (p_cert (w := 0) (x := -1) (y := -1) (z := 3) (r := 0) (s := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    · exact a_pos_of (p_cert (w := 1) (x := 1) (y := 1) (z := -3) (r := 1) (s := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
