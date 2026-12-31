import OMAStatements.S_oeis_a285601

/-!
Shortened proof for OEIS A285601 (the first proof on main keeps its credit; the idea of using the small eigenvalue
of the substitution is the same).

`E u = c * #(tracked letter in u) - length u`, with `1 / c` the density, is multiplied by the small eigenvalue when
the substitution is applied (`F`). Every prefix of an iterate is the image of a prefix followed by a short
word, so `E u ^ 2 ≤ K * length u` follows by induction with the inequality of arithmetic and geometric means (`Q`).
So `(c * n - a n) ^ 2` is at most a constant times `a n ^ 1`, and `a n / n` tends to `c`.
-/

open OMA.S_oeis_a285601 Filter Asymptotics

def T (y : ℕ) := (sigma y).flatMap sigma

noncomputable def E (u : List ℕ) : ℝ := (1 + √17) / 4 * u.countP (· ≠ 0) - u.length

lemma I (k) : iter (k + 1) = (iter k).flatMap T := by
  simp [iter, Function.iterate_succ_apply', List.flatMap_assoc]; rfl

lemma S : 4.12 < √17 ∧ √17 < 4.33 := by constructor <;> norm_num [Real.lt_sqrt, Real.sqrt_lt']

lemma F (w) : E (w.flatMap T) = (13 - 3 * √17) / 2 * E w ∧ 8 * w.length ≤ (w.flatMap T).length := by
  induction w with
  | nil => simp [E]
  | cons y w h => rcases y with _ | y <;> simp [E, T, sigma] at * <;> grind

lemma R {u} (h : u.length ≤ 14) : |E u| ≤ 14 := by
  have : (u.countP (· ≠ 0) : ℝ) ≤ u.length := mod_cast u.countP_le_length
  have : (u.length : ℝ) ≤ 14 := mod_cast h
  have := S
  rw [abs_le, E]
  constructor <;> nlinarith

lemma Q (k) : ∀ u, u <+: iter k → |E u| ≤ 21 := by
  induction k with
  | zero => exact fun u h => by linarith [R (h.length_le.trans (by decide))]
  | succ k q =>
    rw [I]
    generalize iter k = w at *
    induction w using List.reverseRecOn with
    | nil => simp [E]
    | append_singleton w y g =>
      intro u h
      rw [List.flatMap_append, List.flatMap_singleton] at h
      rcases List.prefix_or_prefix_of_prefix h (List.prefix_append ..) with h | ⟨t, rfl⟩
      · exact g (fun u h => q u (h.trans (List.prefix_append ..))) u h
      have h₀ := q w (List.prefix_append ..)
      have e := (F w).1
      have h₁ := R (((List.prefix_append_right_inj _).1 h).length_le.trans (by rcases y with _ | y <;> simp [T, sigma]))
      have h₂ : 0 ≤ (13 - 3 * √17) / 2 ∧ (13 - 3 * √17) / 2 ≤ 1 / 3 := by
        constructor <;> nlinarith [S.1, S.2]
      rw [show E (w.flatMap T ++ t) = E (w.flatMap T) + E t by simp [E]; ring, e]
      rw [abs_le] at h₀ h₁ ⊢
      constructor <;> nlinarith [h₀.1, h₀.2, h₁.1, h₁.2, h₂.1, h₂.2]

lemma L (k) : k < (iter k).length := by
  induction k with
  | zero => decide
  | succ k h => rw [I]; have := (F (iter k)).2; omega

lemma X {i k} (h : i ≤ k) : iter i <+: iter k :=
  Nat.rel_of_forall_rel_succ_of_le (· <+: ·) (fun k => by
    induction k with
    | zero => decide
    | succ k h => simpa only [← I] using h.flatMap T) h

lemma Z {k y} (h : y ∈ iter k) : y < 2 := by
  induction k generalizing y with
  | zero => simp_all [iter]
  | succ k g =>
    rw [I, List.mem_flatMap] at h
    obtain ⟨z, a, h⟩ := h
    rcases z with _ | z <;> simp [T, sigma] at h <;> omega

abbrev P (i : ℕ) := 1 ≤ i ∧ A285599 i = 1

lemma C {n k} (h : n ≤ k) : ((iter k).take n).countP (· ≠ 0) = Nat.count P (n + 1) := by
  induction n with
  | zero => simp [Nat.count_succ]
  | succ n g =>
    have := L k
    have l := L (n + 1)
    have : A285599 (n + 1) = (iter k)[n] := by
      rw [← (X h).getElem (by omega)]
      simp [A285599, show n < (iter (n + 1)).length by omega]
    rw [Nat.count_succ, ← g (by omega), List.take_add_one, List.getElem?_eq_getElem (by omega), List.countP_append]
    have := Z ((iter k).getElem_mem (n := n) (by omega))
    simp [P, *, List.countP_singleton]
    grind

lemma D (n : ℕ) : |(1 + √17) / 4 * Nat.count P (n + 1) - n| ≤ 21 := by
  rw [← C le_rfl]
  simpa [E, (L n).le] using Q n _ (List.take_prefix n _)

lemma N : (Set.ofPred P).Infinite := fun h => by
  obtain ⟨n, l⟩ := exists_nat_gt (3 * h.toFinset.card + 43 : ℝ)
  have : (Nat.count P (n + 1) : ℝ) ≤ h.toFinset.card := mod_cast Nat.count_le_card h _
  nlinarith [(abs_le.1 (D n)).1, S.2]

theorem OMA.solution : type_of% @OMA.S_oeis_a285601.main := by
  have t : Tendsto (fun n => (a n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ((Nat.nth_strictMono N).tendsto_atTop.comp (tendsto_sub_atTop_nat 1))
  have : (fun n : ℕ => (1 + √17) / 4 * n) ~[atTop] fun n => (a n : ℝ) := by
    refine IsBigO.trans_isLittleO (.of_bound 21 ?_)
      ((isLittleO_const_id_atTop (c := (1 : ℝ))).comp_tendsto t)
    filter_upwards [eventually_ge_atTop 1] with n l
    have := D (a n)
    rw [Nat.count_succ, a, Nat.count_nth_of_infinite N, if_pos (Nat.nth_mem_of_infinite N _), Nat.sub_add_cancel l] at this
    simpa [a] using this
  refine (this.symm.div (.refl (u := fun n : ℕ => (n : ℝ)))).symm.tendsto_nhds (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with n h
  simp [field]
