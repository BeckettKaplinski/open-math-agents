import FormalConjectures.ErdosProblems.«89»

-- Reduction Erdos89.erdos_89.R4 of Erdos Problem 89 (Distinct Distances in the Plane)
-- Credit: @granaria

/- Reduce the planar distance bound to distance energy and a middle-band estimate. -/

namespace OMA.R_Erdos89_erdos_89_R4

open Filter EuclideanGeometry Finset
open scoped Classical BigOperators

-- Guth and Katz, Annals of Mathematics 181 (2015), distance energy bound.
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (P : Finset ℝ²), 2 ≤ P.card →
    (∑ d ∈ distanceSet P, (distanceMultiplicity P d : ℝ) ^ 2) ≤
      C * (P.card : ℝ) ^ 3 * Real.log (P.card : ℝ)

-- The remaining case has no rich line and at least half the pairs in the middle band.
def H2 : Prop :=
  ∀ K : ℝ, 1 ≤ K → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (n : ℕ) (P : Finset ℝ²),
    N₀ ≤ n → P.card = n →
    (∑ d ∈ distanceSet P, (distanceMultiplicity P d : ℝ) ^ 2) ≤
      K * (n : ℝ) ^ 3 * Real.log (n : ℝ) →
    (∀ a b c0 : ℝ, (a ≠ 0 ∨ b ≠ 0) →
      ((P.filter (fun p => a * p 0 + b * p 1 = c0)).card : ℝ) ≤
        (n : ℝ) / Real.sqrt (Real.log (n : ℝ))) →
    ((n.choose 2 : ℝ) / 2 ≤
      ∑ d ∈ (distanceSet P).filter (fun d =>
        (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) < (distanceMultiplicity P d : ℝ) ∧
        (distanceMultiplicity P d : ℝ) ≤ K * (n : ℝ) * Real.log (n : ℝ)),
        (distanceMultiplicity P d : ℝ)) →
    c * ((n : ℝ) / Real.sqrt (Real.log (n : ℝ))) ≤ (distinctDistances P : ℝ)

lemma collinear_distinctDistances_ge (P : Finset ℝ²) (a b c0 : ℝ)
    (hab : a ≠ 0 ∨ b ≠ 0) :
    (P.filter (fun p => a * p 0 + b * p 1 = c0)).card ≤ distinctDistances P + 1 := by
  let S := P.filter (fun p => a * p 0 + b * p 1 = c0)
  change S.card ≤ _
  rcases S.eq_empty_or_nonempty with h | h
  · simp [h]
  let t (p : ℝ²) := -b * p 0 + a * p 1
  have hpos : 0 < a ^ 2 + b ^ 2 := by
    rcases hab with ha | hb
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hb)
  have formula (p q : ℝ²) (hp : p ∈ S) (hq : q ∈ S) :
      dist p q ^ 2 = (t p - t q) ^ 2 / (a ^ 2 + b ^ 2) := by
    have hn : a * (p 0 - q 0) + b * (p 1 - q 1) = 0 := by
      linear_combination (mem_filter.mp hp).2 - (mem_filter.mp hq).2
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq,
      sq_abs, sq_abs, Real.sq_sqrt (by positivity)]
    apply (eq_div_iff hpos.ne').2
    dsimp [t]
    linear_combination (a * (p 0 - q 0) + b * (p 1 - q 1)) * hn
  obtain ⟨p₀, hp₀, hmin⟩ := exists_min_image S t h
  have hinj : Set.InjOn (dist p₀) ↑(S.erase p₀) := by
    intro p hp q hq he
    have hp' := (mem_erase.mp hp).2
    have hq' := (mem_erase.mp hq).2
    have hs : (t p - t p₀) ^ 2 = (t q - t p₀) ^ 2 := by
      apply (div_left_inj' hpos.ne').mp
      rw [← formula p p₀ hp' hp₀, ← formula q p₀ hq' hp₀,
        dist_comm p, dist_comm q, he]
    have ht := sub_left_inj.mp ((sq_eq_sq₀ (sub_nonneg.mpr (hmin p hp'))
      (sub_nonneg.mpr (hmin q hq'))).mp hs)
    apply dist_eq_zero.mp
    apply (sq_eq_zero_iff).mp
    rw [formula p q hp' hq', ht, sub_self, zero_pow (by decide : 2 ≠ 0), zero_div]
  have hcard : (S.erase p₀).card ≤ (distanceSet P).card := by
    apply card_le_card_of_injOn (dist p₀) _ hinj
    intro p hp
    obtain ⟨hne, hp'⟩ := mem_erase.mp hp
    exact mem_image.mpr ⟨(p₀, p), mem_offDiag.mpr
      ⟨(mem_filter.mp hp₀).1, (mem_filter.mp hp').1, hne.symm⟩, rfl⟩
  rw [card_erase_of_mem hp₀] at hcard
  exact Nat.sub_le_iff_le_add.mp hcard

lemma log_ge_one_of_ge_four {n : ℕ} (hn : 4 ≤ n) : 1 ≤ Real.log (n : ℝ) := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  calc
    1 = Real.log (Real.exp 1) := (Real.log_exp _).symm
    _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos _) (by linarith [Real.exp_one_lt_d9])

lemma choose_two_ge {n : ℕ} (hn : 4 ≤ n) :
    (3 / 8 : ℝ) * (n : ℝ) ^ 2 ≤ (n.choose 2 : ℝ) := by
  rw [Nat.cast_choose_two]
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

lemma n_div_sqrt_log_ge_two {n : ℕ} (hn : 4 ≤ n) :
    2 ≤ (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one (log_ge_one_of_ge_four hn)
  apply (le_div_iff₀ (Real.sqrt_pos.mpr hl)).2
  have hlog := Real.log_le_sub_one_of_pos (show 0 < (n : ℝ) by linarith)
  nlinarith [Real.sq_sqrt hl.le, sq_nonneg (Real.sqrt (Real.log (n : ℝ)) - 1)]

lemma band_sum (D : Finset ℝ) (m : ℝ → ℝ) {L U : ℝ} (h : L ≤ U) :
    (∑ d ∈ D.filter (fun d => m d ≤ L), m d) +
    (∑ d ∈ D.filter (fun d => L < m d ∧ m d ≤ U), m d) +
    (∑ d ∈ D.filter (fun d => U < m d), m d) = ∑ d ∈ D, m d := by
  simp only [sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro d _
  rcases le_or_gt (m d) L with hd | hd
  · simp [hd, not_lt.mpr hd, not_lt.mpr (hd.trans h)]
  · rcases le_or_gt (m d) U with hu | hu
    · simp [hd, hu, not_le.mpr hd, not_lt.mpr hu]
    · simp [hu, not_le.mpr hd, not_le.mpr hu]

lemma high_band_le (D : Finset ℝ) (m : ℝ → ℝ) (hm : ∀ d, 0 ≤ m d)
    {U B : ℝ} (hu : 0 < U) (he : (∑ d ∈ D, m d ^ 2) ≤ U * B) :
    (∑ d ∈ D.filter (fun d => U < m d), m d) ≤ B := by
  apply le_of_mul_le_mul_left _ hu
  rw [mul_sum]
  refine le_trans (sum_le_sum (g := fun d => m d ^ 2) ?_) (le_trans ?_ he)
  · intro d hd
    rw [sq]
    exact mul_le_mul_of_nonneg_right (mem_filter.mp hd).2.le (hm d)
  · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun d _ _ => sq_nonneg _)

lemma low_band_le (D : Finset ℝ) (m : ℝ → ℝ) {L : ℝ} (hL : 0 ≤ L) :
    (∑ d ∈ D.filter (fun d => m d ≤ L), m d) ≤ (D.card : ℝ) * L := by
  calc
    _ ≤ ∑ _d ∈ D.filter (fun d => m d ≤ L), L :=
      sum_le_sum fun _ hd => (mem_filter.mp hd).2
    _ = ((D.filter (fun d => m d ≤ L)).card : ℝ) * L := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) hL

lemma point_set_lower_bound (h1 : H1) (h2 : H2) :
    ∃ c' : ℝ, 0 < c' ∧ ∃ N₀ : ℕ, ∀ (n : ℕ) (P : Finset ℝ²),
      max 4 N₀ ≤ n → P.card = n →
      c' * ((n : ℝ) / Real.sqrt (Real.log (n : ℝ))) ≤ (distinctDistances P : ℝ) := by
  obtain ⟨C, hC, energy⟩ := h1
  let K := max 1 (16 * C)
  have hK : 1 ≤ K := le_max_left _ _
  have hCK : 16 * C ≤ K := le_max_right _ _
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  obtain ⟨c, hc, N₀, frontier⟩ := h2 K hK
  let c' := min c (3 / 32 : ℝ)
  have hc' : c' ≤ 3 / 32 := min_le_right _ _
  refine ⟨c', lt_min hc (by norm_num), N₀, ?_⟩
  intro n P hn hP
  obtain ⟨hn4, hn₀⟩ := max_le_iff.mp hn
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hl := log_ge_one_of_ge_four hn4
  have hlpos := zero_lt_one.trans_le hl
  have hs := Real.sqrt_pos.mpr hlpos
  have hr := n_div_sqrt_log_ge_two hn4
  have hrpos := div_pos hnpos hs
  by_cases rich : ∃ a b c0 : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
      (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) <
        ((P.filter (fun p => a * p 0 + b * p 1 = c0)).card : ℝ)
  · obtain ⟨a, b, c0, hab, hk⟩ := rich
    have hline := Nat.cast_le (α := ℝ) |>.mpr (collinear_distinctDistances_ge P a b c0 hab)
    rw [Nat.cast_add, Nat.cast_one] at hline
    refine le_trans (mul_le_mul_of_nonneg_right (show c' ≤ 1 / 2 by linarith) hrpos.le) ?_
    linarith only [hk, hr, hline]
  push Not at rich
  let D := distanceSet P
  let m (d : ℝ) : ℝ := distanceMultiplicity P d
  let L := (n : ℝ) * Real.sqrt (Real.log (n : ℝ))
  let U := K * (n : ℝ) * Real.log (n : ℝ)
  have hL : 0 < L := mul_pos hnpos hs
  have hU : 0 < U := mul_pos (mul_pos hKpos hnpos) hlpos
  have hLU : L ≤ U := by
    have hnk : (n : ℝ) ≤ K * n := le_mul_of_one_le_left hnpos.le hK
    exact mul_le_mul hnk (Real.sqrt_le_self_iff.mpr (.inr hl)) hs.le (by positivity)
  have he := energy P (by omega)
  rw [hP] at he
  have htotal : (∑ d ∈ D, m d) = (n.choose 2 : ℝ) := by
    dsimp [D, m]
    rw [← Nat.cast_sum, sum_distanceMultiplicity, hP]
  have hbands := (band_sum D m hLU).trans htotal
  have hchoose := choose_two_ge hn4
  have hhigh : (∑ d ∈ D.filter (fun d => U < m d), m d) < (n.choose 2 : ℝ) / 4 := by
    have henergy : (∑ d ∈ D, m d ^ 2) ≤ U * ((n : ℝ) ^ 2 / 16) := by
      calc
        _ ≤ C * (n : ℝ) ^ 3 * Real.log (n : ℝ) := he
        _ ≤ K / 16 * (n : ℝ) ^ 3 * Real.log (n : ℝ) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith only [hCK]) (by positivity)) hlpos.le
        _ = _ := by dsimp [U]; ring
    refine lt_of_le_of_lt (high_band_le D m (fun d => Nat.cast_nonneg _) hU henergy) ?_
    linarith only [hchoose, sq_pos_of_pos hnpos]
  rcases le_or_gt ((n.choose 2 : ℝ) / 4) (∑ d ∈ D.filter (fun d => m d ≤ L), m d)
    with hlow | hlow
  · have hcount : (3 / 32 : ℝ) * (n : ℝ) ^ 2 ≤ (distinctDistances P : ℝ) * L :=
      le_trans (by linarith only [hchoose] : (3 / 32 : ℝ) * (n : ℝ) ^ 2 ≤ (n.choose 2 : ℝ) / 4)
        (hlow.trans (low_band_le D m hL.le))
    refine le_trans (mul_le_mul_of_nonneg_right hc' hrpos.le) ?_
    apply le_of_mul_le_mul_right _ hL
    calc
      _ = (3 / 32 : ℝ) * (n : ℝ) ^ 2 := by
        unfold L
        field_simp
      _ ≤ _ := hcount
  · have hmid : (n.choose 2 : ℝ) / 2 ≤
        ∑ d ∈ D.filter (fun d => L < m d ∧ m d ≤ U), m d := by
      linarith only [hbands, hhigh, hlow]
    refine le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hrpos.le)
      (frontier n P hn₀ hP ?_ rich hmid)
    exact he.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [hC, hCK]) (by positivity)) hlpos.le)

lemma minimum_attained (n : ℕ) :
    ∃ P : Finset ℝ², P.card = n ∧ distinctDistances P = minimalDistinctDistances ℝ² n := by
  let f (i : ℕ) : ℝ² := WithLp.toLp 2 (fun j : Fin 2 => if j = 0 then (i : ℝ) else 0)
  have hf : Function.Injective f := by
    intro i j hij
    have h := congrArg (fun p : ℝ² => p 0) hij
    simpa [f] using h
  let P := (range n).image f
  have hP : P.card = n := (card_image_of_injective _ hf).trans (card_range n)
  have hne : {m : ℕ | ∃ Q : Finset ℝ², Q.card = n ∧ distinctDistances Q = m}.Nonempty :=
    ⟨distinctDistances P, P, hP, rfl⟩
  exact Nat.sInf_mem hne

theorem main : H1 → H2 → type_of% @Erdos89.erdos_89 := by
  intro h1 h2
  obtain ⟨c', hc', N₀, bound⟩ := point_set_lower_bound h1 h2
  apply Asymptotics.IsBigO.of_bound (c'⁻¹)
  filter_upwards [eventually_ge_atTop (max 4 N₀)] with n hn
  obtain ⟨P, hP, hmin⟩ := minimum_attained n
  have h := bound n P hn hP
  rw [hmin] at h
  have hx : 0 ≤ (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) := by positivity
  have hy : 0 ≤ (minimalDistinctDistances ℝ² n : ℝ) := Nat.cast_nonneg _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hx, abs_of_nonneg hy]
  exact (le_inv_mul_iff₀ hc').mpr h

end OMA.R_Erdos89_erdos_89_R4
