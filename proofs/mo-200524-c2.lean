import OMAStatements.S_mo_200524_c2

namespace OMA.P_mo_200524_c2

open MeasureTheory Set Filter Topology ArithmeticFunction OMA.S_mo_200524_c2

private lemma nth_prime_prime (i : ℕ) : (Nat.nth Nat.Prime i).Prime :=
  Nat.prime_nth_prime i

private lemma nth_prime_pos (i : ℕ) : 0 < Nat.nth Nat.Prime i :=
  (nth_prime_prime i).pos

private lemma nth_prime_strictMono : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private lemma nth_prime_not_dvd_of_lt {i j : ℕ} (h : i < j) :
    ¬ Nat.nth Nat.Prime i ∣ Nat.nth Nat.Prime j := by
  intro hdvd
  have hpi := nth_prime_prime i
  have hpj := nth_prime_prime j
  have heq := (Nat.prime_dvd_prime_iff_eq hpi hpj).mp hdvd
  exact (nth_prime_strictMono h).ne heq

private lemma isRough_self (j : ℕ) : isRough j (Nat.nth Nat.Prime j) := by
  intro i hi
  exact nth_prime_not_dvd_of_lt (Finset.mem_range.mp hi)

private lemma le_of_isRough {j n : ℕ} (hn : 2 ≤ n) (hr : isRough j n) :
    Nat.nth Nat.Prime j ≤ n := by
  have hne1 : n ≠ 1 := by omega
  have hqp : n.minFac.Prime := Nat.minFac_prime hne1
  have hqle : n.minFac ≤ n := Nat.minFac_le (by omega)
  have hqdvd : n.minFac ∣ n := Nat.minFac_dvd n
  set m := Nat.count Nat.Prime n.minFac
  have hqm : Nat.nth Nat.Prime m = n.minFac := Nat.nth_count hqp
  have hjm : j ≤ m := by
    by_contra hlt
    push Not at hlt
    exact hr m (Finset.mem_range.mpr hlt) (hqm ▸ hqdvd)
  calc Nat.nth Nat.Prime j
      ≤ Nat.nth Nat.Prime m := nth_prime_strictMono.monotone hjm
    _ = n.minFac := hqm
    _ ≤ n := hqle

private lemma primorial_pos (j : ℕ) : 0 < OMA.S_mo_200524_c2.primorial j := by
  unfold OMA.S_mo_200524_c2.primorial
  exact Finset.prod_pos fun i _ => nth_prime_pos i

private lemma primorial_coprime_nth (j k : ℕ) (hjk : j ≤ k) :
    Nat.Coprime (OMA.S_mo_200524_c2.primorial j) (Nat.nth Nat.Prime k) := by
  unfold OMA.S_mo_200524_c2.primorial
  refine Nat.Coprime.prod_left fun i hi => ?_
  have hlt : i < k := lt_of_lt_of_le (Finset.mem_range.mp hi) hjk
  exact (nth_prime_prime i).coprime_iff_not_dvd.mpr (nth_prime_not_dvd_of_lt hlt)

private lemma primorial_divisors_succ (j : ℕ) :
    (OMA.S_mo_200524_c2.primorial (j + 1)).divisors =
      (OMA.S_mo_200524_c2.primorial j).divisors ∪
        (OMA.S_mo_200524_c2.primorial j).divisors.image (fun d => d * Nat.nth Nat.Prime j) := by
  have hsucc : OMA.S_mo_200524_c2.primorial (j + 1) =
      OMA.S_mo_200524_c2.primorial j * Nat.nth Nat.Prime j := by
    unfold OMA.S_mo_200524_c2.primorial; rw [Finset.prod_range_succ]
  have hp : (Nat.nth Nat.Prime j).Prime := nth_prime_prime j
  rw [hsucc, Nat.divisors_mul]
  have hdp : (Nat.nth Nat.Prime j).divisors = {1, Nat.nth Nat.Prime j} := hp.divisors
  rw [hdp]
  ext x
  simp only [Finset.mem_mul, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union,
    Finset.mem_image]
  constructor
  · rintro ⟨a, ha, b, rfl | rfl, rfl⟩
    · left; simpa using ha
    · right; exact ⟨a, ha, rfl⟩
  · rintro (hx | ⟨a, ha, rfl⟩)
    · exact ⟨x, hx, 1, Or.inl rfl, by simp⟩
    · exact ⟨a, ha, Nat.nth Nat.Prime j, Or.inr rfl, rfl⟩

private lemma iterJ_moebius (g : ℝ → ℝ) (j : ℕ) (x : ℝ) :
    iterJ j g x =
      ∑ d ∈ (OMA.S_mo_200524_c2.primorial j).divisors, (moebius d : ℝ) * g ((d : ℝ) * x) := by
  induction j generalizing x with
  | zero =>
    simp [iterJ, OMA.S_mo_200524_c2.primorial]
  | succ j ih =>
    have hcop : Nat.Coprime (OMA.S_mo_200524_c2.primorial j) (Nat.nth Nat.Prime j) :=
      primorial_coprime_nth j j le_rfl
    have hp : (Nat.nth Nat.Prime j).Prime := nth_prime_prime j
    have hdisj : Disjoint (OMA.S_mo_200524_c2.primorial j).divisors
        ((OMA.S_mo_200524_c2.primorial j).divisors.image (fun d => d * Nat.nth Nat.Prime j)) := by
      rw [Finset.disjoint_left]
      intro a ha hmem
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hmem
      have hdvd1 : Nat.nth Nat.Prime j ∣ OMA.S_mo_200524_c2.primorial j :=
        dvd_trans (dvd_mul_left _ d) (Nat.dvd_of_mem_divisors ha)
      exact (hp.coprime_iff_not_dvd.mp hcop.symm) hdvd1
    have hinj : Set.InjOn (fun d : ℕ => d * Nat.nth Nat.Prime j)
        ((OMA.S_mo_200524_c2.primorial j).divisors : Set ℕ) := by
      intro a _ b _ hab
      exact Nat.eq_of_mul_eq_mul_right hp.pos hab
    rw [iterJ, opJ, ih x, ih ((Nat.nth Nat.Prime j : ℝ) * x),
      primorial_divisors_succ j, Finset.sum_union hdisj, Finset.sum_image hinj]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_cop : Nat.Coprime d (Nat.nth Nat.Prime j) :=
      hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors hd)
    have hmu : moebius (d * Nat.nth Nat.Prime j) = -moebius d := by
      rw [isMultiplicative_moebius.map_mul_of_coprime hd_cop, moebius_apply_prime hp]
      ring
    rw [hmu]
    push_cast
    ring

private lemma summable_abs_mul_left (f : ℝ → ℝ) (x : ℝ)
    (hs : Summable (fun n : ℕ => |f (((n + 1 : ℕ) : ℝ) * x)|)) (m : ℕ) (hm : 0 < m) :
    Summable (fun n : ℕ => |f (((n + 1 : ℕ) : ℝ) * ((m : ℝ) * x))|) := by
  have hinj : Function.Injective (fun n : ℕ => (n + 1) * m - 1) := by
    intro a b hab
    dsimp only at hab
    have h1 : 1 ≤ (a + 1) * m := Nat.mul_pos (by omega) hm
    have h2 : 1 ≤ (b + 1) * m := Nat.mul_pos (by omega) hm
    have heq : (a + 1) * m = (b + 1) * m := by omega
    have := Nat.eq_of_mul_eq_mul_right hm heq
    omega
  have hcomp := hs.comp_injective hinj
  refine hcomp.congr fun n => ?_
  have h1 : 1 ≤ (n + 1) * m := Nat.mul_pos (by omega) hm
  change |f (((((n + 1) * m - 1) + 1 : ℕ) : ℝ) * x)| = |f (((n + 1 : ℕ) : ℝ) * ((m : ℝ) * x))|
  rw [Nat.sub_add_cancel h1]
  push_cast
  ring_nf

private lemma iterJ_seriesS_eq (f : ℝ → ℝ) (j : ℕ) (x : ℝ)
    (hs : Summable (fun n : ℕ => |f (((n + 1 : ℕ) : ℝ) * x)|)) :
    iterJ j (seriesS f) x =
      f x + ∑' n : ℕ, if isRough j (n + 2) then f (((n + 2 : ℕ) : ℝ) * x) else 0 := by
  induction j generalizing x with
  | zero =>
    have hsf : Summable (fun n : ℕ => f (((n + 1 : ℕ) : ℝ) * x)) := Summable.of_norm hs
    rw [iterJ, seriesS, hsf.tsum_eq_zero_add]
    simp only [Nat.zero_add, Nat.cast_one, one_mul, isRough, Finset.range_zero,
      Finset.notMem_empty, IsEmpty.forall_iff, implies_true, ite_true]
  | succ j ih =>
    set p := Nat.nth Nat.Prime j
    have hp : p.Prime := nth_prime_prime j
    have hppos : 0 < p := hp.pos
    have hpx_abs := summable_abs_mul_left f x hs p hppos
    have ih1 := ih x hs
    have ih2 := ih ((p : ℝ) * x) hpx_abs
    rw [iterJ, opJ, ih1, ih2]
    have htail_abs : Summable (fun n : ℕ => |f (((n + 2 : ℕ) : ℝ) * x)|) := by
      have := (summable_nat_add_iff 1).mpr hs
      refine this.congr fun n => by congr 3
    have h1_s : Summable (fun n : ℕ =>
        if isRough j (n + 2) then f (((n + 2 : ℕ) : ℝ) * x) else 0) :=
      Summable.of_norm (htail_abs.of_nonneg_of_le (fun _ => abs_nonneg _) fun n => by
        rw [Real.norm_eq_abs]; split_ifs <;> simp [abs_nonneg])
    have h2_s : Summable (fun n : ℕ =>
        if isRough j (n + 2) ∧ p ∣ (n + 2) then f (((n + 2 : ℕ) : ℝ) * x) else 0) :=
      Summable.of_norm (htail_abs.of_nonneg_of_le (fun _ => abs_nonneg _) fun n => by
        rw [Real.norm_eq_abs]; split_ifs <;> simp [abs_nonneg])
    have hpx_shift : f ((p : ℝ) * x) +
        ∑' n : ℕ, (if isRough j (n + 2) then f (((n + 2 : ℕ) : ℝ) * ((p : ℝ) * x)) else 0) =
        ∑' n : ℕ, if isRough j (n + 2) ∧ p ∣ (n + 2) then f (((n + 2 : ℕ) : ℝ) * x) else 0 := by
      have hterm_s : Summable (fun m : ℕ =>
          if isRough j (m + 1) then f (((m + 1 : ℕ) : ℝ) * ((p : ℝ) * x)) else 0) := by
        refine Summable.of_norm (hpx_abs.of_nonneg_of_le (fun _ => abs_nonneg _) fun m => by
          rw [Real.norm_eq_abs]; split_ifs <;> simp [abs_nonneg])
      have hsum_all : f ((p : ℝ) * x) +
          ∑' n : ℕ, (if isRough j (n + 2) then f (((n + 2 : ℕ) : ℝ) * ((p : ℝ) * x)) else 0) =
          ∑' m : ℕ, if isRough j (m + 1) then f (((m + 1 : ℕ) : ℝ) * ((p : ℝ) * x)) else 0 := by
        rw [hterm_s.tsum_eq_zero_add]
        have hr1 : isRough j 1 := by
          intro i _ hdvd
          exact (nth_prime_prime i).not_dvd_one hdvd
        rw [if_pos hr1]
        simp only [Nat.zero_add, Nat.cast_one, one_mul]
      rw [hsum_all]
      let g : ℕ → ℝ := fun n =>
        if isRough j (n + 2) ∧ p ∣ (n + 2) then f (((n + 2 : ℕ) : ℝ) * x) else 0
      let emb : ℕ → ℕ := fun m => (m + 1) * p - 2
      have hemb_add : ∀ m : ℕ, emb m + 2 = (m + 1) * p := by
        intro m
        have h2 : 2 ≤ (m + 1) * p := by nlinarith [hp.two_le]
        dsimp [emb]; omega
      have hemb_inj : Function.Injective emb := by
        intro a b hab
        have h := congrArg (· + 2) hab
        rw [hemb_add, hemb_add] at h
        have := Nat.eq_of_mul_eq_mul_right hppos h
        omega
      have hzero_out : ∀ n : ℕ, n ∉ Set.range emb → g n = 0 := by
        intro n hn
        dsimp [g]
        by_cases hcond : isRough j (n + 2) ∧ p ∣ (n + 2)
        · exfalso; apply hn
          obtain ⟨k, hk⟩ := hcond.2
          have hkpos : 1 ≤ k := by
            by_contra h0; push Not at h0
            have : k = 0 := by omega
            subst this; omega
          refine ⟨k - 1, ?_⟩
          have h1 : emb (k - 1) + 2 = n + 2 := by
            rw [hemb_add, show k - 1 + 1 = k by omega]; linarith
          omega
        · exact if_neg hcond
      have hemb_eq := hemb_inj.tsum_eq (f := g) (by
        intro n hn
        by_contra hmem
        exact hn (hzero_out n hmem))
      rw [← hemb_eq]
      refine tsum_congr fun m => ?_
      dsimp [g]
      rw [hemb_add]
      have hiff : (isRough j ((m + 1) * p) ∧ p ∣ (m + 1) * p) ↔ isRough j (m + 1) := by
        constructor
        · rintro ⟨hr, _⟩ i hi hdvd
          exact hr i hi (dvd_mul_of_dvd_left hdvd p)
        · intro hr
          refine ⟨?_, dvd_mul_left p (m + 1)⟩
          intro i hi hdvd
          rcases (nth_prime_prime i).dvd_mul.mp hdvd with h1 | h2
          · exact hr i hi h1
          · exact isRough_self j i hi h2
      by_cases hm : isRough j (m + 1)
      · rw [if_pos hm, if_pos (hiff.mpr hm)]; push_cast; ring
      · rw [if_neg hm, if_neg (fun hc => hm (hiff.mp hc))]
    rw [hpx_shift]
    have hsub_eq : (f x + ∑' n : ℕ, if isRough j (n + 2) then f (((n + 2 : ℕ) : ℝ) * x) else 0) -
        ∑' n : ℕ, (if isRough j (n + 2) ∧ p ∣ (n + 2) then f (((n + 2 : ℕ) : ℝ) * x) else 0) =
        f x + (∑' n : ℕ, (if isRough j (n + 2) then f (((n + 2 : ℕ) : ℝ) * x) else 0) -
          ∑' n : ℕ, (if isRough j (n + 2) ∧ p ∣ (n + 2) then f (((n + 2 : ℕ) : ℝ) * x) else 0)) := by
      ring
    rw [hsub_eq, ← h1_s.tsum_sub h2_s]
    congr 1
    refine tsum_congr fun n => ?_
    have hrough_succ : isRough (j + 1) (n + 2) ↔ isRough j (n + 2) ∧ ¬ p ∣ (n + 2) := by
      unfold isRough
      rw [Finset.range_add_one]
      constructor
      · intro h
        exact ⟨fun i hi => h i (Finset.mem_insert_of_mem hi), h j (Finset.mem_insert_self j _)⟩
      · rintro ⟨h1, h2⟩ i hi
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · exact h2
        · exact h1 i hi'
    by_cases h1 : isRough j (n + 2)
    · by_cases h2 : p ∣ (n + 2)
      · simp [h2, hrough_succ]
      · simp [h2, hrough_succ]
    · simp [h1, hrough_succ]

private lemma uniform_tail_and_conv (f M : ℝ → ℝ) (a : ℝ) (ha : 0 < a)
    (hbd : ∀ x > 0, |f x| ≤ M x)
    (hanti : AntitoneOn M (Set.Ioi 0))
    (hsM : Summable (fun n : ℕ => M (((n + 1 : ℕ) : ℝ) * a))) :
    (∀ (j : ℕ) (x : ℝ), a ≤ x →
      |iterJ j (seriesS f) x - f x| ≤
        ∑' n : ℕ, if Nat.nth Nat.Prime j ≤ n + 2 then M (((n + 2 : ℕ) : ℝ) * a) else 0) ∧
    TendstoUniformlyOn (fun j x => iterJ j (seriesS f) x) f Filter.atTop (Set.Ici a) := by
  have hMnn : ∀ x > 0, 0 ≤ M x := fun x hx => le_trans (abs_nonneg _) (hbd x hx)
  have hMshift : Summable (fun n : ℕ => M (((n + 2 : ℕ) : ℝ) * a)) := by
    have := (summable_nat_add_iff 1).mpr hsM
    refine this.congr fun n => by congr 2
  have htail_bd : ∀ (j : ℕ) (x : ℝ), a ≤ x →
      |iterJ j (seriesS f) x - f x| ≤
        ∑' n : ℕ, if Nat.nth Nat.Prime j ≤ n + 2 then M (((n + 2 : ℕ) : ℝ) * a) else 0 := by
    intro j x hx
    have hsf_abs : Summable (fun n : ℕ => |f (((n + 1 : ℕ) : ℝ) * x)|) := by
      refine hsM.of_nonneg_of_le (fun _ => abs_nonneg _) fun n => ?_
      have h1 : 0 < ((n + 1 : ℕ) : ℝ) * a := by positivity
      have h2 : ((n + 1 : ℕ) : ℝ) * a ≤ ((n + 1 : ℕ) : ℝ) * x :=
        mul_le_mul_of_nonneg_left hx (by positivity)
      exact le_trans (hbd _ (lt_of_lt_of_le h1 h2)) (hanti h1 (lt_of_lt_of_le h1 h2) h2)
    rw [iterJ_seriesS_eq f j x hsf_abs, add_sub_cancel_left]
    have h1_s : Summable (fun n : ℕ =>
        ‖if isRough j (n + 2) then f (((n + 2 : ℕ) : ℝ) * x) else 0‖) := by
      refine hMshift.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
      rw [Real.norm_eq_abs]
      split_ifs
      · have h1 : 0 < ((n + 2 : ℕ) : ℝ) * a := by positivity
        have h2 : ((n + 2 : ℕ) : ℝ) * a ≤ ((n + 2 : ℕ) : ℝ) * x :=
          mul_le_mul_of_nonneg_left hx (by positivity)
        exact le_trans (hbd _ (lt_of_lt_of_le h1 h2)) (hanti h1 (lt_of_lt_of_le h1 h2) h2)
      · rw [abs_zero]; exact hMnn _ (by positivity)
    have h2_s : Summable (fun n : ℕ =>
        if Nat.nth Nat.Prime j ≤ n + 2 then M (((n + 2 : ℕ) : ℝ) * a) else 0) :=
      hMshift.of_nonneg_of_le (fun n => by split_ifs <;> [exact hMnn _ (by positivity); exact le_rfl])
        (fun n => by split_ifs <;> [exact le_rfl; exact hMnn _ (by positivity)])
    calc |∑' n : ℕ, if isRough j (n + 2) then f (((n + 2 : ℕ) : ℝ) * x) else 0|
        ≤ ∑' n : ℕ, ‖if isRough j (n + 2) then f (((n + 2 : ℕ) : ℝ) * x) else 0‖ :=
          norm_tsum_le_tsum_norm h1_s
      _ ≤ ∑' n : ℕ, if Nat.nth Nat.Prime j ≤ n + 2 then M (((n + 2 : ℕ) : ℝ) * a) else 0 := by
          refine h1_s.tsum_le_tsum (fun n => ?_) h2_s
          rw [Real.norm_eq_abs]
          by_cases hr : isRough j (n + 2)
          · have hge : Nat.nth Nat.Prime j ≤ n + 2 := le_of_isRough (by omega) hr
            rw [if_pos hr, if_pos hge]
            have h1 : 0 < ((n + 2 : ℕ) : ℝ) * a := by positivity
            have h2 : ((n + 2 : ℕ) : ℝ) * a ≤ ((n + 2 : ℕ) : ℝ) * x :=
              mul_le_mul_of_nonneg_left hx (by positivity)
            exact le_trans (hbd _ (lt_of_lt_of_le h1 h2)) (hanti h1 (lt_of_lt_of_le h1 h2) h2)
          · rw [if_neg hr, abs_zero]
            split_ifs <;> [exact hMnn _ (by positivity); exact le_rfl]
  refine ⟨htail_bd, ?_⟩
  have htend : Tendsto (fun j : ℕ =>
      ∑' n : ℕ, if Nat.nth Nat.Prime j ≤ n + 2 then M (((n + 2 : ℕ) : ℝ) * a) else 0)
      atTop (𝓝 0) := by
    have hrem : Tendsto (fun j : ℕ => ∑' n : ℕ, M (((n + j + 2 : ℕ) : ℝ) * a)) atTop (𝓝 0) := by
      have h := tendsto_sum_nat_add (fun n : ℕ => M (((n + 2 : ℕ) : ℝ) * a))
      exact h.congr fun j => tsum_congr fun n => by congr 2
    have hge_add2 : ∀ j : ℕ, j + 2 ≤ Nat.nth Nat.Prime j := by
      intro j
      induction j with
      | zero => simp [Nat.nth_prime_zero_eq_two]
      | succ j ih =>
        have hlt : Nat.nth Nat.Prime j < Nat.nth Nat.Prime (j + 1) :=
          nth_prime_strictMono (Nat.lt_succ_self j)
        omega
    refine squeeze_zero (fun j => tsum_nonneg fun n => by
        split_ifs <;> [exact hMnn _ (by positivity); exact le_rfl]) (fun j => ?_) hrem
    have h1_s : Summable (fun n : ℕ =>
        if Nat.nth Nat.Prime j ≤ n + 2 then M (((n + 2 : ℕ) : ℝ) * a) else 0) :=
      hMshift.of_nonneg_of_le (fun n => by split_ifs <;> [exact hMnn _ (by positivity); exact le_rfl])
        (fun n => by split_ifs <;> [exact le_rfl; exact hMnn _ (by positivity)])
    have h2_s : Summable (fun n : ℕ => if j ≤ n then M (((n + 2 : ℕ) : ℝ) * a) else 0) :=
      hMshift.of_nonneg_of_le (fun n => by split_ifs <;> [exact hMnn _ (by positivity); exact le_rfl])
        (fun n => by split_ifs <;> [exact le_rfl; exact hMnn _ (by positivity)])
    have hstep1 : (∑' n : ℕ, if Nat.nth Nat.Prime j ≤ n + 2 then M (((n + 2 : ℕ) : ℝ) * a) else 0) ≤
        ∑' n : ℕ, if j ≤ n then M (((n + 2 : ℕ) : ℝ) * a) else 0 := by
      refine h1_s.tsum_le_tsum (fun n => ?_) h2_s
      by_cases h1 : Nat.nth Nat.Prime j ≤ n + 2
      · have h2 : j ≤ n := by have := hge_add2 j; omega
        rw [if_pos h1, if_pos h2]
      · rw [if_neg h1]
        split_ifs <;> [exact hMnn _ (by positivity); exact le_rfl]
    have hshift_eq : (∑' n : ℕ, if j ≤ n then M (((n + 2 : ℕ) : ℝ) * a) else 0) =
        ∑' k : ℕ, M (((k + j + 2 : ℕ) : ℝ) * a) := by
      have hsplit := h2_s.sum_add_tsum_nat_add j
      have hhead : (∑ i ∈ Finset.range j, if j ≤ i then M (((i + 2 : ℕ) : ℝ) * a) else 0) = 0 :=
        Finset.sum_eq_zero fun i hi => if_neg (by have := Finset.mem_range.mp hi; omega)
      rw [hhead, zero_add] at hsplit
      rw [← hsplit]
      refine tsum_congr fun k => ?_
      rw [if_pos (by omega : j ≤ k + j)]
    exact hshift_eq ▸ hstep1
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [htend.eventually (gt_mem_nhds hε)] with j hj x hx
  rw [Real.dist_eq, abs_sub_comm]
  exact lt_of_le_of_lt (htail_bd j x hx) hj

private lemma x2_exp_neg_x2_le (x : ℝ) (_hx : 0 ≤ x) :
    x ^ 2 * Real.exp (-(x ^ 2)) ≤ 2 * Real.exp (-(x ^ 2) / 2) := by
  have h1 : x ^ 2 / 2 ≤ Real.exp (x ^ 2 / 2) := by linarith [Real.add_one_le_exp (x ^ 2 / 2)]
  have h2 : x ^ 2 * Real.exp (-(x ^ 2)) = 2 * (x ^ 2 / 2 * Real.exp (-(x ^ 2) / 2)) *
      Real.exp (-(x ^ 2) / 2) := by
    rw [mul_assoc, mul_assoc, ← Real.exp_add]
    have hexp : -(x ^ 2) / 2 + -(x ^ 2) / 2 = -(x ^ 2) := by ring
    rw [hexp]; ring
  have h3 : x ^ 2 / 2 * Real.exp (-(x ^ 2) / 2) ≤ 1 := by
    calc x ^ 2 / 2 * Real.exp (-(x ^ 2) / 2)
        ≤ Real.exp (x ^ 2 / 2) * Real.exp (-(x ^ 2) / 2) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, show x ^ 2 / 2 + -(x ^ 2) / 2 = 0 by ring, Real.exp_zero]
  rw [h2]
  nlinarith [Real.exp_pos (-(x ^ 2) / 2)]

private lemma exp_neg_sq_half_le (x : ℝ) :
    Real.exp (-(x ^ 2) / 2) ≤ Real.exp (1 / 2) * Real.exp (-x) := by
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (x - 1)])

private lemma exampleF_majorant (α : ℝ) (hα : 1 < α) :
    ∃ M : ℝ → ℝ,
      (∀ x > 0, |exampleF α x| ≤ M x) ∧
      AntitoneOn M (Set.Ioi 0) ∧
      (∀ a > 0, Summable (fun n : ℕ => M (((n + 1 : ℕ) : ℝ) * a))) := by
  let M : ℝ → ℝ := fun x => 2 * (1 + α ^ 3) * Real.exp (-(x ^ 2) / 2)
  refine ⟨M, ?_, ?_, ?_⟩
  · intro x hx
    unfold exampleF
    have hαpos : 0 < α := by linarith
    have h1 : |x ^ 2 * Real.exp (-(x ^ 2))| ≤ 2 * Real.exp (-(x ^ 2) / 2) := by
      rw [abs_of_nonneg (by positivity)]
      exact x2_exp_neg_x2_le x hx.le
    have h2 : |α * (α * x) ^ 2 * Real.exp (-((α * x) ^ 2))| ≤
        2 * α ^ 3 * Real.exp (-(x ^ 2) / 2) := by
      rw [abs_of_nonneg (by positivity)]
      have hm := x2_exp_neg_x2_le (α * x) (by positivity)
      have hsq : x ^ 2 ≤ (α * x) ^ 2 := by
        have hα1 : 1 ≤ α ^ 2 := by nlinarith
        nlinarith [sq_nonneg x]
      have he : Real.exp (-((α * x) ^ 2) / 2) ≤ Real.exp (-(x ^ 2) / 2) :=
        Real.exp_le_exp.mpr (by linarith)
      have hpow : α * 2 ≤ 2 * α ^ 3 := by
        have : 1 ≤ α ^ 2 := by nlinarith
        nlinarith
      calc α * (α * x) ^ 2 * Real.exp (-((α * x) ^ 2))
          = α * ((α * x) ^ 2 * Real.exp (-((α * x) ^ 2))) := by ring
        _ ≤ α * (2 * Real.exp (-((α * x) ^ 2) / 2)) := mul_le_mul_of_nonneg_left hm hαpos.le
        _ ≤ α * (2 * Real.exp (-(x ^ 2) / 2)) := by
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by norm_num)) hαpos.le
        _ = 2 * α * Real.exp (-(x ^ 2) / 2) := by ring
        _ ≤ 2 * α ^ 3 * Real.exp (-(x ^ 2) / 2) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    calc |x ^ 2 * Real.exp (-(x ^ 2)) - α * (α * x) ^ 2 * Real.exp (-((α * x) ^ 2))|
        ≤ |x ^ 2 * Real.exp (-(x ^ 2))| + |α * (α * x) ^ 2 * Real.exp (-((α * x) ^ 2))| :=
          abs_sub _ _
      _ ≤ 2 * Real.exp (-(x ^ 2) / 2) + 2 * α ^ 3 * Real.exp (-(x ^ 2) / 2) :=
          add_le_add h1 h2
      _ = M x := by dsimp [M]; ring
  · intro x hx y hy hxy
    dsimp [M]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hsq : x ^ 2 ≤ y ^ 2 := by nlinarith [Set.mem_Ioi.mp hx, Set.mem_Ioi.mp hy]
    linarith
  · intro a ha
    have hgeom : Summable (fun n : ℕ => (Real.exp (-a)) ^ n) :=
      summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
    have hC := hgeom.mul_left (2 * (1 + α ^ 3) * Real.exp (1 / 2) * Real.exp (-a))
    refine hC.of_nonneg_of_le (fun _ => by dsimp [M]; positivity) fun n => ?_
    dsimp [M]
    have he := exp_neg_sq_half_le (((n + 1 : ℕ) : ℝ) * a)
    have hpow : Real.exp (-(((n + 1 : ℕ) : ℝ) * a)) = Real.exp (-a) * (Real.exp (-a)) ^ n := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    calc 2 * (1 + α ^ 3) * Real.exp (-((((n + 1 : ℕ) : ℝ) * a) ^ 2) / 2)
        ≤ 2 * (1 + α ^ 3) * (Real.exp (1 / 2) * Real.exp (-(((n + 1 : ℕ) : ℝ) * a))) :=
          mul_le_mul_of_nonneg_left he (by positivity)
      _ = 2 * (1 + α ^ 3) * Real.exp (1 / 2) * Real.exp (-a) * (Real.exp (-a)) ^ n := by
          rw [hpow]; ring

private lemma exampleF_props (α : ℝ) (hα : 1 < α) :
    exampleF α 0 = 0 ∧
    (∫ x in Set.Ioi (0 : ℝ), exampleF α x) = 0 ∧
    (∀ x ≥ 0,
      Filter.Tendsto (fun j => iterJ j (seriesS (exampleF α)) x) Filter.atTop
        (nhds (exampleF α x))) ∧
    (∀ a > 0,
      TendstoUniformlyOn (fun j x => iterJ j (seriesS (exampleF α)) x) (exampleF α)
        Filter.atTop (Set.Ici a)) ∧
    (∃ c > 0, ∀ ε > 0, ∀ᶠ j in Filter.atTop,
      ∃ x ∈ Set.Ioo (0 : ℝ) ε,
        c ≤ iterJ j (seriesS (exampleF α)) x - exampleF α x) ∧
    (∀ ε > 0,
      ¬ TendstoUniformlyOn (fun j x => iterJ j (seriesS (exampleF α)) x) (exampleF α)
        Filter.atTop (Set.Ioo (0 : ℝ) ε)) := by
  have hαpos : 0 < α := by linarith
  obtain ⟨M, hbd, hanti, hsM⟩ := exampleF_majorant α hα
  have hzero : exampleF α 0 = 0 := by simp [exampleF]
  have hbase_int : IntegrableOn (fun x : ℝ => x ^ 2 * Real.exp (-(x ^ 2))) (Set.Ioi 0) := by
    have hdom : IntegrableOn (fun x : ℝ => 2 * Real.exp (1 / 2) * Real.exp (-1 * x)) (Set.Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul (2 * Real.exp (1 / 2))
    refine hdom.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc x ^ 2 * Real.exp (-(x ^ 2))
        ≤ 2 * Real.exp (-(x ^ 2) / 2) := x2_exp_neg_x2_le x (Set.mem_Ioi.mp hx).le
      _ ≤ 2 * (Real.exp (1 / 2) * Real.exp (-x)) :=
          mul_le_mul_of_nonneg_left (exp_neg_sq_half_le x) (by norm_num)
      _ = 2 * Real.exp (1 / 2) * Real.exp (-1 * x) := by rw [neg_one_mul]; ring
  have hscaled_int : IntegrableOn
      (fun x : ℝ => α * ((α * x) ^ 2 * Real.exp (-((α * x) ^ 2)))) (Set.Ioi 0) := by
    have hdom : IntegrableOn
        (fun x : ℝ => 2 * α ^ 3 * Real.exp (1 / 2) * Real.exp (-1 * x)) (Set.Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul _
    refine hdom.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hxm : 0 < x := Set.mem_Ioi.mp hx
    have hm := x2_exp_neg_x2_le (α * x) (by positivity)
    have hsq : x ^ 2 ≤ (α * x) ^ 2 := by
      have hα1 : 1 ≤ α ^ 2 := by nlinarith
      nlinarith [sq_nonneg x]
    have he1 : Real.exp (-((α * x) ^ 2) / 2) ≤ Real.exp (-(x ^ 2) / 2) :=
      Real.exp_le_exp.mpr (by linarith)
    have he2 := exp_neg_sq_half_le x
    have hpow : α ≤ α ^ 3 := by
      have hα1 : 1 ≤ α ^ 2 := by nlinarith
      nlinarith
    calc α * ((α * x) ^ 2 * Real.exp (-((α * x) ^ 2)))
        ≤ α * (2 * Real.exp (-((α * x) ^ 2) / 2)) := mul_le_mul_of_nonneg_left hm hαpos.le
      _ ≤ α * (2 * Real.exp (-(x ^ 2) / 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he1 (by norm_num)) hαpos.le
      _ ≤ α * (2 * (Real.exp (1 / 2) * Real.exp (-x))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he2 (by norm_num)) hαpos.le
      _ = 2 * α * Real.exp (1 / 2) * Real.exp (-1 * x) := by rw [neg_one_mul]; ring
      _ ≤ 2 * α ^ 3 * Real.exp (1 / 2) * Real.exp (-1 * x) := by
          gcongr
  have hint : (∫ x in Set.Ioi (0 : ℝ), exampleF α x) = 0 := by
    have heq : exampleF α = fun x =>
        x ^ 2 * Real.exp (-(x ^ 2)) - α * ((α * x) ^ 2 * Real.exp (-((α * x) ^ 2))) := by
      ext x; unfold exampleF; ring
    rw [heq, integral_sub hbase_int hscaled_int]
    have hscale : (∫ x in Set.Ioi (0 : ℝ), α * ((α * x) ^ 2 * Real.exp (-((α * x) ^ 2)))) =
        ∫ u in Set.Ioi (0 : ℝ), u ^ 2 * Real.exp (-(u ^ 2)) := by
      rw [integral_const_mul,
        MeasureTheory.integral_comp_mul_left_Ioi (fun u : ℝ => u ^ 2 * Real.exp (-(u ^ 2))) 0 hαpos]
      simp [hαpos.ne']
    rw [hscale, sub_self]
  have hunif : ∀ a > 0,
      TendstoUniformlyOn (fun j x => iterJ j (seriesS (exampleF α)) x) (exampleF α)
        Filter.atTop (Set.Ici a) := fun a ha =>
    (uniform_tail_and_conv (exampleF α) M a ha hbd hanti (hsM a ha)).2
  have hpt : ∀ x ≥ 0,
      Tendsto (fun j => iterJ j (seriesS (exampleF α)) x) atTop (𝓝 (exampleF α x)) := by
    intro x hx
    rcases eq_or_lt_of_le hx with rfl | hxpos
    · have hS0 : ∀ j : ℕ, iterJ j (seriesS (exampleF α)) 0 = 0 := by
        intro j
        rw [iterJ_moebius]
        refine Finset.sum_eq_zero fun d _ => ?_
        simp [seriesS, hzero]
      simp_rw [hS0, hzero]
      exact tendsto_const_nhds
    · exact (hunif x hxpos).tendsto_at (by simp : x ∈ Set.Ici x)
  -- Non-uniform convergence near 0
  have hα2 : 0 < α ^ 2 - 1 := by nlinarith
  obtain ⟨y0, hy0_ge1, hy0_exp⟩ : ∃ y0 : ℝ, 1 ≤ y0 ∧ 2 * α ^ 3 ≤ Real.exp ((α ^ 2 - 1) * y0 ^ 2) := by
    refine ⟨max 1 (Real.sqrt (Real.log (2 * α ^ 3) / (α ^ 2 - 1) + 1)), le_max_left _ _, ?_⟩
    have hlog_le : Real.log (2 * α ^ 3) ≤ (α ^ 2 - 1) *
        (max 1 (Real.sqrt (Real.log (2 * α ^ 3) / (α ^ 2 - 1) + 1))) ^ 2 := by
      have hpos : 0 < 2 * α ^ 3 := by positivity
      have hlog_nn : 0 ≤ Real.log (2 * α ^ 3) := Real.log_nonneg (by nlinarith)
      have hsq_ge : Real.log (2 * α ^ 3) / (α ^ 2 - 1) + 1 ≤
          (max 1 (Real.sqrt (Real.log (2 * α ^ 3) / (α ^ 2 - 1) + 1))) ^ 2 := by
        have hs : Real.sqrt (Real.log (2 * α ^ 3) / (α ^ 2 - 1) + 1) ≤
            max 1 (Real.sqrt (Real.log (2 * α ^ 3) / (α ^ 2 - 1) + 1)) := le_max_right _ _
        have hnn : 0 ≤ Real.log (2 * α ^ 3) / (α ^ 2 - 1) + 1 :=
          add_nonneg (div_nonneg hlog_nn hα2.le) zero_le_one
        calc Real.log (2 * α ^ 3) / (α ^ 2 - 1) + 1
            = (Real.sqrt (Real.log (2 * α ^ 3) / (α ^ 2 - 1) + 1)) ^ 2 :=
              (Real.sq_sqrt hnn).symm
          _ ≤ (max 1 (Real.sqrt (Real.log (2 * α ^ 3) / (α ^ 2 - 1) + 1))) ^ 2 := by
              nlinarith [Real.sqrt_nonneg (Real.log (2 * α ^ 3) / (α ^ 2 - 1) + 1)]
      have hmul := mul_le_mul_of_nonneg_left hsq_ge hα2.le
      have hdiv : (α ^ 2 - 1) * (Real.log (2 * α ^ 3) / (α ^ 2 - 1)) = Real.log (2 * α ^ 3) :=
        mul_div_cancel₀ _ hα2.ne'
      linarith
    calc 2 * α ^ 3
        = Real.exp (Real.log (2 * α ^ 3)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp ((α ^ 2 - 1) *
            (max 1 (Real.sqrt (Real.log (2 * α ^ 3) / (α ^ 2 - 1) + 1))) ^ 2) :=
          Real.exp_le_exp.mpr hlog_le
  have hf_pos : ∀ y : ℝ, y0 ≤ y → 0 ≤ exampleF α y := by
    intro y hy
    unfold exampleF
    have he : α ^ 3 ≤ Real.exp ((α ^ 2 - 1) * y ^ 2) := by
      have hsq : y0 ^ 2 ≤ y ^ 2 := by nlinarith
      calc α ^ 3 ≤ 2 * α ^ 3 := by linarith [pow_pos hαpos 3]
        _ ≤ Real.exp ((α ^ 2 - 1) * y0 ^ 2) := hy0_exp
        _ ≤ Real.exp ((α ^ 2 - 1) * y ^ 2) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsq hα2.le)
    have hfac : α * (α * y) ^ 2 * Real.exp (-((α * y) ^ 2)) ≤ y ^ 2 * Real.exp (-(y ^ 2)) := by
      have hrel : Real.exp (-((α * y) ^ 2)) =
          Real.exp (-(y ^ 2)) * (Real.exp ((α ^ 2 - 1) * y ^ 2))⁻¹ := by
        rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
      rw [hrel]
      have hinv : α ^ 3 * (Real.exp ((α ^ 2 - 1) * y ^ 2))⁻¹ ≤ 1 := by
        rw [mul_inv_le_iff₀ (Real.exp_pos _)]; linarith
      calc α * (α * y) ^ 2 * (Real.exp (-(y ^ 2)) * (Real.exp ((α ^ 2 - 1) * y ^ 2))⁻¹)
          = (α ^ 3 * (Real.exp ((α ^ 2 - 1) * y ^ 2))⁻¹) * (y ^ 2 * Real.exp (-(y ^ 2))) := by ring
        _ ≤ 1 * (y ^ 2 * Real.exp (-(y ^ 2))) :=
            mul_le_mul_of_nonneg_right hinv (by positivity)
        _ = y ^ 2 * Real.exp (-(y ^ 2)) := one_mul _
    linarith
  have hc_pos : 0 < exampleF α y0 := by
    unfold exampleF
    have hrel : Real.exp (-((α * y0) ^ 2)) =
        Real.exp (-(y0 ^ 2)) * (Real.exp ((α ^ 2 - 1) * y0 ^ 2))⁻¹ := by
      rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
    rw [hrel]
    have hinv : α ^ 3 * (Real.exp ((α ^ 2 - 1) * y0 ^ 2))⁻¹ ≤ 1 / 2 := by
      rw [mul_inv_le_iff₀ (Real.exp_pos _)]; linarith
    have hy0_pos : 0 < y0 ^ 2 * Real.exp (-(y0 ^ 2)) := by positivity
    calc (0 : ℝ)
        < (1 / 2) * (y0 ^ 2 * Real.exp (-(y0 ^ 2))) := by positivity
      _ = y0 ^ 2 * Real.exp (-(y0 ^ 2)) - (1 / 2) * (y0 ^ 2 * Real.exp (-(y0 ^ 2))) := by ring
      _ ≤ y0 ^ 2 * Real.exp (-(y0 ^ 2)) -
          (α ^ 3 * (Real.exp ((α ^ 2 - 1) * y0 ^ 2))⁻¹) * (y0 ^ 2 * Real.exp (-(y0 ^ 2))) := by
          linarith [mul_le_mul_of_nonneg_right hinv hy0_pos.le]
      _ = y0 ^ 2 * Real.exp (-(y0 ^ 2)) -
          α * (α * y0) ^ 2 * (Real.exp (-(y0 ^ 2)) * (Real.exp ((α ^ 2 - 1) * y0 ^ 2))⁻¹) := by
          ring
  have hlower_all : ∀ j : ℕ,
      exampleF α y0 ≤
        iterJ j (seriesS (exampleF α)) (y0 / (Nat.nth Nat.Prime j : ℝ)) -
          exampleF α (y0 / (Nat.nth Nat.Prime j : ℝ)) := by
    intro j
    set p := Nat.nth Nat.Prime j
    have hppos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (nth_prime_pos j)
    set x := y0 / (p : ℝ)
    have hxpos : 0 < x := div_pos (by linarith) hppos
    have hs_abs : Summable (fun n : ℕ => |exampleF α (((n + 1 : ℕ) : ℝ) * x)|) := by
      refine (hsM x hxpos).of_nonneg_of_le (fun _ => abs_nonneg _) fun n => hbd _ (by positivity)
    rw [iterJ_seriesS_eq (exampleF α) j x hs_abs, add_sub_cancel_left]
    have htail_s : Summable (fun n : ℕ =>
        if isRough j (n + 2) then exampleF α (((n + 2 : ℕ) : ℝ) * x) else 0) := by
      have h1 := (summable_nat_add_iff 1).mpr hs_abs
      refine Summable.of_norm (h1.of_nonneg_of_le (fun _ => abs_nonneg _) fun n => ?_)
      split_ifs
      · rw [Real.norm_eq_abs]
      · simp [abs_nonneg]
    have hnn : ∀ n : ℕ, 0 ≤ if isRough j (n + 2) then exampleF α (((n + 2 : ℕ) : ℝ) * x) else 0 := by
      intro n
      split_ifs with hr
      · have hge : p ≤ n + 2 := le_of_isRough (by omega) hr
        have hy : y0 ≤ ((n + 2 : ℕ) : ℝ) * x := by
          dsimp [x]
          rw [mul_div_assoc', le_div_iff₀ hppos]
          have : (p : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := Nat.cast_le.mpr hge
          nlinarith
        exact hf_pos _ hy
      · exact le_rfl
    have hle := htail_s.le_tsum (p - 2) (fun n _ => hnn n)
    have hp2 : p - 2 + 2 = p := by have := (nth_prime_prime j).two_le; omega
    have hval : (if isRough j (p - 2 + 2) then exampleF α (((p - 2 + 2 : ℕ) : ℝ) * x) else 0) =
        exampleF α y0 := by
      rw [hp2, if_pos (isRough_self j)]
      congr 1; dsimp [x]; exact mul_div_cancel₀ y0 hppos.ne'
    rw [hval] at hle
    exact hle
  have hnot_ev : ∃ c > 0, ∀ ε > 0, ∀ᶠ j in atTop,
      ∃ x ∈ Set.Ioo (0 : ℝ) ε, c ≤ iterJ j (seriesS (exampleF α)) x - exampleF α x := by
    refine ⟨exampleF α y0, hc_pos, fun ε hε => ?_⟩
    obtain ⟨J, hJ⟩ := exists_nat_gt (y0 / ε)
    filter_upwards [Filter.eventually_ge_atTop J] with j hj
    set p := Nat.nth Nat.Prime j
    have hppos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (nth_prime_pos j)
    refine ⟨y0 / (p : ℝ), ⟨div_pos (by linarith) hppos, ?_⟩, hlower_all j⟩
    have hp_ge : (j : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr (nth_prime_strictMono.id_le j)
    have hJp : y0 / ε < (p : ℝ) := lt_of_lt_of_le hJ (le_trans (Nat.cast_le.mpr hj) hp_ge)
    rw [div_lt_iff₀ hppos]
    have := (div_lt_iff₀ hε).mp hJp
    linarith
  have hnot_unif : ∀ ε > 0,
      ¬ TendstoUniformlyOn (fun j x => iterJ j (seriesS (exampleF α)) x) (exampleF α)
        atTop (Set.Ioo (0 : ℝ) ε) := by
    intro ε hε hun
    rw [Metric.tendstoUniformlyOn_iff] at hun
    have h1 := hun (exampleF α y0) hc_pos
    obtain ⟨c, hc, hce⟩ := hnot_ev
    -- Directly contradict using exampleF α y0
    obtain ⟨J, hJ⟩ := exists_nat_gt (y0 / ε)
    have h2 : ∀ᶠ j in atTop, ∀ x ∈ Set.Ioo (0 : ℝ) ε,
        |iterJ j (seriesS (exampleF α)) x - exampleF α x| < exampleF α y0 := by
      filter_upwards [h1] with j hj x hx
      have := hj x hx
      rw [Real.dist_eq, abs_sub_comm] at this
      exact this
    obtain ⟨j, hj_lt, hj_ge⟩ := (h2.and (Filter.eventually_ge_atTop J)).exists
    set p := Nat.nth Nat.Prime j
    have hppos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (nth_prime_pos j)
    have hxmem : y0 / (p : ℝ) ∈ Set.Ioo (0 : ℝ) ε := by
      refine ⟨div_pos (by linarith) hppos, ?_⟩
      have hp_ge : (j : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr (nth_prime_strictMono.id_le j)
      have hJp : y0 / ε < (p : ℝ) := lt_of_lt_of_le hJ (le_trans (Nat.cast_le.mpr hj_ge) hp_ge)
      rw [div_lt_iff₀ hppos]
      have := (div_lt_iff₀ hε).mp hJp
      linarith
    have hlt := hj_lt _ hxmem
    have hge := hlower_all j
    linarith [le_abs_self (iterJ j (seriesS (exampleF α)) (y0 / (p : ℝ)) -
      exampleF α (y0 / (p : ℝ)))]
  exact ⟨hzero, hint, hpt, hunif, hnot_ev, hnot_unif⟩

private lemma exampleF_two_lower (j : ℕ) :
    (1 / 5 : ℝ) ≤
      iterJ j (seriesS (exampleF 2)) (1 / (Nat.nth Nat.Prime j : ℝ)) -
        exampleF 2 (1 / (Nat.nth Nat.Prime j : ℝ)) := by
  have he_lo : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he_hi : Real.exp 1 < (2.719 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he3_gt : (8 : ℝ) ≤ Real.exp 3 := by
    have : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h2 3
  have hf_pos : ∀ y : ℝ, 1 ≤ y → 0 ≤ exampleF 2 y := by
    intro y hy
    unfold exampleF
    have hrel : Real.exp (-((2 * y) ^ 2)) =
        Real.exp (-(y ^ 2)) * (Real.exp (3 * y ^ 2))⁻¹ := by
      rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
    rw [hrel]
    have hexp : (8 : ℝ) ≤ Real.exp (3 * y ^ 2) :=
      le_trans he3_gt (Real.exp_le_exp.mpr (by nlinarith))
    have hinv : 8 * (Real.exp (3 * y ^ 2))⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ (Real.exp_pos _)]; linarith
    have hfac : 2 * (2 * y) ^ 2 * (Real.exp (-(y ^ 2)) * (Real.exp (3 * y ^ 2))⁻¹) ≤
        y ^ 2 * Real.exp (-(y ^ 2)) := by
      calc 2 * (2 * y) ^ 2 * (Real.exp (-(y ^ 2)) * (Real.exp (3 * y ^ 2))⁻¹)
          = (8 * (Real.exp (3 * y ^ 2))⁻¹) * (y ^ 2 * Real.exp (-(y ^ 2))) := by ring
        _ ≤ 1 * (y ^ 2 * Real.exp (-(y ^ 2))) :=
            mul_le_mul_of_nonneg_right hinv (by positivity)
        _ = y ^ 2 * Real.exp (-(y ^ 2)) := one_mul _
    linarith
  have hf1_ge : (1 / 5 : ℝ) ≤ exampleF 2 1 := by
    unfold exampleF
    have he1 : Real.exp (-1 : ℝ) = (Real.exp 1)⁻¹ := Real.exp_neg 1
    have he4 : Real.exp (-4 : ℝ) = ((Real.exp 1) ^ 4)⁻¹ := by
      rw [Real.exp_neg, ← Real.exp_nat_mul]; norm_num
    rw [show -((1 : ℝ) ^ 2) = (-1 : ℝ) by norm_num,
      show -((2 * (1 : ℝ)) ^ 2) = (-4 : ℝ) by norm_num, he1, he4]
    have hp : 0 < Real.exp 1 := Real.exp_pos 1
    have h4 : 0 < (Real.exp 1) ^ 4 := by positivity
    rw [show (1 : ℝ) ^ 2 * (Real.exp 1)⁻¹ - 2 * (2 * (1 : ℝ)) ^ 2 * ((Real.exp 1) ^ 4)⁻¹ =
      ((Real.exp 1) ^ 3 - 8) / (Real.exp 1) ^ 4 by field_simp; ring]
    rw [le_div_iff₀ h4]
    nlinarith [sq_nonneg (Real.exp 1 - 2.718)]
  obtain ⟨M, hbd, _, hsM⟩ := exampleF_majorant 2 (by norm_num)
  set p := Nat.nth Nat.Prime j
  have hppos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (nth_prime_pos j)
  set x := 1 / (p : ℝ)
  have hxpos : 0 < x := div_pos zero_lt_one hppos
  have hs_abs : Summable (fun n : ℕ => |exampleF 2 (((n + 1 : ℕ) : ℝ) * x)|) :=
    (hsM x hxpos).of_nonneg_of_le (fun _ => abs_nonneg _) fun n => hbd _ (by positivity)
  rw [iterJ_seriesS_eq (exampleF 2) j x hs_abs, add_sub_cancel_left]
  have htail_s : Summable (fun n : ℕ =>
      if isRough j (n + 2) then exampleF 2 (((n + 2 : ℕ) : ℝ) * x) else 0) := by
    have h1 := (summable_nat_add_iff 1).mpr hs_abs
    refine Summable.of_norm (h1.of_nonneg_of_le (fun _ => abs_nonneg _) fun n => ?_)
    split_ifs
    · rw [Real.norm_eq_abs]
    · simp [abs_nonneg]
  have hnn : ∀ n : ℕ, 0 ≤ if isRough j (n + 2) then exampleF 2 (((n + 2 : ℕ) : ℝ) * x) else 0 := by
    intro n
    split_ifs with hr
    · have hge : p ≤ n + 2 := le_of_isRough (by omega) hr
      have hy : 1 ≤ ((n + 2 : ℕ) : ℝ) * x := by
        dsimp [x]
        rw [mul_div_assoc', one_le_div hppos]
        simpa using (Nat.cast_le (α := ℝ)).mpr hge
      exact hf_pos _ hy
    · exact le_rfl
  have hle := htail_s.le_tsum (p - 2) (fun n _ => hnn n)
  have hp2 : p - 2 + 2 = p := by have := (nth_prime_prime j).two_le; omega
  have hval : (if isRough j (p - 2 + 2) then exampleF 2 (((p - 2 + 2 : ℕ) : ℝ) * x) else 0) =
      exampleF 2 1 := by
    rw [hp2, if_pos (isRough_self j)]
    congr 1; dsimp [x]; field_simp
  rw [hval] at hle
  exact le_trans hf1_ge hle

private lemma finite_moebius (f g : ℕ → ℤ) :
    (∀ n > 0, ∑ i ∈ n.divisors, f i = g n) ↔
      ∀ n > 0, ∑ x ∈ n.divisorsAntidiagonal, moebius x.1 * g x.2 = f n :=
  ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq

end OMA.P_mo_200524_c2

theorem OMA.solution : type_of% @OMA.S_mo_200524_c2.main :=
  ⟨OMA.P_mo_200524_c2.iterJ_moebius,
   OMA.P_mo_200524_c2.iterJ_seriesS_eq,
   OMA.P_mo_200524_c2.uniform_tail_and_conv,
   OMA.P_mo_200524_c2.exampleF_props,
   OMA.P_mo_200524_c2.exampleF_two_lower,
   OMA.P_mo_200524_c2.finite_moebius⟩
