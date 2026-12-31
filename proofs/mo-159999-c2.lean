import OMAStatements.S_mo_159999_c2

open OMA.S_mo_159999_c2 MvPolynomial Filter
open scoped Topology BigOperators


private abbrev P := MvPolynomial (Fin 2) ℂ

private noncomputable def step (F : Fin 2 → P) : P →+* P := eval₂Hom C F

private theorem step_comp (F G : Fin 2 → P) (p : P) :
    step F (step G p) = step (fun i => step F (G i)) p := by
  have h : (step F).comp (step G) = step (fun i => step F (G i)) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [step]
    · intro i
      simp [step]
  exact DFunLike.congr_fun h p

private theorem step_coordinates (F : Fin 2 → P) (k : ℕ) (i : Fin 2) :
    step F (coordinates F k i) = coordinates F (k + 1) i := by
  induction k generalizing i with
  | zero => simp [step, coordinates]
  | succ k ih =>
    change step F (step (coordinates F k) (F i)) =
      step (coordinates F (k + 1)) (F i)
    rw [step_comp]
    exact congrArg (fun G => step G (F i)) (funext ih)

private theorem degree_pair (m : Fin 2 →₀ ℕ) (i j : Fin 2) (hij : i ≠ j) :
    (m.sum fun _ e => e) = m i + m j := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp_all [add_comm]

private theorem prod_pair (F : Fin 2 → P) (m : Fin 2 →₀ ℕ)
    (i j : Fin 2) (hij : i ≠ j) :
    (∏ v, F v ^ m v) = F i ^ m i * F j ^ m j := by
  rw [Fin.prod_univ_two]
  fin_cases i <;> fin_cases j <;> simp_all [mul_comm]

private theorem upper (F : Fin 2 → P) (p : P) :
    (step F p).totalDegree ≤ p.totalDegree * max (F 0).totalDegree (F 1).totalDegree := by
  classical
  change (eval₂ C F p).totalDegree ≤ _
  rw [eval₂_eq']
  apply totalDegree_finsetSum_le
  intro m hm
  rw [Fin.prod_univ_two]
  have hd := le_totalDegree hm
  rw [degree_pair m 0 1 (by decide)] at hd
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_mul _ _).trans ?_
  refine (Nat.add_le_add (totalDegree_pow _ _) (totalDegree_pow _ _)).trans ?_
  exact (Nat.add_le_add (Nat.mul_le_mul_left _ (le_max_left _ _))
    (Nat.mul_le_mul_left _ (le_max_right _ _))).trans
    (by simpa [Nat.add_mul] using (Nat.mul_le_mul_right
      (max (F 0).totalDegree (F 1).totalDegree) hd))

private theorem degree_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → P)
    {m : ι} (hm : m ∈ s)
    (h : ∀ n ∈ s, n ≠ m → (f n).totalDegree < (f m).totalDegree)
    (hd : 0 < (f m).totalDegree) :
    (∑ n ∈ s, f n).totalDegree = (f m).totalDegree := by
  have he : (∑ n ∈ s.erase m, f n).totalDegree ≤ (f m).totalDegree - 1 :=
    totalDegree_finsetSum_le fun n hn =>
      Nat.le_sub_one_of_lt (h n (Finset.mem_of_mem_erase hn) (Finset.ne_of_mem_erase hn))
  rw [← Finset.add_sum_erase _ _ hm]
  exact totalDegree_add_eq_left_of_totalDegree_lt (by omega)

private theorem degree_pow {p : P} (hp : p ≠ 0) (n : ℕ) :
    (p ^ n).totalDegree = n * p.totalDegree := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, totalDegree_mul_of_isDomain (pow_ne_zero _ hp) hp, ih, Nat.succ_mul]

private theorem lower (F : Fin 2 → P) (p : P) (i j : Fin 2) (hij : i ≠ j)
    (hpos : 0 < (F j).totalDegree)
    (hgap : p.totalDegree * (F j).totalDegree < (F i).totalDegree)
    (hdep : ∃ m ∈ p.support, 0 < m i) :
    (F i).totalDegree ≤ (step F p).totalDegree := by
  classical
  let w (m : Fin 2 →₀ ℕ) := m i * (F i).totalDegree + m j * (F j).totalDegree
  let f (m : Fin 2 →₀ ℕ) := C (p.coeff m) * ∏ v, F v ^ m v
  have hx : 0 < (F i).totalDegree := Nat.zero_le _ |>.trans_lt hgap
  have hn (v : Fin 2) (hv : 0 < (F v).totalDegree) : F v ≠ 0 := by
    intro hz
    simp [hz] at hv
  have hf m (hm : m ∈ p.support) : (f m).totalDegree = w m := by
    have hc : C (p.coeff m) ≠ (0 : P) := by simpa [mem_support_iff] using hm
    dsimp [f, w]
    rw [prod_pair F m i j hij,
      totalDegree_mul_of_isDomain hc (mul_ne_zero (pow_ne_zero _ (hn _ hx))
        (pow_ne_zero _ (hn _ hpos))), totalDegree_C, zero_add,
      totalDegree_mul_of_isDomain (pow_ne_zero _ (hn _ hx)) (pow_ne_zero _ (hn _ hpos))]
    rw [degree_pow (hn _ hx), degree_pow (hn _ hpos)]
  have hsmall m (hm : m ∈ p.support) : m j * (F j).totalDegree < (F i).totalDegree := by
    apply lt_of_le_of_lt _ hgap
    apply Nat.mul_le_mul_right
    have hd := le_totalDegree hm
    rw [degree_pair m i j hij] at hd
    omega
  have hstrict {a b} (ha : a ∈ p.support) (hab : a i < b i) : w a < w b := by
    dsimp [w]
    have hmul := Nat.mul_le_mul_right (F i).totalDegree (show a i + 1 ≤ b i by omega)
    rw [Nat.add_mul, one_mul] at hmul
    have := hsmall a ha
    omega
  obtain ⟨m₀, hm₀, h₀⟩ := hdep
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image p.support w ⟨m₀, hm₀⟩
  have htop : (F i).totalDegree ≤ w m :=
    (le_add_of_le_left (by simpa using Nat.mul_le_mul_right (F i).totalDegree h₀)).trans
      (hmax m₀ hm₀)
  change (F i).totalDegree ≤ (eval₂ C F p).totalDegree
  rw [eval₂_eq', degree_sum p.support f hm ?_ (by rw [hf m hm]; omega), hf m hm]
  · exact htop
  · intro n hmem hne
    rw [hf n hmem, hf m hm]
    rcases lt_trichotomy (n i) (m i) with hi | hi | hi
    · exact hstrict hmem hi
    · have hj : n j < m j := by
        by_contra! hle
        have hn := hmax n hmem
        dsimp [w] at hn
        rw [hi] at hn
        have he : n j = m j := by
          by_contra h'
          have hl := Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne hle (Ne.symm h')) hpos
          omega
        apply hne
        ext v
        fin_cases i <;> fin_cases j <;> fin_cases v <;> simp_all
      dsimp [w]
      rw [hi]
      exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hj hpos) _
    · exact (not_lt_of_ge (hmax n hmem) (hstrict hm hi)).elim

private theorem dep (F : Fin 2 → P) (h : Nonreducible F) (i j : Fin 2)
    (hij : i ≠ j) : ∃ m ∈ (F j).support, 0 < m i := by
  by_contra! hn
  obtain ⟨a, b, hab, hne⟩ := h j
  apply hne
  change eval₂ (RingHom.id ℂ) a (F j) = eval₂ (RingHom.id ℂ) b (F j)
  apply eval₂_congr
  intro v m hv hm
  by_cases hj : v = j
  · simpa [hj] using hab
  · have hi : v = i := by
      fin_cases v <;> fin_cases i <;> fin_cases j <;> simp_all
    subst v
    exact (Finsupp.mem_support_iff.mp hv (Nat.eq_zero_of_le_zero
      (hn m (mem_support_iff.mpr hm)))).elim

private theorem step_line (G : Fin 2 → P) (j : Fin 2) (c : ℂ)
    (h : G j = C c) (p : P) :
    step G p = Polynomial.aeval (G (1 - j))
      (eval₂Hom Polynomial.C (fun v => if v = j then Polynomial.C c else Polynomial.X) p) := by
  classical
  let S := eval₂Hom Polynomial.C (fun v : Fin 2 => if v = j then Polynomial.C c else Polynomial.X)
  have hh : step G = (Polynomial.aeval (G (1 - j))).toRingHom.comp S := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [step, S, algebraMap_eq]
    · intro v
      have hv : v = j ∨ v = 1 - j := by fin_cases j <;> fin_cases v <;> decide
      rcases hv with rfl | hv
      · simpa [step, S, algebraMap_eq] using h
      · subst v
        have hn : 1 - j ≠ j := by fin_cases j <;> decide
        simp [step, S, hn]
  exact DFunLike.congr_fun hh p

private theorem line_dvd (j : Fin 2) (c : ℂ) (p : P) :
    X j - C c ∣ p - step (fun v => if v = j then C c else X v) p := by
  classical
  let S : P →+* P := step (fun v => if v = j then C c else X v)
  change X j - C c ∣ p - S p
  induction p using MvPolynomial.induction_on with
  | C a =>
    have he : S (C a) = C a := by simp [S, step]
    rw [he, sub_self]
    exact dvd_zero _
  | add a b ha hb =>
    rw [map_add, add_sub_add_comm]
    exact dvd_add ha hb
  | mul_X a v ha =>
    have hv : X j - C c ∣ X v - S (X v) := by
      by_cases he : v = j <;> simp [he, S, step]
    rw [map_mul, show a * X v - S a * S (X v) =
      (a - S a) * X v + S a * (X v - S (X v)) by ring]
    exact dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_right hv _)

private theorem aeval_nonconstant {q : Polynomial ℂ} {a : P}
    (ha : 0 < a.totalDegree) (hz : Polynomial.aeval a q = 0) : q = 0 := by
  by_contra hq
  have hs : (q.map (algebraMap ℂ ℂ)).Splits := IsAlgClosed.splits _
  have hm := (Polynomial.mem_rootSet (p := q) (S := P)).2 ⟨hq, hz⟩
  rw [← hs.image_rootSet_algebraMap (B := P)] at hm
  obtain ⟨c, _, hc⟩ := hm
  have hca : a = C c := hc.symm
  simp [hca] at ha

private theorem positive (F : Fin 2 → P) (h : Nonreducible F)
    (hg : Tendsto (fun k => max (coordinates F k 0).totalDegree
      (coordinates F k 1).totalDegree) atTop atTop) (k : ℕ) (j : Fin 2) :
    0 < (coordinates F k j).totalDegree := by
  classical
  have hmax (n : ℕ) : 0 < max (coordinates F n 0).totalDegree
      (coordinates F n 1).totalDegree := by
    by_contra! hn
    have hz (m : ℕ) : ∀ v, (coordinates F (n + m) v).totalDegree = 0 := by
      induction m with
      | zero =>
        intro v
        rw [Nat.add_zero]
        fin_cases v
        · change (coordinates F n 0).totalDegree = 0
          exact Nat.eq_zero_of_le_zero ((le_max_left _ _).trans hn)
        · change (coordinates F n 1).totalDegree = 0
          exact Nat.eq_zero_of_le_zero ((le_max_right _ _).trans hn)
      | succ m ih =>
        intro v
        have hu := upper F (coordinates F (n + m) v)
        rw [step_coordinates, ih v, zero_mul] at hu
        exact Nat.eq_zero_of_le_zero hu
    obtain ⟨m, hm⟩ := eventually_atTop.1 (hg.eventually_ge_atTop 1)
    specialize hm (n + m) (by omega)
    simp [hz] at hm
  induction k with
  | zero => simp [coordinates]
  | succ k ih =>
    by_contra! hz
    let c := (coordinates F (k + 1) j).coeff 0
    have hc : coordinates F (k + 1) j = C c :=
      totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hz)
    have ha : 0 < (coordinates F (k + 1) (1 - j)).totalDegree := by
      have hm := hmax (k + 1)
      fin_cases j
      · change 0 < (coordinates F (k + 1) 1).totalDegree
        change (coordinates F (k + 1) 0).totalDegree ≤ 0 at hz
        omega
      · change 0 < (coordinates F (k + 1) 0).totalDegree
        change (coordinates F (k + 1) 1).totalDegree ≤ 0 at hz
        omega
    have hne : F j - C c ≠ 0 := by
      intro he
      obtain ⟨a, b, _, hne⟩ := h j
      rw [sub_eq_zero.mp he] at hne
      simp at hne
    have hd : (X j - C c : P).totalDegree = 1 := by
      rw [sub_eq_add_neg, totalDegree_add_eq_left_of_totalDegree_lt]
      · simp
      · simp
    have hex : ∃ d, ∃ p : P, p.totalDegree = d ∧ p ≠ 0 ∧ step F p = 0 := by
      refine ⟨_, coordinates F k j - C c, rfl, ?_, ?_⟩
      · intro he
        have h0 := congrArg totalDegree (sub_eq_zero.mp he)
        simp at h0
        omega
      · simp [map_sub, step_coordinates, hc, show step F (C c) = C c by simp [step]]
    obtain ⟨p, hpdeg, hp, hpz⟩ := Nat.find_spec hex
    have hpk : step (coordinates F (k + 1)) p = 0 := by
      have he := step_comp (coordinates F k) F p
      rw [hpz, map_zero] at he
      exact he.symm
    rw [step_line _ _ _ hc] at hpk
    have he := aeval_nonconstant ha hpk
    have hs : step (fun v => if v = j then C c else X v) p = 0 := by
      rw [step_line _ j c (by simp), he, map_zero]
    obtain ⟨q, hq⟩ := line_dvd j c p
    rw [hs, sub_zero] at hq
    have hqn : q ≠ 0 := by intro hqz; simp [hqz] at hq; exact hp hq
    have hqz : step F q = 0 := by
      rw [hq, map_mul] at hpz
      apply (mul_eq_zero.mp hpz).resolve_left
      rw [map_sub]
      simpa [step] using hne
    have hlt : q.totalDegree < Nat.find hex := by
      have hdne : (X j - C c : P) ≠ 0 := by intro hd0; simp [hd0] at hd
      rw [← hpdeg, hq, totalDegree_mul_of_isDomain hdne hqn, hd]
      omega
    exact Nat.find_min hex hlt ⟨q, rfl, hqn, hqz⟩

private theorem bounded (F : Fin 2 → P) (h : Nonreducible F)
    (hg : Tendsto (fun k => max (coordinates F k 0).totalDegree
      (coordinates F k 1).totalDegree) atTop atTop) (k : ℕ) (i j : Fin 2) (hij : i ≠ j) :
    (coordinates F k i).totalDegree ≤
      (coordinates F k j).totalDegree * max (F 0).totalDegree (F 1).totalDegree := by
  by_contra! hgap
  have hdeg : (F j).totalDegree ≤ max (F 0).totalDegree (F 1).totalDegree := by
    fin_cases j
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hl := lower (coordinates F k) (F j) i j hij (positive F h hg k j)
    (lt_of_le_of_lt (by simpa [Nat.mul_comm] using (Nat.mul_le_mul_right
      (coordinates F k j).totalDegree hdeg)) hgap) (dep F h i j hij)
  change (coordinates F k i).totalDegree ≤ (coordinates F (k + 1) j).totalDegree at hl
  rw [← step_coordinates F k j] at hl
  exact hgap.not_ge (hl.trans (upper F _))

theorem OMA.solution : type_of% @OMA.S_mo_159999_c2.main := by
  intro F h hg
  let A (k : ℕ) := (coordinates F k 0).totalDegree
  let B (k : ℕ) := (coordinates F k 1).totalDegree
  let M := max (F 0).totalDegree (F 1).totalDegree
  have hAB (k : ℕ) : A k ≤ B k * M := bounded F h hg k 0 1 (by decide)
  have hBA (k : ℕ) : B k ≤ A k * M := bounded F h hg k 1 0 (by decide)
  have hM : 0 < M := by
    have hb := hAB 0
    have ha : A 0 = 1 := by simp [A, coordinates]
    rw [ha] at hb
    by_contra! hm
    simp [Nat.eq_zero_of_le_zero hm] at hb
  have hBt : Tendsto B atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [hg.eventually_ge_atTop (n * M)] with k hk
    have hl : max (A k) (B k) ≤ B k * M :=
      max_le (hAB k) (Nat.le_mul_of_pos_right _ hM)
    exact Nat.le_of_mul_le_mul_right (hk.trans hl) hM
  have hL : Tendsto (fun k => Real.log (B k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_iff.2 hBt)
  have ht : Tendsto (fun k => Real.log (M : ℝ) / Real.log (B k : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hL
  change Tendsto (fun k => Real.log (A k : ℝ) / Real.log (B k : ℝ)) atTop (nhds 1)
  have h1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1) := tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using h1.sub ht)
    (by simpa using h1.add ht) ?_ ?_
  · filter_upwards [hL.eventually_gt_atTop 0] with k hk
    have hA : 0 < (A k : ℝ) := by exact_mod_cast positive F h hg k 0
    have hB : 0 < (B k : ℝ) := by exact_mod_cast positive F h hg k 1
    have hm : 0 < (M : ℝ) := by exact_mod_cast hM
    have hl := Real.log_le_log hB (show (B k : ℝ) ≤ (A k : ℝ) * M by exact_mod_cast hBA k)
    rw [Real.log_mul hA.ne' hm.ne'] at hl
    rw [one_sub_div hk.ne']
    exact div_le_div_of_nonneg_right (by linarith) hk.le
  · filter_upwards [hL.eventually_gt_atTop 0] with k hk
    have hA : 0 < (A k : ℝ) := by exact_mod_cast positive F h hg k 0
    have hB : 0 < (B k : ℝ) := by exact_mod_cast positive F h hg k 1
    have hm : 0 < (M : ℝ) := by exact_mod_cast hM
    have hl := Real.log_le_log hA (show (A k : ℝ) ≤ (B k : ℝ) * M by exact_mod_cast hAB k)
    rw [Real.log_mul hB.ne' hm.ne'] at hl
    rw [one_add_div hk.ne']
    exact div_le_div_of_nonneg_right hl hk.le
