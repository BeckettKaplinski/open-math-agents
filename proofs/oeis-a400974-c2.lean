import OMAStatements.S_oeis_a400974_c2
/- Dyadic decomposition and uniqueness adapted from the proof of oeis-a400974. -/

open OMA.S_oeis_a400974_c2

private lemma odd_iff_not_two_dvd (d : ℕ) : Odd d ↔ ¬ 2 ∣ d := by
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]

private lemma dyadic_mem {n d j : ℕ} (hd : d ∈ n.divisors.filter Odd)
    (hj : j ≤ n.factorization 2) : 2 ^ j * d ∈ n.divisors := by
  obtain ⟨hd, ho⟩ := Finset.mem_filter.mp hd
  obtain ⟨hdvd, hn⟩ := Nat.mem_divisors.mp hd
  have hcop : (2 ^ j).Coprime d :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr ((odd_iff_not_two_dvd d).mp ho)).pow_left j
  exact Nat.mem_divisors.mpr
    ⟨hcop.mul_dvd_of_dvd_of_dvd
      ((Nat.prime_two.pow_dvd_iff_le_factorization hn).mpr hj) hdvd, hn⟩

private lemma divisor_decomposition {n x : ℕ} (hx : x ∈ n.divisors) :
    ∃ d ∈ n.divisors.filter Odd, ∃ j ≤ n.factorization 2, x = 2 ^ j * d := by
  obtain ⟨hxn, hn⟩ := Nat.mem_divisors.mp hx
  have hx0 : x ≠ 0 := by
    intro h
    subst x
    exact hn (zero_dvd_iff.mp hxn)
  let d := x / 2 ^ x.factorization 2
  refine ⟨d, Finset.mem_filter.mpr ⟨?_, ?_⟩, x.factorization 2, ?_, ?_⟩
  · exact Nat.mem_divisors.mpr ⟨(Nat.ordCompl_dvd x 2).trans hxn, hn⟩
  · exact (odd_iff_not_two_dvd d).mpr (Nat.not_dvd_ordCompl Nat.prime_two hx0)
  · exact (Nat.prime_two.pow_dvd_iff_le_factorization hn).mp
      ((Nat.ordProj_dvd x 2).trans hxn)
  · exact (Nat.ordProj_mul_ordCompl_eq_self x 2).symm

private lemma mirror {n d k : ℕ} (hd : d ∈ n.divisors) (hk : 0 < k) :
    (n / d ≤ (2*n-1)/k ∧ (2*n-1)/k < 2*(n/d)) ↔ (d ≤ k ∧ k < 2*d) := by
  obtain ⟨hdv, hn⟩ := Nat.mem_divisors.mp hd
  have he := Nat.div_mul_cancel hdv
  have hp : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdv)
    (Nat.pos_of_dvd_of_pos hdv (by omega))
  have h1 : n/d * k < 2*n ↔ k < 2*d := by
    have eq : 2*n = n/d * (2*d) := by rw [mul_left_comm, he]
    rw [eq, Nat.mul_lt_mul_left hp]
  have h2 : 2*n ≤ 2*(n/d)*k ↔ d ≤ k := by
    have eq : 2*n = 2*(n/d)*d := by rw [mul_assoc, he]
    rw [eq, mul_le_mul_iff_right₀ (by omega : 0 < 2*(n/d))]
  rw [Nat.le_div_iff_mul_le hk, Nat.div_lt_iff_lt_mul hk]
  omega

private lemma unfold_width (n k : ℕ) : width n k = legWidth n k := by
  unfold width
  split
  · rfl
  by_cases hk : k = 0
  · simp [hk]
  unfold legWidth
  symm
  apply Finset.card_bij (fun d _ => n / d)
  · intro d hd
    obtain ⟨hd, h⟩ := Finset.mem_filter.mp hd
    obtain ⟨hv, hn⟩ := Nat.mem_divisors.mp hd
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hv, hn⟩,
      (mirror hd (by omega)).mpr h⟩
  · intro d hd e he h
    have hd' := Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1
    have he' := Nat.mem_divisors.mp (Finset.mem_filter.mp he).1
    simpa [Nat.div_div_self hd'.1 hd'.2, Nat.div_div_self he'.1 he'.2] using
      congrArg (fun x => n / x) h
  · intro d hd
    obtain ⟨hd, h⟩ := Finset.mem_filter.mp hd
    obtain ⟨hv, hn⟩ := Nat.mem_divisors.mp hd
    have he : n/d ∈ n.divisors := Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hv, hn⟩
    have eq := Nat.div_div_self hv hn
    refine ⟨n/d, Finset.mem_filter.mpr ⟨he, (mirror he (by omega)).mp ?_⟩, eq⟩
    rwa [eq]

private lemma width_pos (n k : ℕ) :
    0 < width n k ↔ ∃ d ∈ n.divisors, d ≤ k ∧ k < 2*d := by
  rw [unfold_width, legWidth, Finset.card_pos]
  simp [Finset.Nonempty]

private lemma increment (n k : ℕ) :
    width n k - width n (k-1) = if k ∈ n.divisors ∧ Odd k then 1 else 0 := by
  rw [unfold_width, unfold_width]
  let prev := n.divisors.filter fun d => d ≤ k-1 ∧ k-1 < 2*d
  let curr := n.divisors.filter fun d => d ≤ k ∧ k < 2*d
  change curr.card - prev.card = _
  by_cases hk : k ∈ n.divisors
  · have kp := Nat.pos_of_mem_divisors hk
    have hsub : curr ⊆ insert k prev := by
      intro d hd
      obtain ⟨hd, h⟩ := Finset.mem_filter.mp hd
      by_cases he : d = k
      · exact Finset.mem_insert.mpr (.inl he)
      · exact Finset.mem_insert.mpr (.inr (Finset.mem_filter.mpr ⟨hd, by omega⟩))
    have hnot : k ∉ prev := fun h => by
      have := (Finset.mem_filter.mp h).2
      omega
    by_cases ho : Odd k
    · have heq : curr = insert k prev := by
        apply Finset.Subset.antisymm hsub
        intro d hd
        rcases Finset.mem_insert.mp hd with rfl|hd
        · exact Finset.mem_filter.mpr ⟨hk, by omega⟩
        obtain ⟨hd,h⟩ := Finset.mem_filter.mp hd
        obtain ⟨i, hi⟩ := ho
        exact Finset.mem_filter.mpr ⟨hd, by omega⟩
      rw [heq, Finset.card_insert_of_notMem hnot, if_pos ⟨hk,ho⟩]
      omega
    · rw [if_neg (fun h => ho h.2)]
      obtain ⟨i, hi⟩ := Nat.not_odd_iff_even.mp ho
      have hi' : i ∈ n.divisors := by
        obtain ⟨hv, hn⟩ := Nat.mem_divisors.mp hk
        exact Nat.mem_divisors.mpr ⟨dvd_trans (show i ∣ k from ⟨2, by omega⟩) hv, hn⟩
      have hip : i ∈ prev := Finset.mem_filter.mpr ⟨hi', by omega⟩
      have hic : i ∉ curr := fun h => by
        have := (Finset.mem_filter.mp h).2
        omega
      have hs : insert i curr ⊆ insert k prev :=
        Finset.insert_subset (Finset.mem_insert_of_mem hip) hsub
      have hc := Finset.card_le_card hs
      rw [Finset.card_insert_of_notMem hic, Finset.card_insert_of_notMem hnot] at hc
      omega
  · rw [if_neg (fun h => hk h.1)]
    apply Nat.sub_eq_zero_of_le
    apply Finset.card_le_card
    intro d hd
    obtain ⟨hd,h⟩ := Finset.mem_filter.mp hd
    have : d ≠ k := by rintro rfl; contradiction
    exact Finset.mem_filter.mpr ⟨hd, by omega⟩

private lemma exit_image (n : ℕ) :
    exits n = (blockEnds n.divisors 2).image (fun x => 2*x) := by
  ext k
  simp only [exits, Finset.mem_filter, Finset.mem_range, Finset.mem_image,
    blockEnds, width_pos]
  constructor
  · rintro ⟨_, ⟨d, hd, h⟩, hz⟩
    have gap (y) (hy : y ∈ n.divisors) : ¬ (y ≤ k ∧ k < 2*y) := by
      intro hyk
      have := (width_pos n k).mpr ⟨y,hy,hyk⟩
      omega
    have := gap d hd
    have hp := Nat.pos_of_mem_divisors hd
    refine ⟨d, ⟨hd, ?_⟩, by omega⟩
    intro y hy hdy
    have := gap y hy
    omega
  · rintro ⟨d, ⟨hd,h⟩, rfl⟩
    have := Nat.divisor_le hd
    have hp := Nat.pos_of_mem_divisors hd
    refine ⟨by omega, ⟨d,hd,by omega⟩, ?_⟩
    by_contra! hne
    obtain ⟨y,hy,hy'⟩ := (width_pos n (2*d)).mp (Nat.pos_of_ne_zero hne)
    have := h y hy (by omega)
    omega

private lemma central_iff {n k : ℕ} (hk : k ∈ n.divisors) :
    k ∈ centralPart n ↔ k ∈ middleBlock n.divisors 2 := by
  have inj : Function.Injective (fun x : ℕ => 2*x) := by
    intro x y h
    change 2*x = 2*y at h
    omega
  have hc : (exits n).card = (blockEnds n.divisors 2).card := by
    rw [exit_image, Finset.card_image_of_injective _ inj]
  have hi : ((exits n).filter fun i => i ≤ k).card = blockIndex n.divisors 2 k := by
    unfold blockIndex
    rw [exit_image, Finset.filter_image]
    have eq : ((blockEnds n.divisors 2).filter fun x => 2*x ≤ k) =
        ((blockEnds n.divisors 2).filter fun x => x < k) := by
      ext x
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hx,h⟩
        have := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hx).1
        exact ⟨hx,by omega⟩
      · rintro ⟨hx,h⟩
        exact ⟨hx, ((Finset.mem_filter.mp hx).2 k hk h).le⟩
    rw [Finset.card_image_of_injective _ inj, eq]
  have hp := Nat.pos_of_mem_divisors hk
  have hl := Nat.divisor_le hk
  have hw := (width_pos n k).mpr ⟨k,hk,by omega⟩
  unfold centralPart middleBlock
  rw [hc]
  split <;> simp [hk, hw, hi, show k < 2*n by omega]

private lemma subparts (n : ℕ) :
    A384230 n = ((middleBlock n.divisors 2).filter Odd).card := by
  unfold A384230
  simp_rw [increment]
  rw [Finset.sum_boole, Nat.cast_id]
  congr 1
  ext k
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨h,hk,ho⟩
    exact ⟨(central_iff hk).mp h,ho⟩
  · rintro ⟨h,ho⟩
    have hk : k ∈ n.divisors := by
      unfold middleBlock at h
      split at h
      · exact (Finset.mem_filter.mp h).1
      · simp at h
    exact ⟨(central_iff hk).mpr h,hk,ho⟩

private lemma same_block {n d j : ℕ} (hd : d ∈ n.divisors.filter Odd)
    (hj : j ≤ n.factorization 2) :
    2^j*d ∈ middleBlock n.divisors 2 ↔ d ∈ middleBlock n.divisors 2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hj' := Nat.le_of_succ_le hj
    have hx := dyadic_mem hd hj'
    have hy := dyadic_mem hd hj
    have he : 2^(j+1)*d = 2*(2^j*d) := by rw [pow_succ]; ac_rfl
    rw [he] at hy ⊢
    rw [← ih hj']
    let x := 2^j*d
    have hi : blockIndex n.divisors 2 (2*x) = blockIndex n.divisors 2 x := by
      unfold blockIndex
      congr 1
      ext y
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨h, hlt⟩
        refine ⟨h, ?_⟩
        by_contra! hle
        have := (Finset.mem_filter.mp h).2 (2*x) hy hlt
        omega
      · rintro ⟨h, hlt⟩
        exact ⟨h, by omega⟩
    change 2*x ∈ middleBlock n.divisors 2 ↔ x ∈ middleBlock n.divisors 2
    change x ∈ n.divisors at hx
    change 2*x ∈ n.divisors at hy
    unfold middleBlock
    split <;> simp [hx,hy,hi]

private lemma scale_injective (m : ℕ) :
    Function.Injective (fun d : ℕ => 2 ^ m * d) :=
  fun _ _ h => Nat.mul_left_cancel (by positivity) h

private lemma factorization_dyadic {d : ℕ} (hd : Odd d) (j : ℕ) :
    (2 ^ j * d).factorization 2 = j := by
  have hd0 : d ≠ 0 := hd.pos.ne'
  rw [Nat.factorization_mul (by positivity) hd0, Finsupp.add_apply,
    Nat.factorization_pow_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd ((odd_iff_not_two_dvd d).mp hd), add_zero]

private lemma middle_subset {s : Finset ℕ} {c : ℕ} : middleBlock s c ⊆ s := by
  intro x hx
  unfold middleBlock at hx
  split at hx
  · exact (Finset.mem_filter.mp hx).1
  · simp at hx

theorem OMA.solution : type_of% @OMA.S_oeis_a400974_c2.main := by
  intro n _
  rw [a, subparts, ← Finset.card_range (A001511 n), ← Finset.card_product]
  symm
  apply Finset.card_bij (fun p _ => 2 ^ p.1 * p.2)
  · intro ⟨j, d⟩ hp
    obtain ⟨hj, hd⟩ := Finset.mem_product.mp hp
    obtain ⟨hm, ho⟩ := Finset.mem_filter.mp hd
    have hj' : j ≤ n.factorization 2 := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    exact (same_block (Finset.mem_filter.mpr ⟨middle_subset hm, ho⟩) hj').mpr hm
  · intro ⟨i, d⟩ hp ⟨j, e⟩ hq h
    have hd := (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
    have he := (Finset.mem_filter.mp (Finset.mem_product.mp hq).2).2
    change 2 ^ i * d = 2 ^ j * e at h
    have heq : i = j := by
      rw [← factorization_dyadic hd i, h, factorization_dyadic he j]
    subst j
    exact Prod.ext rfl (scale_injective i h)
  · intro x hx
    obtain ⟨d, hd, j, hj, rfl⟩ := divisor_decomposition (middle_subset hx)
    exact ⟨(j,d), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj),
      Finset.mem_filter.mpr ⟨(same_block hd hj).mp hx, (Finset.mem_filter.mp hd).2⟩⟩, rfl⟩
