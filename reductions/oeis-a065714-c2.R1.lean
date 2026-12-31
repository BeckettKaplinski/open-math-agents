import OMAStatements.S_oeis_a065714_c2

-- Reduction oeis-a065714-c2.R1 of A065714: Number of 3's in decimal expansion of 2^n.
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a065714_c2_R1

/-
Read the low digits in pairs. At each stage at most 23 of the 25
extensions need no charge, and the other two consume at least one 3.
This gives an unconditional 24^k * 2^x bound for low counts at depth k.

In a block of 4 * 125^k exponents, split each power into a suffix of
k+1 pairs and the remaining high part. Weight by the reciprocal of one
plus the count in the high part. The first estimate controls the mean
over the entire block. The second only tests the exponents at which
one specified pair makes the suffix count exceed the budget. For k ≥ 1
the period 4 * 5^(2j+1) of this test divides the block length.

The disjoint exit sets control the excess weight on the survivors.
Their number times the mean decays at least geometrically since
24 * 5 * 26 / 3125 = 624 / 625. Even a single power with at most x
threes would then carry more weight than the entire surviving set.
-/

/-- Average the reciprocal of one plus the count above the last k+1 decimal pairs.
A block of 4 * 125^k consecutive exponents may still contain individual large weights. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ t : ℕ, 1 ≤ t → t < 125 →
    let I := Finset.Ico (t * (4 * 125^k)) (t * (4 * 125^k) + 4 * 125^k)
    let w := fun n : ℕ => 1 / (((Nat.digits 10 (2^n / 100^(k+1))).count 3 : ℝ) + 1)
    (∑ n ∈ I, w n) / (4 * (125:ℝ)^k) ≤ 25 * (26/3125 : ℝ)^k

/-- Test one pair of decimal places at a time. On the periodic set where the
suffix count first exceeds x at this pair, bound the total shortfall of the
upper-part weights from their block mean. This is a signed sum. -/
def H2 : Prop :=
  ∀ x : ℕ, ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ t : ℕ, 1 ≤ t → t < 125 →
    let I := Finset.Ico (t * (4 * 125^k)) (t * (4 * 125^k) + 4 * 125^k)
    let w := fun n : ℕ => 1 / (((Nat.digits 10 (2^n / 100^(k+1))).count 3 : ℝ) + 1)
    let μ := (∑ n ∈ I, w n) / (4 * (125:ℝ)^k)
    let c := fun (j n : ℕ) => (Nat.digits 10 (2^n % 100^j)).count 3
    ∀ j : ℕ, j ≤ k →
      (∑ n ∈ I.filter (fun n => c j n ≤ x ∧ x < c (j+1) n), (μ - w n)) ≤
        (1 / ((x : ℝ) + 1) / 2) / ((k : ℝ) + 1)

open Finset

lemma digitThree (n : ℕ) : (Nat.digits 10 n).count 3 =
    (Nat.digits 10 (n / 10)).count 3 + if n % 10 = 3 then 1 else 0 := by
  by_cases h : n = 0
  · simp [h]
  rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) h, List.count_cons]
  simp only [beq_iff_eq]

lemma digitCut (m n : ℕ) : (Nat.digits 10 n).count 3 =
    (Nat.digits 10 (n % 10^m)).count 3 + (Nat.digits 10 (n / 10^m)).count 3 := by
  induction m generalizing n with
  | zero => simp [Nat.mod_one]
  | succ m ih =>
    rw [pow_succ, digitThree n, digitThree (n % _), Nat.mod_mod_of_dvd _ (dvd_mul_left _ _),
      Nat.mod_mul_left_div_self, ih (n / 10), Nat.div_div_eq_div_mul, mul_comm (10^m) 10]
    omega

-- Lift the exponent in 16^d - 1, including d = 0 via extended multiplicity.
lemma gapDvd (k d : ℕ) (h : 5^(k+1) ∣ 16^d - 1) : 5^k ∣ d := by
  have e := Nat.emultiplicity_pow_sub_pow (by decide : Nat.Prime 5) (show Odd 5 from ⟨2, rfl⟩)
    (show 5 ∣ 16 - 1 by decide) (by decide : ¬ 5 ∣ 16) d
  rw [one_pow] at e
  rw [pow_dvd_iff_le_emultiplicity] at h ⊢
  rw [e] at h
  have ev : emultiplicity 5 (16 - 1 : ℕ) = 1 :=
    emultiplicity_eq_of_dvd_of_not_dvd (a := 5) (b := (16-1 : ℕ)) (k := 1) (by decide) (by decide)
  rw [ev] at h
  push_cast at h
  rw [add_comm (k : ℕ∞)] at h
  exact (ENat.add_le_add_iff_left (by simp)).mp h

lemma powSpacing {m n k : ℕ} (hmn : m ≤ n) (hg : n - m < 5^k)
    (he : 2^m ≡ 2^n [MOD 5^(k+1)]) : m = n := by
  have hc : Nat.Coprime (5^(k+1)) (2^m) :=
    ((show Nat.Coprime 5 2 by decide).pow_left _).pow_right _
  have hd : 1 ≡ 2^(n-m) [MOD 5^(k+1)] := by
    apply Nat.ModEq.cancel_left_of_coprime hc
    rwa [mul_one, ← pow_add, Nat.add_sub_of_le hmn]
  have hl : 1 ≡ 16^(n-m) [MOD 5^(k+1)] := by
    have aux := hd.pow 4
    rwa [one_pow, ← pow_mul, mul_comm, pow_mul, show (2:ℕ)^4 = 16 by decide] at aux
  have key := gapDvd k (n-m) ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide) : 1 ≤ 16^(n-m))).mp hl)
  have := Nat.eq_zero_of_dvd_of_lt key hg
  omega

lemma pairedCut (k n : ℕ) : (Nat.digits 10 n).count 3 =
    (Nat.digits 10 (n % 100^k)).count 3 + (Nat.digits 10 (n / 100^k)).count 3 := by
  simpa only [pow_mul, show (10 : ℕ)^2 = 100 by decide] using digitCut (2*k) n

-- With the lower k pairs fixed, divisibility by 4^(k+1) determines
-- the next pair modulo 4. Its quotient by 4 therefore identifies it.
lemma pairInject {k m n : ℕ} (hm : 4^(k+1) ∣ m) (hn : 4^(k+1) ∣ n)
    (he : m % 100^k = n % 100^k) (hv : m / 100^k / 4 = n / 100^k / 4) : m = n := by
  have h : m ≡ n [MOD 4^(k+1)] := (Nat.mod_eq_zero_of_dvd hm).trans (Nat.mod_eq_zero_of_dvd hn).symm
  have h' : 100^k * (m / 100^k) ≡ 100^k * (n / 100^k) [MOD 4^(k+1)] := by
    apply Nat.ModEq.add_left_cancel (show m % 100^k ≡ n % 100^k [MOD 4^(k+1)] by rw [he])
    rwa [Nat.mod_add_div, Nat.mod_add_div]
  have fac : 100^k = 4^k * 25^k := by rw [← mul_pow]; rfl
  have h'' : 4^k * (25^k * (m / 100^k)) ≡ 4^k * (25^k * (n / 100^k)) [MOD 4^k * 4] := by
    rwa [← mul_assoc, ← mul_assoc, ← fac, ← pow_succ]
  have hc : Nat.Coprime 4 (25^k) := (show Nat.Coprime 4 25 by decide).pow_right _
  have aux : m / 100^k ≡ n / 100^k [MOD 4] :=
    Nat.ModEq.cancel_left_of_coprime hc (Nat.ModEq.mul_left_cancel' (by positivity) h'')
  have eq : m / 100^k = n / 100^k := by
    unfold Nat.ModEq at aux
    omega
  exact (Nat.mod_add_div m (100^k)).symm.trans (by rw [he, eq, Nat.mod_add_div])

lemma extensionBound {k : ℕ} (S : Finset ℕ)
    (h : ∀ m ∈ S, m < 100^(k+1) ∧ 4^(k+1) ∣ m)
    (lo : ℕ) (hs : ∀ m ∈ S, m % 100^k = lo)
    (T : Finset ℕ) (ht : ∀ m ∈ S, m / 100^k / 4 ∈ T) : S.card ≤ T.card := by
  apply Finset.card_le_card_of_injOn (fun m => m / 100^k / 4) ht
  intro m hm n hn hv
  exact pairInject (h m hm).2 (h n hn).2 ((hs m hm).trans (hs n hn).symm) hv

lemma nextLt {k m : ℕ} (h : m < 100^(k+1)) : m / 100^k < 100 := by
  rwa [Nat.div_lt_iff_lt_mul (by positivity), ← pow_succ']

lemma unmarkedBound {k : ℕ} (S : Finset ℕ)
    (h : ∀ m ∈ S, m < 100^(k+1) ∧ 4^(k+1) ∣ m)
    (hc : ∀ m ∈ S, m / 100^k / 4 ≠ 8 ∧ m / 100^k / 4 ≠ 9) :
    S.card ≤ 23 * (S.image (fun m => m % 100^k)).card := by
  apply Finset.card_le_mul_card_image
  intro lo _
  let T := ((range 25).erase 8).erase 9
  have cT : T.card = 23 := by
    unfold T
    rw [card_erase_of_mem (by simp), card_erase_of_mem (by simp), card_range]
  rw [← cT]
  apply extensionBound _ (fun m hm => h m (mem_filter.mp hm).1) lo (fun _ hm => (mem_filter.mp hm).2) T
  intro m hm
  have hm' := (mem_filter.mp hm).1
  have := nextLt (h m hm').1
  have := hc m hm'
  simp only [T, mem_erase, mem_range]
  omega

lemma markedBound {k : ℕ} (S : Finset ℕ)
    (h : ∀ m ∈ S, m < 100^(k+1) ∧ 4^(k+1) ∣ m)
    (hc : ∀ m ∈ S, ¬ (m / 100^k / 4 ≠ 8 ∧ m / 100^k / 4 ≠ 9)) :
    S.card ≤ 2 * (S.image (fun m => m % 100^k)).card := by
  apply Finset.card_le_mul_card_image
  intro lo _
  have cT : ({8,9} : Finset ℕ).card = 2 := by simp
  rw [← cT]
  apply extensionBound _ (fun m hm => h m (mem_filter.mp hm).1) lo (fun _ hm => (mem_filter.mp hm).2) {8,9}
  intro m hm
  have := hc m (mem_filter.mp hm).1
  simp only [mem_insert, mem_singleton]
  omega

lemma markedThree {q : ℕ} (h : ¬ (q / 4 ≠ 8 ∧ q / 4 ≠ 9)) :
    1 ≤ (Nat.digits 10 q).count 3 := by
  have ht : q / 10 % 10 = 3 := by omega
  rw [digitThree q, digitThree (q / 10), if_pos ht]
  omega

-- Mark the groups 32 through 35 and 36 through 39. The factor 2^x
-- pays for the two marked extensions when one unit of budget is spent.
lemma suffixBound (k : ℕ) (x : ℕ) (S : Finset ℕ)
    (h : ∀ m ∈ S, m < 100^k ∧ 4^k ∣ m ∧ (Nat.digits 10 m).count 3 ≤ x) :
    S.card ≤ 24^k * 2^x := by
  induction k generalizing x S with
  | zero =>
    have hs : S.card ≤ 1 := by
      apply card_le_one.mpr
      intro m hm n hn
      have ha := (h m hm).1
      have hb := (h n hn).1
      simp only [pow_zero] at ha hb
      omega
    exact hs.trans (by simpa only [pow_zero, one_mul] using Nat.one_le_pow x 2 (by decide))
  | succ k ih =>
    let P := fun m : ℕ => m / 100^k / 4 ≠ 8 ∧ m / 100^k / 4 ≠ 9
    let A := S.filter P
    let B := S.filter fun m => ¬ P m
    let f := fun m : ℕ => m % 100^k
    have prop : ∀ m ∈ S, m < 100^(k+1) ∧ 4^(k+1) ∣ m :=
      fun m hm => ⟨(h m hm).1, (h m hm).2.1⟩
    have low : ∀ m ∈ S, f m < 100^k ∧ 4^k ∣ f m := by
      intro m hm
      refine ⟨Nat.mod_lt _ (by positivity), ?_⟩
      exact (Nat.dvd_mod_iff (pow_dvd_pow_of_dvd (show 4 ∣ 100 by decide) k)).mpr
        (Nat.pow_dvd_of_le_of_pow_dvd (by omega : k ≤ k+1) (h m hm).2.1)
    have ca : A.card ≤ 23 * (24^k * 2^x) := by
      apply (unmarkedBound (k := k) A (fun m hm => prop m (mem_filter.mp hm).1)
          (fun m hm => (mem_filter.mp hm).2)).trans
      apply Nat.mul_le_mul_left
      apply ih
      intro r hr
      obtain ⟨m, hm, rfl⟩ := mem_image.mp hr
      have hs := (mem_filter.mp hm).1
      obtain ⟨hl, hd⟩ := low m hs
      have hc := (h m hs).2.2
      rw [pairedCut k m] at hc
      exact ⟨hl, hd, (Nat.le_add_right _ _).trans hc⟩
    have cb : B.card ≤ 24^k * 2^x := by
      have charge : ∀ m ∈ B, (Nat.digits 10 (f m)).count 3 + 1 ≤ x := by
        intro m hm
        obtain ⟨hs, hp⟩ := mem_filter.mp hm
        have hc := (h m hs).2.2
        rw [pairedCut k m] at hc
        exact (Nat.add_le_add_left (markedThree hp) _).trans hc
      cases x with
      | zero =>
        have : B = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro m hm
          have := charge m hm
          omega
        simp [this]
      | succ x =>
        rw [pow_succ, ← mul_assoc, mul_comm _ 2]
        apply (markedBound (k := k) B (fun m hm => prop m (mem_filter.mp hm).1)
            (fun m hm => (mem_filter.mp hm).2)).trans
        apply Nat.mul_le_mul_left
        apply ih
        intro r hr
        obtain ⟨m, hm, rfl⟩ := mem_image.mp hr
        obtain ⟨hl, hd⟩ := low m (mem_filter.mp hm).1
        exact ⟨hl, hd, Nat.le_of_succ_le_succ (charge m hm)⟩
    have ab : A.card + B.card = S.card := card_filter_add_card_filter_not P
    rw [← ab, pow_succ', mul_assoc]
    omega

lemma intervalInject {a k : ℕ} {S : Finset ℕ} (hs : ∀ n ∈ S, a ≤ n ∧ n < a + 25^k) :
    Set.InjOn (fun n : ℕ => 2^n % 100^(k+1)) (S : Set ℕ) := by
  have d : 5^(2*k+1) ∣ 100^(k+1) := by
    calc
      5^(2*k+1) ∣ 5^(2*(k+1)) := Nat.pow_dvd_pow _ (by omega)
      _ ∣ 100^(k+1) := by
        rw [pow_mul]
        exact pow_dvd_pow_of_dvd (by decide) _
  have short : ∀ m ∈ S, ∀ n ∈ S, m ≤ n → 2^m ≡ 2^n [MOD 100^(k+1)] → m = n := by
    intro m hm n hn hmn he
    have hm' := hs m hm
    have hn' := hs n hn
    apply powSpacing hmn _ (he.of_dvd d)
    rw [pow_mul, show (5:ℕ)^2 = 25 by decide]
    omega
  intro m hm n hn he
  rcases le_total m n with h | h
  · exact short m hm n hn h he
  · exact (short n hn m hm h he.symm).symm

lemma intervalBound (a k x : ℕ) (S : Finset ℕ)
    (hs : ∀ n ∈ S, a ≤ n ∧ n < a + 25^k)
    (hc : ∀ n ∈ S, 2*(k+1) ≤ n ∧ (Nat.digits 10 (2^n % 100^(k+1))).count 3 ≤ x) :
    S.card ≤ 24^(k+1) * 2^x := by
  rw [← Finset.card_image_of_injOn (intervalInject hs)]
  apply suffixBound
  intro r hr
  obtain ⟨n, hn, rfl⟩ := mem_image.mp hr
  refine ⟨Nat.mod_lt _ (by positivity), ?_, (hc n hn).2⟩
  apply (Nat.dvd_mod_iff (pow_dvd_pow_of_dvd (show 4 ∣ 100 by decide) (k+1))).mpr
  have aux := Nat.pow_dvd_pow 2 (hc n hn).1
  rwa [pow_mul, show (2:ℕ)^2 = 4 by decide] at aux

-- A centered sum on survivors is the sum of the shortfalls on the
-- disjoint sets that left at earlier stages.
lemma passToSuffix (I : Finset ℕ) (w : ℕ → ℝ) (μ : ℝ)
    (c : ℕ → ℕ → ℕ) (x K : ℕ) (e : ℝ)
    (hc : ∀ n, c 0 n = 0) (hm : ∀ j n, c j n ≤ c (j+1) n)
    (hμ : (∑ n ∈ I, (w n - μ)) = 0)
    (hd : ∀ j < K, (∑ n ∈ I.filter (fun n => c j n ≤ x ∧ x < c (j+1) n), (μ - w n)) ≤ e) :
    (∑ n ∈ I.filter (fun n => c K n ≤ x), (w n - μ)) ≤ (K : ℝ) * e := by
  induction K with
  | zero => simp [hc, hμ]
  | succ K ih =>
    let A := I.filter (fun n => c K n ≤ x)
    let B := I.filter (fun n => c (K+1) n ≤ x)
    let D := I.filter (fun n => c K n ≤ x ∧ x < c (K+1) n)
    have hsplit : A = B ∪ D := by
      ext n
      simp only [A, B, D, mem_filter, mem_union]
      have := hm K n
      grind
    have hdis : Disjoint B D := by
      rw [Finset.disjoint_left]
      intro n hn hn'
      exact (not_lt.mpr (mem_filter.mp hn).2) (mem_filter.mp hn').2.2
    have hi : (∑ n ∈ A, (w n - μ)) ≤ (K : ℝ) * e :=
      ih (fun j hj => hd j (by omega))
    rw [hsplit, Finset.sum_union hdis] at hi
    have he : (∑ n ∈ D, (μ - w n)) ≤ e := hd K (by omega)
    have hr : (∑ n ∈ D, (w n - μ)) = -(∑ n ∈ D, (μ - w n)) := by
      rw [← Finset.sum_neg_distrib]
      simp only [neg_sub]
    rw [hr] at hi
    change (∑ n ∈ B, (w n - μ)) ≤ (_ : ℝ) * e
    push_cast
    linarith

lemma largeEnough (k : ℕ) : 2*(k+1) ≤ 4 * 125^k := by
  have : k < 125^k := Nat.lt_pow_self (by decide)
  omega

-- Partition a long block into intervals of length 25^k, where the
-- suffix map is injective by the spacing lemma.
lemma bandBound (a k x : ℕ) (ha : 4 * 125^k ≤ a) :
    ((Ico a (a + 4 * 125^k)).filter (fun n =>
      (Nat.digits 10 (2^n % 100^(k+1))).count 3 ≤ x)).card ≤
      24^(k+1) * 2^x * (4 * 5^k) := by
  let S := (Ico a (a + 4 * 125^k)).filter (fun n =>
    (Nat.digits 10 (2^n % 100^(k+1))).count 3 ≤ x)
  let f := fun n : ℕ => (n-a) / 25^k
  have hc : ∀ n ∈ S, f n ∈ range (4 * 5^k) := by
    intro n hn
    have hn' := (mem_Ico.mp (mem_filter.mp hn).1).2
    have hp : 0 < 125^k := by positivity
    rw [mem_range]
    unfold f
    rw [Nat.div_lt_iff_lt_mul (by positivity), mul_assoc, ← mul_pow,
      show (5:ℕ)*25 = 125 by decide]
    omega
  have hd : ∀ b ∈ range (4 * 5^k), (S.filter fun n => f n = b).card ≤ 24^(k+1) * 2^x := by
    intro b _
    apply intervalBound (a + 25^k * b)
    · intro n hn
      obtain ⟨hs, rfl⟩ := mem_filter.mp hn
      have hn' := (mem_Ico.mp (mem_filter.mp hs).1).1
      have h0 := Nat.mul_div_le (n-a) (25^k)
      have h1 := Nat.lt_mul_div_succ (n-a) (by positivity : 0 < 25^k)
      rw [mul_add, mul_one] at h1
      unfold f
      omega
    · intro n hn
      have hs := (mem_filter.mp hn).1
      have hn' := (mem_Ico.mp (mem_filter.mp hs).1).1
      exact ⟨(largeEnough k).trans (ha.trans hn'), (mem_filter.mp hs).2⟩
  simpa only [card_range] using card_le_mul_card_image_of_maps_to hc _ hd

lemma chooseBand (n K : ℕ) (hn : 4 * 125^K ≤ n) :
    ∃ k ≥ K, ∃ t : ℕ, 1 ≤ t ∧ t < 125 ∧
      n ∈ Ico (t * (4 * 125^k)) (t * (4 * 125^k) + 4 * 125^k) := by
  let k := Nat.log 125 (n / 4)
  have he : 125^K ≤ n / 4 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
  have hk : K ≤ k := Nat.le_log_of_pow_le (by decide) he
  have hpos : n / 4 ≠ 0 := ne_of_gt (lt_of_lt_of_le (by positivity) he)
  have hle : 4 * 125^k ≤ n := by
    have := (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mp (Nat.pow_log_le_self 125 hpos)
    unfold k
    omega
  have hlt : n < 125 * (4 * 125^k) := by
    have h : n / 4 < 125^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
    rw [Nat.div_lt_iff_lt_mul (by decide), pow_succ'] at h
    convert h using 1
    ring
  have hN : 0 < 4 * 125^k := by positivity
  refine ⟨k, hk, n / (4 * 125^k), (Nat.le_div_iff_mul_le hN).mpr (by simpa using hle),
    (Nat.div_lt_iff_lt_mul hN).mpr hlt, mem_Ico.mpr ?_⟩
  rw [mul_comm (n / _)]
  refine ⟨Nat.mul_div_le _ _, ?_⟩
  simpa only [mul_add, mul_one] using Nat.lt_mul_div_succ n hN

lemma sparseTimesMean (x : ℕ) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      (24:ℝ)^(k+1) * 2^x * (4 * 5^k) * (25 * (26/3125:ℝ)^k) <
        1 / ((x : ℝ) + 1) / 2 := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 624/625) (by norm_num : (624:ℝ)/625 < 1)
  have h' := h.const_mul ((2400:ℝ) * 2^x)
  rw [mul_zero] at h'
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
    (h'.eventually (gt_mem_nhds (by positivity : (0:ℝ) < 1 / ((x : ℝ) + 1) / 2)))
  refine ⟨K, fun k hk => ?_⟩
  have he : (624:ℝ)/625 = 24 * 5 * (26/3125:ℝ) := by norm_num
  have hh : (2400:ℝ) * 2^x * ((624:ℝ)/625)^k < 1 / ((x : ℝ) + 1) / 2 := hK k hk
  rw [he, mul_pow, mul_pow] at hh
  rw [pow_succ]
  convert hh using 1
  ring

lemma countMonoCut (j n : ℕ) :
    (Nat.digits 10 (2^n % 100^j)).count 3 ≤
    (Nat.digits 10 (2^n % 100^(j+1))).count 3 := by
  have h := pairedCut j (2^n % 100^(j+1))
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 100 (by omega : j ≤ j+1))] at h
  rw [h]
  exact Nat.le_add_right _ _

lemma excludeLarge (k t x : ℕ) (ht : 1 ≤ t)
    (hdecay : (24:ℝ)^(k+1) * 2^x * (4 * 5^k) * (25 * (26/3125:ℝ)^k) <
        1 / ((x : ℝ) + 1) / 2)
    (hm : let I := Ico (t * (4 * 125^k)) (t * (4 * 125^k) + 4 * 125^k)
          let w := fun n : ℕ => 1 / (((Nat.digits 10 (2^n / 100^(k+1))).count 3 : ℝ) + 1)
          (∑ n ∈ I, w n) / (4 * (125:ℝ)^k) ≤ 25 * (26/3125 : ℝ)^k)
    (hd : let I := Ico (t * (4 * 125^k)) (t * (4 * 125^k) + 4 * 125^k)
          let w := fun n : ℕ => 1 / (((Nat.digits 10 (2^n / 100^(k+1))).count 3 : ℝ) + 1)
          let μ := (∑ n ∈ I, w n) / (4 * (125:ℝ)^k)
          let c := fun (j n : ℕ) => (Nat.digits 10 (2^n % 100^j)).count 3
          ∀ j : ℕ, j ≤ k →
            (∑ n ∈ I.filter (fun n => c j n ≤ x ∧ x < c (j+1) n), (μ - w n)) ≤
              (1 / ((x : ℝ) + 1) / 2) / ((k : ℝ) + 1))
    (n : ℕ) (hn : n ∈ Ico (t * (4 * 125^k)) (t * (4 * 125^k) + 4 * 125^k)) :
    x < (Nat.digits 10 (2^n)).count 3 := by
  let a := t * (4 * 125^k)
  let I := Ico a (a + 4 * 125^k)
  let w := fun m : ℕ => 1 / (((Nat.digits 10 (2^m / 100^(k+1))).count 3 : ℝ) + 1)
  let μ := (∑ m ∈ I, w m) / (4 * (125:ℝ)^k)
  let c := fun (j m : ℕ) => (Nat.digits 10 (2^m % 100^j)).count 3
  let S := I.filter fun m => c (k+1) m ≤ x
  let b := 1 / ((x : ℝ) + 1) / 2
  have hw : ∀ m, 0 ≤ w m := by intro m; unfold w; positivity
  have hmean : μ ≤ 25 * (26/3125 : ℝ)^k := hm
  have hμ : (∑ m ∈ I, (w m - μ)) = 0 := by
    have hI : I.card = 4 * 125^k := by simp [I, Nat.card_Ico]
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hI]
    push_cast
    unfold μ
    field_simp
    ring
  have hsig : (∑ m ∈ S, (w m - μ)) ≤ b := by
    have aux := passToSuffix I w μ c x (k+1) (b / ((k:ℝ) + 1))
      (by intro m; simp [c, Nat.mod_one]) countMonoCut hμ
      (fun j hj => hd j (by omega))
    rw [Nat.cast_add, Nat.cast_one, mul_div_cancel₀ _ (by positivity)] at aux
    exact aux
  have ha : 4 * 125^k ≤ a := by
    unfold a
    simpa only [one_mul] using Nat.mul_le_mul_right (4 * 125^k) ht
  have cardBound : (S.card : ℝ) ≤ (24:ℝ)^(k+1) * 2^x * (4 * 5^k) := by
    have hc : S.card ≤ 24^(k+1) * 2^x * (4 * 5^k) := bandBound a k x ha
    exact_mod_cast hc
  have hsmall : (S.card : ℝ) * μ < b := by
    apply lt_of_le_of_lt _ hdecay
    exact mul_le_mul_of_nonneg_left hmean (by positivity) |>.trans
      (mul_le_mul_of_nonneg_right cardBound (by positivity))
  have htotal : (∑ m ∈ S, w m) < 1 / ((x : ℝ) + 1) := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at hsig
    unfold b at hsmall hsig
    linarith
  by_contra! hx
  rw [pairedCut (k+1)] at hx
  have hn' : n ∈ S := mem_filter.mpr ⟨hn, (Nat.le_add_right _ _).trans hx⟩
  have hrest : (Nat.digits 10 (2^n / 100^(k+1))).count 3 ≤ x := (Nat.le_add_left _ _).trans hx
  have hlow : 1 / ((x : ℝ) + 1) ≤ w n := by
    apply one_div_le_one_div_of_le (by positivity)
    exact add_le_add_left (Nat.cast_le.mpr hrest) _
  exact (not_le_of_gt htotal) (hlow.trans (single_le_sum (fun m _ => hw m) hn'))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a065714_c2.main := by
  intro h1 h2 x
  obtain ⟨K1, hK1⟩ := h1
  obtain ⟨K2, hK2⟩ := h2 x
  obtain ⟨K3, hK3⟩ := sparseTimesMean x
  let K := K1 + K2 + K3
  apply (Set.finite_Iio (4 * 125^K : ℕ)).subset
  intro n hn
  change (Nat.digits 10 (2^n)).count 3 = x at hn
  change n < 4 * 125^K
  by_contra! h
  obtain ⟨k, hk, t, ht, ht', hm⟩ := chooseBand n K h
  unfold K at hk
  have := excludeLarge k t x ht (hK3 k (by omega))
    (hK1 k (by omega) t ht ht') (hK2 k (by omega) t ht ht') n hm
  exact (ne_of_gt this) hn

end OMA.R_oeis_a065714_c2_R1
