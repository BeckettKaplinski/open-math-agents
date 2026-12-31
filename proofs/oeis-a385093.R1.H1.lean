import OMAReductions.R_oeis_a385093_R1

-- Step oeis-a385093.R1.H1
-- Credit: @charlesbreeze
-- Credit: @max-otc for the A385093 statement and @Rahpaka for the reduction (#423670).
-- Source: https://oeis.org/A385093
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/423670
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a385093.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2219c5f2eeff522790f1f864bf33301cc3a6d5a4/reductions/oeis-a385093.R1.lean
-- Credit: The second moment and Euler product adapt @charlesbreeze's A281022 proof
-- with GPT-6 and Gemini Neon. That proof credits @eltociear for the statement,
-- @izislesar for the split and @Loungeless for the sieve comparison in note 3043557.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/417374
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a4aa6ec459b6d6e7400cce2a4c2a79aaa0d12889/proofs/oeis-a281022.R1.H2.lean
-- Source: https://lefttosolve.com/r/187316
-- Source: https://oeis.org/A281022
-- Credit: Gemini Neon drafted and repaired the neighbor, counting and limit arguments.
-- GPT-6 devised the variable-gap sieve, handled exceptional primes, proved the
-- Chebyshev estimate, integrated the arguments and checked the proof.

/-!
Write k for the binary logarithm of n. Fix a positive integer B and take k ≥ B⁸.
Centers with previous gap > Bk have disjoint intervals of that length. For
other centers the neighbors have offsets -ad, bd, with d ≤ Bk and a+b ≤ 4.

Test each center against three residues at primes p ≥ 5 not dividing d.
The centered test equals -1 on the forbidden classes and 3/(p-3) elsewhere.
Products over distinct squarefree indices are orthogonal over a common period.
Truncating at D costs at most half of the Euler product by a logarithmic moment.
The product over the omitted primes has cube at most d². This leaves a sieve
weight of order at least B²k². Summing the resulting count over the two
orientations and over d gives a bound of order n/(Bk). Chebyshev's lower
bound for the prime count then lets B tend to infinity.
-/

namespace GapSieve

open Finset
noncomputable section

def Good (s : Finset ℕ) : Prop := ∀ p ∈ s, Nat.Prime p ∧ 5 ≤ p
def spanN (s : Finset ℕ) := ∏ p ∈ s, p
def loss (p : ℕ) : ℝ := 3 / (p - 3 : ℝ)
def wt (s : Finset ℕ) : ℝ := ∏ p ∈ s, loss p

structure Marks where
  residues : ℕ → Finset ℕ
  sub : ∀ p, 5 ≤ p → residues p ⊆ range p
  card : ∀ p, 5 ≤ p → (residues p).card = 3

variable (M : Marks)

def atom (M : Marks) (p n : ℕ) : ℝ := if n % p ∈ M.residues p then -1 else loss p
def test (M : Marks) (s : Finset ℕ) (n : ℕ) : ℝ := ∏ p ∈ s, atom M p n

lemma Good.mono {s t : Finset ℕ} (h : Good s) (ht : t ⊆ s) : Good t :=
  fun p hp => h p (ht hp)

lemma Good.pos {s : Finset ℕ} (h : Good s) : 0 < spanN s :=
  prod_pos fun p hp => (h p hp).1.pos

lemma Good.factors {s : Finset ℕ} (h : Good s) : (spanN s).primeFactors = s :=
  Nat.primeFactors_prod fun p hp => (h p hp).1

lemma loss_pos {p : ℕ} (hp : 5 ≤ p) : 0 < loss p := by
  have hp' : (5:ℝ) ≤ p := by exact_mod_cast hp
  unfold loss
  exact div_pos (by norm_num) (by linarith)

lemma Good.wpos {s : Finset ℕ} (h : Good s) : 0 < wt s :=
  prod_pos fun p hp => loss_pos (h p hp).2

lemma atom_law {p : ℕ} (hp : 5 ≤ p) (f : ℝ → ℝ) :
    (∑ n ∈ range p, f (atom M p n)) = 3 * f (-1) + ((p:ℝ)-3) * f (loss p) := by
  have hm := M.sub p hp
  have hc := M.card p hp
  have hf : (range p).filter (· ∈ M.residues p) = M.residues p :=
    filter_mem_eq_inter |>.trans (inter_eq_right.mpr hm)
  have hg : (range p).filter (· ∉ M.residues p) = range p \ M.residues p := by
    ext n
    simp
  rw [← sum_filter_add_sum_filter_not _ (· ∈ M.residues p), hf, hg]
  have left : ∀ n ∈ M.residues p, f (atom M p n) = f (-1) := by
    intro n hn
    rw [atom, Nat.mod_eq_of_lt (mem_range.mp (hm hn)), if_pos hn]
  have right : ∀ n ∈ range p \ M.residues p, f (atom M p n) = f (loss p) := by
    intro n hn
    rw [atom, Nat.mod_eq_of_lt (mem_range.mp (mem_sdiff.mp hn).1), if_neg (mem_sdiff.mp hn).2]
  rw [sum_congr rfl left, sum_congr rfl right, sum_const, sum_const,
    card_sdiff_of_subset hm, card_range, hc, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub (by omega)]
  norm_num

lemma atom_sum {p : ℕ} (hp : 5 ≤ p) : (∑ n ∈ range p, atom M p n) = 0 := by
  have h : 3 < (p:ℝ) := by exact_mod_cast (show 3 < p by omega)
  rw [atom_law M hp (fun x => x)]
  unfold loss
  have hne := sub_ne_zero.mpr h.ne'
  field_simp [hne]
  ring

lemma atom_sq {p : ℕ} (hp : 5 ≤ p) :
    (∑ n ∈ range p, atom M p n * atom M p n) = (p:ℝ) * loss p := by
  have h : 3 < (p:ℝ) := by exact_mod_cast (show 3 < p by omega)
  rw [atom_law M hp (fun x => x * x)]
  unfold loss
  have hne := sub_ne_zero.mpr h.ne'
  field_simp [hne]
  ring

def pool (x : ℕ) := (Nat.primesBelow (2^x)).filter (5 ≤ ·)
def blocks (U : Finset ℕ) (D : ℕ) := U.powerset.filter (fun s => spanN s ≤ D)
def mass (U : Finset ℕ) (D : ℕ) := ∑ s ∈ blocks U D, wt s
def total (U : Finset ℕ) := ∏ p ∈ U, (1 + loss p)

lemma good_pool (x : ℕ) : Good (pool x) := by
  intro p hp
  obtain ⟨hp, hx⟩ := mem_filter.mp hp
  exact ⟨(Nat.mem_primesBelow.mp hp).2,hx⟩

lemma Good.block {U : Finset ℕ} {D : ℕ} {s : Finset ℕ} (h : Good U)
    (hs : s ∈ blocks U D) : Good s := h.mono (mem_powerset.mp (mem_filter.mp hs).1)

lemma Good.count {U : Finset ℕ} (h : Good U) (D : ℕ) : (blocks U D).card ≤ D := by
  have H : (blocks U D).card ≤ (Icc 1 D).card := by
    apply card_le_card_of_injOn spanN
    · intro s hs
      exact mem_Icc.mpr ⟨(h.block hs).pos, (mem_filter.mp hs).2⟩
    · intro s hs t ht heq
      rw [← (h.block hs).factors, ← (h.block ht).factors, heq]
  simpa using H

lemma Good.one {U : Finset ℕ} (h : Good U) {D : ℕ} (hD : 1 ≤ D) : 1 ≤ mass U D := by
  have me : ∅ ∈ blocks U D := by
    exact mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simpa [spanN] using hD⟩
  have H := single_le_sum (f := wt) (fun s hs => (h.block hs).wpos.le) me
  simpa [wt, mass] using H

lemma repeat_test {s : Finset ℕ} (a b : ℕ) (hab : a ≡ b [MOD spanN s]) :
    test M s a = test M s b := by
  unfold test
  apply Finset.prod_congr rfl
  intro p hp
  have hdvd : p ∣ spanN s := Finset.dvd_prod_of_mem (fun x => x) hp
  have hmod : a % p = b % p := hab.of_dvd hdvd
  simp only [atom, hmod]

private lemma sum_prod_periodic {u : Finset ℕ} (hu : Good u) (g : ℕ → ℕ → ℝ)
    (hg : ∀ p ∈ u, ∀ a b : ℕ, a ≡ b [MOD p] → g p a = g p b) :
    (∑ n ∈ range (spanN u), ∏ p ∈ u, g p n) =
      ∏ p ∈ u, ∑ r ∈ range p, g p r := by
  induction u using Finset.induction_on with
  | empty =>
    simp [spanN]
  | @insert p u hp ih =>
    have hp_good : Nat.Prime p ∧ 5 ≤ p := hu p (mem_insert_self p u)
    have hu_good : Good u := hu.mono (subset_insert p u)
    have hp_pos : 0 < p := hp_good.1.pos
    have hd_pos : 0 < spanN u := hu_good.pos
    have hcop : p.Coprime (spanN u) := by
      refine hp_good.1.coprime_iff_not_dvd.mpr fun hdvd => hp ?_
      rw [← hu_good.factors]
      exact Nat.mem_primeFactors.mpr ⟨hp_good.1, hdvd, hd_pos.ne'⟩
    have hspan : spanN (insert p u) = p * spanN u := by
      simp [spanN, prod_insert hp]
    rw [hspan]
    have hbij :
        (∑ n ∈ range (p * spanN u), ∏ q ∈ insert p u, g q n) =
          ∑ x ∈ range p ×ˢ range (spanN u), g p x.1 * ∏ q ∈ u, g q x.2 := by
      refine Finset.sum_bij (fun n _ => (n % p, n % spanN u)) ?_ ?_ ?_ ?_
      · intro a _
        exact mem_product.mpr
          ⟨mem_range.mpr (Nat.mod_lt a hp_pos), mem_range.mpr (Nat.mod_lt a hd_pos)⟩
      · intro a₁ ha₁ a₂ ha₂ h
        have h1 : a₁ ≡ a₂ [MOD p] := congrArg Prod.fst h
        have h2 : a₁ ≡ a₂ [MOD spanN u] := congrArg Prod.snd h
        have h12 : a₁ ≡ a₂ [MOD p * spanN u] :=
          (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩
        exact h12.eq_of_lt_of_lt (mem_range.mp ha₁) (mem_range.mp ha₂)
      · intro ⟨r, s⟩ hb
        obtain ⟨hr, hs⟩ := mem_product.mp hb
        have hr' : r < p := mem_range.mp hr
        have hs' : s < spanN u := mem_range.mp hs
        let k := Nat.chineseRemainder hcop r s
        refine ⟨k.1, mem_range.mpr (Nat.chineseRemainder_lt_mul hcop r s hp_pos.ne' hd_pos.ne'), ?_⟩
        exact Prod.ext
          (Eq.trans k.2.1 (Nat.mod_eq_of_lt hr'))
          (Eq.trans k.2.2 (Nat.mod_eq_of_lt hs'))
      · intro a _
        rw [prod_insert hp]
        congr 1
        · exact hg p (mem_insert_self p u) a (a % p) (Nat.mod_mod a p).symm
        · apply Finset.prod_congr rfl
          intro q hq
          have hqd : q ∣ spanN u := Finset.dvd_prod_of_mem (fun x => x) hq
          exact hg q (mem_insert_of_mem hq) a (a % spanN u) (Nat.mod_mod_of_dvd a hqd).symm
    rw [hbij, Finset.sum_product]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, ih hu_good (fun q hq => hg q (mem_insert_of_mem hq)), prod_insert hp]

lemma orth {s t : Finset ℕ} (hs : Good s) (ht : Good t) :
    (∑ n ∈ range (spanN (s ∪ t)), test M s n * test M t n) =
      (spanN (s ∪ t) : ℝ) * (if s = t then wt s else 0) := by
  have hu : Good (s ∪ t) := fun p hp => (mem_union.mp hp).elim (hs p) (ht p)
  let g : ℕ → ℕ → ℝ := fun p n =>
    (if p ∈ s then atom M p n else 1) * (if p ∈ t then atom M p n else 1)
  have hprod : ∀ n : ℕ, test M s n * test M t n = ∏ p ∈ s ∪ t, g p n := by
    intro n
    have h1 : test M s n = ∏ p ∈ s ∪ t, (if p ∈ s then atom M p n else 1) := by
      unfold test
      rw [← Finset.prod_subset subset_union_left]
      · exact Finset.prod_congr rfl fun p hp => by simp [hp]
      · intro p _ hps
        simp [hps]
    have h2 : test M t n = ∏ p ∈ s ∪ t, (if p ∈ t then atom M p n else 1) := by
      unfold test
      rw [← Finset.prod_subset subset_union_right]
      · exact Finset.prod_congr rfl fun p hp => by simp [hp]
      · intro p _ hpt
        simp [hpt]
    rw [h1, h2, ← Finset.prod_mul_distrib]
  simp_rw [hprod]
  have hg : ∀ p ∈ s ∪ t, ∀ a b : ℕ, a ≡ b [MOD p] → g p a = g p b := by
    intro p _ a b hab
    have hmod : a % p = b % p := hab
    simp only [g, atom, hmod]
  rw [sum_prod_periodic hu g hg]
  by_cases hst : s = t
  · subst hst
    simp only [union_idempotent, ↓reduceIte]
    have hdiag : (∏ p ∈ s, ∑ r ∈ range p, g p r) = ∏ p ∈ s, ((p : ℝ) * loss p) := by
      apply Finset.prod_congr rfl
      intro p hp
      have hgp : ∀ r, g p r = atom M p r * atom M p r := fun r => by simp [g, hp]
      simp_rw [hgp]
      exact atom_sq M (hs p hp).2
    rw [hdiag, Finset.prod_mul_distrib]
    simp [spanN, wt]
  · simp only [hst, ↓reduceIte, mul_zero]
    have hex : ∃ p ∈ s ∪ t, (p ∈ s ∧ p ∉ t) ∨ (p ∉ s ∧ p ∈ t) := by
      by_contra h
      push Not at h
      apply hst
      ext p
      constructor
      · intro hp
        exact (h p (mem_union_left t hp)).1 hp
      · intro hp
        by_contra hns
        exact (h p (mem_union_right s hp)).2 hns hp
    obtain ⟨p, hpu, hpst⟩ := hex
    refine Finset.prod_eq_zero hpu ?_
    rcases hpst with ⟨hps, hpt⟩ | ⟨hps, hpt⟩
    · simp [g, hps, hpt, atom_sum M (hu p hpu).2]
    · simp [g, hps, hpt, atom_sum M (hu p hpu).2]

private lemma Good.union {s t : Finset ℕ} (hs : Good s) (ht : Good t) : Good (s ∪ t) := by
  intro p hp
  rcases mem_union.mp hp with hp | hp
  · exact hs p hp
  · exact ht p hp

private lemma abs_atom_le {p : ℕ} (hp : 5 ≤ p) (n : ℕ) : |atom M p n| ≤ (p : ℝ) := by
  have hp' : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  unfold atom
  split_ifs
  · rw [abs_neg, abs_one]
    linarith
  · rw [abs_of_pos (loss_pos hp)]
    unfold loss
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < (p : ℝ) - 3)]
    nlinarith

private lemma abs_test_le {s : Finset ℕ} (hs : Good s) (n : ℕ) : |test M s n| ≤ (spanN s : ℝ) := by
  unfold test spanN
  rw [Finset.abs_prod, Nat.cast_prod]
  exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun p hp => abs_atom_le M (hs p hp).2 n)

private lemma spanN_union_le {s t : Finset ℕ} {D : ℕ} (hs : Good s)
    (hD : spanN s ≤ D) (he : spanN t ≤ D) : spanN (s ∪ t) ≤ D ^ 2 := by
  have hpos : 0 < spanN (s ∩ t) := (hs.mono inter_subset_left).pos
  have hprod : spanN (s ∪ t) * spanN (s ∩ t) = spanN s * spanN t :=
    Finset.prod_union_inter
  calc
    spanN (s ∪ t) ≤ spanN (s ∪ t) * spanN (s ∩ t) := Nat.le_mul_of_pos_right _ hpos
    _ = spanN s * spanN t := hprod
    _ ≤ D * D := Nat.mul_le_mul hD he
    _ = D ^ 2 := (sq D).symm

private lemma periodic_sum_le {f : ℕ → ℝ} {P : ℕ} {μ M : ℝ}
    (hP : 0 < P) (hμ : 0 ≤ μ) (hM : 0 ≤ M)
    (hper : ∀ n, f (P + n) = f n)
    (hsum : (∑ n ∈ range P, f n) = (P : ℝ) * μ)
    (hbd : ∀ n, f n ≤ M)
    (N : ℕ) :
    (∑ n ∈ range N, f n) ≤ (N : ℝ) * μ + (P : ℝ) * M := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hPN : P ≤ N
    · have hsplit : N = P + (N - P) := (Nat.add_sub_of_le hPN).symm
      have hlt : N - P < N := Nat.sub_lt (lt_of_lt_of_le hP hPN) hP
      have hih := ih (N - P) hlt
      have hshift : (∑ x ∈ range (N - P), f (P + x)) = ∑ x ∈ range (N - P), f x :=
        Finset.sum_congr rfl fun x _ => hper x
      have hcast : (N : ℝ) = (P : ℝ) + ((N - P : ℕ) : ℝ) := by
        exact_mod_cast hsplit
      conv_lhs => rw [hsplit]
      rw [Finset.sum_range_add, hsum, hshift, hcast, add_mul, add_assoc]
      exact add_le_add le_rfl hih
    · have hNP : N ≤ P := le_of_not_ge hPN
      have h1 : (∑ n ∈ range N, f n) ≤ (N : ℝ) * M := by
        have hle := Finset.sum_le_card_nsmul (range N) f M (fun x _ => hbd x)
        simpa [Finset.card_range, nsmul_eq_mul] using hle
      have h2 : (N : ℝ) * M ≤ (P : ℝ) * M :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hNP) hM
      have h3 : 0 ≤ (N : ℝ) * μ := mul_nonneg (Nat.cast_nonneg N) hμ
      linarith

lemma corr {s t : Finset ℕ} {D : ℕ} (hs : Good s) (ht : Good t) (hD : spanN s ≤ D)
    (he : spanN t ≤ D) (N : ℕ) :
    (∑ n ∈ range N, test M s n * test M t n) ≤
      (N : ℝ) * (if s = t then wt s else 0) + (D : ℝ)^4 := by
  have hP : 0 < spanN (s ∪ t) := (hs.union ht).pos
  have hμ : 0 ≤ (if s = t then wt s else 0) := by
    split_ifs
    · exact le_of_lt hs.wpos
    · exact le_refl 0
  have hM : 0 ≤ (D : ℝ) ^ 2 := sq_nonneg (D : ℝ)
  have hper : ∀ n, test M s (spanN (s ∪ t) + n) * test M t (spanN (s ∪ t) + n) =
      test M s n * test M t n := by
    intro n
    have hmod : spanN (s ∪ t) + n ≡ n [MOD spanN (s ∪ t)] := Nat.add_mod_left (spanN (s ∪ t)) n
    have hdvd_s : spanN s ∣ spanN (s ∪ t) :=
      Finset.prod_dvd_prod_of_subset s (s ∪ t) (fun p => p) subset_union_left
    have hdvd_t : spanN t ∣ spanN (s ∪ t) :=
      Finset.prod_dvd_prod_of_subset t (s ∪ t) (fun p => p) subset_union_right
    have hs_eq : test M s (spanN (s ∪ t) + n) = test M s n :=
      repeat_test M _ _ (Nat.ModEq.of_dvd hdvd_s hmod)
    have ht_eq : test M t (spanN (s ∪ t) + n) = test M t n :=
      repeat_test M _ _ (Nat.ModEq.of_dvd hdvd_t hmod)
    rw [hs_eq, ht_eq]
  have hbd : ∀ n, test M s n * test M t n ≤ (D : ℝ) ^ 2 := by
    intro n
    have hs_le : |test M s n| ≤ (D : ℝ) :=
      le_trans (abs_test_le M hs n) (by exact_mod_cast hD)
    have ht_le : |test M t n| ≤ (D : ℝ) :=
      le_trans (abs_test_le M ht n) (by exact_mod_cast he)
    calc
      test M s n * test M t n ≤ |test M s n * test M t n| := le_abs_self _
      _ = |test M s n| * |test M t n| := abs_mul _ _
      _ ≤ (D : ℝ) * (D : ℝ) := mul_le_mul hs_le ht_le (abs_nonneg _) (Nat.cast_nonneg D)
      _ = (D : ℝ) ^ 2 := (sq (D : ℝ)).symm
  have hmain := periodic_sum_le hP hμ hM hper (orth M hs ht) hbd N
  have hP_le : (spanN (s ∪ t) : ℝ) ≤ (D : ℝ) ^ 2 := by
    exact_mod_cast spanN_union_le hs hD he
  have hmul : (spanN (s ∪ t) : ℝ) * (D : ℝ) ^ 2 ≤ (D : ℝ) ^ 4 := by
    calc
      (spanN (s ∪ t) : ℝ) * (D : ℝ) ^ 2 ≤ (D : ℝ) ^ 2 * (D : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hP_le hM
      _ = (D : ℝ) ^ 4 := by ring
  linarith

private def invMonoidHom : ℕ →* ℝ where
  toFun n := (n : ℝ)⁻¹
  map_one' := by simp
  map_mul' _ _ := by simp [mul_comm]

private lemma log_le_euler_prod {N : ℕ} (hN : 0 < N) :
    Real.log (N : ℝ) ≤ ∏ p ∈ N.primesBelow, (1 - (p : ℝ)⁻¹)⁻¹ := by
  have hEP := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := invMonoidHom) (fun {p} hp => by
      change ‖(p : ℝ)⁻¹‖ < 1
      rw [Real.norm_of_nonneg (by positivity)]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)) N
  have hsum : Summable (fun m : N.smoothNumbers ↦ ((m : ℕ) : ℝ)⁻¹) := hEP.2.summable
  have htsum : (∑' m : N.smoothNumbers, ((m : ℕ) : ℝ)⁻¹) =
      ∏ p ∈ N.primesBelow, (1 - (p : ℝ)⁻¹)⁻¹ := hEP.2.tsum_eq
  let e : { i // i ∈ Icc 1 (N - 1) } ↪ N.smoothNumbers :=
    ⟨fun i => ⟨i.1, Nat.mem_smoothNumbers_of_lt (mem_Icc.mp i.2).1
        (by have := (mem_Icc.mp i.2).2; omega)⟩,
     fun a b hab => Subtype.ext (congrArg (fun m : N.smoothNumbers => m.val) hab)⟩
  have hhar : ((harmonic (N - 1) : ℚ) : ℝ) =
      ∑ m ∈ (Icc 1 (N - 1)).attach.map e, ((m : ℕ) : ℝ)⁻¹ := by
    rw [Finset.sum_map, harmonic_eq_sum_Icc]
    push_cast
    exact (Finset.sum_attach (Icc 1 (N - 1)) (fun i => (i : ℝ)⁻¹)).symm
  have hle : ((harmonic (N - 1) : ℚ) : ℝ) ≤ ∏ p ∈ N.primesBelow, (1 - (p : ℝ)⁻¹)⁻¹ := by
    rw [hhar, ← htsum]
    exact hsum.sum_le_tsum ((Icc 1 (N - 1)).attach.map e) (fun _ _ => by positivity)
  have hlog : Real.log (N : ℝ) ≤ ((harmonic (N - 1) : ℚ) : ℝ) := by
    have h := log_add_one_le_harmonic (N - 1)
    rwa [Nat.sub_add_cancel hN] at h
  exact hlog.trans hle

private lemma euler_term_cube_le {p : ℕ} (hp : 5 ≤ p) :
    ((1 - (p : ℝ)⁻¹)⁻¹) ^ 3 ≤ 1 + loss p := by
  have hp' : (5 : ℝ) ≤ p := by exact_mod_cast hp
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hp3 : (0 : ℝ) < (p : ℝ) - 3 := by linarith
  have h1 : (1 - (p : ℝ)⁻¹)⁻¹ = (p : ℝ) / ((p : ℝ) - 1) := by
    field_simp
  have h2 : 1 + loss p = (p : ℝ) / ((p : ℝ) - 3) := by
    unfold loss
    field_simp
    ring
  rw [h1, h2, div_pow, div_le_div_iff₀ (by positivity) hp3]
  have hid : (p : ℝ) * ((p : ℝ) - 1) ^ 3 - (p : ℝ) ^ 3 * ((p : ℝ) - 3) =
      (p : ℝ) * (3 * (p : ℝ) - 1) := by ring
  nlinarith

lemma cube {x : ℕ} (hx : 2 ≤ x) :
    ((x : ℝ) * Real.log 2 / 3) ^ 3 ≤ total (pool x) := by
  have h4 : 4 ≤ 2 ^ x := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ x := Nat.pow_le_pow_right (by norm_num) hx
  have hdecomp : (2 ^ x).primesBelow = insert 2 (insert 3 (pool x)) := by
    ext p
    simp only [Nat.mem_primesBelow, mem_insert, pool, mem_filter]
    constructor
    · rintro ⟨hlt, hpr⟩
      by_cases h2 : p = 2
      · exact Or.inl h2
      · by_cases h3 : p = 3
        · exact Or.inr (Or.inl h3)
        · exact Or.inr (Or.inr ⟨⟨hlt, hpr⟩, hpr.five_le_of_ne_two_of_ne_three h2 h3⟩)
    · rintro (rfl | rfl | ⟨⟨hlt, hpr⟩, _⟩)
      · exact ⟨by omega, Nat.prime_two⟩
      · exact ⟨by omega, Nat.prime_three⟩
      · exact ⟨hlt, hpr⟩
  have h3not : 3 ∉ pool x := by simp [pool]
  have h2not : 2 ∉ insert 3 (pool x) := by simp [pool]
  have hprod : ∏ p ∈ Nat.primesBelow (2 ^ x), (1 - ((p : ℕ) : ℝ)⁻¹)⁻¹ =
      3 * ∏ p ∈ pool x, (1 - (p : ℝ)⁻¹)⁻¹ := by
    rw [hdecomp, prod_insert h2not, prod_insert h3not]
    norm_num
    ring
  have hlog : (x : ℝ) * Real.log 2 ≤ 3 * ∏ p ∈ pool x, (1 - (p : ℝ)⁻¹)⁻¹ := by
    have h := log_le_euler_prod (N := 2 ^ x) (by positivity)
    rw [hprod] at h
    have hlp : Real.log ((2 ^ x : ℕ) : ℝ) = (x : ℝ) * Real.log 2 := by
      push_cast
      exact Real.log_pow 2 x
    rwa [hlp] at h
  have hdiv : (x : ℝ) * Real.log 2 / 3 ≤ ∏ p ∈ pool x, (1 - (p : ℝ)⁻¹)⁻¹ := by linarith
  have hlog2 : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  calc ((x : ℝ) * Real.log 2 / 3) ^ 3
      ≤ (∏ p ∈ pool x, (1 - (p : ℝ)⁻¹)⁻¹) ^ 3 := pow_le_pow_left₀ (by positivity) hdiv 3
    _ = ∏ p ∈ pool x, ((1 - (p : ℝ)⁻¹)⁻¹) ^ 3 := (Finset.prod_pow (pool x) 3 (fun p => (1 - (p:ℝ)⁻¹)⁻¹)).symm
    _ ≤ ∏ p ∈ pool x, (1 + loss p) := by
        refine Finset.prod_le_prod (fun p hp => ?_) (fun p hp => euler_term_cube_le ((good_pool x) p hp).2)
        have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast ((good_pool x) p hp).2
        have hpos : 0 < 1 - (p : ℝ)⁻¹ := by
          have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
          linarith
        positivity
    _ = total (pool x) := rfl

lemma prime_bound (x : ℕ) :
    (∑ p ∈ (2^x : ℕ).primesLE, Real.log p / (p:ℝ)) ≤ 4 * x * Real.log 2 := by
  induction x with
  | zero =>
    simp [Nat.primesLE_one]
  | succ x ih =>
    have hsub : (2 ^ x : ℕ).primesLE ⊆ (2 ^ (x + 1) : ℕ).primesLE :=
      Nat.primesLE_mono (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ x))
    have hsplit := Finset.sum_sdiff (f := fun p : ℕ => Real.log p / (p : ℝ)) hsub
    rw [← hsplit]
    have h2x_pos : (0 : ℝ) < ((2 ^ x : ℕ) : ℝ) := by positivity
    have hstep :
        (∑ p ∈ (2 ^ (x + 1) : ℕ).primesLE \ (2 ^ x : ℕ).primesLE, Real.log p / (p : ℝ)) ≤
          4 * Real.log 2 := by
      calc
        ∑ p ∈ (2 ^ (x + 1) : ℕ).primesLE \ (2 ^ x : ℕ).primesLE, Real.log p / (p : ℝ)
            ≤ ∑ p ∈ (2 ^ (x + 1) : ℕ).primesLE \ (2 ^ x : ℕ).primesLE,
                Real.log p / ((2 ^ x : ℕ) : ℝ) := by
              refine Finset.sum_le_sum fun p hp => ?_
              obtain ⟨hp1, hp2⟩ := Finset.mem_sdiff.mp hp
              have hprime : Nat.Prime p := (Nat.mem_primesLE.mp hp1).2
              have hgt : 2 ^ x < p := by
                by_contra hle
                exact hp2 (Nat.mem_primesLE.mpr ⟨Nat.le_of_not_lt hle, hprime⟩)
              have hlog : 0 ≤ Real.log p :=
                Real.log_nonneg (by exact_mod_cast hprime.one_le)
              exact div_le_div_of_nonneg_left hlog h2x_pos (by exact_mod_cast hgt.le)
        _ = (∑ p ∈ (2 ^ (x + 1) : ℕ).primesLE \ (2 ^ x : ℕ).primesLE, Real.log p) /
              ((2 ^ x : ℕ) : ℝ) := by
              rw [Finset.sum_div]
        _ ≤ (∑ p ∈ (2 ^ (x + 1) : ℕ).primesLE, Real.log p) / ((2 ^ x : ℕ) : ℝ) := by
              refine div_le_div_of_nonneg_right ?_ h2x_pos.le
              refine Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun p hp _ => ?_
              exact Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le)
        _ = Chebyshev.theta ((2 ^ (x + 1) : ℕ) : ℝ) / ((2 ^ x : ℕ) : ℝ) := by
              rw [Chebyshev.theta_eq_sum_primesLE_log]
        _ ≤ (Real.log 4 * ((2 ^ (x + 1) : ℕ) : ℝ)) / ((2 ^ x : ℕ) : ℝ) := by
              exact div_le_div_of_nonneg_right
                (Chebyshev.theta_le_log4_mul_x (by positivity)) h2x_pos.le
        _ = 4 * Real.log 2 := by
              have hlog4 : Real.log 4 = 2 * Real.log 2 := by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
                norm_num
              rw [hlog4]
              push_cast
              field_simp
              ring
    have hfinal :
        4 * Real.log 2 + 4 * (x : ℝ) * Real.log 2 = 4 * ((x + 1 : ℕ) : ℝ) * Real.log 2 := by
      push_cast
      ring
    linarith

private lemma total_eq_sum (U : Finset ℕ) : total U = ∑ s ∈ U.powerset, wt s := by
  unfold total wt
  exact Finset.prod_one_add U

private lemma total_nonneg {U : Finset ℕ} (hU : Good U) : 0 ≤ total U := by
  rw [total_eq_sum]
  exact Finset.sum_nonneg fun s hs => le_of_lt (hU.mono (Finset.mem_powerset.mp hs)).wpos

private lemma sum_wt_log_le {U : Finset ℕ} (hU : Good U) :
    ∑ s ∈ U.powerset, wt s * Real.log (spanN s : ℝ) ≤
      total U * ∑ p ∈ U, loss p * Real.log (p : ℝ) := by
  induction U using Finset.induction_on with
  | empty =>
    simp [spanN, wt, total]
  | @insert a U ha ih =>
    have hU' : Good U := hU.mono (Finset.subset_insert a U)
    have ha_good : Nat.Prime a ∧ 5 ≤ a := hU a (Finset.mem_insert_self a U)
    have hloss_pos : 0 < loss a := loss_pos ha_good.2
    have hlog_a : 0 ≤ Real.log (a : ℝ) := by
      apply Real.log_nonneg
      have : (5 : ℝ) ≤ a := by exact_mod_cast ha_good.2
      linarith
    have hterm :
        ∑ s ∈ U.powerset, wt (insert a s) * Real.log (spanN (insert a s) : ℝ) =
          loss a * (∑ s ∈ U.powerset, wt s * Real.log (spanN s : ℝ)) +
            (loss a * Real.log (a : ℝ)) * total U := by
      have hpoint :
          ∀ s ∈ U.powerset,
            wt (insert a s) * Real.log (spanN (insert a s) : ℝ) =
              loss a * (wt s * Real.log (spanN s : ℝ)) +
                (loss a * Real.log (a : ℝ)) * wt s := by
        intro s hs
        have has : a ∉ s := fun h => ha (Finset.mem_powerset.mp hs h)
        have hs_good : Good s := hU'.mono (Finset.mem_powerset.mp hs)
        have hwt : wt (insert a s) = loss a * wt s := by
          unfold wt
          exact Finset.prod_insert has
        have hspan : (spanN (insert a s) : ℝ) = (a : ℝ) * (spanN s : ℝ) := by
          unfold spanN
          rw [Finset.prod_insert has, Nat.cast_mul]
        have ha_ne : (a : ℝ) ≠ 0 := by exact_mod_cast ha_good.1.ne_zero
        have hs_ne : (spanN s : ℝ) ≠ 0 := by exact_mod_cast hs_good.pos.ne'
        rw [hwt, hspan, Real.log_mul ha_ne hs_ne]
        ring
      rw [Finset.sum_congr rfl hpoint, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, ← total_eq_sum]
    have htot_ins : total (insert a U) = (1 + loss a) * total U := by
      unfold total
      exact Finset.prod_insert ha
    have h1 :
        ∑ s ∈ (insert a U).powerset, wt s * Real.log (spanN s : ℝ) =
          (1 + loss a) * (∑ s ∈ U.powerset, wt s * Real.log (spanN s : ℝ)) +
            (loss a * Real.log (a : ℝ)) * total U := by
      rw [Finset.sum_powerset_insert ha, hterm]
      ring
    have h2 :
        (1 + loss a) * (∑ s ∈ U.powerset, wt s * Real.log (spanN s : ℝ)) ≤
          total (insert a U) * ∑ p ∈ U, loss p * Real.log (p : ℝ) := by
      rw [htot_ins, mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih hU') (by linarith)
    have h3 :
        (loss a * Real.log (a : ℝ)) * total U ≤
          total (insert a U) * (loss a * Real.log (a : ℝ)) := by
      rw [htot_ins, mul_comm (loss a * Real.log (a : ℝ))]
      have htot_nn : 0 ≤ total U := total_nonneg hU'
      have hle : total U ≤ (1 + loss a) * total U := by nlinarith
      exact mul_le_mul_of_nonneg_right hle (mul_nonneg (le_of_lt hloss_pos) hlog_a)
    rw [h1, Finset.sum_insert ha, mul_add]
    linarith

private lemma loss_le_div {p : ℕ} (hp : 5 ≤ p) : loss p ≤ 8 / (p : ℝ) := by
  have hp' : (5 : ℝ) ≤ p := by exact_mod_cast hp
  unfold loss
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

private lemma sum_pool_le (x : ℕ) :
    ∑ p ∈ pool x, loss p * Real.log (p : ℝ) ≤ 32 * (x : ℝ) * Real.log 2 := by
  have h1 :
      ∑ p ∈ pool x, loss p * Real.log (p : ℝ) ≤
        ∑ p ∈ pool x, 8 * (Real.log (p : ℝ) / (p : ℝ)) := by
    apply Finset.sum_le_sum
    intro p hp
    have hp5 : 5 ≤ p := (good_pool x p hp).2
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := by
      apply Real.log_nonneg
      have : (5 : ℝ) ≤ p := by exact_mod_cast hp5
      linarith
    have hle : loss p * Real.log (p : ℝ) ≤ (8 / (p : ℝ)) * Real.log (p : ℝ) :=
      mul_le_mul_of_nonneg_right (loss_le_div hp5) hlog_nn
    linarith [show (8 / (p : ℝ)) * Real.log (p : ℝ) = 8 * (Real.log (p : ℝ) / (p : ℝ)) by ring]
  have hsub : pool x ⊆ (2 ^ x : ℕ).primesLE := by
    intro p hp
    have hbp := (Finset.mem_filter.mp hp).1
    obtain ⟨hlt, hprime⟩ := Nat.mem_primesBelow.mp hbp
    exact Nat.mem_primesLE.mpr ⟨le_of_lt hlt, hprime⟩
  have h2 :
      ∑ p ∈ pool x, Real.log (p : ℝ) / (p : ℝ) ≤
        ∑ p ∈ (2 ^ x : ℕ).primesLE, Real.log (p : ℝ) / (p : ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro p hp _
    have hprime : Nat.Prime p := (Nat.mem_primesLE.mp hp).2
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hprime.one_lt.le
    exact div_nonneg (Real.log_nonneg hp1) (by linarith)
  have h3 : ∑ p ∈ (2 ^ x : ℕ).primesLE, Real.log (p : ℝ) / (p : ℝ) ≤ 4 * (x : ℝ) * Real.log 2 :=
    prime_bound x
  rw [← Finset.mul_sum] at h1
  linarith

lemma tail {x : ℕ} (hx : 2 ≤ x) {U : Finset ℕ} (hsub : U ⊆ pool x) :
    total U ≤ 2 * mass U (2 ^ (64 * x)) := by
  set D := 2 ^ (64 * x)
  have hU : Good U := (good_pool x).mono hsub
  have small : ∑ p ∈ U, loss p * Real.log (p:ℝ) ≤ 32 * (x:ℝ) * Real.log 2 := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg hsub ?_) (sum_pool_le x)
    intro p hp _
    exact mul_nonneg (loss_pos ((good_pool x) p hp).2).le
      (Real.log_nonneg (by exact_mod_cast ((good_pool x) p hp).1.one_lt.le))
  set R := ∑ s ∈ U.powerset.filter (fun s => ¬ spanN s ≤ D), wt s
  have hsplit : total U = mass U D + R := by
    rw [total_eq_sum]
    exact (Finset.sum_filter_add_sum_filter_not U.powerset (fun s => spanN s ≤ D) wt).symm
  have hlogD : Real.log (D : ℝ) = 64 * (x : ℝ) * Real.log 2 := by
    have hDcast : (D : ℝ) = (2 : ℝ) ^ (64 * x) := by
      simp [D]
    rw [hDcast, Real.log_pow]
    push_cast
    ring
  have hR1 :
      R * (64 * (x : ℝ) * Real.log 2) ≤
        ∑ s ∈ U.powerset.filter (fun s => ¬ spanN s ≤ D), wt s * Real.log (spanN s : ℝ) := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro s hs
    obtain ⟨hsp, hnot⟩ := Finset.mem_filter.mp hs
    have hDlt : D < spanN s := lt_of_not_ge hnot
    have hDpos : (0 : ℝ) < (D : ℝ) := by
      have : 0 < D := Nat.pow_pos (by norm_num)
      exact_mod_cast this
    have hDle : (D : ℝ) ≤ (spanN s : ℝ) := by exact_mod_cast le_of_lt hDlt
    have hlog_le : 64 * (x : ℝ) * Real.log 2 ≤ Real.log (spanN s : ℝ) := by
      rw [← hlogD]
      exact Real.log_le_log hDpos hDle
    have hwpos : 0 ≤ wt s := le_of_lt (hU.mono (Finset.mem_powerset.mp hsp)).wpos
    exact mul_le_mul_of_nonneg_left hlog_le hwpos
  have hR2 :
      ∑ s ∈ U.powerset.filter (fun s => ¬ spanN s ≤ D), wt s * Real.log (spanN s : ℝ) ≤
        ∑ s ∈ U.powerset, wt s * Real.log (spanN s : ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro s hs _
    have hs_good : Good s := hU.mono (Finset.mem_powerset.mp hs)
    have hspan1 : (1 : ℝ) ≤ (spanN s : ℝ) := by exact_mod_cast hs_good.pos
    exact mul_nonneg (le_of_lt hs_good.wpos) (Real.log_nonneg hspan1)
  have hR3 :
      ∑ s ∈ U.powerset, wt s * Real.log (spanN s : ℝ) ≤
        total U * (32 * (x : ℝ) * Real.log 2) := by
    calc
      ∑ s ∈ U.powerset, wt s * Real.log (spanN s : ℝ)
          ≤ total U * ∑ p ∈ U, loss p * Real.log (p : ℝ) := sum_wt_log_le hU
      _ ≤ total U * (32 * (x : ℝ) * Real.log 2) :=
          mul_le_mul_of_nonneg_left small (total_nonneg hU)
  have hpos_fac : 0 < 32 * (x : ℝ) * Real.log 2 := by
    have hx' : (0 : ℝ) < (x : ℝ) := by
      have : 0 < x := by omega
      exact_mod_cast this
    have hlog2 : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    positivity
  have h2R : 2 * R ≤ total U := by
    have hmul : (2 * R) * (32 * (x : ℝ) * Real.log 2) ≤
        total U * (32 * (x : ℝ) * Real.log 2) := by
      linarith
    exact le_of_mul_le_mul_right hmul hpos_fac
  linarith

lemma square_budget {U : Finset ℕ} (h : Good U) (D N : ℕ) :
    (∑ n ∈ range N, (∑ s ∈ blocks U D, test M s n)^2) ≤
      (N : ℝ) * mass U D + (D : ℝ)^6 := by
  let B := blocks U D
  have hB : (B.card : ℝ) ≤ D := by exact_mod_cast h.count D
  calc
    _ = ∑ s ∈ B, ∑ t ∈ B, ∑ n ∈ range N, test M s n * test M t n := by
      simp only [sq, sum_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun s _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ ∑ s ∈ B, ∑ t ∈ B, ((N : ℝ) * (if s = t then wt s else 0) + (D : ℝ)^4) := by
      refine sum_le_sum fun s hs => sum_le_sum fun t ht => ?_
      exact corr M (h.block hs) (h.block ht) (mem_filter.mp hs).2 (mem_filter.mp ht).2 N
    _ = (N : ℝ) * mass U D + (B.card : ℝ)^2 * (D : ℝ)^4 := by
      have row : ∀ s ∈ B, (∑ t ∈ B, ((N : ℝ) * (if s = t then wt s else 0) + (D : ℝ)^4)) =
          (N:ℝ) * wt s + B.card * (D:ℝ)^4 := by
        intro s hs
        rw [sum_add_distrib, ← mul_sum, sum_ite_eq, if_pos hs, sum_const, nsmul_eq_mul]
      rw [sum_congr rfl row, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      simp only [mass, B]
      ring
    _ ≤ _ := by
      rw [show (D : ℝ)^6 = (D:ℝ)^2 * (D:ℝ)^4 by ring]
      gcongr

/-- For the progression with gaps u,v, the forbidden residues are 0, u and -v.
We only test primes for which they are distinct. -/
def pattern (u v : ℕ) : Marks where
  residues p := if u%p ≠ 0 ∧ v%p ≠ 0 ∧ u%p + v%p ≠ p
    then {0, u%p, p - v%p} else {0,1,2}
  sub p hp := by
    intro n hn
    have hu := Nat.mod_lt u (show 0 < p by omega)
    have hv := Nat.mod_lt v (show 0 < p by omega)
    split_ifs at hn <;> simp only [mem_insert, mem_singleton] at hn <;> rw [mem_range] <;> omega
  card p hp := by
    have hu := Nat.mod_lt u (show 0 < p by omega)
    have hv := Nat.mod_lt v (show 0 < p by omega)
    split_ifs <;>
      rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;>
      simp only [mem_insert, mem_singleton] <;> omega

lemma no_mark {p r a b d : ℕ} (hp : p.Prime) (hp' : 5 ≤ p) (hpd : ¬ p ∣ d)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b ≤ 4)
    (hr : p < r-a*d) (h : r.Prime) (hl : (r-a*d).Prime) (hu : (r+b*d).Prime) :
    r % p ∉ (pattern (a*d) (b*d)).residues p := by
  have nz (c : ℕ) (hc : 1 ≤ c) (hc' : c ≤ 4) : c*d % p ≠ 0 := by
    intro e
    have hd := (hp.dvd_mul.mp (Nat.dvd_of_mod_eq_zero e)).resolve_right hpd
    have := Nat.le_of_dvd hc hd
    omega
  have hs : a*d % p + b*d % p ≠ p := by
    intro e
    apply nz (a+b) (by omega) hab
    rw [add_mul, Nat.add_mod, e, Nat.mod_self]
  have avoid : ∀ m : ℕ, Nat.Prime m → p < m → ¬ p ∣ m := by
    intro m hm hpm hd
    rcases (Nat.dvd_prime hm).mp hd with e|e <;> omega
  simp only [pattern, if_pos (And.intro (nz a ha (by omega)) (And.intro (nz b hb (by omega)) hs)),
    mem_insert, mem_singleton]
  rintro (e|e|e)
  · exact avoid _ h (by omega) (Nat.dvd_of_mod_eq_zero e)
  · exact avoid _ hl hr ((Nat.modEq_iff_dvd' (show a*d ≤ r by omega)).mp e.symm)
  · apply avoid _ hu (by omega)
    have := Nat.mod_lt (b*d) hp.pos
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, e, Nat.sub_add_cancel (by omega), Nat.mod_self]

/-- Discount for missing primes. Cubing each local factor costs at most two
copies of the prime, including at the smallest possible prime 5. -/
lemma total_cube_le {V : Finset ℕ} (hV : Good V) :
    total V ^ 3 ≤ (spanN V : ℝ) ^ 2 := by
  unfold total spanN
  rw [Nat.cast_prod, ← prod_pow, ← prod_pow]
  apply prod_le_prod
  · intro p hp
    have : 0 < loss p := loss_pos (hV p hp).2
    positivity
  intro p hp
  have h : (5 : ℝ) ≤ p := by exact_mod_cast (hV p hp).2
  have h' : (0 : ℝ) < (p:ℝ) - 3 := by linarith
  have he : 1 + loss p = (p:ℝ) / (p-3) := by
    unfold loss
    field_simp
    ring
  rw [he, div_pow, div_le_iff₀ (pow_pos h' _), pow_succ]
  have hex : (p:ℝ) ≤ ((p:ℝ) - 3)^3 := by
    nlinarith [pow_nonneg (show 0 ≤ (p:ℝ) - 5 by linarith) 3, sq_nonneg ((p:ℝ) - 5)]
  exact mul_le_mul_of_nonneg_left hex (sq_nonneg _)

lemma discount {k B d : ℕ} (V : Finset ℕ) (hV : Good V) (hdiv : ∀ p ∈ V, p ∣ d)
    (hd : 1 ≤ d) (hd' : d ≤ B*k) (hbig : B^8 ≤ k) :
    (B:ℝ)^2 * total V ≤ k := by
  have hv : V ⊆ d.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨(hV p hp).1, hdiv p hp, by omega⟩
  have hwd : spanN V ∣ d :=
    (prod_dvd_prod_of_subset V d.primeFactors (fun p => p) hv).trans (Nat.prod_primeFactors_dvd d)
  have hw : (spanN V : ℝ) ≤ (B:ℝ)*k := by
    exact_mod_cast (Nat.le_of_dvd hd hwd).trans hd'
  have hB : (B:ℝ)^8 ≤ (k:ℝ) := by exact_mod_cast hbig
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (Nat.cast_nonneg k)
  calc
    _ = (B:ℝ)^6 * total V ^ 3 := by ring
    _ ≤ (B:ℝ)^6 * ((B:ℝ)*k)^2 := mul_le_mul_of_nonneg_left
      ((total_cube_le hV).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hw _)) (by positivity)
    _ = (B:ℝ)^8 * (k:ℝ)^2 := by ring
    _ ≤ (k:ℝ) * (k:ℝ)^2 := mul_le_mul_of_nonneg_right hB (by positivity)
    _ = _ := by ring

/-- Target hit set from the sieve lemma. -/
def hit (n k a b d : ℕ) : Finset ℕ :=
  (range (n + 1)).filter fun p =>
    2 * 2 ^ (k / 512) < p ∧ p.Prime ∧ (p - a * d).Prime ∧ (p + b * d).Prime ∧
      2 ^ (k / 512) < p - a * d

/-- At a hit each surviving test is exactly its weight. -/
lemma at_hit {n k a b d r D : ℕ} {U : Finset ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b ≤ 4)
    (hsub : U ⊆ pool (k / 512)) (hdiv : ∀ p ∈ U, ¬ p ∣ d)
    (hr : r ∈ hit n k a b d) :
    (∑ s ∈ blocks U D, test (pattern (a*d) (b*d)) s r) = mass U D := by
  obtain ⟨_, _, h, hl, hu, hsml⟩ := mem_filter.mp hr
  refine sum_congr rfl fun s hs => prod_congr rfl fun p hp => ?_
  have hv := mem_powerset.mp (mem_filter.mp hs).1 hp
  have hg := good_pool _ p (hsub hv)
  have hx : p < 2 ^ (k/512) := (Nat.mem_primesBelow.mp (mem_filter.mp (hsub hv)).1).1
  exact if_neg (no_mark hg.1 hg.2 (hdiv p hv) ha hb hab (hx.trans hsml) h hl hu)

lemma hit_budget {n k a b d D : ℕ} {U : Finset ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b ≤ 4)
    (hsub : U ⊆ pool (k / 512)) (hdiv : ∀ p ∈ U, ¬ p ∣ d)
    (hD : 1 ≤ D) (hr : D ^ 6 ≤ n) :
    ((hit n k a b d).card : ℝ) * mass U D ≤ 3 * n := by
  let G := mass U D
  let M := pattern (a*d) (b*d)
  have hg := (good_pool _).mono hsub
  have hG : 1 ≤ G := hg.one hD
  have hs : hit n k a b d ⊆ range (n+1) := filter_subset _ _
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ D^6 from one_le_pow₀ hD).trans hr
  have hrr : (D : ℝ)^6 ≤ n := by exact_mod_cast hr
  apply le_of_mul_le_mul_right _ (show 0 < G from lt_of_lt_of_le zero_lt_one hG)
  calc
    _ = ∑ _ ∈ hit n k a b d, G^2 := by rw [sum_const, nsmul_eq_mul, sq, mul_assoc]
    _ = ∑ r ∈ hit n k a b d, (∑ s ∈ blocks U D, test M s r)^2 :=
      sum_congr rfl fun r hr' => by
        exact congrArg (fun t : ℝ => t^2) (at_hit (D := D) ha hb hab hsub hdiv hr').symm
    _ ≤ ∑ r ∈ range (n+1), (∑ s ∈ blocks U D, test M s r)^2 :=
      sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => sq_nonneg _
    _ ≤ _ := by
      refine (square_budget M hg D _).trans ?_
      push_cast
      change ((n:ℝ) + 1) * G + (D:ℝ)^6 ≤ _
      linarith [mul_le_mul_of_nonneg_left hG (Nat.cast_nonneg n),
        mul_le_mul_of_nonneg_right hn (zero_le_one.trans hG)]

lemma smallHits (n k B a b d : ℕ) (hk : 1024 ≤ k) (_hB : 1 ≤ B) (hbig : B^8 ≤ k)
    (hkn : 2 ^ k ≤ n) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b ≤ 4)
    (hd : 1 ≤ d) (hd' : d ≤ B*k) :
    B^2 * k^2 * (hit n k a b d).card ≤ 6 * 6144^3 * n := by
  let x := k / 512
  have hx : 2 ≤ x := by unfold x; omega
  have hL : k ≤ 1024 * x := by unfold x; omega
  let D := 2^(64*x)
  have hpow : D^6 ≤ n := by
    unfold D
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide) (by unfold x; omega)).trans hkn
  let U := (pool x).filter (fun p => ¬ p ∣ d)
  let V := (pool x).filter (fun p => p ∣ d)
  have hu : U ⊆ pool x := filter_subset _ _
  have hv : V ⊆ pool x := filter_subset _ _
  have hp : total V * total U = total (pool x) :=
    prod_filter_mul_prod_filter_not (pool x) (fun p => p ∣ d) (fun p => 1 + loss p)
  have hm := hit_budget (n := n) (k := k) (d := d) ha hb hab hu
    (fun _ h => (mem_filter.mp h).2) (show 1 ≤ D from Nat.one_le_pow _ _ (by decide)) hpow
  have hdisc := discount V ((good_pool _).mono hv) (fun _ h => (mem_filter.mp h).2) hd hd' hbig
  have hbnd : (k : ℝ) ≤ 6144 * ((x:ℝ) * Real.log 2 / 3) := by
    have hL' : (k:ℝ) ≤ 1024 * x := by exact_mod_cast hL
    have hl : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg x)]
  have h1 := pow_le_pow_left₀ (Nat.cast_nonneg k) hbnd 3
  rw [mul_pow] at h1
  have hc := cube hx
  rw [← hp] at hc
  have h2 := h1.trans (mul_le_mul_of_nonneg_left hc (by positivity))
  have h3 : (B:ℝ)^2 * (k:ℝ)^2 ≤ 6144^3 * (2 * mass U D) := by
    apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ) from Nat.cast_pos.mpr (by omega))
    calc
      _ = (B:ℝ)^2 * (k:ℝ)^3 := by ring
      _ ≤ (B:ℝ)^2 * (6144^3 * (total V * total U)) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = 6144^3 * (((B:ℝ)^2 * total V) * total U) := by ring
      _ ≤ 6144^3 * ((k:ℝ) * (2 * mass U D)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul hdisc (tail hx hu) (total_nonneg ((good_pool x).mono hu)) (Nat.cast_nonneg _)
      _ = _ := by ring
  have h4 : (B:ℝ)^2 * (k:ℝ)^2 * (hit n k a b d).card ≤ 6 * 6144^3 * (n:ℝ) := by
    refine (mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg _)).trans ?_
    linarith [mul_le_mul_of_nonneg_left hm (show 0 ≤ (6144:ℝ)^3 by positivity)]
  exact_mod_cast h4

open Filter

lemma primes_many :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) / (4 * (Nat.log 2 n : ℝ)) ≤ (Nat.primeCounting n : ℝ) := by
  filter_upwards [eventually_ge_atTop (16 : ℕ)] with n hn
  let k := Nat.log 2 n
  have hk : 4 ≤ k := Nat.le_log_of_pow_le (by decide) (by change 16 ≤ n; exact hn)
  have growth : ∀ j : ℕ, 4 ≤ j → 2 * (j+1) ≤ 2^j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ j _ ih => rw [pow_succ]; omega
  have hk' : 2*(k+1) ≤ n := (growth k hk).trans (Nat.pow_log_le_self 2 (by omega))
  have hk₁ : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hn' : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hkn : 2*((k:ℝ)+1) ≤ n := by exact_mod_cast hk'
  have hlog2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hL : Real.log (n+1 : ℝ) ≤ ((k:ℝ)+1) * Real.log 2 := by
    have hnlt : n+1 ≤ 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) n
    have hnle : (n:ℝ)+1 ≤ (2:ℝ)^(k+1) := by exact_mod_cast hnlt
    have h := Real.log_le_log (by positivity) hnle
    rw [Real.log_pow] at h
    simpa using h
  have htop : (n:ℝ) * Real.log 2 / 2 ≤ n * Real.log 2 - Real.log (n+1 : ℝ) := by
    linarith [mul_le_mul_of_nonneg_right hkn hlog2.le]
  have hbot : Real.log (n:ℝ) ≤ 2*(k:ℝ)*Real.log 2 := by
    refine (Real.log_le_log (by positivity) (show (n:ℝ) ≤ n+1 by linarith)).trans (hL.trans ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) hlog2.le
  change (n:ℝ) / (4*(k:ℝ)) ≤ _
  refine le_trans ?_ (Chebyshev.pi_ge n)
  calc
    _ = ((n:ℝ) * Real.log 2 / 2) / (2*(k:ℝ)*Real.log 2) := by
      have : (0:ℝ) < k := by linarith
      field_simp
      ring
    _ ≤ _ := div_le_div₀ (le_trans (by positivity) htop) htop (Real.log_pos hn') hbot

end
end GapSieve

open Finset Filter
open scoped Classical Topology

namespace OMA_A385093_Assembly

open GapSieve

/-- Neighbor predicate matching `OMA.R_oeis_a385093_R1.H1`. -/
def IsConsecPair (p : ℕ) (w : ℕ × ℕ) : Prop :=
  w.1 < p ∧ p < w.2 ∧ w.2 < 2 * p ∧ w.1.Prime ∧ w.2.Prime ∧
    (∀ m ∈ Ioo w.1 p, ¬ m.Prime) ∧ (∀ m ∈ Ioo p w.2, ¬ m.Prime)

/-- Existence of consecutive prime neighbors for every prime `p > 2`. -/
lemma exists_consecPair {p : ℕ} (hp2 : 2 < p) :
    ∃ w : ℕ × ℕ, IsConsecPair p w := by
  -- Previous prime via Finset.max' on primes in `range p`
  have hprev_ne : ((range p).filter Nat.Prime).Nonempty :=
    ⟨2, mem_filter.mpr ⟨mem_range.mpr hp2, Nat.prime_two⟩⟩
  set q := ((range p).filter Nat.Prime).max' hprev_ne
  have hq_mem : q ∈ (range p).filter Nat.Prime := max'_mem _ hprev_ne
  have hq_lt : q < p := mem_range.mp (mem_filter.mp hq_mem).1
  have hq_prime : q.Prime := (mem_filter.mp hq_mem).2
  have hq_none : ∀ m ∈ Ioo q p, ¬ m.Prime := by
    intro m hm hmp
    have hm_mem : m ∈ (range p).filter Nat.Prime :=
      mem_filter.mpr ⟨mem_range.mpr (mem_Ioo.mp hm).2, hmp⟩
    have hm_le : m ≤ q := le_max' _ m hm_mem
    exact not_lt_of_ge hm_le (mem_Ioo.mp hm).1
  -- Next prime via Bertrand's postulate and Finset.min' on primes in `Ioo p (2 * p)`
  obtain ⟨r0, hr0_prime, hr0_gt, hr0_le⟩ :=
    Nat.exists_prime_lt_and_le_two_mul p (by omega)
  have hr0_lt : r0 < 2 * p := by
    rcases lt_or_eq_of_le hr0_le with hlt | heq
    · exact hlt
    · exfalso
      have h2_dvd : 2 ∣ 2 * p := dvd_mul_right 2 p
      rw [← heq] at h2_dvd
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hr0_prime).mp h2_dvd
      omega
  have hnext_ne : ((Ioo p (2 * p)).filter Nat.Prime).Nonempty :=
    ⟨r0, mem_filter.mpr ⟨mem_Ioo.mpr ⟨hr0_gt, hr0_lt⟩, hr0_prime⟩⟩
  set r := ((Ioo p (2 * p)).filter Nat.Prime).min' hnext_ne
  have hr_mem : r ∈ (Ioo p (2 * p)).filter Nat.Prime := min'_mem _ hnext_ne
  have hr_gt : p < r := (mem_Ioo.mp (mem_filter.mp hr_mem).1).1
  have hr_lt : r < 2 * p := (mem_Ioo.mp (mem_filter.mp hr_mem).1).2
  have hr_prime : r.Prime := (mem_filter.mp hr_mem).2
  have hr_none : ∀ m ∈ Ioo p r, ¬ m.Prime := by
    intro m hm hmp
    have hm_mem : m ∈ (Ioo p (2 * p)).filter Nat.Prime :=
      mem_filter.mpr ⟨mem_Ioo.mpr ⟨(mem_Ioo.mp hm).1, lt_trans (mem_Ioo.mp hm).2 hr_lt⟩, hmp⟩
    have hm_ge : r ≤ m := min'_le _ m hm_mem
    exact not_lt_of_ge hm_ge (mem_Ioo.mp hm).2
  exact ⟨(q, r), hq_lt, hr_gt, hr_lt, hq_prime, hr_prime, hq_none, hr_none⟩

/-- Bertrand forces the previous prime `w.1` to exceed `M` whenever `2 * M < p`. -/
lemma prev_prime_gt_of_two_mul_lt {p M : ℕ} {w : ℕ × ℕ}
    (hw : IsConsecPair p w) (hM : 1 ≤ M) (hp : 2 * M < p) : M < w.1 := by
  obtain ⟨r, hr_prime, hr_gt, hr_le⟩ :=
    Nat.exists_prime_lt_and_le_two_mul M (by omega)
  by_contra hle
  push Not at hle
  have hr_in : r ∈ Ioo w.1 p := mem_Ioo.mpr ⟨lt_of_le_of_lt hle hr_gt, lt_of_le_of_lt hr_le hp⟩
  exact hw.2.2.2.2.2.1 r hr_in hr_prime

/-- Elementary bound: `3 * k^2 ≤ 2^(k / 2)` for `k ≥ 1024`. -/
lemma three_mul_sq_le_two_pow_half : ∀ k : ℕ, 1024 ≤ k → 3 * k ^ 2 ≤ 2 ^ (k / 2) := by
  have hbase : ∀ m : ℕ, 16 ≤ m → 3 * (2 * m + 1) ^ 2 ≤ 2 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      have hstep : 3 * (2 * (m + 1) + 1) ^ 2 ≤ 2 * (3 * (2 * m + 1) ^ 2) := by nlinarith
      calc 3 * (2 * (m + 1) + 1) ^ 2
          ≤ 2 * (3 * (2 * m + 1) ^ 2) := hstep
        _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (m + 1) := by ring
  intro k hk
  have hm : 16 ≤ k / 2 := by omega
  have hkle : k ≤ 2 * (k / 2) + 1 := by omega
  calc 3 * k ^ 2
      ≤ 3 * (2 * (k / 2) + 1) ^ 2 := by nlinarith
    _ ≤ 2 ^ (k / 2) := hbase (k / 2) hm

/-- Small-prime contribution bound: `B * k * (2 * 2^(k/512) + 1) ≤ n`. -/
lemma small_primes_bound {n k B : ℕ} (hk : 1024 ≤ k) (hbig : B ^ 8 ≤ k) (hkn : 2 ^ k ≤ n) :
    B * k * (2 * 2 ^ (k / 512) + 1) ≤ n := by
  have hBk : B ≤ k := by
    by_cases hB0 : B = 0
    · omega
    · have : B ≤ B ^ 8 := Nat.le_self_pow (by decide) B
      omega
  have h1 : 2 * 2 ^ (k / 512) + 1 ≤ 3 * 2 ^ (k / 512) := by
    have : 1 ≤ 2 ^ (k / 512) := Nat.one_le_two_pow
    omega
  have h2 : 2 ^ (k / 512) ≤ 2 ^ (k / 2) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have h3 : 3 * k ^ 2 ≤ 2 ^ (k / 2) := three_mul_sq_le_two_pow_half k hk
  have h4 : 2 ^ (k / 2) * 2 ^ (k / 2) ≤ 2 ^ k := by
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  calc B * k * (2 * 2 ^ (k / 512) + 1)
      ≤ k * k * (3 * 2 ^ (k / 512)) := by
        exact Nat.mul_le_mul (Nat.mul_le_mul_right k hBk) h1
    _ = (3 * k ^ 2) * 2 ^ (k / 512) := by ring
    _ ≤ 2 ^ (k / 2) * 2 ^ (k / 2) := Nat.mul_le_mul h3 h2
    _ ≤ 2 ^ k := h4
    _ ≤ n := hkn

/-- Disjointness of previous-gap intervals `(prev p, p]` for distinct primes. -/
lemma disjoint_prev_intervals {p₁ p₂ : ℕ} {w₁ w₂ : ℕ × ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hw₁ : IsConsecPair p₁ w₁) (hw₂ : IsConsecPair p₂ w₂) (hne : p₁ ≠ p₂) :
    Disjoint (Ioc w₁.1 p₁) (Ioc w₂.1 p₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- `p₁ < p₂` implies `p₁ ≤ w₂.1` since no prime lies in `(w₂.1, p₂)`
    have hp₁_le : p₁ ≤ w₂.1 := by
      by_contra h
      push Not at h
      exact hw₂.2.2.2.2.2.1 p₁ (mem_Ioo.mpr ⟨h, hlt⟩) hp₁
    have := (mem_Ioc.mp hx₁).2
    have := (mem_Ioc.mp hx₂).1
    omega
  · have hp₂_le : p₂ ≤ w₁.1 := by
      by_contra h
      push Not at h
      exact hw₁.2.2.2.2.2.1 p₂ (mem_Ioo.mpr ⟨h, hgt⟩) hp₂
    have := (mem_Ioc.mp hx₂).2
    have := (mem_Ioc.mp hx₁).1
    omega

/-- Main finite-`n` counting bound: `B * k * count ≤ (3 + 12 * 6144^3) * n`. -/
lemma count_bound_of_smallHits
    (hsmall : ∀ n k B a b d : ℕ, 1024 ≤ k → 1 ≤ B → B ^ 8 ≤ k → 2 ^ k ≤ n →
      1 ≤ a → 1 ≤ b → a + b ≤ 4 → 1 ≤ d → d ≤ B * k →
      B ^ 2 * k ^ 2 * (hit n k a b d).card ≤ 6 * 6144 ^ 3 * n)
    {n B j : ℕ} (hj1 : 1 ≤ j) (hj3 : j ≤ 3)
    (hB : 1 ≤ B) (hk : 1024 ≤ Nat.log 2 n) (hbig : B ^ 8 ≤ Nat.log 2 n) :
    let W := fun p : ℕ =>
      if h : ∃ w : ℕ × ℕ, IsConsecPair p w then (p - h.choose.1, h.choose.2 - p) else (1, 1)
    let G := ((range (n + 1)).filter Nat.Prime).filter fun p =>
      j * min (W p).1 (W p).2 = max (W p).1 (W p).2
    B * Nat.log 2 n * G.card ≤ (3 + 12 * 6144 ^ 3) * n := by
  intro W G
  set k := Nat.log 2 n
  have hn0 : n ≠ 0 := by
    intro h0; subst h0; simp [k] at hk
  have hkn : 2 ^ k ≤ n := Nat.pow_log_le_self 2 hn0
  -- Partition `G` into small primes, large previous gaps, and bounded minimum gaps
  set G_small := G.filter fun p => p ≤ 2 * 2 ^ (k / 512)
  set G_large := G.filter fun p => 2 * 2 ^ (k / 512) < p ∧ B * k < (W p).1
  set G_med   := G.filter fun p => 2 * 2 ^ (k / 512) < p ∧ (W p).1 ≤ B * k
  have hG_sub : G ⊆ G_small ∪ (G_large ∪ G_med) := by
    intro p hp
    by_cases h1 : p ≤ 2 * 2 ^ (k / 512)
    · exact mem_union_left _ (mem_filter.mpr ⟨hp, h1⟩)
    · push Not at h1
      by_cases h2 : B * k < (W p).1
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hp, h1, h2⟩))
      · push Not at h2
        exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hp, h1, h2⟩))
  have hG_card : G.card ≤ G_small.card + G_large.card + G_med.card := by
    calc G.card
        ≤ (G_small ∪ (G_large ∪ G_med)).card := card_le_card hG_sub
      _ ≤ G_small.card + (G_large ∪ G_med).card := card_union_le _ _
      _ ≤ G_small.card + (G_large.card + G_med.card) :=
          Nat.add_le_add_left (card_union_le _ _) _
      _ = G_small.card + G_large.card + G_med.card := by omega

  -- 1. Bound `G_small`
  have hsmall_card : G_small.card ≤ 2 * 2 ^ (k / 512) + 1 := by
    calc G_small.card
        ≤ (range (2 * 2 ^ (k / 512) + 1)).card := by
          apply card_le_card
          intro p hp
          exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hp).2)
      _ = 2 * 2 ^ (k / 512) + 1 := card_range _
  have h1_bound : B * k * G_small.card ≤ n :=
    le_trans (Nat.mul_le_mul_left (B * k) hsmall_card) (small_primes_bound hk hbig hkn)

  -- 2. Bound `G_large` via pairwise disjoint intervals `(prev p, p] ⊆ (0, n]`
  let prev : ℕ → ℕ := fun p =>
    if h : ∃ w : ℕ × ℕ, IsConsecPair p w then h.choose.1 else 0
  have hlarge_disj : Set.PairwiseDisjoint (G_large : Set ℕ) (fun p => Ioc (prev p) p) := by
    intro p₁ hp₁ p₂ hp₂ hne
    have hp₁G := (mem_filter.mp hp₁).1
    have hp₂G := (mem_filter.mp hp₂).1
    have hp₁_prime : p₁.Prime := (mem_filter.mp (mem_filter.mp hp₁G).1).2
    have hp₂_prime : p₂.Prime := (mem_filter.mp (mem_filter.mp hp₂G).1).2
    have hp₁_gt2 : 2 < p₁ := by
      have := (mem_filter.mp hp₁).2.1
      have : 1 ≤ 2 ^ (k / 512) := Nat.one_le_two_pow
      omega
    have hp₂_gt2 : 2 < p₂ := by
      have := (mem_filter.mp hp₂).2.1
      have : 1 ≤ 2 ^ (k / 512) := Nat.one_le_two_pow
      omega
    have hex₁ : ∃ w, IsConsecPair p₁ w := exists_consecPair hp₁_gt2
    have hex₂ : ∃ w, IsConsecPair p₂ w := exists_consecPair hp₂_gt2
    change Disjoint (Ioc (prev p₁) p₁) (Ioc (prev p₂) p₂)
    simp only [prev, dif_pos hex₁, dif_pos hex₂]
    exact disjoint_prev_intervals hp₁_prime hp₂_prime hex₁.choose_spec hex₂.choose_spec hne
  have h2_bound : B * k * G_large.card ≤ n := by
    have hsum : G_large.card * (B * k) ≤ ∑ p ∈ G_large, (Ioc (prev p) p).card := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_le_sum
      intro p hp
      have hpG := (mem_filter.mp hp).1
      have hp_prime : p.Prime := (mem_filter.mp (mem_filter.mp hpG).1).2
      have hp_gt2 : 2 < p := by
        have := (mem_filter.mp hp).2.1
        have : 1 ≤ 2 ^ (k / 512) := Nat.one_le_two_pow
        omega
      have hex : ∃ w, IsConsecPair p w := exists_consecPair hp_gt2
      have hgap : B * k < (W p).1 := (mem_filter.mp hp).2.2
      simp only [W, prev, dif_pos hex] at hgap ⊢
      rw [Nat.card_Ioc]
      omega
    have hsub : G_large.biUnion (fun p => Ioc (prev p) p) ⊆ Ioc 0 n := by
      intro x hx
      rcases mem_biUnion.mp hx with ⟨p, hp, hxp⟩
      have hpG := (mem_filter.mp hp).1
      have hp_le : p ≤ n := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp (mem_filter.mp hpG).1).1)
      have hx1 := (mem_Ioc.mp hxp).1
      have hx2 := (mem_Ioc.mp hxp).2
      exact mem_Ioc.mpr ⟨by omega, le_trans hx2 hp_le⟩
    calc B * k * G_large.card
        = G_large.card * (B * k) := Nat.mul_comm _ _
      _ ≤ ∑ p ∈ G_large, (Ioc (prev p) p).card := hsum
      _ = (G_large.biUnion (fun p => Ioc (prev p) p)).card := (card_biUnion hlarge_disj).symm
      _ ≤ (Ioc 0 n).card := card_le_card hsub
      _ = n := by simp

  -- 3. Bound `G_med` via `smallHits` on `(1, j)` and `(j, 1)`
  have hmed_sub : G_med ⊆ (Icc 1 (B * k)).biUnion (fun d => hit n k 1 j d ∪ hit n k j 1 d) := by
    intro p hp
    have hpG := (mem_filter.mp hp).1
    have hp_range : p ∈ range (n + 1) := (mem_filter.mp (mem_filter.mp hpG).1).1
    have hp_prime : p.Prime := (mem_filter.mp (mem_filter.mp hpG).1).2
    have hp_eq : j * min (W p).1 (W p).2 = max (W p).1 (W p).2 := (mem_filter.mp hpG).2
    have hp_big : 2 * 2 ^ (k / 512) < p := (mem_filter.mp hp).2.1
    have hp_gap : (W p).1 ≤ B * k := (mem_filter.mp hp).2.2
    have hp_gt2 : 2 < p := by
      have : 1 ≤ 2 ^ (k / 512) := Nat.one_le_two_pow
      omega
    have hex : ∃ w, IsConsecPair p w := exists_consecPair hp_gt2
    set w := hex.choose
    have hw : IsConsecPair p w := hex.choose_spec
    have hw1_gt : 2 ^ (k / 512) < w.1 :=
      prev_prime_gt_of_two_mul_lt hw Nat.one_le_two_pow hp_big
    simp only [W, dif_pos hex] at hp_eq hp_gap
    set d₁ := p - w.1
    set d₂ := w.2 - p
    have hd₁_pos : 1 ≤ d₁ := by have := hw.1; omega
    have hd₂_pos : 1 ≤ d₂ := by have := hw.2.1; omega
    have hsub_eq : p - d₁ = w.1 := by have := hw.1; omega
    have hadd_eq : p + d₂ = w.2 := by have := hw.2.1; omega
    rw [mem_biUnion]
    by_cases hle : d₁ ≤ d₂
    · refine ⟨d₁, mem_Icc.mpr ⟨hd₁_pos, hp_gap⟩, mem_union_left _ ?_⟩
      rw [min_eq_left hle, max_eq_right hle] at hp_eq
      refine mem_filter.mpr ⟨hp_range, hp_big, hp_prime, ?_, ?_, ?_⟩
      · simpa [one_mul, hsub_eq] using hw.2.2.2.1
      · simpa [hp_eq, hadd_eq] using hw.2.2.2.2.1
      · simpa [one_mul, hsub_eq] using hw1_gt
    · push Not at hle
      have hd₂_le : d₂ ≤ B * k := le_trans (le_of_lt hle) hp_gap
      refine ⟨d₂, mem_Icc.mpr ⟨hd₂_pos, hd₂_le⟩, mem_union_right _ ?_⟩
      rw [min_eq_right (le_of_lt hle), max_eq_left (le_of_lt hle)] at hp_eq
      refine mem_filter.mpr ⟨hp_range, hp_big, hp_prime, ?_, ?_, ?_⟩
      · simpa [hp_eq, hsub_eq] using hw.2.2.2.1
      · simpa [one_mul, hadd_eq] using hw.2.2.2.2.1
      · simpa [hp_eq, hsub_eq] using hw1_gt

  have h3_bound : B * k * G_med.card ≤ 12 * 6144 ^ 3 * n := by
    have hBK_pos : 0 < B * k := Nat.mul_pos (by omega) (by omega)
    have hsq : B ^ 2 * k ^ 2 * G_med.card ≤ (B * k) * (12 * 6144 ^ 3 * n) := by
      calc B ^ 2 * k ^ 2 * G_med.card
          ≤ B ^ 2 * k ^ 2 * ((Icc 1 (B * k)).biUnion (fun d => hit n k 1 j d ∪ hit n k j 1 d)).card :=
            Nat.mul_le_mul_left _ (card_le_card hmed_sub)
        _ ≤ B ^ 2 * k ^ 2 * ∑ d ∈ Icc 1 (B * k), (hit n k 1 j d ∪ hit n k j 1 d).card :=
            Nat.mul_le_mul_left _ card_biUnion_le
        _ = ∑ d ∈ Icc 1 (B * k), B ^ 2 * k ^ 2 * (hit n k 1 j d ∪ hit n k j 1 d).card := by
            rw [Finset.mul_sum]
        _ ≤ ∑ d ∈ Icc 1 (B * k), (12 * 6144 ^ 3 * n) := by
            apply Finset.sum_le_sum
            intro d hd
            have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
            have hdk : d ≤ B * k := (mem_Icc.mp hd).2
            have ha := hsmall n k B 1 j d hk hB hbig hkn (by decide) hj1 (by omega) hd1 hdk
            have hb := hsmall n k B j 1 d hk hB hbig hkn hj1 (by decide) (by omega) hd1 hdk
            calc B ^ 2 * k ^ 2 * (hit n k 1 j d ∪ hit n k j 1 d).card
                ≤ B ^ 2 * k ^ 2 * ((hit n k 1 j d).card + (hit n k j 1 d).card) :=
                  Nat.mul_le_mul_left _ (card_union_le _ _)
              _ = B ^ 2 * k ^ 2 * (hit n k 1 j d).card + B ^ 2 * k ^ 2 * (hit n k j 1 d).card :=
                  Nat.mul_add _ _ _
              _ ≤ 6 * 6144 ^ 3 * n + 6 * 6144 ^ 3 * n := Nat.add_le_add ha hb
              _ = 12 * 6144 ^ 3 * n := by ring
        _ = (B * k) * (12 * 6144 ^ 3 * n) := by
            rw [Finset.sum_const, Nat.card_Icc]
            simp
    have hsq' : (B * k) * (B * k * G_med.card) ≤ (B * k) * (12 * 6144 ^ 3 * n) := by
      simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using hsq
    exact Nat.le_of_mul_le_mul_left hsq' hBK_pos

  -- Combine all three bounds
  calc B * k * G.card
      ≤ B * k * (G_small.card + G_large.card + G_med.card) :=
        Nat.mul_le_mul_left _ hG_card
    _ = B * k * G_small.card + B * k * G_large.card + B * k * G_med.card := by ring
    _ ≤ n + n + 12 * 6144 ^ 3 * n := Nat.add_le_add (Nat.add_le_add h1_bound h2_bound) h3_bound
    _ ≤ (3 + 12 * 6144 ^ 3) * n := by omega

/-- Final Tendsto assembly from `smallHits` and Chebyshev's lower bound on `π(n)`. -/
theorem solution_of_smallHits
    (hsmall : ∀ n k B a b d : ℕ, 1024 ≤ k → 1 ≤ B → B ^ 8 ≤ k → 2 ^ k ≤ n →
      1 ≤ a → 1 ≤ b → a + b ≤ 4 → 1 ≤ d → d ≤ B * k →
      B ^ 2 * k ^ 2 * (hit n k a b d).card ≤ 6 * 6144 ^ 3 * n)
    (hcheb : ∀ᶠ n : ℕ in atTop, (n : ℝ) / (4 * (Nat.log 2 n : ℝ)) ≤ (Nat.primeCounting n : ℝ)) :
    OMA.R_oeis_a385093_R1.H1 := by
  intro j hj1 hj3
  rw [Metric.tendsto_atTop]
  intro ε hε
  set C : ℝ := 4 * (3 + 12 * (6144 : ℝ) ^ 3)
  have hC_pos : 0 < C := by positivity
  set B : ℕ := Nat.ceil (C / ε) + 1
  have hB1 : 1 ≤ B := by omega
  have hB_gt : C / ε < (B : ℝ) := by
    have : C / ε ≤ (Nat.ceil (C / ε) : ℝ) := Nat.le_ceil (C / ε)
    push_cast [B]
    linarith
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hcheb
  refine ⟨max N₀ (2 ^ max 1024 (B ^ 8)), ?_⟩
  intro n hn
  have hn_cheb : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn_pow : 2 ^ max 1024 (B ^ 8) ≤ n := le_trans (le_max_right _ _) hn
  have hk_ge : max 1024 (B ^ 8) ≤ Nat.log 2 n :=
    Nat.le_log_of_pow_le (by decide) hn_pow
  have hk : 1024 ≤ Nat.log 2 n := le_trans (le_max_left _ _) hk_ge
  have hbig : B ^ 8 ≤ Nat.log 2 n := le_trans (le_max_right _ _) hk_ge
  set k := Nat.log 2 n
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) hn_pow
    exact Nat.cast_pos.mpr this
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpi_ge : (n : ℝ) / (4 * (k : ℝ)) ≤ (Nat.primeCounting n : ℝ) := hN₀ n hn_cheb
  have hpi_pos : (0 : ℝ) < (Nat.primeCounting n : ℝ) :=
    lt_of_lt_of_le (by positivity) hpi_ge

  -- Relate the indicator sum to `G.card`
  let W := fun p : ℕ =>
    if h : ∃ w : ℕ × ℕ, IsConsecPair p w then (p - h.choose.1, h.choose.2 - p) else (1, 1)
  let G := ((range (n + 1)).filter Nat.Prime).filter fun p =>
    j * min (W p).1 (W p).2 = max (W p).1 (W p).2
  have hsum_eq :
      (∑ p ∈ (range (n + 1)).filter Nat.Prime,
        if j * min (W p).1 (W p).2 = max (W p).1 (W p).2 then (1 : ℝ) else 0) = (G.card : ℝ) := by
    rw [Finset.sum_boole]
  have hcount_nat : B * k * G.card ≤ (3 + 12 * 6144 ^ 3) * n :=
    count_bound_of_smallHits hsmall hj1 hj3 hB1 hk hbig
  have hcount_real : (B : ℝ) * (k : ℝ) * (G.card : ℝ) ≤ (3 + 12 * (6144 : ℝ) ^ 3) * (n : ℝ) := by
    exact_mod_cast hcount_nat
  have hratio_le : (G.card : ℝ) / (Nat.primeCounting n : ℝ) ≤ C / (B : ℝ) := by
    have h1 : (G.card : ℝ) ≤ (3 + 12 * (6144 : ℝ) ^ 3) * (n : ℝ) / ((B : ℝ) * (k : ℝ)) := by
      rw [le_div_iff₀ (mul_pos hB_pos hk_pos)]
      linarith
    calc (G.card : ℝ) / (Nat.primeCounting n : ℝ)
        ≤ ((3 + 12 * (6144 : ℝ) ^ 3) * (n : ℝ) / ((B : ℝ) * (k : ℝ))) / ((n : ℝ) / (4 * (k : ℝ))) := by
          exact div_le_div₀ (by positivity) h1 (by positivity) hpi_ge
      _ = C / (B : ℝ) := by
          dsimp [C]
          field_simp [ne_of_gt hn_pos, ne_of_gt hk_pos, ne_of_gt hB_pos]
  have hratio_lt : (G.card : ℝ) / (Nat.primeCounting n : ℝ) < ε := by
    calc (G.card : ℝ) / (Nat.primeCounting n : ℝ)
        ≤ C / (B : ℝ) := hratio_le
      _ < ε := (div_lt_iff₀ hB_pos).mpr (by
          have := (div_lt_iff₀ hε).mp hB_gt
          linarith)
  rw [Real.dist_eq, sub_zero]
  change |(∑ p ∈ (range (n + 1)).filter Nat.Prime,
      if j * min (W p).1 (W p).2 = max (W p).1 (W p).2 then (1 : ℝ) else 0) /
    (Nat.primeCounting n : ℝ)| < ε
  rw [hsum_eq, abs_of_nonneg (by positivity)]
  exact hratio_lt

end OMA_A385093_Assembly

theorem OMA.solution : OMA.R_oeis_a385093_R1.H1 := by
  exact OMA_A385093_Assembly.solution_of_smallHits GapSieve.smallHits GapSieve.primes_many
