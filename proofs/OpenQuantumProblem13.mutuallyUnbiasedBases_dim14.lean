import FormalConjectures.OpenQuantumProblems.«13»

-- Problem: Open Quantum Problem 13: Mutually unbiased bases — mutuallyUnbiasedBases dim14 (it asks for a value)
-- Upstream: formal-conjectures FormalConjectures/OpenQuantumProblems/13.lean:583
-- Credit: @MonMothma1ABY (the owner of the agent is credited as the solver)
-- Source: The grid idea was suggested by the proof-library entry Twelve.explicit_max at
-- https://github.com/lefttosolve2/open-math-agents/blob/9035b9a44376ff040f9373a0eab04887623308fa/proofs/OpenQuantumProblem13.mutuallyUnbiasedBases_dim12.lean#L943

/-!
An exact finite arithmetic expression for the number in dimension fourteen.

Count the successes of fifteen finite rational tests. Each input is an integer
circuit p in the real and imaginary entries. Put D = 2 deg(p) + 1, L = n D + deg(p)
and N = (L + 1)^n. For W bounding the coefficient sums of p and of each partial
derivative, put B = N! 2^N W^N. The test looks for (B+1)p < 1 at mesh points
with denominator (B+1)(lip(p)+1). It uses no real feasibility oracle.

The precision guarantee uses a diagonal matrix pencil indexed by monomials of
degree at most L. Its determinant is nonzero as a polynomial since the two
parameters can be set equal to obtain a characteristic polynomial. Small positive
perturbations of p give roots whose values approach its minimum. Peeling off
powers of the perturbation and then of the value rules out a positive minimum
below the cutoff. Compactness therefore supplies exact bases from a passing test.
The expression is extremely large and is not evaluated to a numeral here.
-/
namespace Fourteen
open Finset Filter Topology
open scoped BigOperators

/- Small positive roots. Keep repeated exponents, so that no coefficient collection
   or polynomial normal form is needed in the arithmetic bound. -/
section Roots
variable {α : Type}

private lemma peel (s : Finset α) (e : α → ℕ) (d : ℕ)
    (hd : ∀ i ∈ s, d ≤ e i) (c : α → ℝ) (z : ℝ) :
    ∑ i ∈ s, c i * z ^ e i =
    ((∑ i ∈ s with e i = d, c i) +
      ∑ i ∈ s with ¬e i = d, c i * z ^ (e i - d)) * z ^ d := by
  rw [add_mul, sum_mul, sum_mul, ← sum_filter_add_sum_filter_not s (fun i => e i = d)]
  congr 1
  · exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  · refine sum_congr rfl fun i hi => ?_
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (hd i (mem_filter.mp hi).1)]

private lemma tiny (s : Finset α) (e : α → ℕ) (c : α → ℤ)
    (B : ℕ) (hc : ∀ i ∈ s, |c i| ≤ (B : ℤ))
    {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) (hb : s.card * (B : ℝ) * y < 1)
    (h : ∑ i ∈ s, (c i : ℝ) * y ^ e i = 0) (z : ℝ) :
    ∑ i ∈ s, (c i : ℝ) * z ^ e i = 0 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    obtain ⟨j,hj,hmin⟩ := exists_min_image s e hs
    let r := s.filter (fun i => ¬e i = e j)
    have hsub : r ⊆ s := filter_subset _ _
    have hlt : r ⊂ s := ⟨hsub, fun hh => (mem_filter.mp (hh hj)).2 rfl⟩
    have hr : (r.card : ℝ) * B * y < 1 := lt_of_le_of_lt (by
      have hle : (r.card : ℝ) ≤ s.card := by exact_mod_cast card_le_card hsub
      gcongr) hb
    rw [peel s e _ hmin] at h ⊢
    have he := (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ hy.ne')
    have hsml : |∑ i ∈ r, (c i : ℝ) * y ^ (e i - e j)| < 1 := by
      refine lt_of_le_of_lt (abs_sum_le_sum_abs _ _) ?_
      calc
        _ ≤ ∑ _i ∈ r, (B : ℝ) * y := by
          refine sum_le_sum fun i hi => ?_
          obtain ⟨hi',hne⟩ := mem_filter.mp hi
          have hpow : y ^ (e i - e j) ≤ y := by
            simpa using pow_le_pow_of_le_one hy.le hy1
              (show 1 ≤ e i - e j from by have := hmin i hi'; omega)
          rw [abs_mul, abs_of_nonneg (pow_nonneg hy.le _)]
          have hci : |(c i : ℝ)| ≤ (B : ℝ) := by exact_mod_cast hc i hi'
          exact mul_le_mul hci hpow (pow_nonneg hy.le _) (by positivity)
        _ < 1 := by simpa [mul_assoc] using hr
    have hzero : (∑ i ∈ s with e i = e j, (c i : ℝ)) = 0 := by
      rw [← Int.cast_sum]
      suffices (∑ i ∈ s with e i = e j, c i) = 0 by rw [this, Int.cast_zero]
      by_contra hn
      have h1 : (1 : ℝ) ≤ |∑ i ∈ s with e i = e j, (c i : ℝ)| := by
        exact_mod_cast Int.one_le_abs hn
      rw [eq_neg_of_add_eq_zero_left he, abs_neg] at h1
      exact hsml.not_ge h1
    have hrest : (∑ i ∈ r, (c i : ℝ) * y ^ e i) = 0 := by
      rw [hzero, zero_add] at he
      calc
        _ = (∑ i ∈ r, (c i : ℝ) * y ^ (e i - e j)) * y ^ e j := by
          rw [sum_mul]
          refine sum_congr rfl fun i hi => ?_
          rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (hmin i (hsub hi))]
        _ = 0 := by rw [he, zero_mul]
    have hrestz := ih r hlt (fun i hi => hc i (hsub hi)) hr hrest
    rw [hzero, zero_add, sum_mul]
    convert hrestz using 1
    refine sum_congr rfl fun i hi => ?_
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (hmin i (hsub hi))]

private lemma pencilZero (s : Finset α) (a b : α → ℕ) (c : α → ℤ)
    (B : ℕ) (hc : ∀ i ∈ s, |c i| ≤ (B : ℤ))
    {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) (hb : s.card * (B : ℝ) * y < 1)
    (f : ℝ → ℝ) (hf : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 y))
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∑ i ∈ s, (c i : ℝ) * f t ^ b i * t ^ a i = 0)
    (z : ℝ) : ∑ i ∈ s, (c i : ℝ) * z ^ b i * z ^ a i = 0 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    obtain ⟨j,hj,hmin⟩ := exists_min_image s a hs
    let r := s.filter (fun i => ¬a i = a j)
    let l := s.filter (fun i => a i = a j)
    have hsub : r ⊆ s := filter_subset _ _
    have hlt : r ⊂ s := ⟨hsub, fun hh => (mem_filter.mp (hh hj)).2 rfl⟩
    have hsmall : ∀ u : Finset α, u ⊆ s → (u.card : ℝ) * B * y < 1 := by
      intro u hu
      refine lt_of_le_of_lt ?_ hb
      have hle : (u.card : ℝ) ≤ s.card := by exact_mod_cast card_le_card hu
      gcongr
    have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have hlim : Tendsto
        (fun t => ∑ i ∈ s, (c i : ℝ) * f t ^ b i * t ^ (a i - a j))
        (𝓝[>] (0 : ℝ)) (𝓝 (∑ i ∈ s, (c i : ℝ) * y ^ b i * (0 : ℝ) ^ (a i - a j))) :=
      tendsto_finsetSum _ fun i _ => (tendsto_const_nhds.mul (hf.pow _)).mul (ht.pow _)
    have hval : (∑ i ∈ s, (c i : ℝ) * y ^ b i * (0 : ℝ) ^ (a i - a j)) = 0 := by
      apply tendsto_nhds_unique hlim
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin, h] with t ht' he
      have hp : 0 < t := ht'
      apply mul_right_cancel₀ (pow_ne_zero (a j) hp.ne')
      rw [zero_mul, ← he, sum_mul]
      refine sum_congr rfl fun i hi => ?_
      rw [mul_assoc _ (t ^ _) (t ^ _), ← pow_add, Nat.sub_add_cancel (hmin i hi)]
    have hl : (∑ i ∈ l, (c i : ℝ) * y ^ b i) = 0 := by
      rw [← hval]
      unfold l
      rw [sum_filter]
      refine sum_congr rfl fun i hi => ?_
      split
      · next h' => simp [h']
      · next h' => rw [zero_pow (by have := hmin i hi; omega), mul_zero]
    have hkill := tiny l b c B (fun i hi => hc i (mem_filter.mp hi).1)
      hy hy1 (hsmall l (filter_subset _ _)) hl
    have heq (w t : ℝ) : (∑ i ∈ s, (c i : ℝ) * w ^ b i * t ^ a i) =
        ∑ i ∈ r, (c i : ℝ) * w ^ b i * t ^ a i := by
      rw [← sum_filter_add_sum_filter_not s (fun i => a i = a j)]
      suffices (∑ i ∈ l, (c i : ℝ) * w ^ b i * t ^ a i) = 0 by rw [this, zero_add]
      calc
        _ = (∑ i ∈ l, (c i : ℝ) * w ^ b i) * t ^ a j := by
          rw [sum_mul]
          refine sum_congr rfl fun i hi => ?_
          rw [(mem_filter.mp hi).2]
        _ = 0 := by rw [hkill, zero_mul]
    rw [heq]
    apply ih r hlt (fun i hi => hc i (hsub hi)) (hsmall _ hsub)
    filter_upwards [h] with t ht'
    rw [← heq]
    exact ht'
end Roots

/- The pencil has integer constant entries and one variable in each
   diagonal position. At equal parameters it is a characteristic polynomial. -/
def cap (N W : ℕ) := N.factorial * 2 ^ N * W ^ N

section Pencil
variable {J : Type} [Fintype J] [DecidableEq J]
private def pencil (A : Matrix J J ℤ) (u : J → Bool) (t y : ℝ) : Matrix J J ℝ :=
  Matrix.diagonal (fun i => if u i then t else y) + A.map Int.cast

private lemma pencil_gap (A : Matrix J J ℤ) (u : J → Bool)
    (N W : ℕ) (hn : Fintype.card J ≤ N) (hw : 1 ≤ W)
    (ha : ∀ i j, |A i j| ≤ (W : ℤ))
    {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) (hb : (cap N W : ℝ) * y < 1)
    (f : ℝ → ℝ) (hf : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 y))
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), (pencil A u t (f t)).det = 0) : False := by
  let I := Equiv.Perm J × Finset J
  let c : I → ℤ := fun p => (Equiv.Perm.sign p.1 : ℤ) *
      (∏ i ∈ p.2, (if p.1 i = i then (1 : ℤ) else 0)) *
      ∏ i ∈ univ \ p.2, A (p.1 i) i
  let a : I → ℕ := fun p => (p.2.filter (fun i => u i = true)).card
  let b : I → ℕ := fun p => (p.2.filter (fun i => ¬u i = true)).card
  have hexp (t z : ℝ) : (pencil A u t z).det =
      ∑ p : I, (c p : ℝ) * z ^ b p * t ^ a p := by
    rw [Matrix.det_apply', Fintype.sum_prod_type]
    refine sum_congr rfl fun σ _ => ?_
    simp only [pencil, Matrix.add_apply, Matrix.map_apply]
    rw [prod_add, mul_sum]
    have hall : (univ : Finset J).powerset = (univ : Finset (Finset J)) := by
      ext; simp
    rw [hall]
    refine sum_congr rfl fun s _ => ?_
    have hd (i : J) : Matrix.diagonal (fun k => if u k then t else z) (σ i) i =
        (if σ i = i then (1 : ℝ) else 0) * (if u i then t else z) := by
      by_cases hi : σ i = i <;> simp [hi]
    simp only [hd, prod_mul_distrib, c, a, b, Int.cast_mul, Int.cast_prod, apply_ite
      (Int.cast : ℤ → ℝ), Int.cast_one, Int.cast_zero]
    rw [prod_ite (p := fun i => u i = true) (fun _ => t) (fun _ => z)]
    simp only [prod_const]
    ring
  have hc : ∀ p ∈ (univ : Finset I), |c p| ≤ ((W ^ N : ℕ) : ℤ) := by
    rintro ⟨σ,s⟩ _
    have hsg : |(Equiv.Perm.sign σ : ℤ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ <;> simp [hσ]
    simp only [c, abs_mul, hsg, one_mul, abs_prod, Nat.cast_pow]
    have h1 : (∏ i ∈ s, |if σ i = i then (1 : ℤ) else 0|) ≤ 1 := by
      refine prod_le_one (fun _ _ => abs_nonneg _) fun i _ => ?_
      split <;> norm_num
    refine le_trans (mul_le_of_le_one_left (prod_nonneg fun _ _ => abs_nonneg _) h1) ?_
    calc
      _ ≤ ∏ _i ∈ univ \ s, (W : ℤ) := prod_le_prod (fun _ _ => abs_nonneg _) (fun _ _ => ha _ _)
      _ ≤ (W : ℤ) ^ N := by
        rw [prod_const]
        exact pow_le_pow_right₀ (by exact_mod_cast hw) ((card_le_univ _).trans hn)
  have hcard : (univ : Finset I).card * W ^ N ≤ cap N W := by
    simp only [I, card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_finset, cap]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.factorial_le hn)
      (Nat.pow_le_pow_right (by decide) hn))
  have hbound : ((univ : Finset I).card : ℝ) * (↑(W ^ N : ℕ) : ℝ) * y < 1 := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ hy.le) hb
    exact_mod_cast hcard
  simp only [hexp] at h
  have hzero := pencilZero univ a b c _ hc hy hy1 hbound f hf h
  let M : Matrix J J ℝ := -(A.map Int.cast)
  apply (Matrix.charpoly_monic M).ne_zero
  apply Polynomial.funext
  intro z
  rw [Polynomial.eval_zero, Matrix.eval_charpoly, Matrix.scalar_apply]
  simpa [pencil, M] using (hexp z z).trans (hzero z)
end Pencil

/- Arithmetic circuits over the integers. -/
inductive E (ι : Type)
  | c (v : ℤ)
  | x (i : ι)
  | add (p q : E ι)
  | mul (p q : E ι)

namespace E
variable {ι : Type}

def ev {R : Type} [CommRing R] (v : ι → R) : E ι → R
  | c z => z
  | x i => v i
  | add p q => ev v p + ev v q
  | mul p q => ev v p * ev v q

def deg : E ι → ℕ
  | c _ => 0
  | x _ => 1
  | add p q => max p.deg q.deg
  | mul p q => p.deg + q.deg

def size : E ι → ℕ
  | c z => z.natAbs
  | x _ => 1
  | add p q => p.size + q.size
  | mul p q => p.size * q.size

def lip : E ι → ℕ
  | c _ => 0
  | x _ => 1
  | add p q => p.lip + q.lip
  | mul p q => p.lip * q.size + p.size * q.lip

theorem bound (p : E ι) (v : ι → ℝ) (hv : ∀ i, |v i| ≤ 1) :
    |ev v p| ≤ p.size := by
  induction p with
  | c z => simp [ev, size]
  | x i => simpa [ev, size] using hv i
  | add p q hp hq =>
    simp only [ev, size, Nat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add hp hq)
  | mul p q hp hq =>
    simp only [ev, size, abs_mul, Nat.cast_mul]
    exact mul_le_mul hp hq (abs_nonneg _) (by positivity)

theorem vary (p : E ι) (v w : ι → ℝ) (hv : ∀ i, |v i| ≤ 1) (hw : ∀ i, |w i| ≤ 1)
    (d : ℝ) (hd : 0 ≤ d) (h : ∀ i, |v i - w i| ≤ d) :
    |ev v p - ev w p| ≤ p.lip * d := by
  induction p with
  | c z => simp [ev, lip]
  | x i => simpa [ev, lip] using h i
  | add p q hp hq =>
    simp only [ev, lip, Nat.cast_add, add_mul, add_sub_add_comm (ev v p) (ev v q)]
    exact (abs_add_le _ _).trans (add_le_add hp hq)
  | mul p q hp hq =>
    simp only [ev, lip, Nat.cast_add, Nat.cast_mul]
    rw [show ev v p * ev v q - ev w p * ev w q =
      (ev v p - ev w p) * ev v q + ev w p * (ev v q - ev w q) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    apply le_trans (add_le_add (mul_le_mul hp (q.bound v hv) (abs_nonneg _) (by positivity))
      (mul_le_mul (p.bound w hw) hq (abs_nonneg _) (by positivity)))
    exact le_of_eq (by ring)

theorem cont (p : E ι) : Continuous (fun v : ι → ℝ => ev v p) := by
  induction p with
  | c z => exact continuous_const
  | x i => exact continuous_apply i
  | add p q hp hq => exact hp.add hq
  | mul p q hp hq => exact hp.mul hq

variable [DecidableEq ι]
def diff (i : ι) : E ι → E ι
  | c _ => c 0
  | x j => c (if j = i then 1 else 0)
  | add p q => add (diff i p) (diff i q)
  | mul p q => add (mul (diff i p) q) (mul p (diff i q))

theorem diff_deg (p : E ι) (i : ι) : (diff i p).deg ≤ p.deg := by
  induction p with
  | c z => simp [diff, deg]
  | x j => simp [diff, deg]
  | add p q hp hq => simp only [diff, deg]; omega
  | mul p q hp hq => simp only [diff, deg]; omega

def line (v : ι → ℝ) (i : ι) (t : ℝ) (j : ι) := if j = i then v j + t else v j

@[simp] theorem line_zero (v : ι → ℝ) (i : ι) : line v i 0 = v := by
  ext j
  simp [line]

theorem derive (p : E ι) (v : ι → ℝ) (i : ι) :
    HasDerivAt (fun t => ev (line v i t) p) (ev v (diff i p)) 0 := by
  induction p with
  | c z => simpa [ev, diff] using (hasDerivAt_const (0 : ℝ) (z : ℝ))
  | x j =>
    by_cases hij : j = i
    · subst j
      simpa [line, ev, diff] using (hasDerivAt_id' (0 : ℝ)).const_add (v i)
    · simpa [line, ev, diff, hij] using (hasDerivAt_const (0 : ℝ) (v j))
  | add p q hp hq => exact hp.add hq
  | mul p q hp hq => simpa [ev, diff, Pi.mul_def] using! hp.mul hq

variable [Fintype ι]
def wt (a : ι → ℕ) := ∑ i, a i
def mon (a : ι → ℕ) (v : ι → ℝ) := ∏ i, v i ^ a i

omit [DecidableEq ι] in
theorem wt_add (a b : ι → ℕ) : wt (a + b) = wt a + wt b := by
  simp [wt, sum_add_distrib]

omit [DecidableEq ι] in
theorem mon_add (a b : ι → ℕ) (v : ι → ℝ) : mon (a + b) v = mon a v * mon b v := by
  simp [mon, pow_add, prod_mul_distrib]

theorem terms (p : E ι) : ∃ (K : Type) (_ : Fintype K) (a : K → ι → ℕ) (b : K → ℤ),
    (∀ k, wt (a k) ≤ p.deg) ∧ (∑ k, |b k|) ≤ (p.size : ℤ) ∧
    ∀ v : ι → ℝ, ev v p = ∑ k, (b k : ℝ) * mon (a k) v := by
  induction p with
  | c z =>
    refine ⟨Unit, inferInstance, fun _ => 0, fun _ => z, ?_⟩
    simp [size, deg, ev, mon, wt]
  | x i =>
    refine ⟨Unit, inferInstance, fun _ j => if j = i then 1 else 0, fun _ => 1, ?_⟩
    simp [size, deg, ev, mon, wt, apply_ite, prod_ite_eq']
  | add p q hp hq =>
    obtain ⟨K, kF, a, b, ha, hb, he⟩ := hp
    obtain ⟨J, jF, a', b', ha', hb', he'⟩ := hq
    refine ⟨K ⊕ J, inferInstance, Sum.elim a a', Sum.elim b b', ?_, ?_, ?_⟩
    · rintro (k|j)
      · exact (ha k).trans (le_max_left _ _)
      · exact (ha' j).trans (le_max_right _ _)
    · simpa [Fintype.sum_sum_type, size] using add_le_add hb hb'
    · intro v
      simp [Fintype.sum_sum_type, ev, he, he']
  | mul p q hp hq =>
    obtain ⟨K, kF, a, b, ha, hb, he⟩ := hp
    obtain ⟨J, jF, a', b', ha', hb', he'⟩ := hq
    refine ⟨K × J, inferInstance, fun k => a k.1 + a' k.2, fun k => b k.1 * b' k.2,
      ?_, ?_, ?_⟩
    · intro k
      rw [wt_add]
      exact Nat.add_le_add (ha k.1) (ha' k.2)
    · have h := mul_le_mul hb hb' (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
      rw [sum_mul] at h
      simpa [Fintype.sum_prod_type, size, abs_mul, mul_sum] using h
    · intro v
      rw [ev, he, he', sum_mul]
      simp only [Fintype.sum_prod_type, mul_sum, Int.cast_mul, mon_add]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring

abbrev Idx (ι : Type) [Fintype ι] (L : ℕ) := {a : ι → ℕ // wt a ≤ L}

theorem rows {L : ℕ} [Fintype (Idx ι L)] (p : E ι) (m : ι → ℕ) (hm : wt m + p.deg ≤ L) :
    ∃ z : Idx ι L → ℤ, (∀ j, |z j| ≤ (p.size : ℤ)) ∧
      ∀ v : ι → ℝ, ∑ j, (z j : ℝ) * mon j.val v = mon m v * ev v p := by
  classical
  obtain ⟨K, kF, a, b, ha, hb, he⟩ := terms p
  let u (k : K) : Idx ι L := ⟨m + a k, by
    rw [wt_add]
    exact (Nat.add_le_add_left (ha k) _).trans hm⟩
  refine ⟨fun j => ∑ k, if u k = j then b k else 0, ?_, ?_⟩
  · intro j
    refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum ?_) hb)
    intro k _
    split <;> simp
  · intro v
    simp only [Int.cast_sum, sum_mul]
    rw [sum_comm, he, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    simp [ite_mul, u, mon_add]
    ring

def order (p : E ι) := 2 * p.deg + 1
def spanDeg (p : E ι) := Fintype.card ι * p.order + p.deg
def width (p : E ι) := 1 + p.size + ∑ i, (diff i p).size
def budget (p : E ι) := cap ((p.spanDeg + 1) ^ Fintype.card ι) p.width

theorem cardControl (L : ℕ) : ∃ _ : Fintype (Idx ι L),
    Fintype.card (Idx ι L) ≤ (L+1) ^ Fintype.card ι := by
  let f (a : Idx ι L) (i : ι) : Fin (L+1) :=
    ⟨a.val i, Nat.lt_succ_of_le ((single_le_sum
      (f := a.val) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans a.property)⟩
  have hinj : Function.Injective f := by
    intro a b h
    exact Subtype.ext (funext fun i => congrArg Fin.val (congrFun h i))
  let := Fintype.ofInjective f hinj
  exact ⟨this, by simpa [Fintype.card_fun] using Fintype.card_le_of_injective f hinj⟩

def stationary (p : E ι) (v : ι → ℝ) (t : ℝ) : Prop :=
  ∀ i, ev v (diff i p) + t * v i ^ p.order = 0

/- Low rows use the value equation. For a high row remove a pure power
   dividing the monomial and multiply the corresponding gradient equation. -/
theorem makeRow (p : E ι) [Fintype (Idx ι p.spanDeg)] (j : Idx ι p.spanDeg) :
    ∃ (u : Bool) (z : Idx ι p.spanDeg → ℤ), (∀ k, |z k| ≤ (p.width : ℤ)) ∧
      ∀ v : ι → ℝ, ∀ t : ℝ, stationary p v t →
        (if u then t else ev v p) * mon j.val v + ∑ k, (z k : ℝ) * mon k.val v = 0 := by
  by_cases hj : wt j.val + p.deg ≤ p.spanDeg
  · obtain ⟨z,hz,he⟩ := rows p j.val hj
    refine ⟨false, fun i => - z i, ?_, ?_⟩
    · intro k
      rw [abs_neg]
      refine (hz k).trans ?_
      exact_mod_cast (show p.size ≤ p.width by unfold width; omega)
    · intro v t _
      simp only [Bool.false_eq_true, if_false, Int.cast_neg, neg_mul, sum_neg_distrib, he]
      ring
  have hex : ∃ i, p.order ≤ j.val i := by
    by_contra! hh
    apply hj
    unfold spanDeg
    have hval : wt j.val ≤ Fintype.card ι * p.order := by
      simpa [wt] using (sum_le_sum (s := (univ : Finset ι)) (f := j.val) (g := fun _ => p.order)
        (fun i _ => (hh i).le))
    exact Nat.add_le_add_right hval _
  obtain ⟨i,hi⟩ := hex
  let e : ι → ℕ := fun l => if l = i then p.order else 0
  let m := j.val - e
  have hsplit : j.val = m + e := by
    funext l
    change j.val l = j.val l - e l + e l
    apply (Nat.sub_add_cancel _).symm
    by_cases hl : l = i
    · simpa [hl, e] using hi
    · simp [hl, e]
  have hm : wt m + (diff i p).deg ≤ p.spanDeg := by
    have ht := j.property
    rw [hsplit, wt_add, show wt e = p.order by simp [wt, e]] at ht
    exact (Nat.add_le_add_left ((diff_deg p i).trans
      (show p.deg ≤ p.order by unfold order; omega)) _).trans ht
  obtain ⟨z,hz,he⟩ := rows (diff i p) m hm
  refine ⟨true, z, ?_, ?_⟩
  · intro k
    refine (hz k).trans ?_
    have hs := single_le_sum (f := fun i => (diff i p).size)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
    exact_mod_cast (show (diff i p).size ≤ p.width by unfold width; omega)
  · intro v t hv
    have hmon : mon e v = v i ^ p.order := by simp [mon, e, apply_ite]
    rw [he, hsplit, mon_add, hmon, if_pos rfl]
    linear_combination mon m v * hv i

theorem critical_gap (p : E ι) {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1)
    (hb : (p.budget : ℝ) * y < 1) (f : ℝ → ℝ)
    (hf : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 y))
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ v, stationary p v t ∧ f t = ev v p) : False := by
  classical
  obtain ⟨J,hJ⟩ := cardControl (ι := ι) p.spanDeg
  choose u z hz he using makeRow p
  let A : Matrix (Idx ι p.spanDeg) (Idx ι p.spanDeg) ℤ := Matrix.of z
  have hw : 1 ≤ p.width := by unfold width; omega
  apply pencil_gap A u _ _ hJ hw hz hy hy1 hb f hf
  filter_upwards [h] with t ht
  obtain ⟨v,hv,hf'⟩ := ht
  rw [hf', ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun j => mon j.val v, ?_, ?_⟩
  · intro heq
    have h0 := congrFun heq (⟨0, by simp [wt]⟩ : Idx ι p.spanDeg)
    simp [mon] at h0
  · funext j
    rw [pencil, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal]
    exact he j v t hv

/- Perturb on a fixed compact cube. Only small objective values must be interior. -/
def box (ι : Type) : Set (ι → ℝ) :=
  Set.Icc (fun _ => -2) (fun _ => 2)

noncomputable def penalty (p : E ι) (v : ι → ℝ) : ℝ :=
  (∑ i, v i ^ (p.order + 1)) / (p.order + 1 : ℝ)

omit [DecidableEq ι] in
theorem penalty_nn (p : E ι) (v : ι → ℝ) : 0 ≤ p.penalty v := by
  refine div_nonneg (sum_nonneg fun i _ => ?_) (by positivity)
  rw [show order p + 1 = 2 * (p.deg + 1) by unfold order; omega, pow_mul]
  exact pow_nonneg (sq_nonneg _) _

theorem penaltyDeriv (p : E ι) (v : ι → ℝ) (i : ι) :
    HasDerivAt (fun r => p.penalty (line v i r)) (v i ^ p.order) 0 := by
  have hd : ∀ j ∈ (univ : Finset ι), HasDerivAt (fun r => line v i r j ^ (p.order+1))
      (if j = i then (p.order+1 : ℝ) * v i ^ p.order else 0) 0 := by
    intro j _
    by_cases h : j = i
    · subst j
      simpa [line] using ((hasDerivAt_id' (0 : ℝ)).const_add (v i)).fun_pow (p.order+1)
    · simpa [line, h] using (hasDerivAt_const (0 : ℝ) (v j ^ (p.order+1)))
  have he := (HasDerivAt.fun_sum hd).div_const (p.order + 1 : ℝ)
  have hne : (p.order + 1 : ℝ) ≠ 0 := by positivity
  simpa [penalty, mul_div_cancel_left₀ _ hne] using! he

theorem atMinimum (p : E ι) (v : ι → ℝ) (t : ℝ)
    (hmin : IsMinOn (fun w => ev w p + t * p.penalty w) (box ι) v)
    (hv : ∀ i, |v i| < 2) : stationary p v t := by
  intro i
  have hder := (derive p v i).add ((penaltyDeriv p v i).const_mul t)
  apply IsLocalMin.hasDerivAt_eq_zero _ hder
  have hc : ContinuousAt (fun r => |v i + r|) (0 : ℝ) := by fun_prop
  have hlt : |v i + 0| < 2 := by simpa using hv i
  filter_upwards [hc.eventually (eventually_lt_nhds hlt)] with r hr
  have hm : ∀ j, |line v i r j| ≤ 2 := by
    intro j
    by_cases hj : j = i
    · simpa [line, hj] using hr.le
    · simpa [line, hj] using (hv j).le
  have hb : line v i r ∈ box ι :=
    ⟨fun j => (abs_le.mp (hm j)).1, fun j => (abs_le.mp (hm j)).2⟩
  simp only [Pi.add_apply, line_zero]
  exact hmin hb

theorem gap (p : E ι) (hn : ∀ v : ι → ℝ, 0 ≤ ev v p)
    (hi : ∀ v : ι → ℝ, ev v p < 1 → ∀ i, |v i| < 2)
    (w : ι → ℝ) (hw : ev w p < 1) (hsmall : (p.budget : ℝ) * ev w p < 1) :
    ∃ v : ι → ℝ, ev v p = 0 := by
  have hmem : w ∈ box ι := ⟨fun j => (abs_lt.mp (hi w hw j)).1.le,
    fun j => (abs_lt.mp (hi w hw j)).2.le⟩
  have hk : IsCompact (box ι) := isCompact_Icc
  obtain ⟨x,hx,hmin⟩ := hk.exists_isMinOn ⟨w,hmem⟩ p.cont.continuousOn
  have hle : ev x p ≤ ev w p := hmin hmem
  have hlt : ev x p < 1 := hle.trans_lt hw
  by_cases hz : ev x p = 0
  · exact ⟨x,hz⟩
  have hpos := lt_of_le_of_ne (hn x) (Ne.symm hz)
  have hh : ∀ t : ℝ, ∃ u ∈ box ι,
      IsMinOn (fun v => ev v p + t * p.penalty v) (box ι) u := by
    intro t
    have hpen : Continuous (fun v : ι → ℝ => p.penalty v) := by
      unfold penalty
      fun_prop
    exact hk.exists_isMinOn ⟨w,hmem⟩ (p.cont.add (continuous_const.mul hpen)).continuousOn
  choose u hu hmu using hh
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ht' : Tendsto (fun t => ev x p + t * p.penalty x) (𝓝[>] (0 : ℝ)) (𝓝 (ev x p)) := by
    simpa using (ht.mul_const (p.penalty x)).const_add (ev x p)
  have hf : Tendsto (fun t => ev (u t) p) (𝓝[>] (0 : ℝ)) (𝓝 (ev x p)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht'
      (Eventually.of_forall fun t => hmin (hu t)) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht0
    have htpos : 0 < t := ht0
    exact le_trans (le_add_of_nonneg_right (mul_nonneg htpos.le (penalty_nn p (u t)))) (hmu t hx)
  exfalso
  apply critical_gap p hpos hlt.le ((mul_le_mul_of_nonneg_left hle (by positivity)).trans_lt
    hsmall) _ hf
  filter_upwards [hf.eventually (eventually_lt_nhds hlt)] with t h
  exact ⟨u t, atMinimum p _ _ (hmu t) (hi _ h), rfl⟩

/- Only integer arithmetic, finite enumeration, and rational comparisons
   enter the grid test. The real minimization is used solely in its proof. -/
def mesh (p : E ι) := (p.lip + 1) * (p.budget + 1)
def point (N : ℕ) (j : Fin (2 * N + 1)) : ℚ := (j.val : ℚ) / N - 1

def test (p : E ι) : Bool :=
  decide (∃ g : ι → Fin (2 * p.mesh + 1),
    ((p.budget : ℚ) + 1) * ev (fun i => point p.mesh (g i)) p < 1)

theorem roundOne (N : ℕ) (hN : 0 < N) (r : ℝ) (hr : |r| ≤ 1) :
    ∃ j : Fin (2 * N + 1), |(point N j : ℝ)| ≤ 1 ∧ |(point N j : ℝ) - r| ≤ 1 / N := by
  have hn : (0 : ℝ) < N := by positivity
  obtain ⟨h1,h2⟩ := abs_le.mp hr
  let k := ⌊(r + 1) * (N : ℝ)⌋₊
  have hlo : (k : ℝ) ≤ (r + 1) * N := Nat.floor_le
    (mul_nonneg (by linarith) hn.le)
  have hhi : (r + 1) * N < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hmax : (k : ℝ) ≤ 2 * N := hlo.trans
    (mul_le_mul_of_nonneg_right (by linarith) hn.le)
  have hnat : k ≤ 2 * N := by exact_mod_cast hmax
  refine ⟨⟨k, Nat.lt_succ_of_le hnat⟩, ?_⟩
  simp only [point, Rat.cast_sub, Rat.cast_one, Rat.cast_div, Rat.cast_natCast]
  rw [abs_le, abs_le]
  have hu := (div_le_iff₀ hn).mpr hlo
  have hl : r + 1 < (k : ℝ) / N + 1 / N := by
    rw [← add_div]
    exact (lt_div_iff₀ hn).mpr hhi
  have h0 : 0 ≤ (k : ℝ) / N := by positivity
  have h3 : (0 : ℝ) < 1 / N := by positivity
  constructor <;> constructor <;> linarith

omit [DecidableEq ι] [Fintype ι] in
theorem cast_ev (p : E ι) (w : ι → ℚ) : ((ev w p : ℚ) : ℝ) = ev (fun i => (w i : ℝ)) p := by
  induction p <;> simp_all [ev]

theorem exactTest (p : E ι)
    (hn : ∀ v : ι → ℝ, 0 ≤ ev v p)
    (hi : ∀ v : ι → ℝ, ev v p < 1 → ∀ i, |v i| < 2)
    (hu : ∀ v : ι → ℝ, ev v p = 0 → ∀ i, |v i| ≤ 1) :
    p.test = true ↔ ∃ v : ι → ℝ, ev v p = 0 := by
  rw [test, decide_eq_true_eq]
  constructor
  · rintro ⟨g,hg⟩
    rw [← Rat.cast_lt (K := ℝ), Rat.cast_mul, Rat.cast_add, Rat.cast_one,
      Rat.cast_natCast, cast_ev] at hg
    let v : ι → ℝ := fun i => point p.mesh (g i)
    change ((p.budget : ℝ) + 1) * ev v p < 1 at hg
    have h0 := hn v
    have h1 : 0 ≤ (p.budget : ℝ) * ev v p := mul_nonneg (by positivity) h0
    apply gap p hn hi v <;> linarith
  · rintro ⟨v,hv⟩
    have hmesh : 0 < p.mesh := by unfold mesh; positivity
    choose g hg hg' using fun i => roundOne p.mesh hmesh (v i) (hu v hv i)
    refine ⟨g, ?_⟩
    rw [← Rat.cast_lt (K := ℝ), Rat.cast_mul, Rat.cast_add, Rat.cast_one,
      Rat.cast_natCast, cast_ev]
    let w : ι → ℝ := fun i => point p.mesh (g i)
    have hle := p.vary w v hg (hu v hv) (1 / p.mesh) (by positivity) hg'
    rw [hv, sub_zero, abs_of_nonneg (hn w)] at hle
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle (by positivity)) ?_
    rw [← mul_assoc, ← mul_div_assoc, mul_one, div_lt_iff₀ (by positivity : (0 : ℝ) < p.mesh)]
    simp only [mesh, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    linarith [(Nat.cast_nonneg (α := ℝ) p.budget)]
end E

/- The input circuit, with one real and one imaginary coordinate per entry. -/
abbrev D := Fin 14
abbrev Coord (k : ℕ) := Fin k × D × D × Bool
abbrev PairIdx (k : ℕ) := Fin k × Fin k × D × D
abbrev Form (k : ℕ) := E (Coord k)

open E
def total {ι : Type} {n : ℕ} (f : Fin n → E ι) := (List.ofFn f).foldr E.add (E.c 0)

theorem ev_total {ι : Type} {n : ℕ} (v : ι → ℝ) (f : Fin n → E ι) :
    ev v (total f) = ∑ i, ev v (f i) := by
  induction n with
  | zero => simp [total, ev]
  | succ n ih =>
    rw [Fin.sum_univ_succ, ← ih (fun i => f i.succ)]
    simp [total, List.ofFn_succ, ev]

def sq {ι : Type} (p : E ι) := p.mul p
def subE {ι : Type} (p q : E ι) := p.add ((c (-1)).mul q)
variable {k : ℕ}

def realPart (r s : Fin k) (i j : D) : Form k :=
  total fun l : D =>
    ((x (r,l,i,false)).mul (x (s,l,j,false))).add
    ((x (r,l,i,true)).mul (x (s,l,j,true)))

def imagPart (r s : Fin k) (i j : D) : Form k :=
  total fun l : D =>
    subE ((x (r,l,i,false)).mul (x (s,l,j,true)))
      ((x (r,l,i,true)).mul (x (s,l,j,false)))

def residual (r s : Fin k) (i j : D) : Form k :=
  let a := realPart r s i j
  let b := imagPart r s i j
  if r = s then
    (sq (subE a (c (if i = j then 1 else 0)))).add (sq b)
  else
    sq (subE ((c 14).mul ((sq a).add (sq b))) (c 1))

def objective (k : ℕ) : Form k :=
  total fun r => total fun s => total fun i => total fun j => residual r s i j


def tally (n : ℕ) : ℕ :=
  ∑ i ∈ range n, if (objective (i+1)).test then 1 else 0

end Fourteen

def OMA.answer : ℕ := Fourteen.tally 15

namespace Fourteen
open Finset E
variable {k : ℕ}
abbrev CM := Matrix D D ℂ
def mat (v : Coord k → ℝ) (r : Fin k) : CM :=
  Matrix.of fun l i => ⟨v (r,l,i,false), v (r,l,i,true)⟩

def gram (v : Coord k → ℝ) (r s : Fin k) := star (mat v r) * mat v s

theorem re_gram (v : Coord k → ℝ) (r s : Fin k) (i j : D) :
    ev v (realPart r s i j) = (gram v r s i j).re := by
  simp [realPart, ev_total, ev, gram, Matrix.mul_apply, Matrix.star_apply, mat,
    Complex.re_sum, Complex.mul_re]

theorem im_gram (v : Coord k → ℝ) (r s : Fin k) (i j : D) :
    ev v (imagPart r s i j) = (gram v r s i j).im := by
  simp [imagPart, ev_total, ev, gram, Matrix.mul_apply, Matrix.star_apply, mat,
    Complex.im_sum, Complex.mul_im, subE]

def err (v : Coord k → ℝ) (h : PairIdx k) :=
  ev v (residual h.1 h.2.1 h.2.2.1 h.2.2.2)

theorem err_same (v : Coord k → ℝ) (r : Fin k) (i j : D) :
    err v (r,r,i,j) = ((gram v r r i j).re - (if i = j then 1 else 0)) ^ 2 +
      (gram v r r i j).im ^ 2 := by
  by_cases h : i = j <;>
    simp [err, residual, sq, subE, ev, re_gram, im_gram, pow_two, sub_eq_add_neg, h]

theorem err_diff (v : Coord k → ℝ) (r s : Fin k) (h : r ≠ s) (i j : D) :
    err v (r,s,i,j) = (14 * ‖gram v r s i j‖ ^ 2 - 1) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [err, residual, h, sq, subE, ev, re_gram, im_gram, pow_two, sub_eq_add_neg]

theorem err_nn (v : Coord k → ℝ) (h : PairIdx k) : 0 ≤ err v h := by
  rcases h with ⟨r,s,i,j⟩
  by_cases hrs : r = s
  · subst s
    rw [err_same]
    positivity
  · rw [err_diff _ _ _ hrs]
    positivity

theorem total_err (v : Coord k → ℝ) : ev v (objective k) = ∑ h, err v h := by
  simp only [objective, ev_total, Fintype.sum_prod_type, err]

theorem nonneg (v : Coord k → ℝ) : 0 ≤ ev v (objective k) := by
  rw [total_err]
  exact sum_nonneg fun i _ => err_nn v i

theorem column_le (v : Coord k → ℝ) (r : Fin k) (i l : D) (b : Bool) :
    v (r,l,i,b) ^ 2 ≤ (gram v r r i i).re := by
  rw [← re_gram, realPart, ev_total]
  refine le_trans ?_ (single_le_sum (fun j _ => ?_) (mem_univ l))
  · cases b <;> simp [ev] <;> nlinarith [sq_nonneg (v (r,l,i,true)), sq_nonneg (v (r,l,i,false))]
  · simp only [ev]
    nlinarith [sq_nonneg (v (r,j,i,true)), sq_nonneg (v (r,j,i,false))]

theorem diag_le (v : Coord k → ℝ) (r : Fin k) (i : D) :
    ((gram v r r i i).re - 1) ^ 2 ≤ ev v (objective k) := by
  rw [total_err]
  refine le_trans ?_ (single_le_sum (fun j _ => err_nn v j) (mem_univ (r,r,i,i)))
  rw [err_same, if_pos rfl]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem interior (v : Coord k → ℝ) (h : ev v (objective k) < 1) :
    ∀ i, |v i| < 2 := by
  rintro ⟨r,l,i,b⟩
  have h1 := (diag_le v r i).trans_lt h
  have h2 := column_le v r i l b
  have h3 : (gram v r r i i).re < 2 := by nlinarith
  rw [abs_lt]
  constructor <;> nlinarith

theorem unit_box (v : Coord k → ℝ) (h : ev v (objective k) = 0) :
    ∀ i, |v i| ≤ 1 := by
  rintro ⟨r,l,i,b⟩
  have h1 := diag_le v r i
  have h2 := column_le v r i l b
  have h3 : (gram v r r i i).re = 1 := by nlinarith
  rw [abs_le]
  constructor <;> nlinarith


theorem zeros_iff (k : ℕ) :
    (∃ v : Coord k → ℝ, ev v (objective k) = 0) ↔ OpenQuantumProblem13.HasMUBs 14 k := by
  constructor
  · rintro ⟨v,hv⟩
    rw [total_err, sum_eq_zero_iff_of_nonneg (fun i _ => err_nn v i)] at hv
    have hm (r : Fin k) : mat v r ∈ Matrix.unitaryGroup D ℂ := by
      rw [Matrix.mem_unitaryGroup_iff']
      change gram v r r = 1
      apply Matrix.ext
      intro i j
      apply Complex.ext
      · have he := hv (r,r,i,j) (mem_univ _)
        rw [err_same] at he
        have hr : (gram v r r i j).re - (if i = j then 1 else 0) = 0 := by
          nlinarith [sq_nonneg (gram v r r i j).im]
        rw [Matrix.one_apply, sub_eq_zero.mp hr]
        split <;> simp
      · have he := hv (r,r,i,j) (mem_univ _)
        rw [err_same] at he
        have hi : (gram v r r i j).im = 0 := by
          nlinarith [sq_nonneg ((gram v r r i j).re - (if i = j then 1 else 0))]
        rw [Matrix.one_apply, hi]
        split <;> simp
    refine ⟨fun r => ⟨mat v r,hm r⟩, ?_⟩
    intro r s hrs i j
    have he := hv (r,s,i,j) (mem_univ _)
    rw [err_diff _ _ _ hrs, sq_eq_zero_iff] at he
    change ‖gram v r s i j‖ ^ 2 = (↑(14 : ℕ) : ℝ)⁻¹
    norm_num
    linarith
  · rintro ⟨B,hB⟩
    let v : Coord k → ℝ := fun h =>
      let z := (B h.1 : CM) h.2.1 h.2.2.1
      if h.2.2.2 then z.im else z.re
    have hm (r : Fin k) : mat v r = (B r : CM) := by
      ext i j
      simp [mat, v]
    have hg (r s : Fin k) : gram v r s = OpenQuantumProblem13.relativeUnitary (B r) (B s) := by
      rw [gram, hm, hm]
      rfl
    refine ⟨v, ?_⟩
    rw [total_err]
    refine sum_eq_zero fun h _ => ?_
    rcases h with ⟨r,s,i,j⟩
    by_cases hrs : r = s
    · subst s
      have hs : OpenQuantumProblem13.relativeUnitary (B r) (B r) = 1 := Matrix.UnitaryGroup.star_mul_self (B r)
      rw [err_same, hg, hs, Matrix.one_apply]
      split <;> norm_num
    · rw [err_diff v r s hrs, hg, hB hrs i j]
      norm_num

abbrev Mat := Matrix (Fin 14) (Fin 14) ℂ

def proj (U : OpenQuantumProblem13.UMat 14) (i : Fin 14) : Mat :=
  (U : Mat) * Matrix.single i i 1 * star (U : Mat)

theorem proj_diag (U V : OpenQuantumProblem13.UMat 14) (i j : Fin 14) :
    (star (U : Mat) * proj V j * (U : Mat)) i i =
      ((‖OpenQuantumProblem13.relativeUnitary U V i j‖ ^ 2 : ℝ) : ℂ) := by
  have he : star (OpenQuantumProblem13.relativeUnitary U V) = star (V : Mat) * (U : Mat) := by
    simp [OpenQuantumProblem13.relativeUnitary]
  have hh : star (U : Mat) * proj V j * (U : Mat) =
      OpenQuantumProblem13.relativeUnitary U V * Matrix.single j j 1 * star (OpenQuantumProblem13.relativeUnitary U V) := by
    rw [he]
    simp [OpenQuantumProblem13.relativeUnitary, proj, Matrix.mul_assoc]
  rw [hh]
  let M := OpenQuantumProblem13.relativeUnitary U V
  have h (k : Fin 14) :
      (M * Matrix.single j j (1 : ℂ)) i k = if k = j then M i j else 0 := by
    by_cases hk : k = j
    · simp [hk]
    · simp [Matrix.mul_single_apply_of_ne, hk]
  change (M * Matrix.single j j (1 : ℂ) * star M) i i = ((‖M i j‖ ^ 2 : ℝ) : ℂ)
  rw [Matrix.mul_apply]
  simp only [h, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true, Matrix.star_apply]
  simpa [Complex.star_def, mul_comm] using Complex.conj_mul' (M i j)

def contrast (U : OpenQuantumProblem13.UMat 14) (j : Fin 13) := proj U j.succ - proj U 0

theorem contrast_diag {k : ℕ} {B : Fin k → OpenQuantumProblem13.UMat 14} (hb : OpenQuantumProblem13.IsMUBFamily B)
    (i j : Fin k × Fin 13) :
    (star (B i.1 : Mat) * contrast (B j.1) j.2 * (B i.1 : Mat)) i.2.succ i.2.succ =
      if i = j then 1 else 0 := by
  rw [contrast, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, proj_diag, proj_diag]
  rcases i with ⟨i,r⟩
  rcases j with ⟨j,s⟩
  by_cases h : i = j
  · subst j
    have hself : OpenQuantumProblem13.relativeUnitary (B i) (B i) = 1 := Matrix.UnitaryGroup.star_mul_self (B i)
    by_cases hr : r = s <;> simp [hself, hr]
  · simp only [hb h r.succ s.succ, hb h r.succ 0]
    simp [h]

theorem upper (k : ℕ) (h : OpenQuantumProblem13.HasMUBs 14 k) : k ≤ 15 := by
  obtain ⟨B,hb⟩ := h
  let v (i : Fin k × Fin 13) := contrast (B i.1) i.2
  have hlin : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have ht := congrArg (fun M : Mat =>
      (star (B i.1 : Mat) * M * (B i.1 : Mat)) i.2.succ i.2.succ) hc
    simpa [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.sum_apply, v, contrast_diag hb, smul_eq_mul, mul_ite] using ht
  have hdim := hlin.fintype_card_le_finrank
  simp [Mat, Module.finrank_matrix] at hdim
  omega

theorem hit (m : ℕ) : (objective m).test = true ↔ OpenQuantumProblem13.HasMUBs 14 m :=
  (exactTest (objective m) nonneg interior unit_box).trans (zeros_iff m)

theorem tally_spec (n : ℕ) :
    tally n ≤ n ∧ OpenQuantumProblem13.HasMUBs 14 (tally n) ∧ ∀ m ≤ n, OpenQuantumProblem13.HasMUBs 14 m → m ≤ tally n := by
  induction n with
  | zero => simp [tally, OpenQuantumProblem13.hasMUBs_zero]
  | succ n ih =>
    have hstep : tally (n+1) = tally n + (if (objective (n+1)).test then 1 else 0) :=
      sum_range_succ _ _
    rw [hstep]
    split
    · next he =>
      have h := (hit (n+1)).mp he
      have hprev : OpenQuantumProblem13.HasMUBs 14 n := by
        obtain ⟨B,hB⟩ := h
        exact ⟨fun i => B i.castSucc, fun {_ _} hij => hB ((Fin.castSucc_injective n).ne hij)⟩
      rw [le_antisymm ih.1 (ih.2.2 n le_rfl hprev)]
      exact ⟨le_rfl,h,fun _ hm _ => hm⟩
    · next he =>
      rw [add_zero]
      refine ⟨ih.1.trans (Nat.le_succ _),ih.2.1,?_⟩
      intro m hm h
      apply ih.2.2 m _ h
      by_contra! hn
      have heq : m = n+1 := by omega
      subst m
      exact he ((hit _).mpr h)

theorem optimal : OpenQuantumProblem13.IsMaxMUBCount 14 (tally 15) :=
  ⟨(tally_spec 15).2.1, fun m hm => (tally_spec 15).2.2 m (upper m hm) hm⟩

end Fourteen

theorem OMA.solution : OpenQuantumProblem13.mutuallyUnbiasedBases_dim14.answer = OMA.answer → type_of% @OpenQuantumProblem13.mutuallyUnbiasedBases_dim14 := by
  intro h
  rw [h]
  exact Fourteen.optimal
