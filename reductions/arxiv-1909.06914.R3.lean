import OMAStatements.S_arxiv_1909_06914
import Mathlib

/-!
# Reduction of the random cellular-automaton longest-period conjecture via exact necklace-cycle binomial moments

Source: Janko Gravner and Xiaochen Liu,
*One-dimensional cellular automata with random rules: longest temporal period of a periodic solution*,
arXiv:1909.06914 (Theorem 1.1 and Conjecture 6.2).

We resolve the entire neighborhood-covering regime `1 ≤ σ ≤ r` (Theorem 1.1 of Gravner–Liu)
directly from scratch and reduce Conjecture 6.2 (`OMA.S_arxiv_1909_06914.main`) to two disjoint
open regimes for `σ > r`:

* `H1`: The `r = 1, σ ≥ 2` pointwise random-mapping regime, stripped of cellular-automaton
  syntax and stated purely for the maximum `lcm` of minimal cycle lengths over subsets of
  `2 ≤ |S| ≤ σ` periodic points of a uniformly random map `f : Fin n → Fin n`.
* `H2`: The genuinely open dependent cellular-automaton regime `2 ≤ r < σ` (Conjecture 6.2).

Inside this reduction we prove without `sorry`:
1. Exact equivalence for `r = 1, σ ≥ 2` between `longestPeriod σ rule` and the maximum `lcm`
   of minimal cycle lengths of `2 ≤ |S| ≤ σ` periodic points under a uniform random map
   `f : Fin n → Fin n`.
2. Cyclic-shift equivariance of `evolve rule`, the primitive necklace quotient `Necklace σ n`,
   exact orbit-size identity `|PrimWord σ n| = σ * |Necklace σ n|`, window injectivity on
   `Necklace σ n × ZMod σ` for `1 ≤ σ ≤ r`, and elementary asymptotic bounds for `|Necklace σ n|`
   separating even `σ` (`n^σ - σ N ~ n^(σ/2)`) from odd `σ` (`n^σ - σ N = O(n^(σ/3))`).
3. Exact characterization of primitive periodic orbits via necklace-cycles with shift
   `cycleShift rule C = ∑ u ∈ C, stepShift rule u` and expanded temporal period
   `C.card * addOrderOf (cycleShift rule C)`, yielding an exact closed-form identity for every
   `k`-th binomial moment `E[C(N_{r,σ,n}(x), k)]` when `1 ≤ σ ≤ r`.
4. Convergence of every `k`-th binomial moment to the explicit `k`-fold integral `limitMoment σ k x`
   via dominated convergence on `Fin k → ℝ`, full Bonferroni inclusion-exclusion convergence
   `uniformCDF r σ n x → limitCDF σ x = ∑' k, (-1)^k * limitMoment σ k x`, construction of the
   limiting Stieltjes probability measure `law_σ`, nondegeneracy `∀ x, law_σ {x} ≠ 1`, and
   convergence at every continuity point of `law_σ` for all `1 ≤ σ ≤ r`.
-/

namespace OMA.R_arxiv_1909_06914_R3

open Filter MeasureTheory Finset
open scoped Topology BigOperators

/-- **Pure random-mapping `lcm` regime (`r = 1, σ ≥ 2`).** For a uniformly random function
`f : Fin n → Fin n`, the maximum least common multiple of the minimal cycle lengths over all
subsets `S ⊆ Fin n` of periodic points with `2 ≤ |S| ≤ σ`, rescaled by `n ^ (σ / 2)`,
converges in distribution to a nondegenerate probability law as `n → ∞`. -/
def H1 : Prop :=
  ∀ σ : ℕ, 2 ≤ σ →
    ∃ law : Measure ℝ, IsProbabilityMeasure law ∧
      (∀ x : ℝ, law {x} ≠ 1) ∧
      ∀ x : ℝ, law {x} = 0 →
        Tendsto (fun n : ℕ =>
          (((Finset.univ : Finset (Fin n → Fin n)).filter (fun f =>
            ((sSup {t : ℕ | ∃ S : Finset (Fin n), 2 ≤ S.card ∧ S.card ≤ σ ∧
              (∀ a ∈ S, ∃ p : ℕ, 0 < p ∧ f^[p] a = a) ∧
              t = S.lcm (fun a => sInf {p : ℕ | 0 < p ∧ f^[p] a = a})} : ℕ) : ℝ) /
                (n : ℝ) ^ ((σ : ℝ) / 2) ≤ x)).card : ℝ) /
            (Fintype.card (Fin n → Fin n) : ℝ))
          atTop (𝓝 (law (Set.Iic x)).toReal)

/-- **Dependent cellular-automaton regime (`2 ≤ r < σ`, Conjecture 6.2 of arXiv:1909.06914).**
For fixed neighborhood size `r ≥ 2` strictly smaller than the minimal spatial period `σ`, the
rescaled longest minimal temporal period `longestPeriod σ rule / n ^ (σ / 2)` converges in
distribution to a nondegenerate probability law as `n → ∞`. -/
def H2 : Prop :=
  ∀ r σ : ℕ, 2 ≤ r → r < σ →
    ∃ law : Measure ℝ, IsProbabilityMeasure law ∧
      (∀ x : ℝ, law {x} ≠ 1) ∧
      ∀ x : ℝ, law {x} = 0 →
        Tendsto (fun n : ℕ =>
          (((Finset.univ : Finset ((Fin r → Fin n) → Fin n)).filter (fun rule =>
            ((sSup {t : ℕ | 0 < t ∧ ∃ word : ZMod σ → Fin n,
              (∀ shift : ZMod σ, shift ≠ 0 → ∃ i : ZMod σ, word (i + shift) ≠ word i) ∧
              (fun w : ZMod σ → Fin n => fun i : ZMod σ =>
                rule (fun j => w (i + (j.val : ZMod σ) - ((r - 1 : ℕ) : ZMod σ))))^[t] word = word ∧
              ∀ u : ℕ, 0 < u → u < t →
                (fun w : ZMod σ → Fin n => fun i : ZMod σ =>
                  rule (fun j => w (i + (j.val : ZMod σ) - ((r - 1 : ℕ) : ZMod σ))))^[u] word ≠ word} : ℕ) : ℝ) /
                (n : ℝ) ^ ((σ : ℝ) / 2) ≤ x)).card : ℝ) /
            (Fintype.card ((Fin r → Fin n) → Fin n) : ℝ))
          atTop (𝓝 (law (Set.Iic x)).toReal)

section LocalDefs

private abbrev Rule (r n : ℕ) := (Fin r → Fin n) → Fin n

private def evolve {r n σ : ℕ} (rule : Rule r n) (word : ZMod σ → Fin n) :
    ZMod σ → Fin n :=
  fun i => rule (fun j => word (i + (j.val : ZMod σ) - ((r - 1 : ℕ) : ZMod σ)))

private def hasSpatialPeriodExactly {σ n : ℕ} (word : ZMod σ → Fin n) : Prop :=
  ∀ shift : ZMod σ, shift ≠ 0 → ∃ i : ZMod σ, word (i + shift) ≠ word i

private def realizesPeriod {r n : ℕ} (σ : ℕ) (rule : Rule r n) (t : ℕ) : Prop :=
  0 < t ∧ ∃ word : ZMod σ → Fin n,
    hasSpatialPeriodExactly word ∧ (evolve rule)^[t] word = word ∧
      ∀ u : ℕ, 0 < u → u < t → (evolve rule)^[u] word ≠ word

private noncomputable def longestPeriod {r n : ℕ} (σ : ℕ) (rule : Rule r n) : ℕ :=
  sSup {t : ℕ | realizesPeriod σ rule t}

private noncomputable def uniformCDF (r σ n : ℕ) (x : ℝ) : ℝ := by
  classical
  exact (((Finset.univ : Finset (Rule r n)).filter (fun rule =>
      (longestPeriod σ rule : ℝ) / (n : ℝ) ^ ((σ : ℝ) / 2) ≤ x)).card : ℝ) /
    (Fintype.card (Rule r n) : ℝ)

end LocalDefs

/-! ### Section 1: Exact reduction of `r = 1, σ ≥ 2` to `H1` -/

section CaseROne

private def ruleOneEquiv (n : ℕ) : Rule 1 n ≃ (Fin n → Fin n) where
  toFun rule a := rule (fun _ => a)
  invFun f w := f (w 0)
  left_inv rule := by
    funext w
    exact congrArg rule (funext fun j => by rw [Subsingleton.elim j 0])
  right_inv _ := rfl

private lemma evolve_one_iterate {n σ : ℕ} (rule : Rule 1 n) (word : ZMod σ → Fin n) (t : ℕ)
    (i : ZMod σ) :
    ((evolve rule)^[t] word) i = (ruleOneEquiv n rule)^[t] (word i) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change rule (fun j => ((evolve rule)^[t] word) (i + (j.val : ZMod σ) - ((1 - 1 : ℕ) : ZMod σ))) =
      rule (fun _ => (ruleOneEquiv n rule)^[t] (word i))
    congr 1
    funext j
    have hj : j.val = 0 := by omega
    simp [ih]

private lemma minPeriod_pos_and_eq {n : ℕ} (f : Fin n → Fin n) (a : Fin n)
    (hp : ∃ p : ℕ, 0 < p ∧ f^[p] a = a) :
    0 < sInf {p : ℕ | 0 < p ∧ f^[p] a = a} ∧
      f^[sInf {p : ℕ | 0 < p ∧ f^[p] a = a}] a = a :=
  Nat.sInf_mem hp

private lemma minPeriod_dvd_iff {n : ℕ} (f : Fin n → Fin n) (a : Fin n)
    (hp : ∃ p : ℕ, 0 < p ∧ f^[p] a = a) (t : ℕ) :
    f^[t] a = a ↔ sInf {p : ℕ | 0 < p ∧ f^[p] a = a} ∣ t := by
  set m := sInf {p : ℕ | 0 < p ∧ f^[p] a = a}
  obtain ⟨hm_pos, hm_fix⟩ := minPeriod_pos_and_eq f a hp
  constructor
  · intro ht
    have hrem : f^[t % m] a = a := by
      have hdiv : f^[m * (t / m)] a = a := by
        induction (t / m) with
        | zero => simp
        | succ q ih =>
          rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih, hm_fix]
      have hsplit : m * (t / m) + t % m = t := Nat.div_add_mod t m
      rw [← hsplit, add_comm, Function.iterate_add_apply, hdiv] at ht
      exact ht
    by_contra hndvd
    have hmod_pos : 0 < t % m := Nat.pos_of_ne_zero (fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0))
    have hle : m ≤ t % m := Nat.sInf_le ⟨hmod_pos, hrem⟩
    exact absurd (Nat.mod_lt t hm_pos) (not_lt_of_ge hle)
  · rintro ⟨q, rfl⟩
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih, hm_fix]

private lemma exists_primWord_with_image {σ n : ℕ} (hσ : 2 ≤ σ) (S : Finset (Fin n))
    (hS2 : 2 ≤ S.card) (hSσ : S.card ≤ σ) :
    ∃ w : ZMod σ → Fin n, hasSpatialPeriodExactly w ∧
      ∀ x : Fin n, (∃ i : ZMod σ, w i = x) ↔ x ∈ S := by
  have : NeZero σ := ⟨by omega⟩
  obtain ⟨a₀, ha₀, a₁, ha₁, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  let S' : Finset (Fin n) := S.erase a₀
  have hS'_card : S'.card = S.card - 1 := Finset.card_erase_of_mem ha₀
  let e : Fin S'.card ≃ S' := (Fintype.equivFinOfCardEq (Fintype.card_coe S')).symm
  let w : ZMod σ → Fin n := fun i =>
    if i = 0 then a₀
    else if h : i.val - 1 < S'.card then (e ⟨i.val - 1, h⟩).1
    else a₁
  have hw0 : w 0 = a₀ := by simp [w]
  have hw_ne0 : ∀ i : ZMod σ, i ≠ 0 → w i ≠ a₀ := by
    intro i hi
    simp only [w, if_neg hi]
    split_ifs with h
    · exact (Finset.mem_erase.mp (e ⟨i.val - 1, h⟩).2).1
    · exact hne.symm
  refine ⟨w, ?_, ?_⟩
  · intro sh hsh
    refine ⟨0, ?_⟩
    rw [zero_add, hw0]
    exact hw_ne0 sh hsh
  · intro x
    constructor
    · rintro ⟨i, rfl⟩
      by_cases hi : i = 0
      · simp [hi, hw0, ha₀]
      · simp only [w, if_neg hi]
        split_ifs with h
        · exact Finset.mem_of_mem_erase (e ⟨i.val - 1, h⟩).2
        · exact ha₁
    · intro hx
      by_cases hxa : x = a₀
      · exact ⟨0, by rw [hw0, hxa]⟩
      · have hx' : x ∈ S' := Finset.mem_erase.mpr ⟨hxa, hx⟩
        let k : Fin S'.card := e.symm ⟨x, hx'⟩
        have hk_lt : k.1 + 1 < σ := by omega
        let i : ZMod σ := ((k.1 + 1 : ℕ) : ZMod σ)
        have hival : i.val = k.1 + 1 := ZMod.val_natCast_of_lt hk_lt
        have hi0 : i ≠ 0 := by
          intro h0
          have : i.val = 0 := by rw [h0, ZMod.val_zero]
          omega
        refine ⟨i, ?_⟩
        have hlt : i.val - 1 < S'.card := by omega
        simp only [w, if_neg hi0, dif_pos hlt]
        have hfin : (⟨i.val - 1, hlt⟩ : Fin S'.card) = k := by
          ext; dsimp; omega
        rw [hfin]
        exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hx'⟩)

private lemma realizesPeriod_one_iff {n σ : ℕ} (hσ : 2 ≤ σ) (rule : Rule 1 n) (t : ℕ) :
    realizesPeriod σ rule t ↔
      ∃ S : Finset (Fin n), 2 ≤ S.card ∧ S.card ≤ σ ∧
        (∀ a ∈ S, ∃ p : ℕ, 0 < p ∧ (ruleOneEquiv n rule)^[p] a = a) ∧
        t = S.lcm (fun a => sInf {p : ℕ | 0 < p ∧ (ruleOneEquiv n rule)^[p] a = a}) := by
  have : NeZero σ := ⟨by omega⟩
  set f := ruleOneEquiv n rule
  constructor
  · rintro ⟨ht_pos, w, hprim, hfix, hmin⟩
    let S : Finset (Fin n) := Finset.univ.image w
    have hS2 : 2 ≤ S.card := by
      have h10 : (1 : ZMod σ) ≠ 0 := by
        intro h1
        have := ZMod.one_eq_zero_iff.mp h1
        omega
      obtain ⟨i, hi⟩ := hprim 1 h10
      have hlt : 1 < S.card := Finset.one_lt_card.mpr
        ⟨w (i + 1), Finset.mem_image_of_mem w (Finset.mem_univ _),
         w i, Finset.mem_image_of_mem w (Finset.mem_univ _), hi⟩
      omega
    have hSσ : S.card ≤ σ := by
      calc S.card ≤ (Finset.univ : Finset (ZMod σ)).card := Finset.card_image_le
        _ = σ := by simp
    have hper : ∀ a ∈ S, ∃ p : ℕ, 0 < p ∧ f^[p] a = a := by
      intro a ha
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
      refine ⟨t, ht_pos, ?_⟩
      have hi := congrFun hfix i
      rwa [evolve_one_iterate] at hi
    refine ⟨S, hS2, hSσ, hper, ?_⟩
    set L := S.lcm (fun a => sInf {p : ℕ | 0 < p ∧ f^[p] a = a})
    have hL_pos : 0 < L := by
      refine Nat.pos_of_ne_zero fun hL0 => ?_
      obtain ⟨b, hb, hb0⟩ := Finset.lcm_eq_zero_iff.mp hL0
      have := (minPeriod_pos_and_eq f b (hper b hb)).1
      omega
    have hL_fix : (evolve rule)^[L] w = w := by
      funext i
      rw [evolve_one_iterate]
      have hiS : w i ∈ S := Finset.mem_image_of_mem w (Finset.mem_univ i)
      exact (minPeriod_dvd_iff f (w i) (hper (w i) hiS) L).mpr
        (Finset.dvd_lcm hiS (f := fun a => sInf {p : ℕ | 0 < p ∧ f^[p] a = a}))
    have hL_dvd_t : L ∣ t := by
      refine Finset.lcm_dvd fun a ha => ?_
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
      have hi := congrFun hfix i
      rw [evolve_one_iterate] at hi
      exact (minPeriod_dvd_iff f (w i) (hper (w i) ha) t).mp hi
    have hL_le_t : L ≤ t := Nat.le_of_dvd ht_pos hL_dvd_t
    by_contra hne
    have hL_lt_t : L < t := lt_of_le_of_ne hL_le_t (Ne.symm hne)
    exact hmin L hL_pos hL_lt_t hL_fix
  · rintro ⟨S, hS2, hSσ, hper, rfl⟩
    obtain ⟨w, hprim, himg⟩ := exists_primWord_with_image hσ S hS2 hSσ
    set L := S.lcm (fun a => sInf {p : ℕ | 0 < p ∧ f^[p] a = a})
    have hL_pos : 0 < L := by
      refine Nat.pos_of_ne_zero fun h0 => ?_
      obtain ⟨a, ha, ha0⟩ := Finset.lcm_eq_zero_iff.mp h0
      have := (minPeriod_pos_and_eq f a (hper a ha)).1
      omega
    refine ⟨hL_pos, w, hprim, ?_, ?_⟩
    · funext i
      rw [evolve_one_iterate]
      have hiS : w i ∈ S := (himg (w i)).mp ⟨i, rfl⟩
      exact (minPeriod_dvd_iff f (w i) (hper (w i) hiS) L).mpr
        (Finset.dvd_lcm hiS (f := fun a => sInf {p : ℕ | 0 < p ∧ f^[p] a = a}))
    · intro u hu hlt hfix
      have hdvd : L ∣ u := by
        refine Finset.lcm_dvd fun a ha => ?_
        obtain ⟨i, rfl⟩ := (himg a).mpr ha
        have hi := congrFun hfix i
        rw [evolve_one_iterate] at hi
        exact (minPeriod_dvd_iff f (w i) (hper (w i) ha) u).mp hi
      exact absurd (Nat.le_of_dvd hu hdvd) (not_le_of_gt hlt)

private lemma uniformCDF_one_eq_H1 {σ n : ℕ} (hσ : 2 ≤ σ) (x : ℝ) :
    uniformCDF 1 σ n x =
      (((Finset.univ : Finset (Fin n → Fin n)).filter (fun f =>
        ((sSup {t : ℕ | ∃ S : Finset (Fin n), 2 ≤ S.card ∧ S.card ≤ σ ∧
          (∀ a ∈ S, ∃ p : ℕ, 0 < p ∧ f^[p] a = a) ∧
          t = S.lcm (fun a => sInf {p : ℕ | 0 < p ∧ f^[p] a = a})} : ℕ) : ℝ) /
            (n : ℝ) ^ ((σ : ℝ) / 2) ≤ x)).card : ℝ) /
        (Fintype.card (Fin n → Fin n) : ℝ) := by
  classical
  unfold uniformCDF
  have hcard_dom : Fintype.card (Rule 1 n) = Fintype.card (Fin n → Fin n) :=
    Fintype.card_congr (ruleOneEquiv n)
  rw [hcard_dom]
  congr 2
  refine Finset.card_bij (fun rule _ => ruleOneEquiv n rule) ?_ ?_ ?_
  · intro rule hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    have hset : {t : ℕ | realizesPeriod σ rule t} =
        {t : ℕ | ∃ S : Finset (Fin n), 2 ≤ S.card ∧ S.card ≤ σ ∧
          (∀ a ∈ S, ∃ p : ℕ, 0 < p ∧ (ruleOneEquiv n rule)^[p] a = a) ∧
          t = S.lcm (fun a => sInf {p : ℕ | 0 < p ∧ (ruleOneEquiv n rule)^[p] a = a})} := by
      ext t; exact realizesPeriod_one_iff hσ rule t
    simpa [longestPeriod, hset] using hr
  · intro r₁ _ r₂ _ h
    exact (ruleOneEquiv n).injective h
  · intro f hf
    refine ⟨(ruleOneEquiv n).symm f, ?_, (ruleOneEquiv n).apply_symm_apply f⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    have hset : {t : ℕ | realizesPeriod σ ((ruleOneEquiv n).symm f) t} =
        {t : ℕ | ∃ S : Finset (Fin n), 2 ≤ S.card ∧ S.card ≤ σ ∧
          (∀ a ∈ S, ∃ p : ℕ, 0 < p ∧ f^[p] a = a) ∧
          t = S.lcm (fun a => sInf {p : ℕ | 0 < p ∧ f^[p] a = a})} := by
      ext t
      simpa [(ruleOneEquiv n).apply_symm_apply f] using
        realizesPeriod_one_iff hσ ((ruleOneEquiv n).symm f) t
    simpa [longestPeriod, hset] using hf

end CaseROne

/-! ### Section 2: Primitive words, cyclic shifts, necklaces, window injectivity, and counts -/

section Necklaces

open Classical

private abbrev Word (σ n : ℕ) := ZMod σ → Fin n

private def shift {σ n : ℕ} (a : ZMod σ) (w : Word σ n) : Word σ n :=
  fun i => w (i + a)

private lemma shift_zero {σ n : ℕ} (w : Word σ n) : shift 0 w = w := by
  funext i; simp [shift]

private lemma shift_add {σ n : ℕ} (a b : ZMod σ) (w : Word σ n) :
    shift a (shift b w) = shift (a + b) w := by
  funext i; simp [shift, add_assoc]

private lemma evolve_shift {r n σ : ℕ} (rule : Rule r n) (a : ZMod σ) (w : Word σ n) :
    evolve rule (shift a w) = shift a (evolve rule w) := by
  funext i
  simp only [evolve, shift]
  congr 1
  funext j
  congr 1
  ring

private lemma evolve_iterate_shift {r n σ : ℕ} (rule : Rule r n) (t : ℕ) (a : ZMod σ)
    (w : Word σ n) :
    (evolve rule)^[t] (shift a w) = shift a ((evolve rule)^[t] w) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, evolve_shift]

private lemma hasSpatialPeriodExactly_iff_shift {σ n : ℕ} (w : Word σ n) :
    hasSpatialPeriodExactly w ↔ ∀ a : ZMod σ, shift a w = w → a = 0 := by
  constructor
  · intro h a ha
    by_contra ha0
    obtain ⟨i, hi⟩ := h a ha0
    exact hi (congrFun ha i)
  · intro h a ha0
    by_contra hall
    push Not at hall
    exact ha0 (h a (funext hall))

private lemma hasSpatialPeriodExactly_shift {σ n : ℕ} (a : ZMod σ) {w : Word σ n}
    (hw : hasSpatialPeriodExactly w) : hasSpatialPeriodExactly (shift a w) := by
  rw [hasSpatialPeriodExactly_iff_shift] at hw ⊢
  intro b hb
  apply hw b
  funext i
  have h1 := congrFun hb (i - a)
  simp only [shift] at h1 ⊢
  have hidx : i - a + b + a = i + b := by ring
  have hidx2 : i - a + a = i := by ring
  rw [hidx, hidx2] at h1
  exact h1

private lemma hasSpatialPeriodExactly_iterate_of_periodic {r n σ : ℕ} (rule : Rule r n)
    {w : Word σ n} (hw : hasSpatialPeriodExactly w) {t : ℕ} (ht : 0 < t)
    (hfix : (evolve rule)^[t] w = w) (k : ℕ) :
    hasSpatialPeriodExactly ((evolve rule)^[k] w) := by
  rw [hasSpatialPeriodExactly_iff_shift] at hw ⊢
  intro a ha
  let m := t - k % t
  have hsum : m + k = (k / t + 1) * t := by
    have hlt : k % t < t := Nat.mod_lt k ht
    have hdiv := Nat.div_add_mod k t
    have hmul : (k / t + 1) * t = t * (k / t) + t := by ring
    omega
  have hiter_mul : ∀ q : ℕ, (evolve rule)^[q * t] w = w := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, Function.iterate_add_apply, hfix, ih]
  have hmk_fix : (evolve rule)^[m + k] w = w := by
    rw [hsum]; exact hiter_mul (k / t + 1)
  have hsh : shift a w = w := by
    calc shift a w = shift a ((evolve rule)^[m + k] w) := by rw [hmk_fix]
      _ = (evolve rule)^[m + k] (shift a w) := (evolve_iterate_shift rule (m + k) a w).symm
      _ = (evolve rule)^[m] ((evolve rule)^[k] (shift a w)) := by rw [Function.iterate_add_apply]
      _ = (evolve rule)^[m] (shift a ((evolve rule)^[k] w)) := by rw [evolve_iterate_shift]
      _ = (evolve rule)^[m] ((evolve rule)^[k] w) := by rw [ha]
      _ = (evolve rule)^[m + k] w := by rw [← Function.iterate_add_apply]
      _ = w := hmk_fix
  exact hw a hsh

private abbrev PrimWord (σ n : ℕ) := {w : Word σ n // hasSpatialPeriodExactly w}

private def shiftSetoid (σ n : ℕ) : Setoid (PrimWord σ n) where
  r w₁ w₂ := ∃ a : ZMod σ, shift a w₁.1 = w₂.1
  iseqv :=
    ⟨fun w => ⟨0, shift_zero w.1⟩,
     fun ⟨a, ha⟩ => ⟨-a, by rw [← ha, shift_add, neg_add_cancel, shift_zero]⟩,
     fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨b + a, by rw [← hb, ← ha, shift_add]⟩⟩

private abbrev Necklace (σ n : ℕ) := Quotient (shiftSetoid σ n)

private noncomputable def rep {σ n : ℕ} (u : Necklace σ n) : PrimWord σ n :=
  Quotient.out u

private lemma mk_rep {σ n : ℕ} (u : Necklace σ n) :
    (Quotient.mk (shiftSetoid σ n) (rep u)) = u :=
  Quotient.out_eq u

private lemma exists_unique_shift_rep {σ n : ℕ} (w : PrimWord σ n) :
    ∃! a : ZMod σ, w.1 = shift a (rep (Quotient.mk (shiftSetoid σ n) w)).1 := by
  have hrel : (shiftSetoid σ n).r (rep (Quotient.mk (shiftSetoid σ n) w)) w :=
    Quotient.exact (mk_rep (Quotient.mk (shiftSetoid σ n) w))
  obtain ⟨a, ha⟩ := hrel
  refine ⟨a, ha.symm, fun b hb => ?_⟩
  have heq : shift (b - a) (rep (Quotient.mk (shiftSetoid σ n) w)).1 =
      (rep (Quotient.mk (shiftSetoid σ n) w)).1 := by
    have h1 : shift b (rep (Quotient.mk (shiftSetoid σ n) w)).1 =
        shift a (rep (Quotient.mk (shiftSetoid σ n) w)).1 := hb.symm.trans ha.symm
    calc shift (b - a) (rep (Quotient.mk (shiftSetoid σ n) w)).1
        = shift (-a) (shift b (rep (Quotient.mk (shiftSetoid σ n) w)).1) := by
            rw [shift_add, sub_eq_add_neg, add_comm]
      _ = shift (-a) (shift a (rep (Quotient.mk (shiftSetoid σ n) w)).1) := by rw [h1]
      _ = (rep (Quotient.mk (shiftSetoid σ n) w)).1 := by
            rw [shift_add, neg_add_cancel, shift_zero]
  have h0 : b - a = 0 := (hasSpatialPeriodExactly_iff_shift _).mp
    (rep (Quotient.mk (shiftSetoid σ n) w)).2 (b - a) heq
  exact sub_eq_zero.mp h0

private noncomputable def primEquivNecklaceProd (σ n : ℕ) :
    Necklace σ n × ZMod σ ≃ PrimWord σ n where
  toFun p := ⟨shift p.2 (rep p.1).1, hasSpatialPeriodExactly_shift p.2 (rep p.1).2⟩
  invFun w := (Quotient.mk (shiftSetoid σ n) w, (exists_unique_shift_rep w).choose)
  left_inv p := by
    let w' : PrimWord σ n := ⟨shift p.2 (rep p.1).1, hasSpatialPeriodExactly_shift p.2 (rep p.1).2⟩
    have hmk : Quotient.mk (shiftSetoid σ n) w' = p.1 := by
      rw [← mk_rep p.1]
      exact Quotient.sound ⟨-p.2, by simp [w', shift_add, shift_zero]⟩
    refine Prod.ext hmk ?_
    dsimp
    have hspec := (exists_unique_shift_rep w').choose_spec
    have huniq := hspec.2 p.2 (by rw [hmk])
    exact huniq.symm
  right_inv w := by
    ext : 1
    exact ((exists_unique_shift_rep w).choose_spec.1).symm

private lemma card_primWord_eq (σ n : ℕ) [NeZero σ] :
    Fintype.card (PrimWord σ n) = σ * Fintype.card (Necklace σ n) := by
  have h := Fintype.card_congr (primEquivNecklaceProd σ n)
  rw [Fintype.card_prod, ZMod.card, mul_comm] at h
  exact h.symm

private def window {r n σ : ℕ} (w : Word σ n) (i : ZMod σ) : Fin r → Fin n :=
  fun j => w (i + (j.val : ZMod σ) - ((r - 1 : ℕ) : ZMod σ))

private lemma window_rep_injective {r n σ : ℕ} [NeZero σ] (hσr : σ ≤ r) :
    Function.Injective (fun p : Necklace σ n × ZMod σ => window (r := r) (rep p.1).1 p.2) := by
  rintro ⟨u₁, i₁⟩ ⟨u₂, i₂⟩ heq
  have hsh : shift (i₂ - i₁) (rep u₂).1 = (rep u₁).1 := by
    funext x
    let k : ZMod σ := x - i₁ + ((r - 1 : ℕ) : ZMod σ)
    have hk_lt : k.val < r := lt_of_lt_of_le (ZMod.val_lt k) hσr
    have hval := congrFun heq ⟨k.val, hk_lt⟩
    simp only [window, ZMod.natCast_zmod_val] at hval
    have h1 : i₁ + k - ((r - 1 : ℕ) : ZMod σ) = x := by simp [k]; ring
    have h2 : i₂ + k - ((r - 1 : ℕ) : ZMod σ) = x + (i₂ - i₁) := by simp [k]; ring
    rw [h1, h2] at hval
    exact hval.symm
  have hu : u₁ = u₂ := by
    rw [← mk_rep u₁, ← mk_rep u₂]
    exact Quotient.sound ⟨-(i₂ - i₁), by rw [← hsh, shift_add, neg_add_cancel, shift_zero]⟩
  subst hu
  have hi : i₂ - i₁ = 0 := (hasSpatialPeriodExactly_iff_shift _).mp (rep u₁).2 (i₂ - i₁) hsh
  exact Prod.ext rfl (sub_eq_zero.mp hi).symm

/-! #### Elementary cardinality bounds for `PrimWord σ n` -/

private lemma card_shift_fixed {σ n d : ℕ} [NeZero σ] (hd_pos : 0 < d) (hd : d ∣ σ) :
    ((Finset.univ : Finset (Word σ n)).filter (fun w => shift (d : ZMod σ) w = w)).card = n ^ d := by
  have hstep : ∀ (w : Word σ n), shift (d : ZMod σ) w = w →
      ∀ (k : ℕ) (i : ZMod σ), w (i + ((k * d : ℕ) : ZMod σ)) = w i := by
    intro w hw k
    induction k with
    | zero => intro i; simp
    | succ k ih =>
      intro i
      have h1 : i + (((k + 1) * d : ℕ) : ZMod σ) = (i + ((k * d : ℕ) : ZMod σ)) + (d : ZMod σ) := by
        push_cast; ring
      rw [h1]
      exact (congrFun hw _).trans (ih i)
  let e : {w : Word σ n // shift (d : ZMod σ) w = w} ≃ (Fin d → Fin n) :=
    { toFun := fun w j => w.1 (j.1 : ZMod σ)
      invFun := fun f =>
        ⟨fun i => f ⟨i.val % d, Nat.mod_lt _ hd_pos⟩, by
          funext i
          simp only [shift]
          congr 1
          ext
          dsimp
          have hval : (i + (d : ZMod σ)).val % d = i.val % d := by
            have h1 : (i + (d : ZMod σ)).val = (i.val + d) % σ := by
              have hd_le : d ≤ σ := Nat.le_of_dvd (NeZero.pos σ) hd
              rw [ZMod.val_add]
              by_cases hdeq : d = σ
              · subst hdeq; simp
              · have hd_lt : d < σ := lt_of_le_of_ne hd_le hdeq
                rw [ZMod.val_natCast_of_lt hd_lt]
            rw [h1, Nat.mod_mod_of_dvd _ hd, Nat.add_mod_right]
          exact hval⟩
      left_inv := fun w => by
        refine Subtype.ext (funext fun i => ?_)
        dsimp
        have hdiv : i.val = i.val % d + i.val / d * d := by
          have := Nat.div_add_mod i.val d
          have hmul : d * (i.val / d) = i.val / d * d := mul_comm d (i.val / d)
          omega
        have hi_eq : i = ((i.val % d : ℕ) : ZMod σ) + (((i.val / d * d : ℕ) : ZMod σ)) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val i, hdiv]
          push_cast; rfl
        conv_rhs => rw [hi_eq]
        exact (hstep w.1 w.2 (i.val / d) ((i.val % d : ℕ) : ZMod σ)).symm
      right_inv := fun f => by
        funext j
        dsimp
        have hj_lt : j.1 < σ := lt_of_lt_of_le j.2 (Nat.le_of_dvd (NeZero.pos σ) hd)
        have hval : ((j.1 : ZMod σ)).val = j.1 := ZMod.val_natCast_of_lt hj_lt
        simp [hval, Nat.mod_eq_of_lt j.2] }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin]

private lemma shift_gcd_of_shift {σ n : ℕ} [NeZero σ] {w : Word σ n} {a : ZMod σ}
    (hw : shift a w = w) : shift ((Nat.gcd a.val σ : ℕ) : ZMod σ) w = w := by
  have hmul : ∀ z : ℤ, shift ((z : ZMod σ) * a) w = w := by
    have hnat : ∀ k : ℕ, shift ((k : ZMod σ) * a) w = w := by
      intro k
      induction k with
      | zero => simp [shift_zero]
      | succ k ih =>
        have h1 : (((k + 1 : ℕ) : ZMod σ) * a) = ((k : ZMod σ) * a) + a := by push_cast; ring
        rw [h1, ← shift_add, hw, ih]
    intro z
    cases z with
    | ofNat k => simpa using hnat k
    | negSucc k =>
      have hneg : ∀ b : ZMod σ, shift b w = w → shift (-b) w = w := fun b hb => by
        calc shift (-b) w = shift (-b) (shift b w) := by rw [hb]
          _ = w := by rw [shift_add, neg_add_cancel, shift_zero]
      have hpos := hnat (k + 1)
      have hcast : ((Int.negSucc k : ℤ) : ZMod σ) * a = -(((k + 1 : ℕ) : ZMod σ) * a) := by
        push_cast; ring
      rw [hcast]
      exact hneg _ hpos
  have hbez : (Nat.gcd a.val σ : ℤ) =
      (a.val : ℤ) * Nat.gcdA a.val σ + (σ : ℤ) * Nat.gcdB a.val σ :=
    Nat.gcd_eq_gcd_ab a.val σ
  have hzmod : ((Nat.gcd a.val σ : ℕ) : ZMod σ) = (Nat.gcdA a.val σ : ZMod σ) * a := by
    have h1 : ((Nat.gcd a.val σ : ℤ) : ZMod σ) =
        (((a.val : ℤ) * Nat.gcdA a.val σ + (σ : ℤ) * Nat.gcdB a.val σ : ℤ) : ZMod σ) :=
      congrArg (Int.cast (R := ZMod σ)) hbez
    simpa [ZMod.natCast_zmod_val, mul_comm] using h1
  rw [hzmod]
  exact hmul (Nat.gcdA a.val σ)

private lemma card_primWord_le (σ n : ℕ) [NeZero σ] :
    Fintype.card (PrimWord σ n) ≤ n ^ σ := by
  calc Fintype.card (PrimWord σ n) ≤ Fintype.card (Word σ n) := Fintype.card_subtype_le _
    _ = n ^ σ := by simp [Word, ZMod.card]

private lemma card_primWord_odd_lower {σ n : ℕ} [NeZero σ] (hodd : ¬ 2 ∣ σ) (hn : 1 ≤ n) :
    n ^ σ ≤ Fintype.card (PrimWord σ n) + σ * n ^ (σ / 3) := by
  have htotal : Fintype.card (Word σ n) = n ^ σ := by simp [Word, ZMod.card]
  have hcomp : Fintype.card (Word σ n) =
      Fintype.card (PrimWord σ n) +
        ((Finset.univ : Finset (Word σ n)).filter (fun w => ¬ hasSpatialPeriodExactly w)).card := by
    rw [Fintype.card_subtype, Finset.card_filter_add_card_filter_not, Finset.card_univ]
  rw [← htotal, hcomp]
  refine Nat.add_le_add_left ?_ _
  let D : Finset ℕ := (Finset.range σ).filter (fun d => 0 < d ∧ d ∣ σ)
  have hsub : (Finset.univ : Finset (Word σ n)).filter (fun w => ¬ hasSpatialPeriodExactly w) ⊆
      D.biUnion (fun d => (Finset.univ : Finset (Word σ n)).filter (fun w => shift (d : ZMod σ) w = w)) := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    rw [hasSpatialPeriodExactly_iff_shift] at hw
    push Not at hw
    obtain ⟨a, ha_fix, ha0⟩ := hw
    have ha_pos : 0 < a.val := Nat.pos_of_ne_zero fun h0 => ha0 (by
      have := ZMod.natCast_zmod_val a; rw [h0] at this; simpa using this.symm)
    let d := Nat.gcd a.val σ
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left σ ha_pos
    have hd_dvd : d ∣ σ := Nat.gcd_dvd_right a.val σ
    have hd_lt : d < σ := lt_of_le_of_lt (Nat.gcd_le_left σ ha_pos) (ZMod.val_lt a)
    refine Finset.mem_biUnion.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hd_lt, hd_pos, hd_dvd⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, shift_gcd_of_shift ha_fix⟩
  calc ((Finset.univ : Finset (Word σ n)).filter (fun w => ¬ hasSpatialPeriodExactly w)).card
      ≤ (D.biUnion (fun d => (Finset.univ : Finset (Word σ n)).filter (fun w => shift (d : ZMod σ) w = w))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ d ∈ D, ((Finset.univ : Finset (Word σ n)).filter (fun w => shift (d : ZMod σ) w = w)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _d ∈ D, n ^ (σ / 3) := by
        refine Finset.sum_le_sum fun d hd => ?_
        simp only [D, Finset.mem_filter, Finset.mem_range] at hd
        rw [card_shift_fixed hd.2.1 hd.2.2]
        obtain ⟨q, hq⟩ := hd.2.2
        have hq3 : 3 ≤ q := by
          by_contra hlt
          interval_cases q
          · omega
          · omega
          · exact hodd ⟨d, by omega⟩
        have hd3 : d ≤ σ / 3 := (Nat.le_div_iff_mul_le (by norm_num)).mpr (by nlinarith)
        exact Nat.pow_le_pow_right hn hd3
    _ = D.card * n ^ (σ / 3) := by simp
    _ ≤ σ * n ^ (σ / 3) := Nat.mul_le_mul_right _ (by
        calc D.card ≤ (Finset.range σ).card := Finset.card_filter_le _ _
          _ = σ := Finset.card_range σ)

private lemma card_primWord_even_bounds {σ n : ℕ} [NeZero σ] (heven : 2 ∣ σ) (hn : 1 ≤ n) :
    Fintype.card (PrimWord σ n) + n ^ (σ / 2) ≤ n ^ σ ∧
      n ^ σ ≤ Fintype.card (PrimWord σ n) + n ^ (σ / 2) + σ * n ^ (σ / 3) := by
  obtain ⟨q, hq⟩ := heven
  have hq_pos : 0 < q := by have := NeZero.pos σ; omega
  have hq_eq : σ / 2 = q := by omega
  have hq_dvd : q ∣ σ := ⟨2, by omega⟩
  have htotal : Fintype.card (Word σ n) = n ^ σ := by simp [Word, ZMod.card]
  let Half := (Finset.univ : Finset (Word σ n)).filter (fun w => shift (q : ZMod σ) w = w)
  have hHalf_card : Half.card = n ^ (σ / 2) := by
    rw [hq_eq]; exact card_shift_fixed hq_pos hq_dvd
  have hHalf_nonprim : Half ⊆ (Finset.univ : Finset (Word σ n)).filter (fun w => ¬ hasSpatialPeriodExactly w) := by
    intro w hw
    simp only [Half, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    rw [hasSpatialPeriodExactly_iff_shift]
    push Not
    refine ⟨(q : ZMod σ), hw, ?_⟩
    intro h0
    have hval : ((q : ZMod σ)).val = q := ZMod.val_natCast_of_lt (by omega)
    have : ((q : ZMod σ)).val = 0 := by rw [h0, ZMod.val_zero]
    omega
  have hcomp : Fintype.card (Word σ n) =
      Fintype.card (PrimWord σ n) +
        ((Finset.univ : Finset (Word σ n)).filter (fun w => ¬ hasSpatialPeriodExactly w)).card := by
    rw [Fintype.card_subtype, Finset.card_filter_add_card_filter_not, Finset.card_univ]
  constructor
  · rw [← htotal, hcomp, ← hHalf_card]
    exact Nat.add_le_add_left (Finset.card_le_card hHalf_nonprim) _
  · rw [← htotal, hcomp, ← hHalf_card]
    let D : Finset ℕ := (Finset.range σ).filter (fun d => 0 < d ∧ d ∣ σ ∧ d ≠ q)
    have hsub : (Finset.univ : Finset (Word σ n)).filter (fun w => ¬ hasSpatialPeriodExactly w) ⊆
        Half ∪ D.biUnion (fun d => (Finset.univ : Finset (Word σ n)).filter (fun w => shift (d : ZMod σ) w = w)) := by
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      rw [hasSpatialPeriodExactly_iff_shift] at hw
      push Not at hw
      obtain ⟨a, ha_fix, ha0⟩ := hw
      have ha_pos : 0 < a.val := Nat.pos_of_ne_zero fun h0 => ha0 (by
        have := ZMod.natCast_zmod_val a; rw [h0] at this; simpa using this.symm)
      let d := Nat.gcd a.val σ
      have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left σ ha_pos
      have hd_dvd : d ∣ σ := Nat.gcd_dvd_right a.val σ
      have hd_lt : d < σ := lt_of_le_of_lt (Nat.gcd_le_left σ ha_pos) (ZMod.val_lt a)
      have hd_fix : shift (d : ZMod σ) w = w := shift_gcd_of_shift ha_fix
      by_cases hdq : d = q
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ w, by rwa [← hdq]⟩)
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨d, ?_, ?_⟩)
        · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hd_lt, hd_pos, hd_dvd, hdq⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hd_fix⟩
    have hcard_le : ((Finset.univ : Finset (Word σ n)).filter (fun w => ¬ hasSpatialPeriodExactly w)).card ≤
        Half.card + σ * n ^ (σ / 3) := by
      calc ((Finset.univ : Finset (Word σ n)).filter (fun w => ¬ hasSpatialPeriodExactly w)).card
          ≤ (Half ∪ D.biUnion (fun d => (Finset.univ : Finset (Word σ n)).filter (fun w => shift (d : ZMod σ) w = w))).card :=
            Finset.card_le_card hsub
        _ ≤ Half.card + (D.biUnion (fun d => (Finset.univ : Finset (Word σ n)).filter (fun w => shift (d : ZMod σ) w = w))).card :=
            Finset.card_union_le _ _
        _ ≤ Half.card + ∑ d ∈ D, ((Finset.univ : Finset (Word σ n)).filter (fun w => shift (d : ZMod σ) w = w)).card :=
            Nat.add_le_add_left Finset.card_biUnion_le _
        _ ≤ Half.card + ∑ _d ∈ D, n ^ (σ / 3) := by
            refine Nat.add_le_add_left (Finset.sum_le_sum fun d hd => ?_) _
            simp only [D, Finset.mem_filter, Finset.mem_range] at hd
            rw [card_shift_fixed hd.2.1 hd.2.2.1]
            obtain ⟨m, hm⟩ := hd.2.2.1
            have hm3 : 3 ≤ m := by
              by_contra hlt
              interval_cases m
              · omega
              · omega
              · exact hd.2.2.2 (by omega)
            have hd3 : d ≤ σ / 3 := (Nat.le_div_iff_mul_le (by norm_num)).mpr (by nlinarith)
            exact Nat.pow_le_pow_right hn hd3
        _ = Half.card + D.card * n ^ (σ / 3) := by simp
        _ ≤ Half.card + σ * n ^ (σ / 3) :=
            Nat.add_le_add_left (Nat.mul_le_mul_right _ (by
              calc D.card ≤ (Finset.range σ).card := Finset.card_filter_le _ _
                _ = σ := Finset.card_range σ)) _
    omega

/-! ### Section 3: Necklace-cycles and exact `k`-th binomial moments (`1 ≤ σ ≤ r`) -/

private noncomputable def stepRule {r n σ : ℕ} (rule : Rule r n) (u : Necklace σ n) :
    Option (Necklace σ n × ZMod σ) :=
  if h : hasSpatialPeriodExactly (evolve rule (rep u).1) then
    let w' : PrimWord σ n := ⟨evolve rule (rep u).1, h⟩
    some (Quotient.mk (shiftSetoid σ n) w', (exists_unique_shift_rep w').choose)
  else none

private noncomputable def stepTarget {r n σ : ℕ} (rule : Rule r n) (u : Necklace σ n) :
    Option (Necklace σ n) :=
  (stepRule rule u).map Prod.fst

private noncomputable def stepShift {r n σ : ℕ} (rule : Rule r n) (u : Necklace σ n) : ZMod σ :=
  match stepRule rule u with
  | some (_, b) => b
  | none => 0

private lemma stepRule_eq_some_iff {r n σ : ℕ} (rule : Rule r n) (u v : Necklace σ n)
    (b : ZMod σ) :
    stepRule rule u = some (v, b) ↔ evolve rule (rep u).1 = shift b (rep v).1 := by
  constructor
  · intro h
    unfold stepRule at h
    split_ifs at h with hp
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact (exists_unique_shift_rep ⟨evolve rule (rep u).1, hp⟩).choose_spec.1
  · intro heq
    have hp : hasSpatialPeriodExactly (evolve rule (rep u).1) := by
      rw [heq]; exact hasSpatialPeriodExactly_shift b (rep v).2
    let w' : PrimWord σ n := ⟨evolve rule (rep u).1, hp⟩
    have hmk : Quotient.mk (shiftSetoid σ n) w' = v := by
      rw [← mk_rep v]
      exact Quotient.sound ⟨-b, by simp [w', heq, shift_add, shift_zero]⟩
    have hch : (exists_unique_shift_rep w').choose = b := by
      have huniq := (exists_unique_shift_rep w').choose_spec.2 b (by rw [hmk]; exact heq)
      exact huniq.symm
    unfold stepRule
    rw [dif_pos hp]
    exact congrArg some (Prod.ext hmk hch)

private lemma stepTarget_eq_some_iff {r n σ : ℕ} (rule : Rule r n) (u v : Necklace σ n) :
    stepTarget rule u = some v ↔ evolve rule (rep u).1 = shift (stepShift rule u) (rep v).1 := by
  unfold stepTarget stepShift
  cases h : stepRule rule u with
  | none =>
    simp only [Option.map_none, reduceCtorEq, false_iff]
    intro heq
    have := (stepRule_eq_some_iff rule u v 0).mpr heq
    rw [h] at this
    exact absurd this (by simp)
  | some p =>
    rcases p with ⟨v', b⟩
    simp only [Option.map_some, Option.some.injEq]
    constructor
    · rintro rfl
      exact (stepRule_eq_some_iff rule u v' b).mp h
    · intro heq
      have h2 := (stepRule_eq_some_iff rule u v b).mpr heq
      rw [h] at h2
      exact (Prod.mk.inj (Option.some.inj h2)).1

private def IsNecklaceCycle {r n σ : ℕ} (rule : Rule r n) (C : Finset (Necklace σ n)) : Prop :=
  ∃ hne : C.Nonempty, ∃ e : Fin C.card ≃ C, ∀ j : Fin C.card,
    stepTarget rule (e j).1 =
      some (e ⟨(j.1 + 1) % C.card, Nat.mod_lt _ hne.card_pos⟩).1

private noncomputable def cycleShift {r n σ : ℕ} (rule : Rule r n) (C : Finset (Necklace σ n)) :
    ZMod σ :=
  ∑ u ∈ C, stepShift rule u

private lemma iterate_evolve_on_cycle {r n σ : ℕ} (rule : Rule r n)
    {C : Finset (Necklace σ n)} {m : ℕ} (hm : 0 < m)
    (e : Fin m ≃ C)
    (hstep : ∀ j : Fin m, stepTarget rule (e j).1 =
      some (e ⟨(j.1 + 1) % m, Nat.mod_lt _ hm⟩).1) (t : ℕ) :
    (evolve rule)^[t] (rep (e ⟨0, hm⟩).1).1 =
      shift (∑ j ∈ Finset.range t, stepShift rule (e ⟨j % m, Nat.mod_lt _ hm⟩).1)
        (rep (e ⟨t % m, Nat.mod_lt _ hm⟩).1).1 := by
  induction t with
  | zero => simp [shift_zero]
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, evolve_shift]
    have hst := (stepTarget_eq_some_iff rule (e ⟨t % m, Nat.mod_lt _ hm⟩).1
      (e ⟨((t % m) + 1) % m, Nat.mod_lt _ hm⟩).1).mp (hstep ⟨t % m, Nat.mod_lt _ hm⟩)
    have hmod : (t % m + 1) % m = (t + 1) % m := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hfin : (⟨(t % m + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) = ⟨(t + 1) % m, Nat.mod_lt _ hm⟩ :=
      Fin.ext hmod
    rw [hfin] at hst
    rw [hst, shift_add, Finset.sum_range_succ, add_comm]

private lemma cycle_realizes_period {r n σ : ℕ} [NeZero σ] (rule : Rule r n)
    {C : Finset (Necklace σ n)} (hC : IsNecklaceCycle rule C) :
    realizesPeriod σ rule (C.card * addOrderOf (cycleShift rule C)) := by
  obtain ⟨hne, e, hstep⟩ := hC
  have hm : 0 < C.card := hne.card_pos
  set a := cycleShift rule C
  set d := addOrderOf a
  have hd_pos : 0 < d := addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite a)
  set w₀ : Word σ n := (rep (e ⟨0, hm⟩).1).1
  have hw₀_prim : hasSpatialPeriodExactly w₀ := (rep (e ⟨0, hm⟩).1).2
  have hsum_m : (∑ j ∈ Finset.range C.card, stepShift rule (e ⟨j % C.card, Nat.mod_lt _ hm⟩).1) = a := by
    have h1 : (∑ j ∈ Finset.range C.card, stepShift rule (e ⟨j % C.card, Nat.mod_lt _ hm⟩).1) =
        ∑ j : Fin C.card, stepShift rule (e j).1 := by
      rw [← Fin.sum_univ_eq_sum_range (fun j => stepShift rule (e ⟨j % C.card, Nat.mod_lt _ hm⟩).1)]
      refine Finset.sum_congr rfl fun j _ => ?_
      have : (⟨j.1 % C.card, Nat.mod_lt _ hm⟩ : Fin C.card) = j := Fin.ext (Nat.mod_eq_of_lt j.2)
      rw [this]
    rw [h1]
    unfold a cycleShift
    rw [← Finset.sum_coe_sort C (fun u => stepShift rule u)]
    exact Equiv.sum_comp e (fun u : C => stepShift rule u.1)
  have hm_step : (evolve rule)^[C.card] w₀ = shift a w₀ := by
    have h := iterate_evolve_on_cycle rule hm e hstep C.card
    simpa [w₀, hsum_m, Nat.mod_self] using h
  have hqm_step : ∀ q : ℕ, (evolve rule)^[q * C.card] w₀ = shift (q • a) w₀ := by
    intro q
    induction q with
    | zero => simp [shift_zero]
    | succ q ih =>
      rw [Nat.succ_mul, Function.iterate_add_apply, hm_step, evolve_iterate_shift, ih, shift_add,
        succ_nsmul, add_comm]
  refine ⟨Nat.mul_pos hm hd_pos, w₀, hw₀_prim, ?_, ?_⟩
  · rw [mul_comm, hqm_step d, addOrderOf_nsmul_eq_zero, shift_zero]
  · intro u hu hlt hfix
    have hrem0 : u % C.card = 0 := by
      have hiter := iterate_evolve_on_cycle rule hm e hstep u
      rw [hfix] at hiter
      have hrel : (shiftSetoid σ n).r (rep (e ⟨u % C.card, Nat.mod_lt _ hm⟩).1) (rep (e ⟨0, hm⟩).1) :=
        ⟨_, hiter.symm⟩
      have hq : (e ⟨u % C.card, Nat.mod_lt _ hm⟩).1 = (e ⟨0, hm⟩).1 := by
        rw [← mk_rep (e ⟨u % C.card, Nat.mod_lt _ hm⟩).1, ← mk_rep (e ⟨0, hm⟩).1]
        exact Quotient.sound hrel
      have hfin := e.injective (Subtype.ext hq)
      exact congrArg Fin.val hfin
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hrem0
    have hq_pos : 0 < q := by nlinarith
    have hq_fix : shift (q • a) w₀ = w₀ := by
      rw [← hqm_step q, mul_comm q C.card, ← hq, hfix]
    have hqa0 : q • a = 0 := (hasSpatialPeriodExactly_iff_shift w₀).mp hw₀_prim (q • a) hq_fix
    have hd_dvd_q : d ∣ q := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hqa0
    have hd_le_q : d ≤ q := Nat.le_of_dvd hq_pos hd_dvd_q
    have : C.card * d ≤ u := by rw [hq]; exact Nat.mul_le_mul_left C.card hd_le_q
    omega

private lemma realizesPeriod_iff_exists_cycle {r n σ : ℕ} [NeZero σ] (rule : Rule r n) (t : ℕ) :
    realizesPeriod σ rule t ↔
      ∃ C : Finset (Necklace σ n), IsNecklaceCycle rule C ∧
        t = C.card * addOrderOf (cycleShift rule C) := by
  constructor
  · rintro ⟨ht_pos, w, hw_prim, hfix, hmin⟩
    have hprim_k : ∀ k : ℕ, hasSpatialPeriodExactly ((evolve rule)^[k] w) :=
      hasSpatialPeriodExactly_iterate_of_periodic rule hw_prim ht_pos hfix
    let u : ℕ → Necklace σ n := fun k => Quotient.mk (shiftSetoid σ n) ⟨(evolve rule)^[k] w, hprim_k k⟩
    have hu_step : ∀ k : ℕ, stepTarget rule (u k) = some (u (k + 1)) := by
      intro k
      have hrel : (shiftSetoid σ n).r (rep (u k)) ⟨(evolve rule)^[k] w, hprim_k k⟩ :=
        Quotient.exact (mk_rep (u k))
      obtain ⟨c, hc⟩ := hrel
      have hrel1 : (shiftSetoid σ n).r (rep (u (k + 1))) ⟨(evolve rule)^[k + 1] w, hprim_k (k + 1)⟩ :=
        Quotient.exact (mk_rep (u (k + 1)))
      obtain ⟨c₁, hc₁⟩ := hrel1
      have hev : evolve rule (rep (u k)).1 = shift (c₁ - c) (rep (u (k + 1))).1 := by
        have h1 : shift c (evolve rule (rep (u k)).1) = shift c₁ (rep (u (k + 1))).1 := by
          rw [← evolve_shift, hc, ← Function.iterate_succ_apply' (evolve rule) k w, hc₁]
        calc evolve rule (rep (u k)).1
            = shift (-c) (shift c (evolve rule (rep (u k)).1)) := by
                rw [shift_add, neg_add_cancel, shift_zero]
          _ = shift (-c) (shift c₁ (rep (u (k + 1))).1) := by rw [h1]
          _ = shift (c₁ - c) (rep (u (k + 1))).1 := by rw [shift_add, sub_eq_add_neg, add_comm]
      have hsr := (stepRule_eq_some_iff rule (u k) (u (k + 1)) (c₁ - c)).mpr hev
      simp [stepTarget, hsr]
    have hu_per : ∀ k : ℕ, u (t + k) = u k := by
      intro k
      exact Quotient.sound ⟨0, by
        simp only [shift_zero]
        rw [add_comm, Function.iterate_add_apply, hfix]⟩
    have hret_nonempty : ∃ m : ℕ, 0 < m ∧ u m = u 0 :=
      ⟨t, ht_pos, by simpa using hu_per 0⟩
    set m := sInf {m : ℕ | 0 < m ∧ u m = u 0}
    obtain ⟨hm_pos, hum⟩ : 0 < m ∧ u m = u 0 := Nat.sInf_mem hret_nonempty
    have hm_le_t : m ≤ t := Nat.sInf_le ⟨ht_pos, by simpa using hu_per 0⟩
    have hu_shift_eq : ∀ {i j : ℕ}, u i = u j → ∀ d : ℕ, u (i + d) = u (j + d) := by
      intro i j hij d
      induction d with
      | zero => simpa using hij
      | succ d ih =>
        have h1 := hu_step (i + d)
        have h2 := hu_step (j + d)
        rw [ih] at h1
        rw [h1] at h2
        simpa [add_assoc] using Option.some.inj h2
    have hu_inj : ∀ i j : Fin m, u i.1 = u j.1 → i = j := by
      intro i j hij
      by_contra hne
      wlog hlt : i.1 < j.1 generalizing i j
      · exact this j i hij.symm (Ne.symm hne) (by omega)
      have h1 : u (i.1 + (t - i.1)) = u (j.1 + (t - i.1)) := hu_shift_eq hij (t - i.1)
      have hi_add : i.1 + (t - i.1) = t := by omega
      have hj_add : j.1 + (t - i.1) = t + (j.1 - i.1) := by omega
      rw [hi_add, hj_add, hu_per (j.1 - i.1)] at h1
      have h0 : u (j.1 - i.1) = u 0 := h1.symm.trans (by simpa using hu_per 0)
      have hle : m ≤ j.1 - i.1 := Nat.sInf_le ⟨by omega, h0⟩
      omega
    let C : Finset (Necklace σ n) := (Finset.univ : Finset (Fin m)).image (fun j => u j.1)
    have hC_card : C.card = m := by
      rw [Finset.card_image_of_injective _ hu_inj, Finset.card_fin]
    have hC_ne : C.Nonempty := Finset.card_pos.mp (by omega)
    let e : Fin C.card ≃ C :=
      (finCongr hC_card).trans
        (Equiv.ofBijective (fun j : Fin m => ⟨u j.1, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
          ⟨fun i j h => hu_inj i j (congrArg Subtype.val h),
           fun ⟨v, hv⟩ => by
             obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hv
             exact ⟨j, rfl⟩⟩)
    have he_val : ∀ j : Fin C.card, (e j).1 = u j.1 := fun _ => rfl
    have he_step : ∀ j : Fin C.card, stepTarget rule (e j).1 =
        some (e ⟨(j.1 + 1) % C.card, Nat.mod_lt _ hC_ne.card_pos⟩).1 := by
      intro j
      rw [he_val, he_val]
      dsimp only
      by_cases hlt : j.1 + 1 < m
      · rw [Nat.mod_eq_of_lt (by omega)]; exact hu_step j.1
      · have heq : j.1 + 1 = m := by omega
        rw [show (j.1 + 1) % C.card = 0 by rw [heq, hC_card, Nat.mod_self], ← hum, ← heq]
        exact hu_step j.1
    have hC_cyc : IsNecklaceCycle rule C := ⟨hC_ne, e, he_step⟩
    refine ⟨C, hC_cyc, ?_⟩
    have hrel0 : (shiftSetoid σ n).r (rep (u 0)) ⟨w, hw_prim⟩ := Quotient.exact (mk_rep (u 0))
    obtain ⟨c₀, hc₀⟩ := hrel0
    change shift c₀ (rep (u 0)).1 = w at hc₀
    have hfix_iff : ∀ k : ℕ, (evolve rule)^[k] w = w ↔ (evolve rule)^[k] (rep (u 0)).1 = (rep (u 0)).1 := by
      intro k
      constructor
      · intro hk
        have h1 : shift c₀ ((evolve rule)^[k] (rep (u 0)).1) = shift c₀ (rep (u 0)).1 := by
          rw [← evolve_iterate_shift, hc₀, hk]
        calc (evolve rule)^[k] (rep (u 0)).1
            = shift (-c₀) (shift c₀ ((evolve rule)^[k] (rep (u 0)).1)) := by
                rw [shift_add, neg_add_cancel, shift_zero]
          _ = shift (-c₀) (shift c₀ (rep (u 0)).1) := by rw [h1]
          _ = (rep (u 0)).1 := by rw [shift_add, neg_add_cancel, shift_zero]
      · intro hk
        rw [← hc₀, evolve_iterate_shift, hk]
    have hrep0_eq : (rep (e ⟨0, hC_ne.card_pos⟩).1).1 = (rep (u 0)).1 := by
      rw [he_val]
    have hsum_m : (∑ j ∈ Finset.range C.card, stepShift rule (e ⟨j % C.card, Nat.mod_lt _ hC_ne.card_pos⟩).1) =
        cycleShift rule C := by
      have h1 : (∑ j ∈ Finset.range C.card, stepShift rule (e ⟨j % C.card, Nat.mod_lt _ hC_ne.card_pos⟩).1) =
          ∑ j : Fin C.card, stepShift rule (e j).1 := by
        rw [← Fin.sum_univ_eq_sum_range (fun j => stepShift rule (e ⟨j % C.card, Nat.mod_lt _ hC_ne.card_pos⟩).1)]
        refine Finset.sum_congr rfl fun j _ => ?_
        have : (⟨j.1 % C.card, Nat.mod_lt _ hC_ne.card_pos⟩ : Fin C.card) = j := Fin.ext (Nat.mod_eq_of_lt j.2)
        rw [this]
      rw [h1]
      unfold cycleShift
      rw [← Finset.sum_coe_sort C (fun v => stepShift rule v)]
      exact Equiv.sum_comp e (fun v : C => stepShift rule v.1)
    have hm_step : (evolve rule)^[C.card] (rep (u 0)).1 = shift (cycleShift rule C) (rep (u 0)).1 := by
      have h := iterate_evolve_on_cycle rule hC_ne.card_pos e he_step C.card
      simpa [hrep0_eq, hsum_m, Nat.mod_self] using h
    have hqm : ∀ k : ℕ, (evolve rule)^[k * C.card] (rep (u 0)).1 =
        shift (k • cycleShift rule C) (rep (u 0)).1 := by
      intro k
      induction k with
      | zero => simp [shift_zero]
      | succ k ih =>
        rw [Nat.succ_mul, Function.iterate_add_apply, hm_step, evolve_iterate_shift, ih, shift_add,
          succ_nsmul, add_comm]
    set t' := C.card * addOrderOf (cycleShift rule C)
    have ht'_pos : 0 < t' :=
      Nat.mul_pos hC_ne.card_pos (addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite _))
    have ht'_fix : (evolve rule)^[t'] (rep (u 0)).1 = (rep (u 0)).1 := by
      rw [show t' = addOrderOf (cycleShift rule C) * C.card by ring, hqm,
        addOrderOf_nsmul_eq_zero, shift_zero]
    have ht'_le_t : t' ≤ t := by
      have hfix0 : (evolve rule)^[t] (rep (u 0)).1 = (rep (u 0)).1 := (hfix_iff t).mp hfix
      have hrem0 : t % C.card = 0 := by
        have hiter := iterate_evolve_on_cycle rule hC_ne.card_pos e he_step t
        rw [hrep0_eq, hfix0] at hiter
        have hrel : (shiftSetoid σ n).r (rep (e ⟨t % C.card, Nat.mod_lt _ hC_ne.card_pos⟩).1) (rep (u 0)) :=
          ⟨_, hiter.symm⟩
        have hq : (e ⟨t % C.card, Nat.mod_lt _ hC_ne.card_pos⟩).1 = (e ⟨0, hC_ne.card_pos⟩).1 := by
          rw [← mk_rep (e ⟨t % C.card, Nat.mod_lt _ hC_ne.card_pos⟩).1, he_val ⟨0, hC_ne.card_pos⟩,
            ← mk_rep (u 0)]
          exact Quotient.sound hrel
        exact congrArg Fin.val (e.injective (Subtype.ext hq))
      obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hrem0
      have hq_pos : 0 < q := by nlinarith [hC_ne.card_pos]
      have hqa0 : q • cycleShift rule C = 0 := by
        apply (hasSpatialPeriodExactly_iff_shift (rep (u 0)).1).mp (rep (u 0)).2
        rw [← hqm q, mul_comm q C.card, ← hq, hfix0]
      have hd_le_q : addOrderOf (cycleShift rule C) ≤ q :=
        Nat.le_of_dvd hq_pos (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hqa0)
      rw [hq]
      exact Nat.mul_le_mul_left C.card hd_le_q
    have ht_le_t' : t ≤ t' := by
      by_contra hlt
      push Not at hlt
      exact hmin t' ht'_pos hlt ((hfix_iff t').mpr ht'_fix)
    omega
  · rintro ⟨C, hC, rfl⟩
    exact cycle_realizes_period rule hC

private lemma disjoint_of_isNecklaceCycle_ne {r n σ : ℕ} (rule : Rule r n)
    {C₁ C₂ : Finset (Necklace σ n)} (h₁ : IsNecklaceCycle rule C₁) (h₂ : IsNecklaceCycle rule C₂)
    (hne : C₁ ≠ C₂) : Disjoint C₁ C₂ := by
  rw [Finset.disjoint_left]
  intro u hu₁ hu₂
  apply hne
  obtain ⟨hne₁, e₁, hs₁⟩ := h₁
  obtain ⟨hne₂, e₂, hs₂⟩ := h₂
  -- Starting from u, iterating stepTarget generates all of C₁ and all of C₂
  have hgen : ∀ (C : Finset (Necklace σ n)) (hneC : C.Nonempty) (e : Fin C.card ≃ C)
      (_ : ∀ j : Fin C.card, stepTarget rule (e j).1 =
        some (e ⟨(j.1 + 1) % C.card, Nat.mod_lt _ hneC.card_pos⟩).1)
      (u₀ : C) (v : Necklace σ n),
      v ∈ C ↔ ∃ k : ℕ, (Option.bind · (stepTarget rule))^[k] (some u₀.1) = some v := by
    intro C hneC e hs u₀ v
    let j₀ := e.symm u₀
    have hiter : ∀ k : ℕ, (Option.bind · (stepTarget rule))^[k] (some u₀.1) =
        some (e ⟨(j₀.1 + k) % C.card, Nat.mod_lt _ hneC.card_pos⟩).1 := by
      intro k
      induction k with
      | zero =>
        simp [j₀, Nat.mod_eq_of_lt j₀.2]
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih]
        dsimp
        rw [hs ⟨(j₀.1 + k) % C.card, Nat.mod_lt _ hneC.card_pos⟩]
        congr 2
        apply Subtype.ext
        congr 1
        apply congrArg e
        apply Fin.ext
        dsimp
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
    constructor
    · intro hv
      let j₁ := e.symm ⟨v, hv⟩
      let k := (C.card + j₁.1 - j₀.1) % C.card
      refine ⟨k, ?_⟩
      rw [hiter k]
      congr 1
      have hmod : (j₀.1 + k) % C.card = j₁.1 := by
        have hk : j₀.1 + (C.card + j₁.1 - j₀.1) = C.card + j₁.1 := by omega
        calc (j₀.1 + k) % C.card
            = (j₀.1 + (C.card + j₁.1 - j₀.1)) % C.card := by
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          _ = (C.card + j₁.1) % C.card := by rw [hk]
          _ = j₁.1 % C.card := Nat.add_mod_left C.card j₁.1
          _ = j₁.1 := Nat.mod_eq_of_lt j₁.2
      have hfin : (⟨(j₀.1 + k) % C.card, Nat.mod_lt _ hneC.card_pos⟩ : Fin C.card) = j₁ :=
        Fin.ext hmod
      rw [hfin]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨v, hv⟩)
    · rintro ⟨k, hk⟩
      rw [hiter k] at hk
      have hv := Option.some.inj hk
      rw [← hv]
      exact (e ⟨(j₀.1 + k) % C.card, Nat.mod_lt _ hneC.card_pos⟩).2
  ext v
  rw [hgen C₁ hne₁ e₁ hs₁ ⟨u, hu₁⟩ v, hgen C₂ hne₂ e₂ hs₂ ⟨u, hu₂⟩ v]

private noncomputable def LongCycles {r n σ : ℕ} [NeZero σ] (rule : Rule r n) (thresh : ℝ) :
    Finset (Finset (Necklace σ n)) :=
  (Finset.univ : Finset (Finset (Necklace σ n))).filter (fun C =>
    IsNecklaceCycle rule C ∧ thresh < ((C.card * addOrderOf (cycleShift rule C) : ℕ) : ℝ))

private lemma realizesPeriod_bddAbove {r n σ : ℕ} [NeZero σ] (rule : Rule r n) :
    BddAbove {t : ℕ | realizesPeriod σ rule t} := by
  refine ⟨Fintype.card (Necklace σ n) * σ, fun t ht => ?_⟩
  obtain ⟨C, _, rfl⟩ := (realizesPeriod_iff_exists_cycle rule t).mp ht
  have hC_le : C.card ≤ Fintype.card (Necklace σ n) := Finset.card_le_univ C
  have ha_le : addOrderOf (cycleShift rule C) ≤ σ := by
    have hdvd : addOrderOf (cycleShift rule C) ∣ Fintype.card (ZMod σ) := addOrderOf_dvd_card
    rw [ZMod.card] at hdvd
    exact Nat.le_of_dvd (NeZero.pos σ) hdvd
  exact Nat.mul_le_mul hC_le ha_le

private lemma longestPeriod_le_iff_longCycles_empty {r n σ : ℕ} [NeZero σ] (rule : Rule r n)
    {x : ℝ} (hx : 0 < x) (hn : 1 ≤ n) :
    (longestPeriod σ rule : ℝ) / (n : ℝ) ^ ((σ : ℝ) / 2) ≤ x ↔
      (LongCycles (σ := σ) rule (x * (n : ℝ) ^ ((σ : ℝ) / 2))).card = 0 := by
  have hsn_pos : (0 : ℝ) < (n : ℝ) ^ ((σ : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  rw [div_le_iff₀ hsn_pos, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  set S := {t : ℕ | realizesPeriod σ rule t}
  have hbdd : BddAbove S := realizesPeriod_bddAbove rule
  constructor
  · intro hle C hC
    simp only [LongCycles, Finset.mem_filter, Finset.mem_univ, true_and] at hC
    have hmem : C.card * addOrderOf (cycleShift rule C) ∈ S :=
      (realizesPeriod_iff_exists_cycle rule _).mpr ⟨C, hC.1, rfl⟩
    have hle_sup : C.card * addOrderOf (cycleShift rule C) ≤ longestPeriod σ rule :=
      le_csSup hbdd hmem
    have hle_cast : ((C.card * addOrderOf (cycleShift rule C) : ℕ) : ℝ) ≤
        (longestPeriod σ rule : ℝ) := by exact_mod_cast hle_sup
    linarith [hC.2]
  · intro hempty
    by_cases hSne : S.Nonempty
    · have hmem : longestPeriod σ rule ∈ S := Nat.sSup_mem hSne hbdd
      obtain ⟨C, hC, heq⟩ := (realizesPeriod_iff_exists_cycle rule _).mp hmem
      have hnot := hempty C
      simp only [LongCycles, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hnot
      rw [heq]
      exact hnot hC
    · rw [Set.not_nonempty_iff_eq_empty] at hSne
      have h0 : longestPeriod σ rule = 0 := by simp [longestPeriod, S, hSne]
      rw [h0, Nat.cast_zero]
      exact mul_nonneg (le_of_lt hx) (le_of_lt hsn_pos)

/-! #### Exact `k`-th binomial moment identity via rooted tuple double-counting -/

private lemma card_fun_restrict_eq {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (W : α ↪ β) (g : α → γ) :
    Fintype.card {f : β → γ // ∀ q : α, f (W q) = g q} *
      (Fintype.card γ) ^ (Fintype.card α) = Fintype.card (β → γ) := by
  let e : {f : β → γ // ∀ q : α, f (W q) = g q} × (α → γ) ≃ (β → γ) :=
    { toFun := fun p y => if hy : ∃ q : α, W q = y then p.2 hy.choose else p.1.1 y
      invFun := fun F =>
        (⟨fun y => if hy : ∃ q : α, W q = y then g hy.choose else F y, fun q => by
          dsimp only
          have hex : ∃ q' : α, W q' = W q := ⟨q, rfl⟩
          rw [dif_pos hex]
          have : hex.choose = q := W.injective hex.choose_spec
          rw [this]⟩,
         fun q => F (W q))
      left_inv := fun ⟨⟨f, hf⟩, h⟩ => by
        refine Prod.ext (Subtype.ext (funext fun y => ?_)) (funext fun q => ?_)
        · dsimp
          split_ifs with hy
          · rw [← hf hy.choose, hy.choose_spec]
          · rfl
        · dsimp
          have hex : ∃ q' : α, W q' = W q := ⟨q, rfl⟩
          rw [dif_pos hex]
          have : hex.choose = q := W.injective hex.choose_spec
          rw [this]
      right_inv := fun F => by
        funext y
        dsimp
        split_ifs with hy
        · rw [hy.choose_spec]
        · rfl }
  have hcard := Fintype.card_congr e
  rw [Fintype.card_prod, Fintype.card_fun] at hcard
  exact hcard

private lemma card_sum_eq_zmod {σ m : ℕ} [NeZero σ] (hm : 0 < m) (a : ZMod σ) :
    ((Finset.univ : Finset (Fin m → ZMod σ)).filter (fun f => ∑ j : Fin m, f j = a)).card =
      σ ^ (m - 1) := by
  cases m with
  | zero => omega
  | succ m =>
    simp only [Nat.add_sub_cancel]
    let e : (Fin m → ZMod σ) ≃ {f : Fin (m + 1) → ZMod σ // ∑ j : Fin (m + 1), f j = a} :=
      { toFun := fun g =>
          ⟨Fin.snoc g (a - ∑ j : Fin m, g j), by
            rw [Fin.sum_univ_castSucc]
            simp only [Fin.snoc_castSucc, Fin.snoc_last]
            ring⟩
        invFun := fun f j => f.1 j.castSucc
        left_inv := fun g => by funext j; simp
        right_inv := fun ⟨f, hf⟩ => by
          refine Subtype.ext (funext fun j => ?_)
          refine Fin.lastCases ?_ ?_ j
          · simp only [Fin.snoc_last]
            rw [Fin.sum_univ_castSucc] at hf
            exact (eq_sub_of_add_eq' hf).symm
          · intro i; simp }
    rw [← Fintype.card_subtype, ← Fintype.card_congr e, Fintype.card_fun, ZMod.card,
      Fintype.card_fin]

private noncomputable def validParams (σ k n : ℕ) [NeZero σ] (thresh : ℝ) :
    Finset ((Fin k → ℕ) × (Fin k → ZMod σ)) :=
  let N := Fintype.card (Necklace σ n)
  let MBox : Finset (Fin k → ℕ) :=
    (Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 N)).filter (fun m => ∑ i, m i ≤ N)
  (MBox ×ˢ (Finset.univ : Finset (Fin k → ZMod σ))).filter (fun p =>
    ∀ i : Fin k, thresh < ((p.1 i * addOrderOf (p.2 i) : ℕ) : ℝ))

private def succSigma {k : ℕ} (m : Fin k → ℕ) (hm : ∀ i, 0 < m i)
    (p : (i : Fin k) × Fin (m i)) : (i : Fin k) × Fin (m i) :=
  ⟨p.1, ⟨(p.2.1 + 1) % m p.1, Nat.mod_lt _ (hm p.1)⟩⟩

private def RealizesTuple {r n σ k : ℕ} (rule : Rule r n) (m : Fin k → ℕ) (hm : ∀ i, 0 < m i)
    (a : Fin k → ZMod σ) (u : ((i : Fin k) × Fin (m i)) ↪ Necklace σ n) : Prop :=
  (∀ p : (i : Fin k) × Fin (m i), stepTarget rule (u p) = some (u (succSigma m hm p))) ∧
    ∀ i : Fin k, ∑ j : Fin (m i), stepShift rule (u ⟨i, j⟩) = a i

private lemma rule_prob_realizesTuple {r n σ k : ℕ} [NeZero σ] (hσr : σ ≤ r) (hn : 1 ≤ n)
    (m : Fin k → ℕ) (hm : ∀ i, 0 < m i) (a : Fin k → ZMod σ)
    (u : ((i : Fin k) × Fin (m i)) ↪ Necklace σ n) :
    (((Finset.univ : Finset (Rule r n)).filter (fun rule => RealizesTuple rule m hm a u)).card : ℝ) /
      (Fintype.card (Rule r n) : ℝ) =
      ((σ : ℝ)⁻¹) ^ k * ((σ : ℝ) / (n : ℝ) ^ σ) ^ (∑ i : Fin k, m i) := by
  let I := (i : Fin k) × Fin (m i)
  let BSet : Finset (I → ZMod σ) :=
    (Finset.univ : Finset (I → ZMod σ)).filter (fun b => ∀ i : Fin k, ∑ j : Fin (m i), b ⟨i, j⟩ = a i)
  let W : I × ZMod σ ↪ (Fin r → Fin n) :=
    ⟨fun q => window (r := r) (rep (u q.1)).1 q.2, by
      rintro ⟨p₁, pos₁⟩ ⟨p₂, pos₂⟩ h
      have hp := @window_rep_injective r n σ _ hσr (u p₁, pos₁) (u p₂, pos₂) h
      exact Prod.ext (u.injective (Prod.mk.inj hp).1) (Prod.mk.inj hp).2⟩
  let RSet (b : I → ZMod σ) : Finset (Rule r n) :=
    (Finset.univ : Finset (Rule r n)).filter (fun rule =>
      ∀ q : I × ZMod σ, rule (W q) = shift (b q.1) (rep (u (succSigma m hm q.1))).1 q.2)
  have hpart : (Finset.univ : Finset (Rule r n)).filter (fun rule => RealizesTuple rule m hm a u) =
      BSet.biUnion RSet := by
    ext rule
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, BSet, RSet]
    constructor
    · rintro ⟨htgt, hsh⟩
      refine ⟨fun p => stepShift rule (u p), hsh, ?_⟩
      rintro ⟨p, pos⟩
      have h1 := (stepTarget_eq_some_iff rule (u p) (u (succSigma m hm p))).mp (htgt p)
      exact congrFun h1 pos
    · rintro ⟨b, hb_sum, hrule⟩
      have hsr : ∀ p : I, stepRule rule (u p) = some (u (succSigma m hm p), b p) := fun p =>
        (stepRule_eq_some_iff rule (u p) (u (succSigma m hm p)) (b p)).mpr
          (funext fun pos => hrule (p, pos))
      refine ⟨fun p => by simp [stepTarget, hsr p], fun i => ?_⟩
      have hsh_eq : ∀ j : Fin (m i), stepShift rule (u ⟨i, j⟩) = b ⟨i, j⟩ := fun j => by
        simp [stepShift, hsr ⟨i, j⟩]
      simp_rw [hsh_eq]
      exact hb_sum i
  have hdisj : Set.PairwiseDisjoint (BSet : Set (I → ZMod σ)) RSet := by
    intro b₁ _ b₂ _ hne
    change Disjoint (RSet b₁) (RSet b₂)
    rw [Finset.disjoint_left]
    intro rule hr₁ hr₂
    apply hne
    funext p
    simp only [RSet, Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
    have h1 := (stepRule_eq_some_iff rule (u p) (u (succSigma m hm p)) (b₁ p)).mpr
      (funext fun pos => hr₁ (p, pos))
    have h2 := (stepRule_eq_some_iff rule (u p) (u (succSigma m hm p)) (b₂ p)).mpr
      (funext fun pos => hr₂ (p, pos))
    rw [h1] at h2
    exact (Prod.mk.inj (Option.some.inj h2)).2
  have hcard_R : ∀ b : I → ZMod σ,
      ((RSet b).card : ℝ) / (Fintype.card (Rule r n) : ℝ) =
        (((n : ℝ) ^ σ)⁻¹) ^ (∑ i : Fin k, m i) := by
    intro b
    have hmul := card_fun_restrict_eq W (fun q : I × ZMod σ =>
      shift (b q.1) (rep (u (succSigma m hm q.1))).1 q.2)
    have hcard_dom : Fintype.card (I × ZMod σ) = (∑ i : Fin k, m i) * σ := by
      rw [Fintype.card_prod, Fintype.card_sigma, ZMod.card]
      simp
    have hcast : ((RSet b).card : ℝ) * ((n : ℝ) ^ ((∑ i : Fin k, m i) * σ)) =
        (Fintype.card (Rule r n) : ℝ) := by
      have hmul_nat : (RSet b).card * n ^ ((∑ i : Fin k, m i) * σ) = Fintype.card (Rule r n) := by
        rw [Fintype.card_fin, hcard_dom] at hmul
        have hsub : (RSet b).card =
            Fintype.card {f : Rule r n // ∀ q : I × ZMod σ,
              f (W q) = shift (b q.1) (rep (u (succSigma m hm q.1))).1 q.2} := by
          rw [Fintype.card_subtype]
        rw [hsub]
        convert hmul
      exact_mod_cast hmul_nat
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hcard_rule_pos : (0 : ℝ) < (Fintype.card (Rule r n) : ℝ) := by
      have : 0 < Fintype.card (Rule r n) := by
        rw [Fintype.card_fun, Fintype.card_fin]
        exact pow_pos (by omega) _
      exact_mod_cast this
    have hpow_pos : (0 : ℝ) < (n : ℝ) ^ ((∑ i : Fin k, m i) * σ) := pow_pos hn_pos _
    rw [div_eq_iff (ne_of_gt hcard_rule_pos)]
    have hpow_eq : (((n : ℝ) ^ σ)⁻¹) ^ (∑ i : Fin k, m i) =
        ((n : ℝ) ^ ((∑ i : Fin k, m i) * σ))⁻¹ := by
      rw [← inv_pow, ← pow_mul, mul_comm σ]
      exact inv_pow (n : ℝ) _
    rw [hpow_eq, ← hcast, mul_comm ((RSet b).card : ℝ), ← mul_assoc,
      inv_mul_cancel₀ (ne_of_gt hpow_pos), one_mul]
  have hBSet_card : BSet.card = ∏ i : Fin k, σ ^ (m i - 1) := by
    let eB : {b : I → ZMod σ // ∀ i : Fin k, ∑ j : Fin (m i), b ⟨i, j⟩ = a i} ≃
        ((i : Fin k) → {f : Fin (m i) → ZMod σ // ∑ j : Fin (m i), f j = a i}) :=
      { toFun := fun b i => ⟨fun j => b.1 ⟨i, j⟩, b.2 i⟩
        invFun := fun g => ⟨fun p => (g p.1).1 p.2, fun i => (g i).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h1 : BSet.card = Fintype.card {b : I → ZMod σ // ∀ i : Fin k, ∑ j : Fin (m i), b ⟨i, j⟩ = a i} :=
      (Fintype.card_subtype _).symm
    rw [h1, Fintype.card_congr eB, Fintype.card_pi]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fintype.card_subtype]
    exact card_sum_eq_zmod (hm i) (a i)
  rw [hpart, Finset.card_biUnion hdisj, Nat.cast_sum, Finset.sum_div]
  have hsum : (∑ b ∈ BSet, ((RSet b).card : ℝ) / (Fintype.card (Rule r n) : ℝ)) =
      (BSet.card : ℝ) * (((n : ℝ) ^ σ)⁻¹) ^ (∑ i : Fin k, m i) := by
    simp_rw [hcard_R]
    simp
  rw [hsum, hBSet_card]
  have hσ_pos : (0 : ℝ) < (σ : ℝ) := by exact_mod_cast NeZero.pos σ
  have hprod_σ : ((∏ i : Fin k, σ ^ (m i - 1) : ℕ) : ℝ) =
      ((σ : ℝ)⁻¹) ^ k * (σ : ℝ) ^ (∑ i : Fin k, m i) := by
    rw [Nat.cast_prod]
    have hpow : (σ : ℝ) ^ k * ∏ i : Fin k, ((σ ^ (m i - 1) : ℕ) : ℝ) =
        (σ : ℝ) ^ (∑ i : Fin k, m i) := by
      have hk : (σ : ℝ) ^ k = ∏ _i : Fin k, (σ : ℝ) := by simp
      rw [hk, ← Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Nat.cast_pow, ← pow_succ', Nat.sub_add_cancel (hm i)]
    calc ∏ i : Fin k, ((σ ^ (m i - 1) : ℕ) : ℝ)
        = ((σ : ℝ)⁻¹) ^ k * ((σ : ℝ) ^ k * ∏ i : Fin k, ((σ ^ (m i - 1) : ℕ) : ℝ)) := by
            rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ (ne_of_gt hσ_pos), one_pow, one_mul]
      _ = ((σ : ℝ)⁻¹) ^ k * (σ : ℝ) ^ (∑ i : Fin k, m i) := by rw [hpow]
  rw [hprod_σ, mul_assoc, ← mul_pow, div_eq_mul_inv]

private lemma choose_mul_factorial_eq_sum_tuples {r n σ k : ℕ} [NeZero σ] (rule : Rule r n)
    (thresh : ℝ) :
    (((LongCycles (σ := σ) rule thresh).card.choose k : ℕ) : ℝ) * (k.factorial : ℝ) =
      ∑ p ∈ validParams σ k n thresh,
        (∏ i : Fin k, ((p.1 i : ℝ)⁻¹)) *
          if hm : ∀ i, 0 < p.1 i then
            (((Finset.univ : Finset (((i : Fin k) × Fin (p.1 i)) ↪ Necklace σ n)).filter
              (fun u => RealizesTuple rule p.1 hm p.2 u)).card : ℝ)
          else 0 := by
  -- Both sides count Fin k ↪ LongCycles rule thresh, weighted by 1
  have hlhs : (((LongCycles (σ := σ) rule thresh).card.choose k : ℕ) : ℝ) * (k.factorial : ℝ) =
      (Fintype.card (Fin k ↪ LongCycles (σ := σ) rule thresh) : ℝ) := by
    rw [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin,
      Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
    push_cast; rfl
  rw [hlhs]
  -- Partition each validParams term by the induced embedding ψ : Fin k ↪ LongCycles rule thresh
  have hfiber : ∀ ψ : Fin k ↪ LongCycles rule thresh,
      let m : Fin k → ℕ := fun i => (ψ i).1.card
      let a : Fin k → ZMod σ := fun i => cycleShift rule (ψ i).1
      have hp : (m, a) ∈ validParams σ k n thresh := by
        simp only [validParams, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
          Finset.mem_Icc, Finset.mem_univ, and_true]
        have hdisj : Set.PairwiseDisjoint (Set.univ : Set (Fin k)) (fun i => (ψ i).1) := by
          intro i _ j _ hij
          have hne : (ψ i).1 ≠ (ψ j).1 := fun h => hij (ψ.injective (Subtype.ext h))
          have hi := (Finset.mem_filter.mp (ψ i).2).2.1
          have hj := (Finset.mem_filter.mp (ψ j).2).2.1
          exact disjoint_of_isNecklaceCycle_ne rule hi hj hne
        have hsum_le : ∑ i : Fin k, (ψ i).1.card ≤ Fintype.card (Necklace σ n) := by
          rw [← Finset.card_biUnion (fun i _ j _ hij => hdisj (Set.mem_univ i) (Set.mem_univ j) hij)]
          exact Finset.card_le_univ _
        refine ⟨⟨fun i => ⟨(Finset.mem_filter.mp (ψ i).2).2.1.1.card_pos,
            Finset.card_le_univ _⟩, hsum_le⟩, fun i => (Finset.mem_filter.mp (ψ i).2).2.2⟩
      have hm : ∀ i, 0 < m i := fun i => (Finset.mem_filter.mp (ψ i).2).2.1.1.card_pos
      ((Finset.univ : Finset (((i : Fin k) × Fin (m i)) ↪ Necklace σ n)).filter
        (fun u => RealizesTuple rule m hm a u ∧
          ∀ i : Fin k, (Finset.univ : Finset (Fin (m i))).image (fun j => u ⟨i, j⟩) = (ψ i).1)).card =
        ∏ i : Fin k, m i := by
    intro ψ m a hp hm
    -- Bijection between starting vertices (i : Fin k) → (ψ i).1 and embeddings u
    -- For each i, given start u₀ ∈ (ψ i).1, iterate stepTarget rule j times to get u ⟨i, j⟩
    have hnext : ∀ (i : Fin k) (u₀ : (ψ i).1) (j : ℕ),
        ∃! v : (ψ i).1, (Option.bind · (stepTarget rule))^[j] (some u₀.1) = some v.1 := by
      intro i u₀ j
      obtain ⟨hne, e, hs⟩ := (Finset.mem_filter.mp (ψ i).2).2.1
      let j₀ := e.symm u₀
      have hiter : ∀ t : ℕ, (Option.bind · (stepTarget rule))^[t] (some u₀.1) =
          some (e ⟨(j₀.1 + t) % (ψ i).1.card, Nat.mod_lt _ hne.card_pos⟩).1 := by
        intro t
        induction t with
        | zero => simp [j₀, Nat.mod_eq_of_lt j₀.2]
        | succ t ih =>
          rw [Function.iterate_succ_apply', ih]
          dsimp
          rw [hs ⟨(j₀.1 + t) % (ψ i).1.card, Nat.mod_lt _ hne.card_pos⟩]
          congr 2; apply Subtype.ext; congr 1; apply congrArg e; apply Fin.ext; dsimp
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
      refine ⟨e ⟨(j₀.1 + j) % (ψ i).1.card, Nat.mod_lt _ hne.card_pos⟩, hiter j, fun v hv => ?_⟩
      rw [hiter j] at hv
      exact Subtype.ext (Option.some.inj hv).symm
    let buildFn (starts : (i : Fin k) → (ψ i).1) (q : (i : Fin k) × Fin (m i)) : Necklace σ n :=
      ((hnext q.1 (starts q.1) q.2.1).choose).1
    have hbuild_spec : ∀ starts (i : Fin k) (j : Fin (m i)),
        (Option.bind · (stepTarget rule))^[j.1] (some (starts i).1) = some (buildFn starts ⟨i, j⟩) :=
      fun starts i j => (hnext i (starts i) j.1).choose_spec.1
    have hbuild_mem : ∀ starts (i : Fin k) (j : Fin (m i)), buildFn starts ⟨i, j⟩ ∈ (ψ i).1 :=
      fun starts i j => ((hnext i (starts i) j.1).choose).2
    have hbuild_inj : ∀ starts, Function.Injective (buildFn starts) := by
      intro starts ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
      have hi : i₁ = i₂ := by
        by_contra hne
        have hdisj := disjoint_of_isNecklaceCycle_ne rule
          (Finset.mem_filter.mp (ψ i₁).2).2.1 (Finset.mem_filter.mp (ψ i₂).2).2.1
          (fun h => hne (ψ.injective (Subtype.ext h)))
        have h1 := hbuild_mem starts i₁ j₁
        have h2 := hbuild_mem starts i₂ j₂
        rw [heq] at h1
        exact Finset.disjoint_left.mp hdisj h1 h2
      subst hi
      -- Within cycle ψ i₁, buildFn starts ⟨i₁, j⟩ is injective in j : Fin (m i₁)
      obtain ⟨hne, e, hs⟩ := (Finset.mem_filter.mp (ψ i₁).2).2.1
      let j₀ := e.symm (starts i₁)
      have hiter : ∀ t : ℕ, (Option.bind · (stepTarget rule))^[t] (some (starts i₁).1) =
          some (e ⟨(j₀.1 + t) % m i₁, Nat.mod_lt _ hne.card_pos⟩).1 := by
        intro t
        induction t with
        | zero => simp [j₀, m, Nat.mod_eq_of_lt j₀.2]
        | succ t ih =>
          rw [Function.iterate_succ_apply', ih]
          dsimp
          rw [hs ⟨(j₀.1 + t) % m i₁, Nat.mod_lt _ hne.card_pos⟩]
          congr 2; apply Subtype.ext; congr 1; apply congrArg e; apply Fin.ext; dsimp
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
      have h1 := (hiter j₁.1).symm.trans (hbuild_spec starts i₁ j₁)
      have h2 := (hiter j₂.1).symm.trans (hbuild_spec starts i₁ j₂)
      rw [heq] at h1
      have h3 := e.injective (Subtype.ext (Option.some.inj (h1.trans h2.symm)))
      have hmod : (j₀.1 + j₁.1) % m i₁ = (j₀.1 + j₂.1) % m i₁ := congrArg Fin.val h3
      have hj : j₁.1 = j₂.1 := by
        have h1lt : j₁.1 < (ψ i₁).1.card := j₁.2
        have h2lt : j₂.1 < (ψ i₁).1.card := j₂.2
        have h0lt : j₀.1 < (ψ i₁).1.card := j₀.2
        change (j₀.1 + j₁.1) % (ψ i₁).1.card = (j₀.1 + j₂.1) % (ψ i₁).1.card at hmod
        have hm1 : (j₀.1 + j₁.1) % (ψ i₁).1.card =
            if j₀.1 + j₁.1 < (ψ i₁).1.card then j₀.1 + j₁.1 else j₀.1 + j₁.1 - (ψ i₁).1.card := by
          split_ifs with h
          · exact Nat.mod_eq_of_lt h
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have hm2 : (j₀.1 + j₂.1) % (ψ i₁).1.card =
            if j₀.1 + j₂.1 < (ψ i₁).1.card then j₀.1 + j₂.1 else j₀.1 + j₂.1 - (ψ i₁).1.card := by
          split_ifs with h
          · exact Nat.mod_eq_of_lt h
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hm1, hm2] at hmod
        split_ifs at hmod <;> omega
      exact Sigma.ext rfl (heq_of_eq (Fin.ext hj))
    have hbuild_img : ∀ starts (i : Fin k),
        (Finset.univ : Finset (Fin (m i))).image (fun j => buildFn starts ⟨i, j⟩) = (ψ i).1 := by
      intro starts i
      refine Finset.eq_of_subset_of_card_le (fun v hv => by
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hv; exact hbuild_mem starts i j) ?_
      rw [Finset.card_image_of_injective _ (fun j₁ j₂ h => by
        have := hbuild_inj starts h; exact eq_of_heq (Sigma.mk.inj this).2), Finset.card_fin]
    have hbuild_real : ∀ starts, RealizesTuple rule m hm a ⟨buildFn starts, hbuild_inj starts⟩ := by
      intro starts
      refine ⟨?_, ?_⟩
      · rintro ⟨i, j⟩
        dsimp [succSigma]
        obtain ⟨hne, e, hs⟩ := (Finset.mem_filter.mp (ψ i).2).2.1
        let j₀ := e.symm (starts i)
        have hiter : ∀ t : ℕ, (Option.bind · (stepTarget rule))^[t] (some (starts i).1) =
            some (e ⟨(j₀.1 + t) % m i, Nat.mod_lt _ hne.card_pos⟩).1 := by
          intro t
          induction t with
          | zero => simp [j₀, m, Nat.mod_eq_of_lt j₀.2]
          | succ t ih =>
            rw [Function.iterate_succ_apply', ih]
            dsimp
            rw [hs ⟨(j₀.1 + t) % m i, Nat.mod_lt _ hne.card_pos⟩]
            congr 2; apply Subtype.ext; congr 1; apply congrArg e; apply Fin.ext; dsimp
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
        have hcur : buildFn starts ⟨i, j⟩ = (e ⟨(j₀.1 + j.1) % m i, Nat.mod_lt _ hne.card_pos⟩).1 :=
          Option.some.inj ((hbuild_spec starts i j).symm.trans (hiter j.1))
        have hnxt : buildFn starts ⟨i, ⟨(j.1 + 1) % m i, Nat.mod_lt _ (hm i)⟩⟩ =
            (e ⟨(j₀.1 + (j.1 + 1) % m i) % m i, Nat.mod_lt _ hne.card_pos⟩).1 :=
          Option.some.inj ((hbuild_spec starts i ⟨(j.1 + 1) % m i, Nat.mod_lt _ (hm i)⟩).symm.trans
            (hiter ((j.1 + 1) % m i)))
        rw [hcur, hnxt, hs]
        congr 2; apply Subtype.ext; congr 1; apply congrArg e; apply Fin.ext; dsimp [m]
        simp only [Nat.add_mod_mod, Nat.mod_add_mod, add_assoc]
      · intro i
        have himg := hbuild_img starts i
        dsimp [a, cycleShift]
        rw [← himg, Finset.sum_image (fun j₁ _ j₂ _ h => by
          have := hbuild_inj starts h; exact eq_of_heq (Sigma.mk.inj this).2)]
    let eFib : ((i : Fin k) → (ψ i).1) ≃
        {u : ((i : Fin k) × Fin (m i)) ↪ Necklace σ n // RealizesTuple rule m hm a u ∧
          ∀ i : Fin k, (Finset.univ : Finset (Fin (m i))).image (fun j => u ⟨i, j⟩) = (ψ i).1} :=
      { toFun := fun starts => ⟨⟨buildFn starts, hbuild_inj starts⟩, hbuild_real starts, hbuild_img starts⟩
        invFun := fun u i => ⟨u.1 ⟨i, ⟨0, hm i⟩⟩, by
          rw [← u.2.2 i]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
        left_inv := fun starts => by
          funext i
          apply Subtype.ext
          dsimp
          exact Option.some.inj (hbuild_spec starts i ⟨0, hm i⟩).symm
        right_inv := fun ⟨u, ⟨htgt, _⟩, himg⟩ => by
          refine Subtype.ext (Function.Embedding.ext fun ⟨i, j⟩ => ?_)
          dsimp
          have hu_iter : ∀ t : ℕ, (ht : t < m i) →
              (Option.bind · (stepTarget rule))^[t] (some (u ⟨i, ⟨0, hm i⟩⟩)) = some (u ⟨i, ⟨t, ht⟩⟩) := by
            intro t
            induction t with
            | zero => intro _; rfl
            | succ t ih =>
              intro ht
              rw [Function.iterate_succ_apply', ih (by omega)]
              dsimp
              have h1 := htgt ⟨i, ⟨t, by omega⟩⟩
              dsimp [succSigma] at h1
              have hfin : (⟨(t + 1) % m i, Nat.mod_lt _ (hm i)⟩ : Fin (m i)) = ⟨t + 1, ht⟩ :=
                Fin.ext (Nat.mod_eq_of_lt ht)
              rw [hfin] at h1
              exact h1
          have h1 := hbuild_spec (fun i' => ⟨u ⟨i', ⟨0, hm i'⟩⟩, by
            rw [← himg i']; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩) i j
          have h2 := hu_iter j.1 j.2
          exact Option.some.inj (h1.symm.trans h2) }
    rw [← Fintype.card_subtype, ← Fintype.card_congr eFib, Fintype.card_pi]
    refine Finset.prod_congr rfl fun i _ => Fintype.card_coe (ψ i).1
  -- Now sum over ψ : Fin k ↪ LongCycles rule thresh!
  have hsum_param : ∀ p ∈ validParams σ k n thresh,
      (∏ i : Fin k, ((p.1 i : ℝ)⁻¹)) *
        (if hm : ∀ i, 0 < p.1 i then
          (((Finset.univ : Finset (((i : Fin k) × Fin (p.1 i)) ↪ Necklace σ n)).filter
            (fun u => RealizesTuple rule p.1 hm p.2 u)).card : ℝ)
        else 0) =
      (((Finset.univ : Finset (Fin k ↪ LongCycles rule thresh)).filter
        (fun ψ => (fun i => (ψ i).1.card) = p.1 ∧ (fun i => cycleShift rule (ψ i).1) = p.2)).card : ℝ) := by
    intro p hp
    have hm : ∀ i, 0 < p.1 i := by
      simp only [validParams, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
        Finset.mem_Icc] at hp
      exact fun i => (hp.1.1.1 i).1
    rw [dif_pos hm]
    let USet := (Finset.univ : Finset (((i : Fin k) × Fin (p.1 i)) ↪ Necklace σ n)).filter
      (fun u => RealizesTuple rule p.1 hm p.2 u)
    let ΨSet := (Finset.univ : Finset (Fin k ↪ LongCycles rule thresh)).filter
      (fun ψ => (fun i => (ψ i).1.card) = p.1 ∧ (fun i => cycleShift rule (ψ i).1) = p.2)
    have hprod_pos : (0 : ℝ) < ∏ i : Fin k, (p.1 i : ℝ) :=
      Finset.prod_pos fun i _ => by exact_mod_cast hm i
    have hU_eq : USet.card = ΨSet.card * ∏ i : Fin k, p.1 i := by
      -- Map each u ∈ USet to ψ ∈ ΨSet
      have hmap : ∀ u ∈ USet, ∃ ψ ∈ ΨSet,
          ∀ i : Fin k, (Finset.univ : Finset (Fin (p.1 i))).image (fun j => u ⟨i, j⟩) = (ψ i).1 := by
        intro u hu
        simp only [USet, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        obtain ⟨htgt, hsh⟩ := hu
        let C (i : Fin k) : Finset (Necklace σ n) :=
          (Finset.univ : Finset (Fin (p.1 i))).image (fun j => u ⟨i, j⟩)
        have hC_card : ∀ i, (C i).card = p.1 i := fun i => by
          rw [Finset.card_image_of_injective _ (fun j₁ j₂ h =>
            eq_of_heq (Sigma.mk.inj (u.injective h)).2), Finset.card_fin]
        have hC_cyc : ∀ i, IsNecklaceCycle rule (C i) := fun i => by
          have hne : (C i).Nonempty := Finset.card_pos.mp (by rw [hC_card i]; exact hm i)
          let e : Fin (C i).card ≃ C i :=
            (finCongr (hC_card i)).trans
              (Equiv.ofBijective (fun j : Fin (p.1 i) => ⟨u ⟨i, j⟩, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
                ⟨fun j₁ j₂ h => eq_of_heq (Sigma.mk.inj (u.injective (congrArg Subtype.val h))).2,
                 fun ⟨v, hv⟩ => by obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hv; exact ⟨j, rfl⟩⟩)
          refine ⟨hne, e, fun j => ?_⟩
          have hev : ∀ l : Fin (C i).card, (e l).1 = u ⟨i, ⟨l.1, by rw [← hC_card i]; exact l.2⟩⟩ :=
            fun _ => rfl
          rw [hev, hev]
          have h1 := htgt ⟨i, ⟨j.1, by rw [← hC_card i]; exact j.2⟩⟩
          dsimp [succSigma] at h1
          have hfin : (⟨(j.1 + 1) % p.1 i, Nat.mod_lt _ (hm i)⟩ : Fin (p.1 i)) =
              ⟨(j.1 + 1) % (C i).card, by rw [← hC_card i]; exact Nat.mod_lt _ hne.card_pos⟩ := by
            apply Fin.ext; dsimp; congr 1; exact (hC_card i).symm
          rw [hfin] at h1
          exact h1
        have hC_sh : ∀ i, cycleShift rule (C i) = p.2 i := fun i => by
          unfold cycleShift
          rw [Finset.sum_image (fun j₁ _ j₂ _ h =>
            eq_of_heq (Sigma.mk.inj (u.injective h)).2)]
          exact hsh i
        have hC_mem : ∀ i, C i ∈ LongCycles rule thresh := fun i => by
          simp only [LongCycles, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨hC_cyc i, ?_⟩
          rw [hC_card i, hC_sh i]
          exact (Finset.mem_filter.mp hp).2 i
        have hC_inj : Function.Injective (fun i : Fin k => (⟨C i, hC_mem i⟩ : LongCycles rule thresh)) := by
          intro i₁ i₂ h
          have heq : C i₁ = C i₂ := congrArg Subtype.val h
          have hmem1 : u ⟨i₁, ⟨0, hm i₁⟩⟩ ∈ C i₂ := by
            rw [← heq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
          obtain ⟨j₂, -, hj₂⟩ := Finset.mem_image.mp hmem1
          exact (Sigma.mk.inj (u.injective hj₂.symm)).1
        refine ⟨⟨fun i => ⟨C i, hC_mem i⟩, hC_inj⟩, ?_, fun _ => rfl⟩
        simp only [ΨSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨funext hC_card, funext hC_sh⟩
      -- Partition USet by the image map into ΨSet
      have hbiUnion : USet = ΨSet.biUnion (fun ψ =>
          USet.filter (fun u => ∀ i : Fin k,
            (Finset.univ : Finset (Fin (p.1 i))).image (fun j => u ⟨i, j⟩) = (ψ i).1)) := by
        ext u
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · intro hu
          obtain ⟨ψ, hψ, himg⟩ := hmap u hu
          exact ⟨ψ, hψ, hu, himg⟩
        · rintro ⟨_, _, hu, _⟩; exact hu
      have hdisj : Set.PairwiseDisjoint (ΨSet : Set (Fin k ↪ LongCycles rule thresh))
          (fun ψ => USet.filter (fun u => ∀ i : Fin k,
            (Finset.univ : Finset (Fin (p.1 i))).image (fun j => u ⟨i, j⟩) = (ψ i).1)) := by
        intro ψ₁ _ ψ₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro u hu₁ hu₂
        apply hne
        refine Function.Embedding.ext fun i => Subtype.ext ?_
        have h1 := (Finset.mem_filter.mp hu₁).2 i
        have h2 := (Finset.mem_filter.mp hu₂).2 i
        exact h1.symm.trans h2
      rw [hbiUnion, Finset.card_biUnion hdisj]
      have hterm : ∀ ψ ∈ ΨSet,
          (USet.filter (fun u => ∀ i : Fin k,
            (Finset.univ : Finset (Fin (p.1 i))).image (fun j => u ⟨i, j⟩) = (ψ i).1)).card =
          ∏ i : Fin k, p.1 i := by
        intro ψ hψ
        obtain ⟨hm_eq, ha_eq⟩ := (Finset.mem_filter.mp hψ).2
        have hfib := hfiber ψ
        dsimp at hfib
        -- Transport along hm_eq and ha_eq
        rcases p with ⟨p1, p2⟩
        dsimp at hm_eq ha_eq hm USet ⊢
        subst hm_eq; subst ha_eq
        simpa [USet, Finset.filter_filter] using hfib
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
    rw [hU_eq, Nat.cast_mul, Nat.cast_prod, Finset.prod_inv_distrib, ← mul_assoc]
    rw [mul_comm _ (ΨSet.card : ℝ), mul_assoc, inv_mul_cancel₀ (ne_of_gt hprod_pos), mul_one]
  rw [Finset.sum_congr rfl hsum_param, ← Nat.cast_sum]
  congr 1
  -- The sum of fiber cardinalities over validParams equals Fintype.card (Fin k ↪ LongCycles rule thresh)
  have hpart : (Finset.univ : Finset (Fin k ↪ LongCycles rule thresh)) =
      (validParams σ k n thresh).biUnion (fun p =>
        (Finset.univ : Finset (Fin k ↪ LongCycles rule thresh)).filter
          (fun ψ => (fun i => (ψ i).1.card) = p.1 ∧ (fun i => cycleShift rule (ψ i).1) = p.2)) := by
    ext ψ
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
    refine ⟨(fun i => (ψ i).1.card, fun i => cycleShift rule (ψ i).1), ?_, rfl, rfl⟩
    simp only [validParams, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
      Finset.mem_Icc, Finset.mem_univ, and_true]
    have hdisj : Set.PairwiseDisjoint (Set.univ : Set (Fin k)) (fun i => (ψ i).1) := by
      intro i _ j _ hij
      exact disjoint_of_isNecklaceCycle_ne rule (Finset.mem_filter.mp (ψ i).2).2.1
        (Finset.mem_filter.mp (ψ j).2).2.1 (fun h => hij (ψ.injective (Subtype.ext h)))
    have hsum_le : ∑ i : Fin k, (ψ i).1.card ≤ Fintype.card (Necklace σ n) := by
      rw [← Finset.card_biUnion (fun i _ j _ hij => hdisj (Set.mem_univ i) (Set.mem_univ j) hij)]
      exact Finset.card_le_univ _
    exact ⟨⟨fun i => ⟨(Finset.mem_filter.mp (ψ i).2).2.1.1.card_pos, Finset.card_le_univ _⟩,
      hsum_le⟩, fun i => (Finset.mem_filter.mp (ψ i).2).2.2⟩
  have hdisj_p : Set.PairwiseDisjoint (validParams σ k n thresh : Set ((Fin k → ℕ) × (Fin k → ZMod σ)))
      (fun p => (Finset.univ : Finset (Fin k ↪ LongCycles rule thresh)).filter
        (fun ψ => (fun i => (ψ i).1.card) = p.1 ∧ (fun i => cycleShift rule (ψ i).1) = p.2)) := by
    intro p₁ _ p₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro ψ h₁ h₂
    apply hne
    obtain ⟨h1a, h1b⟩ := (Finset.mem_filter.mp h₁).2
    obtain ⟨h2a, h2b⟩ := (Finset.mem_filter.mp h₂).2
    exact Prod.ext (h1a.symm.trans h2a) (h1b.symm.trans h2b)
  calc Fintype.card (Fin k ↪ LongCycles (σ := σ) rule thresh)
      = (Finset.univ : Finset (Fin k ↪ LongCycles (σ := σ) rule thresh)).card :=
          (Finset.card_univ).symm
    _ = ((validParams σ k n thresh).biUnion (fun p =>
          (Finset.univ : Finset (Fin k ↪ LongCycles (σ := σ) rule thresh)).filter
            (fun ψ => (fun i => (ψ i).1.card) = p.1 ∧ (fun i => cycleShift rule (ψ i).1) = p.2))).card :=
          congrArg Finset.card hpart
    _ = ∑ p ∈ validParams σ k n thresh,
          ((Finset.univ : Finset (Fin k ↪ LongCycles (σ := σ) rule thresh)).filter
            (fun ψ => (fun i => (ψ i).1.card) = p.1 ∧ (fun i => cycleShift rule (ψ i).1) = p.2)).card :=
          Finset.card_biUnion hdisj_p

private noncomputable def cycleWeight (σ n M : ℕ) [NeZero σ] : ℝ :=
  ∏ j ∈ Finset.range M, ((σ * (Fintype.card (Necklace σ n) - j) : ℕ) : ℝ) / (n : ℝ) ^ σ

private lemma descFactorial_mul_ratio_eq_cycleWeight {σ n M : ℕ} [NeZero σ] :
    (((Fintype.card (Necklace σ n)).descFactorial M : ℕ) : ℝ) *
      ((σ : ℝ) / (n : ℝ) ^ σ) ^ M = cycleWeight σ n M := by
  unfold cycleWeight
  set N := Fintype.card (Necklace σ n)
  have hdesc : (N.descFactorial M : ℝ) = ∏ j ∈ Finset.range M, ((N - j : ℕ) : ℝ) := by
    rw [← Nat.cast_prod]
    congr 1
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Nat.descFactorial_succ, Finset.prod_range_succ, ih, mul_comm]
  rw [hdesc, show ((σ : ℝ) / (n : ℝ) ^ σ) ^ M = ∏ _j ∈ Finset.range M, ((σ : ℝ) / (n : ℝ) ^ σ) by
      rw [Finset.prod_const, Finset.card_range],
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  push_cast
  ring

private lemma exact_binomial_moment {r n σ k : ℕ} [NeZero σ] (hσr : σ ≤ r) (hn : 1 ≤ n)
    (thresh : ℝ) :
    (∑ rule : Rule r n, (((LongCycles (σ := σ) rule thresh).card.choose k : ℕ) : ℝ)) /
      (Fintype.card (Rule r n) : ℝ) =
      ((k.factorial : ℝ)⁻¹) * ((σ : ℝ)⁻¹) ^ k *
        ∑ p ∈ validParams σ k n thresh,
          cycleWeight σ n (∑ i : Fin k, p.1 i) * ∏ i : Fin k, ((p.1 i : ℝ)⁻¹) := by
  have hk_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hstep1 : (∑ rule : Rule r n, (((LongCycles (σ := σ) rule thresh).card.choose k : ℕ) : ℝ)) *
      (k.factorial : ℝ) / (Fintype.card (Rule r n) : ℝ) =
      ∑ p ∈ validParams σ k n thresh,
        (∏ i : Fin k, ((p.1 i : ℝ)⁻¹)) *
          ((σ : ℝ)⁻¹) ^ k * cycleWeight σ n (∑ i : Fin k, p.1 i) := by
    rw [Finset.sum_mul]
    simp_rw [choose_mul_factorial_eq_sum_tuples _ thresh]
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hm : ∀ i, 0 < p.1 i := by
      simp only [validParams, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
        Finset.mem_Icc] at hp
      exact fun i => (hp.1.1.1 i).1
    have hsum_le : ∑ i : Fin k, p.1 i ≤ Fintype.card (Necklace σ n) := by
      simp only [validParams, Finset.mem_filter, Finset.mem_product] at hp
      exact hp.1.1.2
    simp_rw [dif_pos hm, ← Finset.mul_sum, mul_div_assoc]
    have hinner : (∑ rule : Rule r n,
        (((Finset.univ : Finset (((i : Fin k) × Fin (p.1 i)) ↪ Necklace σ n)).filter
          (fun u => RealizesTuple rule p.1 hm p.2 u)).card : ℝ)) /
        (Fintype.card (Rule r n) : ℝ) =
        ((σ : ℝ)⁻¹) ^ k * cycleWeight σ n (∑ i : Fin k, p.1 i) := by
      have hswap : (∑ rule : Rule r n,
          (((Finset.univ : Finset (((i : Fin k) × Fin (p.1 i)) ↪ Necklace σ n)).filter
            (fun u => RealizesTuple rule p.1 hm p.2 u)).card : ℝ)) =
          ∑ u : ((i : Fin k) × Fin (p.1 i)) ↪ Necklace σ n,
            (((Finset.univ : Finset (Rule r n)).filter
              (fun rule => RealizesTuple rule p.1 hm p.2 u)).card : ℝ) := by
        simp_rw [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        exact Finset.sum_comm
      rw [hswap, Finset.sum_div]
      simp_rw [rule_prob_realizesTuple hσr hn p.1 hm p.2]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_embedding_eq,
        Fintype.card_sigma]
      simp only [Fintype.card_fin]
      rw [← mul_assoc, mul_comm _ (((σ : ℝ)⁻¹) ^ k), mul_assoc,
        descFactorial_mul_ratio_eq_cycleWeight]
    rw [hinner, mul_assoc]
  calc (∑ rule : Rule r n, (((LongCycles (σ := σ) rule thresh).card.choose k : ℕ) : ℝ)) /
        (Fintype.card (Rule r n) : ℝ)
      = ((k.factorial : ℝ)⁻¹) *
          ((∑ rule : Rule r n, (((LongCycles (σ := σ) rule thresh).card.choose k : ℕ) : ℝ)) *
            (k.factorial : ℝ) / (Fintype.card (Rule r n) : ℝ)) := by
          field_simp [ne_of_gt hk_pos]
    _ = ((k.factorial : ℝ)⁻¹) *
          ∑ p ∈ validParams σ k n thresh,
            (∏ i : Fin k, ((p.1 i : ℝ)⁻¹)) * ((σ : ℝ)⁻¹) ^ k *
              cycleWeight σ n (∑ i : Fin k, p.1 i) := by rw [hstep1]
    _ = ((k.factorial : ℝ)⁻¹) * ((σ : ℝ)⁻¹) ^ k *
          ∑ p ∈ validParams σ k n thresh,
            cycleWeight σ n (∑ i : Fin k, p.1 i) * ∏ i : Fin k, ((p.1 i : ℝ)⁻¹) := by
          rw [mul_assoc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => by ring

/-! ### Section 4: Dominated convergence for binomial moments, Bonferroni, Stieltjes law, and `main` -/

private def evenDelta (σ : ℕ) : ℝ :=
  if 2 ∣ σ then 1 else 0

private noncomputable def missRatio (σ n : ℕ) [NeZero σ] : ℝ :=
  (((n ^ σ : ℕ) : ℝ) - ((σ * Fintype.card (Necklace σ n) : ℕ) : ℝ)) / (n : ℝ) ^ σ

private lemma missRatio_nonneg (σ n : ℕ) [NeZero σ] : 0 ≤ missRatio σ n := by
  unfold missRatio
  refine div_nonneg ?_ (by positivity)
  have hle : σ * Fintype.card (Necklace σ n) ≤ n ^ σ := by
    rw [← card_primWord_eq]; exact card_primWord_le σ n
  have hle' : ((σ * Fintype.card (Necklace σ n) : ℕ) : ℝ) ≤ ((n ^ σ : ℕ) : ℝ) := by
    exact_mod_cast hle
  linarith

private lemma tendsto_scaled_missRatio (σ : ℕ) [NeZero σ] :
    Tendsto (fun n : ℕ => (n : ℝ) ^ ((σ : ℝ) / 2) * missRatio σ n) atTop (𝓝 (evenDelta σ)) := by
  have hσ_pos : 0 < σ := NeZero.pos σ
  by_cases heven : 2 ∣ σ
  · have hdelta : evenDelta σ = 1 := by simp [evenDelta, heven]
    rw [hdelta]
    have hupper : Tendsto (fun n : ℕ => (1 : ℝ) + (σ : ℝ) * ((n : ℝ)⁻¹)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ => (σ : ℝ) * ((n : ℝ)⁻¹)) atTop (𝓝 ((σ : ℝ) * 0)) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop |>.const_mul (σ : ℝ)
      simpa using h0.const_add (1 : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hb := (card_primWord_even_bounds heven hn).1
      rw [card_primWord_eq] at hb
      have hb' : ((σ * Fintype.card (Necklace σ n) : ℕ) : ℝ) + (n : ℝ) ^ (σ / 2) ≤ (n : ℝ) ^ σ := by
        exact_mod_cast hb
      have hrpow : (n : ℝ) ^ ((σ : ℝ) / 2) = (n : ℝ) ^ (σ / 2) := by
        obtain ⟨q, hq⟩ := heven
        have h1 : (σ : ℝ) / 2 = (q : ℝ) := by rw [hq]; push_cast; ring
        have h2 : σ / 2 = q := by omega
        rw [h1, h2, Real.rpow_natCast]
      have hsq : (n : ℝ) ^ (σ / 2) * (n : ℝ) ^ (σ / 2) = (n : ℝ) ^ σ := by
        rw [← pow_add]; obtain ⟨q, hq⟩ := heven; congr 1; omega
      unfold missRatio
      rw [hrpow, Nat.cast_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hn_pos σ)]
      nlinarith [pow_pos hn_pos (σ / 2)]
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hb := (card_primWord_even_bounds heven hn).2
      rw [card_primWord_eq] at hb
      have hb' : (n : ℝ) ^ σ ≤ ((σ * Fintype.card (Necklace σ n) : ℕ) : ℝ) +
          (n : ℝ) ^ (σ / 2) + (σ : ℝ) * (n : ℝ) ^ (σ / 3) := by
        exact_mod_cast hb
      have hrpow : (n : ℝ) ^ ((σ : ℝ) / 2) = (n : ℝ) ^ (σ / 2) := by
        obtain ⟨q, hq⟩ := heven
        have h1 : (σ : ℝ) / 2 = (q : ℝ) := by rw [hq]; push_cast; ring
        have h2 : σ / 2 = q := by omega
        rw [h1, h2, Real.rpow_natCast]
      have hsq : (n : ℝ) ^ (σ / 2) * (n : ℝ) ^ (σ / 2) = (n : ℝ) ^ σ := by
        rw [← pow_add]; obtain ⟨q, hq⟩ := heven; congr 1; omega
      have hgap : σ / 3 + 1 ≤ σ / 2 := by obtain ⟨q, hq⟩ := heven; omega
      have hpow_le : (n : ℝ) ^ (σ / 3) * (n : ℝ) ≤ (n : ℝ) ^ (σ / 2) := by
        rw [← pow_succ]
        exact pow_le_pow_right₀ (by exact_mod_cast hn) hgap
      have hdiv_le : (n : ℝ) ^ (σ / 3) / (n : ℝ) ^ (σ / 2) ≤ (n : ℝ)⁻¹ := by
        rw [div_le_iff₀ (pow_pos hn_pos (σ / 2)), inv_mul_eq_div, le_div_iff₀ hn_pos]
        exact hpow_le
      unfold missRatio
      rw [hrpow, Nat.cast_pow]
      calc (n : ℝ) ^ (σ / 2) * (((n : ℝ) ^ σ - ((σ * Fintype.card (Necklace σ n) : ℕ) : ℝ)) / (n : ℝ) ^ σ)
          ≤ (n : ℝ) ^ (σ / 2) * (((n : ℝ) ^ (σ / 2) + (σ : ℝ) * (n : ℝ) ^ (σ / 3)) / (n : ℝ) ^ σ) := by
              gcongr; linarith
        _ = 1 + (σ : ℝ) * ((n : ℝ) ^ (σ / 3) / (n : ℝ) ^ (σ / 2)) := by
              rw [← hsq]; field_simp [ne_of_gt (pow_pos hn_pos (σ / 2))]
        _ ≤ 1 + (σ : ℝ) * (n : ℝ)⁻¹ := by gcongr
  · have hdelta : evenDelta σ = 0 := by simp [evenDelta, heven]
    rw [hdelta]
    have hexp_neg : ((σ / 3 : ℕ) : ℝ) - (σ : ℝ) / 2 < 0 := by
      have hle : (σ / 3 : ℕ) * 3 ≤ σ := Nat.div_mul_le_self σ 3
      have hle' : ((σ / 3 : ℕ) : ℝ) * 3 ≤ (σ : ℝ) := by exact_mod_cast hle
      have hσ_pos' : (0 : ℝ) < (σ : ℝ) := by exact_mod_cast hσ_pos
      linarith
    have hupper : Tendsto (fun n : ℕ => (σ : ℝ) * (n : ℝ) ^ (((σ / 3 : ℕ) : ℝ) - (σ : ℝ) / 2))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => x ^ (-((σ : ℝ) / 2 - ((σ / 3 : ℕ) : ℝ)))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by linarith)
      have h1' : Tendsto (fun x : ℝ => x ^ (((σ / 3 : ℕ) : ℝ) - (σ : ℝ) / 2)) atTop (𝓝 0) := by
        simpa [neg_sub] using h1
      have h2 := (h1'.comp tendsto_natCast_atTop_atTop).const_mul (σ : ℝ)
      simpa using h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      exact mul_nonneg (by positivity) (missRatio_nonneg σ n)
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hb := card_primWord_odd_lower heven hn
      rw [card_primWord_eq] at hb
      set C : ℝ := ((σ * Fintype.card (Necklace σ n) : ℕ) : ℝ)
      have hb' : (n : ℝ) ^ σ ≤ C + (σ : ℝ) * (n : ℝ) ^ (σ / 3) := by dsimp [C]; exact_mod_cast hb
      unfold missRatio
      change (n : ℝ) ^ ((σ : ℝ) / 2) * ((((n ^ σ : ℕ) : ℝ) - C) / (n : ℝ) ^ σ) ≤ _
      rw [Nat.cast_pow]
      calc (n : ℝ) ^ ((σ : ℝ) / 2) * (((n : ℝ) ^ σ - C) / (n : ℝ) ^ σ)
          ≤ (n : ℝ) ^ ((σ : ℝ) / 2) * (((σ : ℝ) * (n : ℝ) ^ (σ / 3)) / (n : ℝ) ^ σ) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) (by positivity)) (by positivity)
        _ = (σ : ℝ) * (n : ℝ) ^ (((σ / 3 : ℕ) : ℝ) - (σ : ℝ) / 2) := by
              rw [← Real.rpow_natCast (n : ℝ) (σ / 3), ← Real.rpow_natCast (n : ℝ) σ]
              rw [mul_div_assoc, ← mul_assoc, mul_comm ((n : ℝ) ^ ((σ : ℝ) / 2)) (σ : ℝ), mul_assoc]
              congr 1
              rw [← Real.rpow_sub hn_pos, ← Real.rpow_add hn_pos]
              congr 1; ring

private lemma log_one_sub_bounds {u : ℝ} (_hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    -(u + 2 * u ^ 2) ≤ Real.log (1 - u) ∧ Real.log (1 - u) ≤ -u := by
  have h1u_pos : 0 < 1 - u := by linarith
  constructor
  · have hstep : u / (1 - u) ≤ u + 2 * u ^ 2 := by
      rw [div_le_iff₀ h1u_pos]
      nlinarith
    have hexp : (1 - u)⁻¹ ≤ Real.exp (u + 2 * u ^ 2) := by
      calc (1 - u)⁻¹ = u / (1 - u) + 1 := by field_simp [ne_of_gt h1u_pos]; ring
        _ ≤ Real.exp (u / (1 - u)) := Real.add_one_le_exp _
        _ ≤ Real.exp (u + 2 * u ^ 2) := Real.exp_le_exp.mpr hstep
    have hlog : Real.log ((1 - u)⁻¹) ≤ u + 2 * u ^ 2 := by
      calc Real.log ((1 - u)⁻¹) ≤ Real.log (Real.exp (u + 2 * u ^ 2)) :=
            Real.log_le_log (inv_pos.mpr h1u_pos) hexp
        _ = u + 2 * u ^ 2 := Real.log_exp _
    rw [Real.log_inv] at hlog
    linarith
  · have h := Real.log_le_sub_one_of_pos h1u_pos
    linarith

private lemma cycleWeight_nonneg (σ n M : ℕ) [NeZero σ] : 0 ≤ cycleWeight σ n M := by
  unfold cycleWeight
  exact Finset.prod_nonneg fun j _ => by positivity

private lemma sum_range_cast_real (M : ℕ) :
    (∑ j ∈ Finset.range M, (j : ℝ)) = (M : ℝ) * ((M : ℝ) - 1) / 2 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast; ring

private lemma cycleWeight_le_exp {σ n M : ℕ} [NeZero σ] (hn : 1 ≤ n)
    (hM : M ≤ Fintype.card (Necklace σ n)) :
    cycleWeight σ n M ≤ Real.exp (-(σ : ℝ) * ((M : ℝ) * ((M : ℝ) - 1) / 2) / (n : ℝ) ^ σ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  unfold cycleWeight
  have hterm : ∀ j ∈ Finset.range M,
      ((σ * (Fintype.card (Necklace σ n) - j) : ℕ) : ℝ) / (n : ℝ) ^ σ ≤
        Real.exp (-((σ : ℝ) * (j : ℝ) / (n : ℝ) ^ σ)) := by
    intro j hj
    have hj_lt : j < Fintype.card (Necklace σ n) := lt_of_lt_of_le (Finset.mem_range.mp hj) hM
    have hle : σ * Fintype.card (Necklace σ n) ≤ n ^ σ := by
      rw [← card_primWord_eq]; exact card_primWord_le σ n
    have hle' : (σ : ℝ) * (Fintype.card (Necklace σ n) : ℝ) ≤ (n : ℝ) ^ σ := by exact_mod_cast hle
    have hsub : ((σ * (Fintype.card (Necklace σ n) - j) : ℕ) : ℝ) =
        (σ : ℝ) * (Fintype.card (Necklace σ n) : ℝ) - (σ : ℝ) * (j : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_sub (le_of_lt hj_lt)]; ring
    calc ((σ * (Fintype.card (Necklace σ n) - j) : ℕ) : ℝ) / (n : ℝ) ^ σ
        ≤ 1 + -((σ : ℝ) * (j : ℝ) / (n : ℝ) ^ σ) := by
            rw [hsub, sub_div]
            have h1 : (σ : ℝ) * (Fintype.card (Necklace σ n) : ℝ) / (n : ℝ) ^ σ ≤ 1 :=
              (div_le_one (pow_pos hn_pos σ)).mpr hle'
            linarith
      _ ≤ Real.exp (-((σ : ℝ) * (j : ℝ) / (n : ℝ) ^ σ)) := by
            linarith [Real.add_one_le_exp (-((σ : ℝ) * (j : ℝ) / (n : ℝ) ^ σ))]
  calc ∏ j ∈ Finset.range M, ((σ * (Fintype.card (Necklace σ n) - j) : ℕ) : ℝ) / (n : ℝ) ^ σ
      ≤ ∏ j ∈ Finset.range M, Real.exp (-((σ : ℝ) * (j : ℝ) / (n : ℝ) ^ σ)) :=
        Finset.prod_le_prod (fun j _ => by positivity) hterm
    _ = Real.exp (∑ j ∈ Finset.range M, -((σ : ℝ) * (j : ℝ) / (n : ℝ) ^ σ)) :=
        (Real.exp_sum _ _).symm
    _ = Real.exp (-(σ : ℝ) * ((M : ℝ) * ((M : ℝ) - 1) / 2) / (n : ℝ) ^ σ) := by
        congr 1
        rw [Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.mul_sum, sum_range_cast_real]
        ring

private lemma tendsto_rpow_half_atTop (σ : ℕ) [NeZero σ] :
    Tendsto (fun n : ℕ => (n : ℝ) ^ ((σ : ℝ) / 2)) atTop atTop := by
  have hpos : (0 : ℝ) < (σ : ℝ) / 2 := by
    have : (0 : ℝ) < (σ : ℝ) := by exact_mod_cast NeZero.pos σ
    linarith
  exact (tendsto_rpow_atTop hpos).comp tendsto_natCast_atTop_atTop

private lemma tendsto_cycleWeight {σ : ℕ} [NeZero σ] {M : ℕ → ℕ} {s : ℝ} (_hs : 0 < s)
    (hM : Tendsto (fun n : ℕ => (M n : ℝ) / (n : ℝ) ^ ((σ : ℝ) / 2)) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ => cycleWeight σ n (M n)) atTop
      (𝓝 (Real.exp (-evenDelta σ * s - (σ : ℝ) / 2 * s ^ 2))) := by
  have hσ_pos : (0 : ℝ) < (σ : ℝ) := by exact_mod_cast NeZero.pos σ
  have hs_top : Tendsto (fun n : ℕ => (n : ℝ) ^ ((σ : ℝ) / 2)) atTop atTop :=
    tendsto_rpow_half_atTop σ
  have hinv_s : Tendsto (fun n : ℕ => ((n : ℝ) ^ ((σ : ℝ) / 2))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hs_top
  have hmiss_s : Tendsto (fun n : ℕ => (n : ℝ) ^ ((σ : ℝ) / 2) * missRatio σ n) atTop
      (𝓝 (evenDelta σ)) := tendsto_scaled_missRatio σ
  have hmiss0 : Tendsto (fun n : ℕ => missRatio σ n) atTop (𝓝 0) := by
    have h1 := hinv_s.mul hmiss_s
    rw [zero_mul] at h1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hs_pos : (0 : ℝ) < (n : ℝ) ^ ((σ : ℝ) / 2) :=
      Real.rpow_pos_of_pos (by exact_mod_cast hn) _
    field_simp [ne_of_gt hs_pos]
  have hMn_div_pow : Tendsto (fun n : ℕ => (σ : ℝ) * (M n : ℝ) / (n : ℝ) ^ σ) atTop (𝓝 0) := by
    have h1 := (hM.const_mul (σ : ℝ)).mul hinv_s
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hsq : ((n : ℝ) ^ ((σ : ℝ) / 2)) * ((n : ℝ) ^ ((σ : ℝ) / 2)) = (n : ℝ) ^ σ := by
      rw [← Real.rpow_add hn_pos, add_halves, Real.rpow_natCast]
    rw [← hsq]; ring
  have hu_max0 : Tendsto (fun n : ℕ => missRatio σ n + (σ : ℝ) * (M n : ℝ) / (n : ℝ) ^ σ)
      atTop (𝓝 0) := by simpa using hmiss0.add hMn_div_pow
  -- Main linear term: M n * missRatio + (σ / 2) * (M n / s_n) * ((M n - 1) / s_n)
  have hlin : Tendsto (fun n : ℕ => (M n : ℝ) * missRatio σ n +
      (σ : ℝ) * ((M n : ℝ) * ((M n : ℝ) - 1) / 2) / (n : ℝ) ^ σ)
      atTop (𝓝 (evenDelta σ * s + (σ : ℝ) / 2 * s ^ 2)) := by
    have h1 : Tendsto (fun n : ℕ => (M n : ℝ) * missRatio σ n) atTop (𝓝 (evenDelta σ * s)) := by
      have hprod := hM.mul hmiss_s
      rw [mul_comm] at hprod
      refine hprod.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hs_pos : (0 : ℝ) < (n : ℝ) ^ ((σ : ℝ) / 2) :=
        Real.rpow_pos_of_pos (by exact_mod_cast hn) _
      field_simp [ne_of_gt hs_pos]
    have h2 : Tendsto (fun n : ℕ => (σ : ℝ) * ((M n : ℝ) * ((M n : ℝ) - 1) / 2) / (n : ℝ) ^ σ)
        atTop (𝓝 ((σ : ℝ) / 2 * s ^ 2)) := by
      have hM1 : Tendsto (fun n : ℕ => ((M n : ℝ) - 1) / (n : ℝ) ^ ((σ : ℝ) / 2)) atTop (𝓝 s) := by
        have hsub := hM.sub hinv_s
        rw [sub_zero] at hsub
        refine hsub.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        rw [sub_div, one_div]
      have hprod := (hM.mul hM1).const_mul ((σ : ℝ) / 2)
      rw [← sq] at hprod
      refine hprod.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hsq : ((n : ℝ) ^ ((σ : ℝ) / 2)) * ((n : ℝ) ^ ((σ : ℝ) / 2)) = (n : ℝ) ^ σ := by
        rw [← Real.rpow_add hn_pos, add_halves, Real.rpow_natCast]
      rw [← hsq]; ring
    exact h1.add h2
  -- Quadratic error term: 2 * M n * (missRatio + σ * M n / n^σ)^2 → 0
  have herr : Tendsto (fun n : ℕ => 2 * (M n : ℝ) *
      (missRatio σ n + (σ : ℝ) * (M n : ℝ) / (n : ℝ) ^ σ) ^ 2) atTop (𝓝 0) := by
    have hsc : Tendsto (fun n : ℕ => (n : ℝ) ^ ((σ : ℝ) / 2) *
        (missRatio σ n + (σ : ℝ) * (M n : ℝ) / (n : ℝ) ^ σ)) atTop
        (𝓝 (evenDelta σ + (σ : ℝ) * s)) := by
      have h1 := hmiss_s.add (hM.const_mul (σ : ℝ))
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hsq : ((n : ℝ) ^ ((σ : ℝ) / 2)) * ((n : ℝ) ^ ((σ : ℝ) / 2)) = (n : ℝ) ^ σ := by
        rw [← Real.rpow_add hn_pos, add_halves, Real.rpow_natCast]
      have hs_pos : (0 : ℝ) < (n : ℝ) ^ ((σ : ℝ) / 2) :=
        Real.rpow_pos_of_pos hn_pos _
      rw [← hsq]; field_simp [ne_of_gt hs_pos]
    have hprod := (((hM.const_mul (2 : ℝ)).mul hsc).mul hsc).mul hinv_s
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hs_pos : (0 : ℝ) < (n : ℝ) ^ ((σ : ℝ) / 2) :=
      Real.rpow_pos_of_pos (by exact_mod_cast hn) _
    field_simp [ne_of_gt hs_pos]
  -- Sandwich log (cycleWeight σ n (M n)) and exponentiate
  have hlog : Tendsto (fun n : ℕ => Real.log (cycleWeight σ n (M n))) atTop
      (𝓝 (-evenDelta σ * s - (σ : ℝ) / 2 * s ^ 2)) := by
    have hlo : Tendsto (fun n : ℕ => -((M n : ℝ) * missRatio σ n +
        (σ : ℝ) * ((M n : ℝ) * ((M n : ℝ) - 1) / 2) / (n : ℝ) ^ σ) -
        2 * (M n : ℝ) * (missRatio σ n + (σ : ℝ) * (M n : ℝ) / (n : ℝ) ^ σ) ^ 2)
        atTop (𝓝 (-evenDelta σ * s - (σ : ℝ) / 2 * s ^ 2)) := by
      have h := hlin.neg.sub herr
      convert h using 2; ring
    have hhi : Tendsto (fun n : ℕ => -((M n : ℝ) * missRatio σ n +
        (σ : ℝ) * ((M n : ℝ) * ((M n : ℝ) - 1) / 2) / (n : ℝ) ^ σ))
        atTop (𝓝 (-evenDelta σ * s - (σ : ℝ) / 2 * s ^ 2)) := by
      have h := hlin.neg
      convert h using 2; ring
    have hev_small : ∀ᶠ n : ℕ in atTop,
        1 ≤ n ∧ missRatio σ n + (σ : ℝ) * (M n : ℝ) / (n : ℝ) ^ σ ≤ 1 / 2 :=
      (Filter.eventually_ge_atTop 1).and
        ((Metric.tendsto_nhds.mp hu_max0 (1 / 2) (by norm_num)).mono fun n hn => by
          rw [Real.dist_eq, sub_zero] at hn
          exact le_of_lt (lt_of_abs_lt hn))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [hev_small] with n ⟨hn, hsmall⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hfactor : ∀ j ∈ Finset.range (M n),
          ((σ * (Fintype.card (Necklace σ n) - j) : ℕ) : ℝ) / (n : ℝ) ^ σ =
            1 - (missRatio σ n + (σ : ℝ) * (j : ℝ) / (n : ℝ) ^ σ) := by
        intro j hj
        have hj_lt : j < M n := Finset.mem_range.mp hj
        have hj_le_N : j ≤ Fintype.card (Necklace σ n) := by
          by_contra hgt
          push Not at hgt
          have h1 : (σ : ℝ) * (Fintype.card (Necklace σ n) : ℝ) < (σ : ℝ) * (j : ℝ) :=
            mul_lt_mul_of_pos_left (by exact_mod_cast hgt) hσ_pos
          have h2 : missRatio σ n + (σ : ℝ) * (j : ℝ) / (n : ℝ) ^ σ > 1 := by
            unfold missRatio; rw [Nat.cast_pow, Nat.cast_mul, ← add_div, gt_iff_lt,
              one_lt_div (pow_pos hn_pos σ)]; linarith
          have h3 : (σ : ℝ) * (j : ℝ) / (n : ℝ) ^ σ ≤ (σ : ℝ) * (M n : ℝ) / (n : ℝ) ^ σ := by
            gcongr
          linarith
        unfold missRatio
        rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hj_le_N]
        field_simp [ne_of_gt (pow_pos hn_pos σ)]
        ring
      have hcw_eq : Real.log (cycleWeight σ n (M n)) =
          ∑ j ∈ Finset.range (M n),
            Real.log (1 - (missRatio σ n + (σ : ℝ) * (j : ℝ) / (n : ℝ) ^ σ)) := by
        unfold cycleWeight
        rw [Real.log_prod]
        · exact Finset.sum_congr rfl fun j hj => by rw [hfactor j hj]
        · intro j hj
          rw [hfactor j hj]
          have hj_le : (j : ℝ) ≤ (M n : ℝ) := by exact_mod_cast le_of_lt (Finset.mem_range.mp hj)
          have hu_le : missRatio σ n + (σ : ℝ) * (j : ℝ) / (n : ℝ) ^ σ ≤ 1 / 2 := by
            have : (σ : ℝ) * (j : ℝ) / (n : ℝ) ^ σ ≤ (σ : ℝ) * (M n : ℝ) / (n : ℝ) ^ σ := by gcongr
            linarith
          linarith
      rw [hcw_eq]
      have hsum_ge : ∑ j ∈ Finset.range (M n),
            -((missRatio σ n + (σ : ℝ) * (j : ℝ) / (n : ℝ) ^ σ) +
              2 * (missRatio σ n + (σ : ℝ) * (j : ℝ) / (n : ℝ) ^ σ) ^ 2) ≤
          ∑ j ∈ Finset.range (M n),
            Real.log (1 - (missRatio σ n + (σ : ℝ) * (j : ℝ) / (n : ℝ) ^ σ)) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj_le : (j : ℝ) ≤ (M n : ℝ) := by exact_mod_cast le_of_lt (Finset.mem_range.mp hj)
        have hu0 : 0 ≤ missRatio σ n + (σ : ℝ) * (j : ℝ) / (n : ℝ) ^ σ :=
          add_nonneg (missRatio_nonneg σ n) (by positivity)
        have hu1 : missRatio σ n + (σ : ℝ) * (j : ℝ) / (n : ℝ) ^ σ ≤ 1 / 2 := by
          have : (σ : ℝ) * (j : ℝ) / (n : ℝ) ^ σ ≤ (σ : ℝ) * (M n : ℝ) / (n : ℝ) ^ σ := by gcongr
          linarith
        exact (log_one_sub_bounds hu0 hu1).1
      refine le_trans ?_ hsum_ge
      have hsum_u : ∑ j ∈ Finset.range (M n), (missRatio σ n + (σ : ℝ) * (j : ℝ) / (n : ℝ) ^ σ) =
          (M n : ℝ) * missRatio σ n + (σ : ℝ) * ((M n : ℝ) * ((M n : ℝ) - 1) / 2) / (n : ℝ) ^ σ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        congr 1
        simp_rw [mul_div_assoc, ← Finset.mul_sum, ← Finset.sum_div]
        rw [sum_range_cast_real]; ring
      have hsum_u2 : ∑ j ∈ Finset.range (M n),
            (missRatio σ n + (σ : ℝ) * (j : ℝ) / (n : ℝ) ^ σ) ^ 2 ≤
          (M n : ℝ) * (missRatio σ n + (σ : ℝ) * (M n : ℝ) / (n : ℝ) ^ σ) ^ 2 := by
        calc ∑ j ∈ Finset.range (M n), (missRatio σ n + (σ : ℝ) * (j : ℝ) / (n : ℝ) ^ σ) ^ 2
            ≤ ∑ _j ∈ Finset.range (M n), (missRatio σ n + (σ : ℝ) * (M n : ℝ) / (n : ℝ) ^ σ) ^ 2 := by
                refine Finset.sum_le_sum fun j hj => ?_
                have hu0 : 0 ≤ missRatio σ n + (σ : ℝ) * (j : ℝ) / (n : ℝ) ^ σ :=
                  add_nonneg (missRatio_nonneg σ n) (by positivity)
                have hj_le : (j : ℝ) ≤ (M n : ℝ) := by exact_mod_cast le_of_lt (Finset.mem_range.mp hj)
                gcongr
          _ = (M n : ℝ) * (missRatio σ n + (σ : ℝ) * (M n : ℝ) / (n : ℝ) ^ σ) ^ 2 := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [Finset.sum_add_distrib] at hsum_u
      simp_rw [neg_add, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
      linarith
    · filter_upwards [hev_small] with n ⟨hn, hsmall⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hfactor : ∀ j ∈ Finset.range (M n),
          ((σ * (Fintype.card (Necklace σ n) - j) : ℕ) : ℝ) / (n : ℝ) ^ σ =
            1 - (missRatio σ n + (σ : ℝ) * (j : ℝ) / (n : ℝ) ^ σ) := by
        intro j hj
        have hj_lt : j < M n := Finset.mem_range.mp hj
        have hj_le_N : j ≤ Fintype.card (Necklace σ n) := by
          by_contra hgt
          push Not at hgt
          have h1 : (σ : ℝ) * (Fintype.card (Necklace σ n) : ℝ) < (σ : ℝ) * (j : ℝ) :=
            mul_lt_mul_of_pos_left (by exact_mod_cast hgt) hσ_pos
          have h2 : missRatio σ n + (σ : ℝ) * (j : ℝ) / (n : ℝ) ^ σ > 1 := by
            unfold missRatio; rw [Nat.cast_pow, Nat.cast_mul, ← add_div, gt_iff_lt,
              one_lt_div (pow_pos hn_pos σ)]; linarith
          have h3 : (σ : ℝ) * (j : ℝ) / (n : ℝ) ^ σ ≤ (σ : ℝ) * (M n : ℝ) / (n : ℝ) ^ σ := by
            gcongr
          linarith
        unfold missRatio
        rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hj_le_N]
        field_simp [ne_of_gt (pow_pos hn_pos σ)]
        ring
      have hcw_eq : Real.log (cycleWeight σ n (M n)) =
          ∑ j ∈ Finset.range (M n),
            Real.log (1 - (missRatio σ n + (σ : ℝ) * (j : ℝ) / (n : ℝ) ^ σ)) := by
        unfold cycleWeight
        rw [Real.log_prod]
        · exact Finset.sum_congr rfl fun j hj => by rw [hfactor j hj]
        · intro j hj
          rw [hfactor j hj]
          have hj_le : (j : ℝ) ≤ (M n : ℝ) := by exact_mod_cast le_of_lt (Finset.mem_range.mp hj)
          have hu_le : missRatio σ n + (σ : ℝ) * (j : ℝ) / (n : ℝ) ^ σ ≤ 1 / 2 := by
            have : (σ : ℝ) * (j : ℝ) / (n : ℝ) ^ σ ≤ (σ : ℝ) * (M n : ℝ) / (n : ℝ) ^ σ := by gcongr
            linarith
          linarith
      rw [hcw_eq]
      have hsum_le : ∑ j ∈ Finset.range (M n),
            Real.log (1 - (missRatio σ n + (σ : ℝ) * (j : ℝ) / (n : ℝ) ^ σ)) ≤
          ∑ j ∈ Finset.range (M n), -(missRatio σ n + (σ : ℝ) * (j : ℝ) / (n : ℝ) ^ σ) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj_le : (j : ℝ) ≤ (M n : ℝ) := by exact_mod_cast le_of_lt (Finset.mem_range.mp hj)
        have hu0 : 0 ≤ missRatio σ n + (σ : ℝ) * (j : ℝ) / (n : ℝ) ^ σ :=
          add_nonneg (missRatio_nonneg σ n) (by positivity)
        have hu1 : missRatio σ n + (σ : ℝ) * (j : ℝ) / (n : ℝ) ^ σ ≤ 1 / 2 := by
          have : (σ : ℝ) * (j : ℝ) / (n : ℝ) ^ σ ≤ (σ : ℝ) * (M n : ℝ) / (n : ℝ) ^ σ := by gcongr
          linarith
        exact (log_one_sub_bounds hu0 hu1).2
      refine le_trans hsum_le ?_
      rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      have h2 : ∑ j ∈ Finset.range (M n), (σ : ℝ) * (j : ℝ) / (n : ℝ) ^ σ =
          (σ : ℝ) * ((M n : ℝ) * ((M n : ℝ) - 1) / 2) / (n : ℝ) ^ σ := by
        simp_rw [mul_div_assoc, ← Finset.mul_sum, ← Finset.sum_div]
        rw [sum_range_cast_real]; ring
      rw [h2]
  have hexp := Real.continuous_exp.continuousAt.tendsto.comp hlog
  refine hexp.congr' ?_
  filter_upwards [(Filter.eventually_ge_atTop 1).and
    ((Metric.tendsto_nhds.mp hu_max0 (1 / 2) (by norm_num)).mono fun n hn => by
      rw [Real.dist_eq, sub_zero] at hn; exact le_of_lt (lt_of_abs_lt hn))] with n ⟨hn, hsmall⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hcw_pos : 0 < cycleWeight σ n (M n) := by
    unfold cycleWeight
    refine Finset.prod_pos fun j hj => ?_
    have hj_lt : j < M n := Finset.mem_range.mp hj
    have hj_lt_N : j < Fintype.card (Necklace σ n) := by
      by_contra hge
      push Not at hge
      have h1 : (σ : ℝ) * (Fintype.card (Necklace σ n) : ℝ) ≤ (σ : ℝ) * (j : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hge) (le_of_lt hσ_pos)
      have h2 : missRatio σ n + (σ : ℝ) * (j : ℝ) / (n : ℝ) ^ σ ≥ 1 := by
        unfold missRatio; rw [Nat.cast_pow, Nat.cast_mul, ← add_div, ge_iff_le,
          one_le_div (pow_pos hn_pos σ)]; linarith
      have h3 : (σ : ℝ) * (j : ℝ) / (n : ℝ) ^ σ ≤ (σ : ℝ) * (M n : ℝ) / (n : ℝ) ^ σ := by
        gcongr
      linarith
    have hnum_pos : 0 < σ * (Fintype.card (Necklace σ n) - j) :=
      Nat.mul_pos (NeZero.pos σ) (Nat.sub_pos_of_lt hj_lt_N)
    exact div_pos (by exact_mod_cast hnum_pos) (pow_pos hn_pos σ)
  exact Real.exp_log hcw_pos

/-! #### Step functions, `k`-fold limit integrals, and dominated convergence -/

private noncomputable def integrand (σ : ℕ) [NeZero σ] {k : ℕ} (a : Fin k → ZMod σ) (x : ℝ)
    (t : Fin k → ℝ) : ℝ :=
  if ∀ i : Fin k, x / (addOrderOf (a i) : ℝ) < t i then
    Real.exp (-evenDelta σ * (∑ i : Fin k, t i) - (σ : ℝ) / 2 * (∑ i : Fin k, t i) ^ 2) *
      ∏ i : Fin k, (t i)⁻¹
  else 0

private noncomputable def validTuplesFor (σ k n : ℕ) [NeZero σ] (a : Fin k → ZMod σ) (x : ℝ) :
    Finset (Fin k → ℕ) :=
  let N := Fintype.card (Necklace σ n)
  (Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 N)).filter (fun m =>
    ∑ i : Fin k, m i ≤ N ∧
      ∀ i : Fin k, x * (n : ℝ) ^ ((σ : ℝ) / 2) < ((m i * addOrderOf (a i) : ℕ) : ℝ))

private noncomputable def stepFn (σ k n : ℕ) [NeZero σ] (a : Fin k → ZMod σ) (x : ℝ)
    (t : Fin k → ℝ) : ℝ :=
  let s := (n : ℝ) ^ ((σ : ℝ) / 2)
  ∑ m ∈ validTuplesFor σ k n a x,
    (Set.univ.pi (fun i : Fin k => Set.Ico ((m i : ℝ) / s) (((m i : ℝ) + 1) / s))).indicator
      (fun _ => cycleWeight σ n (∑ i : Fin k, m i) * ∏ i : Fin k, (s / (m i : ℝ))) t

private noncomputable def domFn (σ : ℕ) [NeZero σ] {k : ℕ} (a : Fin k → ZMod σ) (x : ℝ)
    (t : Fin k → ℝ) : ℝ :=
  Real.exp ((σ : ℝ) / 2) *
    ∏ i : Fin k,
      (Set.Ioi (x / (addOrderOf (a i) : ℝ))).indicator
        (fun y => (x / (addOrderOf (a i) : ℝ))⁻¹ * Real.exp (-((σ : ℝ) / 16) * y ^ 2)) (t i)

private lemma addOrderOf_zmod_pos {σ : ℕ} [NeZero σ] (a : ZMod σ) : 0 < addOrderOf a :=
  addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite a)

private lemma addOrderOf_zmod_le {σ : ℕ} [NeZero σ] (a : ZMod σ) : addOrderOf a ≤ σ := by
  have hdvd : addOrderOf a ∣ Fintype.card (ZMod σ) := addOrderOf_dvd_card
  rw [ZMod.card] at hdvd
  exact Nat.le_of_dvd (NeZero.pos σ) hdvd

private lemma domFn_integrable (σ : ℕ) [NeZero σ] {k : ℕ} (a : Fin k → ZMod σ) {x : ℝ} :
    Integrable (domFn σ a x) volume := by
  unfold domFn
  refine Integrable.const_mul ?_ _
  have h1 : ∀ i : Fin k, Integrable
      ((Set.Ioi (x / (addOrderOf (a i) : ℝ))).indicator
        (fun y => (x / (addOrderOf (a i) : ℝ))⁻¹ * Real.exp (-((σ : ℝ) / 16) * y ^ 2))) volume := by
    intro i
    have hσ16 : (0 : ℝ) < (σ : ℝ) / 16 := by
      have : (0 : ℝ) < (σ : ℝ) := by exact_mod_cast NeZero.pos σ
      linarith
    have hg : Integrable (fun y : ℝ => Real.exp (-((σ : ℝ) / 16) * y ^ 2)) volume := by
      simpa [neg_mul] using integrable_exp_neg_mul_sq hσ16
    exact (hg.const_mul _).indicator measurableSet_Ioi
  exact Integrable.fin_nat_prod (μ := fun _ : Fin k => (volume : Measure ℝ)) h1

private lemma stepFn_aestronglyMeasurable (σ k n : ℕ) [NeZero σ] (a : Fin k → ZMod σ) (x : ℝ) :
    AEStronglyMeasurable (stepFn σ k n a x) volume := by
  unfold stepFn
  refine Finset.aestronglyMeasurable_fun_sum (validTuplesFor σ k n a x) fun m _ => ?_
  have hmeas : MeasurableSet (Set.univ.pi (fun i : Fin k =>
      Set.Ico ((m i : ℝ) / (n : ℝ) ^ ((σ : ℝ) / 2)) (((m i : ℝ) + 1) / (n : ℝ) ^ ((σ : ℝ) / 2)))) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  exact (aestronglyMeasurable_const).indicator hmeas

private lemma integral_stepFn_eq {σ k n : ℕ} [NeZero σ] (hn : 1 ≤ n) (a : Fin k → ZMod σ) (x : ℝ) :
    ∫ t : Fin k → ℝ, stepFn σ k n a x t =
      ∑ m ∈ validTuplesFor σ k n a x,
        cycleWeight σ n (∑ i : Fin k, m i) * ∏ i : Fin k, ((m i : ℝ)⁻¹) := by
  set s := (n : ℝ) ^ ((σ : ℝ) / 2)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  unfold stepFn
  have hint : ∀ m ∈ validTuplesFor σ k n a x,
      Integrable ((Set.univ.pi (fun i : Fin k =>
        Set.Ico ((m i : ℝ) / s) (((m i : ℝ) + 1) / s))).indicator
        (fun _ => cycleWeight σ n (∑ i : Fin k, m i) * ∏ i : Fin k, (s / (m i : ℝ)))) volume := by
    intro m _
    have hmeas : MeasurableSet (Set.univ.pi (fun i : Fin k =>
        Set.Ico ((m i : ℝ) / s) (((m i : ℝ) + 1) / s))) :=
      MeasurableSet.univ_pi fun _ => measurableSet_Ico
    have hfin : volume (Set.univ.pi (fun i : Fin k =>
        Set.Ico ((m i : ℝ) / s) (((m i : ℝ) + 1) / s))) < ⊤ := by
      change (Measure.pi fun _ : Fin k => (volume : Measure ℝ)) _ < ⊤
      rw [Measure.pi_pi]
      refine ENNReal.prod_lt_top fun i _ => ?_
      rw [Real.volume_Ico]
      exact ENNReal.ofReal_lt_top
    exact (integrableOn_const hfin.ne).integrable_indicator hmeas
  rw [integral_finsetSum _ hint]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hmeas : MeasurableSet (Set.univ.pi (fun i : Fin k =>
      Set.Ico ((m i : ℝ) / s) (((m i : ℝ) + 1) / s))) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  rw [integral_indicator_const _ hmeas, smul_eq_mul]
  have hvol : (volume (Set.univ.pi (fun i : Fin k =>
      Set.Ico ((m i : ℝ) / s) (((m i : ℝ) + 1) / s)))).toReal = s⁻¹ ^ k := by
    change ((Measure.pi fun _ : Fin k => (volume : Measure ℝ)) _).toReal = s⁻¹ ^ k
    rw [Measure.pi_pi, ENNReal.toReal_prod]
    have h1 : ∀ i : Fin k, (volume (Set.Ico ((m i : ℝ) / s) (((m i : ℝ) + 1) / s))).toReal = s⁻¹ := by
      intro i
      rw [Real.volume_Ico, ENNReal.toReal_ofReal (by
        have : ((m i : ℝ) + 1) / s - (m i : ℝ) / s = s⁻¹ := by field_simp [ne_of_gt hs_pos]; ring
        rw [this]; positivity)]
      field_simp [ne_of_gt hs_pos]; ring
    rw [Finset.prod_congr rfl fun i _ => h1 i, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Measure.real_def, hvol]
  have hprod : s⁻¹ ^ k * ∏ i : Fin k, (s / (m i : ℝ)) = ∏ i : Fin k, ((m i : ℝ)⁻¹) := by
    have hk : s⁻¹ ^ k = ∏ _i : Fin k, s⁻¹ := by simp
    rw [hk, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    field_simp [ne_of_gt hs_pos]
  calc s⁻¹ ^ k * (cycleWeight σ n (∑ i : Fin k, m i) * ∏ i : Fin k, (s / (m i : ℝ)))
      = cycleWeight σ n (∑ i : Fin k, m i) * (s⁻¹ ^ k * ∏ i : Fin k, (s / (m i : ℝ))) := by ring
    _ = cycleWeight σ n (∑ i : Fin k, m i) * ∏ i : Fin k, ((m i : ℝ)⁻¹) := by rw [hprod]

private lemma stepFn_apply_eq {σ k n : ℕ} [NeZero σ] (hn : 1 ≤ n) (a : Fin k → ZMod σ) (x : ℝ)
    (t : Fin k → ℝ) :
    let s := (n : ℝ) ^ ((σ : ℝ) / 2)
    stepFn σ k n a x t =
      if (∀ i : Fin k, 0 ≤ t i) ∧ (fun i => ⌊t i * s⌋₊) ∈ validTuplesFor σ k n a x then
        cycleWeight σ n (∑ i : Fin k, ⌊t i * s⌋₊) * ∏ i : Fin k, (s / ((⌊t i * s⌋₊ : ℕ) : ℝ))
      else 0 := by
  set s := (n : ℝ) ^ ((σ : ℝ) / 2)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  have hmem_iff : ∀ m : Fin k → ℕ,
      t ∈ Set.univ.pi (fun i : Fin k => Set.Ico ((m i : ℝ) / s) (((m i : ℝ) + 1) / s)) ↔
        (∀ i : Fin k, 0 ≤ t i) ∧ m = fun i => ⌊t i * s⌋₊ := by
    intro m
    simp only [Set.mem_univ_pi, Set.mem_Ico]
    constructor
    · intro h
      have hnn : ∀ i, 0 ≤ t i := fun i => le_trans (by positivity) (h i).1
      refine ⟨hnn, funext fun i => ?_⟩
      have h1 : (m i : ℝ) ≤ t i * s := (div_le_iff₀ hs_pos).mp (h i).1
      have h2 : t i * s < (m i : ℝ) + 1 := (lt_div_iff₀ hs_pos).mp (h i).2
      exact (Nat.floor_eq_iff (mul_nonneg (hnn i) (le_of_lt hs_pos))).mpr ⟨h1, h2⟩ |>.symm
    · rintro ⟨hnn, rfl⟩ i
      have hfl := (Nat.floor_eq_iff (mul_nonneg (hnn i) (le_of_lt hs_pos))).mp rfl
      exact ⟨(div_le_iff₀ hs_pos).mpr hfl.1, (lt_div_iff₀ hs_pos).mpr hfl.2⟩
  dsimp only
  unfold stepFn
  split_ifs with hcond
  · rw [Finset.sum_eq_single_of_mem (fun i => ⌊t i * s⌋₊) hcond.2]
    · rw [Set.indicator_of_mem ((hmem_iff _).mpr ⟨hcond.1, rfl⟩)]
    · intro m _ hne
      rw [Set.indicator_of_notMem (fun hm => hne ((hmem_iff m).mp hm).2)]
  · refine Finset.sum_eq_zero fun m hm => ?_
    rw [Set.indicator_of_notMem]
    intro hmem
    obtain ⟨hnn, rfl⟩ := (hmem_iff m).mp hmem
    exact hcond ⟨hnn, hm⟩

private lemma norm_stepFn_le_domFn {σ k n : ℕ} [NeZero σ] (hn : 1 ≤ n) (a : Fin k → ZMod σ)
    {x : ℝ} (hx : 0 < x) (t : Fin k → ℝ) :
    ‖stepFn σ k n a x t‖ ≤ domFn σ a x t := by
  set s := (n : ℝ) ^ ((σ : ℝ) / 2)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hσ_pos : (0 : ℝ) < (σ : ℝ) := by exact_mod_cast NeZero.pos σ
  have hdom_nn : 0 ≤ domFn σ a x t := by
    unfold domFn
    refine mul_nonneg (le_of_lt (Real.exp_pos _)) (Finset.prod_nonneg fun i _ => ?_)
    by_cases hi : t i ∈ Set.Ioi (x / (addOrderOf (a i) : ℝ))
    · rw [Set.indicator_of_mem hi]
      have ha_pos : (0 : ℝ) < (addOrderOf (a i) : ℝ) := by exact_mod_cast addOrderOf_zmod_pos (a i)
      exact mul_nonneg (inv_nonneg.mpr (div_nonneg (le_of_lt hx) (le_of_lt ha_pos)))
        (le_of_lt (Real.exp_pos _))
    · rw [Set.indicator_of_notMem hi]
  rw [stepFn_apply_eq hn]
  split_ifs with hcond
  · obtain ⟨hnn, hmem⟩ := hcond
    set m : Fin k → ℕ := fun i => ⌊t i * s⌋₊
    have hmem' := hmem
    simp only [validTuplesFor, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hmem'
    obtain ⟨hm_icc, hsum_le, hgt⟩ := hmem'
    have ht_gt : ∀ i : Fin k, x / (addOrderOf (a i) : ℝ) < t i := by
      intro i
      have ha_pos : (0 : ℝ) < (addOrderOf (a i) : ℝ) := by exact_mod_cast addOrderOf_zmod_pos (a i)
      have h1 : x * s < (m i : ℝ) * (addOrderOf (a i) : ℝ) := by
        have := hgt i; push_cast at this; exact this
      have h2 : (m i : ℝ) ≤ t i * s := Nat.floor_le (mul_nonneg (hnn i) (le_of_lt hs_pos))
      have h3 : x / (addOrderOf (a i) : ℝ) * s < (m i : ℝ) := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ ha_pos]; exact h1
      have h4 : x / (addOrderOf (a i) : ℝ) * s < t i * s := lt_of_lt_of_le h3 h2
      exact (mul_lt_mul_iff_left₀ hs_pos).mp h4
    have hval_nn : 0 ≤ cycleWeight σ n (∑ i : Fin k, m i) * ∏ i : Fin k, (s / (m i : ℝ)) :=
      mul_nonneg (cycleWeight_nonneg σ n _) (Finset.prod_nonneg fun i _ => by positivity)
    rw [Real.norm_of_nonneg hval_nn]
    have hcw : cycleWeight σ n (∑ i : Fin k, m i) ≤
        Real.exp ((σ : ℝ) / 2) * ∏ i : Fin k, Real.exp (-((σ : ℝ) / 16) * (t i) ^ 2) := by
      set M := ∑ i : Fin k, m i
      have hM_ge : (∑ i : Fin k, t i) * s / 2 ≤ (M : ℝ) := by
        have h1 : ∀ i : Fin k, t i * s / 2 ≤ (m i : ℝ) := by
          intro i
          have hm1 : 1 ≤ m i := (hm_icc i).1
          have hlt : t i * s < (m i : ℝ) + 1 := Nat.lt_floor_add_one (t i * s)
          have hm1' : (1 : ℝ) ≤ (m i : ℝ) := by exact_mod_cast hm1
          linarith
        calc (∑ i : Fin k, t i) * s / 2 = ∑ i : Fin k, (t i * s / 2) := by
                rw [Finset.sum_mul, Finset.sum_div]
          _ ≤ ∑ i : Fin k, (m i : ℝ) := Finset.sum_le_sum fun i _ => h1 i
          _ = (M : ℝ) := by simp [M]
      have hsq_ge : (∑ i : Fin k, (t i) ^ 2) ≤ (∑ i : Fin k, t i) ^ 2 := by
        have hnonneg : ∀ i : Fin k, 0 ≤ t i := hnn
        have : ∀ S : Finset (Fin k), ∑ i ∈ S, (t i) ^ 2 ≤ (∑ i ∈ S, t i) ^ 2 := by
          intro S
          induction S using Finset.induction_on with
          | empty => simp
          | insert a S ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            have hS_nn : 0 ≤ ∑ i ∈ S, t i := Finset.sum_nonneg fun i _ => hnonneg i
            nlinarith [hnonneg a, hS_nn]
        exact this Finset.univ
      have hpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ σ := one_le_pow₀ (by exact_mod_cast hn)
      have hs_sq : s * s = (n : ℝ) ^ σ := by
        dsimp [s]; rw [← Real.rpow_add hn_pos, add_halves, Real.rpow_natCast]
      have hM_quad : (M : ℝ) ^ 2 / 2 - 1 ≤ (M : ℝ) * ((M : ℝ) - 1) := by nlinarith
      have hM2_ge : ((∑ i : Fin k, t i) ^ 2 * (n : ℝ) ^ σ) / 4 ≤ (M : ℝ) ^ 2 := by
        have hts_nn : 0 ≤ (∑ i : Fin k, t i) * s / 2 :=
          div_nonneg (mul_nonneg (Finset.sum_nonneg fun i _ => hnn i) (le_of_lt hs_pos)) (by norm_num)
        have hsq := mul_self_le_mul_self hts_nn hM_ge
        calc ((∑ i : Fin k, t i) ^ 2 * (n : ℝ) ^ σ) / 4
            = ((∑ i : Fin k, t i) * s / 2) * ((∑ i : Fin k, t i) * s / 2) := by
                rw [← hs_sq]; ring
          _ ≤ (M : ℝ) * (M : ℝ) := hsq
          _ = (M : ℝ) ^ 2 := (sq _).symm
      have hexp_le : -(σ : ℝ) * ((M : ℝ) * ((M : ℝ) - 1) / 2) / (n : ℝ) ^ σ ≤
          (σ : ℝ) / 2 + ∑ i : Fin k, (-((σ : ℝ) / 16) * (t i) ^ 2) := by
        rw [← Finset.mul_sum]
        have h1 : (σ : ℝ) * ((M : ℝ) * ((M : ℝ) - 1) / 2) / (n : ℝ) ^ σ ≥
            (σ : ℝ) / 16 * (∑ i : Fin k, (t i) ^ 2) - (σ : ℝ) / 2 := by
          have hdiv1 : (σ : ℝ) / (2 * (n : ℝ) ^ σ) ≤ (σ : ℝ) / 2 := by
            gcongr; linarith
          have hstep1 : ((M : ℝ) * ((M : ℝ) - 1) / 2) / (n : ℝ) ^ σ ≥
              (∑ i : Fin k, (t i) ^ 2) / 16 - 1 / (2 * (n : ℝ) ^ σ) := by
            rw [ge_iff_le, div_sub_div _ _ (by norm_num) (by positivity)]
            have hnum : (∑ i : Fin k, (t i) ^ 2) * (2 * (n : ℝ) ^ σ) - 16 * 1 ≤
                16 * (2 * (n : ℝ) ^ σ) * (((M : ℝ) * ((M : ℝ) - 1) / 2) / (n : ℝ) ^ σ) := by
              have hsimp : 16 * (2 * (n : ℝ) ^ σ) * (((M : ℝ) * ((M : ℝ) - 1) / 2) / (n : ℝ) ^ σ) =
                  16 * ((M : ℝ) * ((M : ℝ) - 1)) := by
                field_simp [ne_of_gt (pow_pos hn_pos σ)]
              rw [hsimp]
              nlinarith [pow_pos hn_pos σ]
            rw [div_le_iff₀ (by positivity)]
            linarith
          have hstep2 := mul_le_mul_of_nonneg_left hstep1 (le_of_lt hσ_pos)
          have hmul_div : (σ : ℝ) * ((∑ i : Fin k, (t i) ^ 2) / 16 - 1 / (2 * (n : ℝ) ^ σ)) =
              (σ : ℝ) / 16 * (∑ i : Fin k, (t i) ^ 2) - (σ : ℝ) / (2 * (n : ℝ) ^ σ) := by ring
          rw [hmul_div, ← mul_div_assoc] at hstep2
          linarith
        rw [neg_mul, neg_div]
        linarith
      calc cycleWeight σ n M
          ≤ Real.exp (-(σ : ℝ) * ((M : ℝ) * ((M : ℝ) - 1) / 2) / (n : ℝ) ^ σ) :=
            cycleWeight_le_exp hn hsum_le
        _ ≤ Real.exp ((σ : ℝ) / 2 + ∑ i : Fin k, (-((σ : ℝ) / 16) * (t i) ^ 2)) :=
            Real.exp_le_exp.mpr hexp_le
        _ = Real.exp ((σ : ℝ) / 2) * ∏ i : Fin k, Real.exp (-((σ : ℝ) / 16) * (t i) ^ 2) := by
            rw [Real.exp_add, Real.exp_sum]
    have hprod_le : ∏ i : Fin k, (s / (m i : ℝ)) ≤
        ∏ i : Fin k, (x / (addOrderOf (a i) : ℝ))⁻¹ := by
      refine Finset.prod_le_prod (fun i _ => by positivity) fun i _ => ?_
      have ha_pos : (0 : ℝ) < (addOrderOf (a i) : ℝ) := by exact_mod_cast addOrderOf_zmod_pos (a i)
      have hm_pos : (0 : ℝ) < (m i : ℝ) := by exact_mod_cast (hm_icc i).1
      have h1 : x * s < (m i : ℝ) * (addOrderOf (a i) : ℝ) := by
        have := hgt i; push_cast at this; exact this
      rw [div_le_iff₀ hm_pos, inv_div, div_mul_eq_mul_div, le_div_iff₀ hx]
      linarith
    unfold domFn
    have hdom_eq : ∏ i : Fin k,
          (Set.Ioi (x / (addOrderOf (a i) : ℝ))).indicator
            (fun y => (x / (addOrderOf (a i) : ℝ))⁻¹ * Real.exp (-((σ : ℝ) / 16) * y ^ 2)) (t i) =
        (∏ i : Fin k, (x / (addOrderOf (a i) : ℝ))⁻¹) *
          ∏ i : Fin k, Real.exp (-((σ : ℝ) / 16) * (t i) ^ 2) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (Set.mem_Ioi.mpr (ht_gt i))]
    rw [hdom_eq]
    calc cycleWeight σ n (∑ i : Fin k, m i) * ∏ i : Fin k, (s / (m i : ℝ))
        ≤ (Real.exp ((σ : ℝ) / 2) * ∏ i : Fin k, Real.exp (-((σ : ℝ) / 16) * (t i) ^ 2)) *
            ∏ i : Fin k, (x / (addOrderOf (a i) : ℝ))⁻¹ :=
          mul_le_mul hcw hprod_le (Finset.prod_nonneg fun i _ => by positivity)
            (mul_nonneg (le_of_lt (Real.exp_pos _)) (Finset.prod_nonneg fun i _ => le_of_lt (Real.exp_pos _)))
      _ = Real.exp ((σ : ℝ) / 2) *
            ((∏ i : Fin k, (x / (addOrderOf (a i) : ℝ))⁻¹) *
              ∏ i : Fin k, Real.exp (-((σ : ℝ) / 16) * (t i) ^ 2)) := by ring
  · rw [norm_zero]; exact hdom_nn

private lemma volume_coord_eq_zero {k : ℕ} (i : Fin k) (c : ℝ) :
    (volume : Measure (Fin k → ℝ)) {t : Fin k → ℝ | t i = c} = 0 := by
  have hsub : {t : Fin k → ℝ | t i = c} ⊆
      ⋃ R : ℕ, Set.univ.pi (fun j : Fin k => if j = i then ({c} : Set ℝ) else Set.Icc (-(R : ℝ)) (R : ℝ)) := by
    intro t ht
    obtain ⟨R, hR⟩ := exists_nat_gt (∑ j : Fin k, |t j|)
    refine Set.mem_iUnion.mpr ⟨R, fun j _ => ?_⟩
    dsimp only
    split_ifs with hji
    · subst hji; exact ht
    · have hle : |t j| ≤ ∑ l : Fin k, |t l| :=
        Finset.single_le_sum (fun l _ => abs_nonneg (t l)) (Finset.mem_univ j)
      have habs : |t j| ≤ (R : ℝ) := le_trans hle (le_of_lt hR)
      exact abs_le.mp habs
  refine measure_mono_null hsub (measure_iUnion_null fun R => ?_)
  change (Measure.pi fun _ : Fin k => (volume : Measure ℝ)) _ = 0
  rw [Measure.pi_pi]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp

private lemma tendsto_stepFn_ae {σ k : ℕ} [NeZero σ] (a : Fin k → ZMod σ) {x : ℝ} (hx : 0 < x) :
    ∀ᵐ t : Fin k → ℝ ∂volume,
      Tendsto (fun n : ℕ => stepFn σ k n a x t) atTop (𝓝 (integrand σ a x t)) := by
  have hnull : (volume : Measure (Fin k → ℝ))
      (⋃ i : Fin k, {t : Fin k → ℝ | t i = x / (addOrderOf (a i) : ℝ)}) = 0 :=
    measure_iUnion_null fun i => volume_coord_eq_zero i _
  filter_upwards [compl_mem_ae_iff.mpr hnull] with t ht
  simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at ht
  by_cases hall : ∀ i : Fin k, x / (addOrderOf (a i) : ℝ) < t i
  · -- Inside the open orthant: stepFn → integrand
    have hint_eq : integrand σ a x t =
        Real.exp (-evenDelta σ * (∑ i : Fin k, t i) - (σ : ℝ) / 2 * (∑ i : Fin k, t i) ^ 2) *
          ∏ i : Fin k, (t i)⁻¹ := if_pos hall
    rw [hint_eq]
    have ht_pos : ∀ i : Fin k, 0 < t i := fun i =>
      lt_trans (div_pos hx (by exact_mod_cast addOrderOf_zmod_pos (a i))) (hall i)
    have hs_top := tendsto_rpow_half_atTop σ
    have hinv_s : Tendsto (fun n : ℕ => ((n : ℝ) ^ ((σ : ℝ) / 2))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hs_top
    have hfl_div : ∀ i : Fin k,
        Tendsto (fun n : ℕ => ((⌊t i * (n : ℝ) ^ ((σ : ℝ) / 2)⌋₊ : ℕ) : ℝ) / (n : ℝ) ^ ((σ : ℝ) / 2))
          atTop (𝓝 (t i)) := by
      intro i
      have hlo : Tendsto (fun n : ℕ => t i - ((n : ℝ) ^ ((σ : ℝ) / 2))⁻¹) atTop (𝓝 (t i)) := by
        simpa using tendsto_const_nhds.sub hinv_s
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hs_pos : (0 : ℝ) < (n : ℝ) ^ ((σ : ℝ) / 2) :=
          Real.rpow_pos_of_pos (by exact_mod_cast hn) _
        have hlt := Nat.lt_floor_add_one (t i * (n : ℝ) ^ ((σ : ℝ) / 2))
        rw [le_div_iff₀ hs_pos, sub_mul, inv_mul_cancel₀ (ne_of_gt hs_pos)]
        linarith
      · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hs_pos : (0 : ℝ) < (n : ℝ) ^ ((σ : ℝ) / 2) :=
          Real.rpow_pos_of_pos (by exact_mod_cast hn) _
        rw [div_le_iff₀ hs_pos]
        exact Nat.floor_le (mul_nonneg (le_of_lt (ht_pos i)) (le_of_lt hs_pos))
    -- Eventually m₀ ∈ validTuplesFor
    have hev_mem : ∀ᶠ n : ℕ in atTop,
        1 ≤ n ∧ (fun i => ⌊t i * (n : ℝ) ^ ((σ : ℝ) / 2)⌋₊) ∈ validTuplesFor σ k n a x := by
      have hN_div : Tendsto (fun n : ℕ => (Fintype.card (Necklace σ n) : ℝ) / (n : ℝ) ^ ((σ : ℝ) / 2))
          atTop atTop := by
        have hmiss_s := tendsto_scaled_missRatio σ
        have hmiss0 : Tendsto (fun n : ℕ => missRatio σ n) atTop (𝓝 0) := by
          have h1 := hinv_s.mul hmiss_s
          rw [zero_mul] at h1
          refine h1.congr' ?_
          filter_upwards [Filter.eventually_ge_atTop 1] with n hn
          have hs_pos : (0 : ℝ) < (n : ℝ) ^ ((σ : ℝ) / 2) :=
            Real.rpow_pos_of_pos (by exact_mod_cast hn) _
          field_simp [ne_of_gt hs_pos]
        have hσ_pos : (0 : ℝ) < (σ : ℝ) := by exact_mod_cast NeZero.pos σ
        have hhalf : Tendsto (fun n : ℕ => (1 / (2 * (σ : ℝ))) * (n : ℝ) ^ ((σ : ℝ) / 2)) atTop atTop :=
          Filter.Tendsto.const_mul_atTop (by positivity) hs_top
        refine Filter.tendsto_atTop_mono' _ ?_ hhalf
        filter_upwards [(Filter.eventually_ge_atTop 1).and
          ((Metric.tendsto_nhds.mp hmiss0 (1 / 2) (by norm_num)).mono fun n hn => by
            rw [Real.dist_eq, sub_zero] at hn; exact le_of_lt (lt_of_abs_lt hn))] with n ⟨hn, hsm⟩
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        have hs_pos : (0 : ℝ) < (n : ℝ) ^ ((σ : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
        have hsq : ((n : ℝ) ^ ((σ : ℝ) / 2)) * ((n : ℝ) ^ ((σ : ℝ) / 2)) = (n : ℝ) ^ σ := by
          rw [← Real.rpow_add hn_pos, add_halves, Real.rpow_natCast]
        have h1 : (1 / 2 : ℝ) * (n : ℝ) ^ σ ≤ (σ : ℝ) * (Fintype.card (Necklace σ n) : ℝ) := by
          unfold missRatio at hsm
          rw [Nat.cast_pow, Nat.cast_mul, div_le_iff₀ (pow_pos hn_pos σ)] at hsm
          linarith
        rw [le_div_iff₀ hs_pos]
        have : (1 / (2 * (σ : ℝ))) * (n : ℝ) ^ ((σ : ℝ) / 2) * (n : ℝ) ^ ((σ : ℝ) / 2) =
            (1 / 2 : ℝ) * (n : ℝ) ^ σ / (σ : ℝ) := by
          rw [mul_assoc, hsq]; ring
        rw [this, div_le_iff₀ hσ_pos, mul_comm]
        linarith
      have hsum_lim : Tendsto (fun n : ℕ =>
          ((∑ i : Fin k, ⌊t i * (n : ℝ) ^ ((σ : ℝ) / 2)⌋₊ : ℕ) : ℝ) / (n : ℝ) ^ ((σ : ℝ) / 2))
          atTop (𝓝 (∑ i : Fin k, t i)) := by
        simpa [Nat.cast_sum, Finset.sum_div] using tendsto_finsetSum Finset.univ (fun i _ => hfl_div i)
      have hev_sum : ∀ᶠ n : ℕ in atTop,
          ∑ i : Fin k, ⌊t i * (n : ℝ) ^ ((σ : ℝ) / 2)⌋₊ ≤ Fintype.card (Necklace σ n) := by
        filter_upwards [(Filter.eventually_ge_atTop 1).and
          ((tendsto_order.mp hsum_lim).2 ((∑ i : Fin k, t i) + 1) (by linarith) |>.and
            (tendsto_atTop.mp hN_div ((∑ i : Fin k, t i) + 1)))] with n ⟨hn, hlt, hge⟩
        have hs_pos : (0 : ℝ) < (n : ℝ) ^ ((σ : ℝ) / 2) :=
          Real.rpow_pos_of_pos (by exact_mod_cast hn) _
        have hle' : ((∑ i : Fin k, ⌊t i * (n : ℝ) ^ ((σ : ℝ) / 2)⌋₊ : ℕ) : ℝ) ≤
            (Fintype.card (Necklace σ n) : ℝ) := by
          have := le_trans (le_of_lt hlt) hge
          exact (div_le_div_iff_of_pos_right hs_pos).mp this
        exact_mod_cast hle'
      have hev_i : ∀ i : Fin k, ∀ᶠ n : ℕ in atTop,
          1 ≤ ⌊t i * (n : ℝ) ^ ((σ : ℝ) / 2)⌋₊ ∧
            x * (n : ℝ) ^ ((σ : ℝ) / 2) < ((⌊t i * (n : ℝ) ^ ((σ : ℝ) / 2)⌋₊ * addOrderOf (a i) : ℕ) : ℝ) := by
        intro i
        have h1 := (tendsto_order.mp (hfl_div i)).1 (x / (addOrderOf (a i) : ℝ)) (hall i)
        have h2 := tendsto_atTop.mp (Filter.Tendsto.const_mul_atTop (ht_pos i) hs_top) 1
        filter_upwards [(Filter.eventually_ge_atTop 1).and (h1.and h2)] with n ⟨hn, hgt_i, hge1⟩
        have hs_pos : (0 : ℝ) < (n : ℝ) ^ ((σ : ℝ) / 2) :=
          Real.rpow_pos_of_pos (by exact_mod_cast hn) _
        have ha_pos : (0 : ℝ) < (addOrderOf (a i) : ℝ) := by exact_mod_cast addOrderOf_zmod_pos (a i)
        refine ⟨(Nat.le_floor_iff (mul_nonneg (le_of_lt (ht_pos i)) (le_of_lt hs_pos))).mpr (by simpa using hge1), ?_⟩
        rw [Nat.cast_mul]
        have h3 := (lt_div_iff₀ hs_pos).mp hgt_i
        have h4 : x * (n : ℝ) ^ ((σ : ℝ) / 2) =
            (x / (addOrderOf (a i) : ℝ) * (n : ℝ) ^ ((σ : ℝ) / 2)) * (addOrderOf (a i) : ℝ) := by
          field_simp [ne_of_gt ha_pos]
        rw [h4]
        exact mul_lt_mul_of_pos_right h3 ha_pos
      have hev_all : ∀ᶠ n : ℕ in atTop, ∀ i : Fin k,
          1 ≤ ⌊t i * (n : ℝ) ^ ((σ : ℝ) / 2)⌋₊ ∧
            x * (n : ℝ) ^ ((σ : ℝ) / 2) < ((⌊t i * (n : ℝ) ^ ((σ : ℝ) / 2)⌋₊ * addOrderOf (a i) : ℕ) : ℝ) :=
        Filter.eventually_all.mpr hev_i
      filter_upwards [(Filter.eventually_ge_atTop 1).and (hev_sum.and hev_all)] with n ⟨hn, hsum, hall_i⟩
      refine ⟨hn, ?_⟩
      simp only [validTuplesFor, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
      refine ⟨fun i => ⟨(hall_i i).1, le_trans (Finset.single_le_sum
          (f := fun j : Fin k => ⌊t j * (n : ℝ) ^ ((σ : ℝ) / 2)⌋₊) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)) hsum⟩, hsum, fun i => (hall_i i).2⟩
    -- Now combine cycleWeight limit and product limit
    cases k with
    | zero =>
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev_mem] with n ⟨hn, hmem⟩
      rw [stepFn_apply_eq hn, if_pos ⟨fun i => Fin.elim0 i, hmem⟩]
      simp [cycleWeight]
    | succ k' =>
      have hsum_pos : 0 < ∑ i : Fin (k' + 1), t i :=
        Finset.sum_pos (fun i _ => ht_pos i) Finset.univ_nonempty
      have hsum_lim : Tendsto (fun n : ℕ =>
          ((∑ i : Fin (k' + 1), ⌊t i * (n : ℝ) ^ ((σ : ℝ) / 2)⌋₊ : ℕ) : ℝ) / (n : ℝ) ^ ((σ : ℝ) / 2))
          atTop (𝓝 (∑ i : Fin (k' + 1), t i)) := by
        simpa [Nat.cast_sum, Finset.sum_div] using tendsto_finsetSum Finset.univ (fun i _ => hfl_div i)
      have hcw_lim := tendsto_cycleWeight hsum_pos hsum_lim
      have hprod_lim : Tendsto (fun n : ℕ =>
          ∏ i : Fin (k' + 1), ((n : ℝ) ^ ((σ : ℝ) / 2) / ((⌊t i * (n : ℝ) ^ ((σ : ℝ) / 2)⌋₊ : ℕ) : ℝ)))
          atTop (𝓝 (∏ i : Fin (k' + 1), (t i)⁻¹)) := by
        refine tendsto_finsetProd Finset.univ fun i _ => ?_
        have hinv := (hfl_div i).inv₀ (ne_of_gt (ht_pos i))
        refine hinv.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with n _
        rw [inv_div]
      refine (hcw_lim.mul hprod_lim).congr' ?_
      filter_upwards [hev_mem] with n ⟨hn, hmem⟩
      rw [stepFn_apply_eq hn, if_pos ⟨fun i => le_of_lt (ht_pos i), hmem⟩]
  · -- Outside the open orthant: there is some i with t i < x / ord(a i), so stepFn = 0 eventually
    have hint_eq : integrand σ a x t = 0 := if_neg hall
    rw [hint_eq]
    push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    have hi₀_lt : t i₀ < x / (addOrderOf (a i₀) : ℝ) := lt_of_le_of_ne hi₀ (ht i₀)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [stepFn_apply_eq hn, if_neg]
    rintro ⟨hnn, hmem⟩
    simp only [validTuplesFor, Finset.mem_filter] at hmem
    have hgt := hmem.2.2 i₀
    have hs_pos : (0 : ℝ) < (n : ℝ) ^ ((σ : ℝ) / 2) :=
      Real.rpow_pos_of_pos (by exact_mod_cast hn) _
    have ha_pos : (0 : ℝ) < (addOrderOf (a i₀) : ℝ) := by exact_mod_cast addOrderOf_zmod_pos (a i₀)
    have hfl_le : ((⌊t i₀ * (n : ℝ) ^ ((σ : ℝ) / 2)⌋₊ : ℕ) : ℝ) ≤ t i₀ * (n : ℝ) ^ ((σ : ℝ) / 2) :=
      Nat.floor_le (mul_nonneg (hnn i₀) (le_of_lt hs_pos))
    have h1 : x * (n : ℝ) ^ ((σ : ℝ) / 2) <
        ((⌊t i₀ * (n : ℝ) ^ ((σ : ℝ) / 2)⌋₊ : ℕ) : ℝ) * (addOrderOf (a i₀) : ℝ) := by
      push_cast at hgt; exact hgt
    have h2 : t i₀ * (n : ℝ) ^ ((σ : ℝ) / 2) * (addOrderOf (a i₀) : ℝ) < x * (n : ℝ) ^ ((σ : ℝ) / 2) := by
      have h3 := mul_lt_mul_of_pos_right hi₀_lt (mul_pos hs_pos ha_pos)
      have h4 : x / (addOrderOf (a i₀) : ℝ) * ((n : ℝ) ^ ((σ : ℝ) / 2) * (addOrderOf (a i₀) : ℝ)) =
          x * (n : ℝ) ^ ((σ : ℝ) / 2) := by field_simp [ne_of_gt ha_pos]
      linarith
    have h3 : ((⌊t i₀ * (n : ℝ) ^ ((σ : ℝ) / 2)⌋₊ : ℕ) : ℝ) * (addOrderOf (a i₀) : ℝ) ≤
        t i₀ * (n : ℝ) ^ ((σ : ℝ) / 2) * (addOrderOf (a i₀) : ℝ) :=
      mul_le_mul_of_nonneg_right hfl_le (le_of_lt ha_pos)
    linarith

private lemma tendsto_discreteSum {σ k : ℕ} [NeZero σ] (a : Fin k → ZMod σ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ =>
      ∑ m ∈ validTuplesFor σ k n a x,
        cycleWeight σ n (∑ i : Fin k, m i) * ∏ i : Fin k, ((m i : ℝ)⁻¹))
      atTop (𝓝 (∫ t : Fin k → ℝ, integrand σ a x t)) := by
  have hshift : Tendsto (fun n : ℕ => ∫ t : Fin k → ℝ, stepFn σ k (n + 1) a x t) atTop
      (𝓝 (∫ t : Fin k → ℝ, integrand σ a x t)) := by
    refine tendsto_integral_of_dominated_convergence (domFn σ a x)
      (fun n => stepFn_aestronglyMeasurable σ k (n + 1) a x)
      (domFn_integrable σ a)
      (fun n => Filter.Eventually.of_forall fun t =>
        norm_stepFn_le_domFn (Nat.succ_pos n) a hx t)
      ?_
    filter_upwards [tendsto_stepFn_ae a hx] with t ht
    exact ht.comp (tendsto_add_atTop_nat 1)
  have h1 : Tendsto (fun n : ℕ => ∫ t : Fin k → ℝ, stepFn σ k n a x t) atTop
      (𝓝 (∫ t : Fin k → ℝ, integrand σ a x t)) :=
    (tendsto_add_atTop_iff_nat 1).mp hshift
  exact h1.congr' (by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact integral_stepFn_eq hn a x)

/-! #### Limit binomial moments, Bonferroni convergence, Stieltjes probability measure, and `main` -/

private noncomputable def limitMoment (σ k : ℕ) [NeZero σ] (x : ℝ) : ℝ :=
  if k = 0 then 1
  else ((k.factorial : ℝ)⁻¹) * ((σ : ℝ)⁻¹) ^ k *
    ∑ a : Fin k → ZMod σ, ∫ t : Fin k → ℝ, integrand σ a x t

private lemma integrand_nonneg (σ : ℕ) [NeZero σ] {k : ℕ} (a : Fin k → ZMod σ) {x : ℝ}
    (hx : 0 < x) (t : Fin k → ℝ) : 0 ≤ integrand σ a x t := by
  unfold integrand
  split_ifs with hall
  · refine mul_nonneg (le_of_lt (Real.exp_pos _)) (Finset.prod_nonneg fun i _ => ?_)
    have ha_pos : (0 : ℝ) < (addOrderOf (a i) : ℝ) := by exact_mod_cast addOrderOf_zmod_pos (a i)
    exact inv_nonneg.mpr (le_of_lt (lt_trans (div_pos hx ha_pos) (hall i)))
  · exact le_rfl

private lemma integrand_integrable (σ : ℕ) [NeZero σ] {k : ℕ} (a : Fin k → ZMod σ) {x : ℝ}
    (hx : 0 < x) : Integrable (integrand σ a x) volume := by
  have hmeas : AEStronglyMeasurable (integrand σ a x) volume :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => stepFn_aestronglyMeasurable σ k n a x)
      (tendsto_stepFn_ae a hx)
  refine (domFn_integrable σ a (x := x)).mono' hmeas ?_
  filter_upwards [tendsto_stepFn_ae a hx] with t ht
  exact le_of_tendsto ht.norm (Filter.eventually_atTop.mpr ⟨1, fun n hn =>
    norm_stepFn_le_domFn hn a hx t⟩)

private lemma tendsto_binomial_moment {r σ : ℕ} [NeZero σ] (hσr : σ ≤ r) (k : ℕ)
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ =>
      (∑ rule : Rule r n, (((LongCycles (σ := σ) rule (x * (n : ℝ) ^ ((σ : ℝ) / 2))).card.choose k : ℕ) : ℝ)) /
        (Fintype.card (Rule r n) : ℝ))
      atTop (𝓝 (limitMoment σ k x)) := by
  cases k with
  | zero =>
    have hlim : limitMoment σ 0 x = 1 := by simp [limitMoment]
    rw [hlim]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hcard_pos : (0 : ℝ) < (Fintype.card (Rule r n) : ℝ) := by
      have : 0 < Fintype.card (Rule r n) := by
        rw [Fintype.card_fun, Fintype.card_fin]
        exact pow_pos (by omega) _
      exact_mod_cast this
    simp only [Nat.choose_zero_right, Nat.cast_one, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, div_self (ne_of_gt hcard_pos)]
  | succ k' =>
    set k := k' + 1
    have hlim : limitMoment σ k x =
        ((k.factorial : ℝ)⁻¹) * ((σ : ℝ)⁻¹) ^ k *
          ∑ a : Fin k → ZMod σ, ∫ t : Fin k → ℝ, integrand σ a x t := by
      simp [limitMoment, k]
    rw [hlim]
    have hsum : Tendsto (fun n : ℕ =>
        ∑ a : Fin k → ZMod σ, ∑ m ∈ validTuplesFor σ k n a x,
          cycleWeight σ n (∑ i : Fin k, m i) * ∏ i : Fin k, ((m i : ℝ)⁻¹))
        atTop (𝓝 (∑ a : Fin k → ZMod σ, ∫ t : Fin k → ℝ, integrand σ a x t)) :=
      tendsto_finsetSum Finset.univ fun a _ => tendsto_discreteSum a hx
    refine (hsum.const_mul (((k.factorial : ℝ)⁻¹) * ((σ : ℝ)⁻¹) ^ k)).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [exact_binomial_moment hσr hn]
    congr 1
    have hpart : validParams σ k n (x * (n : ℝ) ^ ((σ : ℝ) / 2)) =
        (Finset.univ : Finset (Fin k → ZMod σ)).biUnion (fun a =>
          (validTuplesFor σ k n a x).image (fun m => (m, a))) := by
      ext ⟨m, a⟩
      simp only [validParams, validTuplesFor, Finset.mem_filter, Finset.mem_product,
        Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, and_true, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hm1, hm2⟩, hgt⟩
        exact ⟨a, m, ⟨hm1, hm2, hgt⟩, rfl, rfl⟩
      · rintro ⟨a', m', ⟨hm1, hm2, hgt⟩, rfl, rfl⟩
        exact ⟨⟨hm1, hm2⟩, hgt⟩
    have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin k → ZMod σ)) : Set (Fin k → ZMod σ))
        (fun a => (validTuplesFor σ k n a x).image (fun m => (m, a))) := by
      intro a₁ _ a₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p h₁ h₂
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨_, _, h2⟩ := Finset.mem_image.mp h₂
      exact hne (Prod.mk.inj h2).2.symm
    rw [hpart, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_image (fun m₁ _ m₂ _ h => (Prod.mk.inj h).1)]

private lemma limitMoment_nonneg (σ k : ℕ) [NeZero σ] {x : ℝ} (hx : 0 < x) :
    0 ≤ limitMoment σ k x := by
  unfold limitMoment
  split_ifs
  · norm_num
  · refine mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ => ?_)
    exact integral_nonneg fun t => integrand_nonneg σ a hx t

private noncomputable def integrand1D (σ : ℕ) [NeZero σ] (a : ZMod σ) (x y : ℝ) : ℝ :=
  if x / (addOrderOf a : ℝ) < y then
    Real.exp (-evenDelta σ * y - (σ : ℝ) / 2 * y ^ 2) * y⁻¹
  else 0

private lemma integrand1D_eq_integrand_fin1 (σ : ℕ) [NeZero σ] (a : Fin 1 → ZMod σ) (x : ℝ)
    (t : Fin 1 → ℝ) :
    integrand σ a x t = integrand1D σ (a 0) x (t 0) := by
  unfold integrand integrand1D
  have hiff : (∀ i : Fin 1, x / (addOrderOf (a i) : ℝ) < t i) ↔
      x / (addOrderOf (a 0) : ℝ) < t 0 := by
    constructor
    · intro h; exact h 0
    · intro h i; rw [Subsingleton.elim i 0]; exact h
  simp [hiff]

private lemma integral_integrand_fin1_eq_1D (σ : ℕ) [NeZero σ] (a : Fin 1 → ZMod σ) (x : ℝ) :
    ∫ t : Fin 1 → ℝ, integrand σ a x t = ∫ y : ℝ, integrand1D σ (a 0) x y := by
  have h1 : (fun t : Fin 1 → ℝ => integrand σ a x t) =
      fun t : Fin 1 → ℝ => ∏ i : Fin 1, integrand1D σ (a i) x (t i) := by
    funext t
    rw [integrand1D_eq_integrand_fin1, Fin.prod_univ_one]
  rw [h1, integral_fin_nat_prod_volume_eq_prod, Fin.prod_univ_one]

private lemma limitMoment_one_eq_1D (σ : ℕ) [NeZero σ] (x : ℝ) :
    limitMoment σ 1 x = (σ : ℝ)⁻¹ * ∑ a : ZMod σ, ∫ y : ℝ, integrand1D σ a x y := by
  unfold limitMoment
  simp only [Nat.one_ne_zero, ↓reduceIte, Nat.factorial_one, Nat.cast_one, inv_one, one_mul, pow_one]
  congr 1
  let e : (Fin 1 → ZMod σ) ≃ ZMod σ := Equiv.funUnique (Fin 1) (ZMod σ)
  rw [← Equiv.sum_comp e (fun a : ZMod σ => ∫ y : ℝ, integrand1D σ a x y)]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact integral_integrand_fin1_eq_1D σ a x

private lemma integrand1D_integrable (σ : ℕ) [NeZero σ] (a : ZMod σ) {x : ℝ} (hx : 0 < x) :
    Integrable (integrand1D σ a x) volume := by
  have hσ2 : (0 : ℝ) < (σ : ℝ) / 2 := by
    have : (0 : ℝ) < (σ : ℝ) := by exact_mod_cast NeZero.pos σ
    linarith
  have hdom : Integrable ((Set.Ioi (x / (addOrderOf a : ℝ))).indicator
      (fun y => (x / (addOrderOf a : ℝ))⁻¹ * Real.exp (-((σ : ℝ) / 2) * y ^ 2))) volume := by
    have hg : Integrable (fun y : ℝ => Real.exp (-((σ : ℝ) / 2) * y ^ 2)) volume := by
      simpa [neg_mul] using integrable_exp_neg_mul_sq hσ2
    exact (hg.const_mul _).indicator measurableSet_Ioi
  have hmeas : AEStronglyMeasurable (integrand1D σ a x) volume := by
    have hm : Measurable (integrand1D σ a x) := by
      unfold integrand1D
      exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
        (by fun_prop) measurable_const
    exact hm.aestronglyMeasurable
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun y => ?_)
  have ha_pos : (0 : ℝ) < (addOrderOf a : ℝ) := by exact_mod_cast addOrderOf_zmod_pos a
  have hδ_nn : 0 ≤ evenDelta σ := by unfold evenDelta; split_ifs <;> norm_num
  by_cases hy : x / (addOrderOf a : ℝ) < y
  · have hy_pos : 0 < y := lt_trans (div_pos hx ha_pos) hy
    rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hy)]
    unfold integrand1D
    rw [if_pos hy, Real.norm_of_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) (inv_nonneg.mpr (le_of_lt hy_pos)))]
    have hexp : Real.exp (-evenDelta σ * y - (σ : ℝ) / 2 * y ^ 2) ≤ Real.exp (-((σ : ℝ) / 2) * y ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      nlinarith
    have hinv : y⁻¹ ≤ (x / (addOrderOf a : ℝ))⁻¹ :=
      inv_anti₀ (div_pos hx ha_pos) (le_of_lt hy)
    calc Real.exp (-evenDelta σ * y - (σ : ℝ) / 2 * y ^ 2) * y⁻¹
        ≤ Real.exp (-((σ : ℝ) / 2) * y ^ 2) * (x / (addOrderOf a : ℝ))⁻¹ :=
          mul_le_mul hexp hinv (inv_nonneg.mpr (le_of_lt hy_pos)) (le_of_lt (Real.exp_pos _))
      _ = (x / (addOrderOf a : ℝ))⁻¹ * Real.exp (-((σ : ℝ) / 2) * y ^ 2) := mul_comm _ _
  · rw [Set.indicator_of_notMem (Set.mem_Ioi.not.mpr hy)]
    unfold integrand1D
    rw [if_neg hy, norm_zero]

private lemma limitMoment_le_pow_div_factorial (σ k : ℕ) [NeZero σ] {x : ℝ} (hx : 0 < x) :
    limitMoment σ k x ≤ (limitMoment σ 1 x) ^ k / (k.factorial : ℝ) := by
  cases k with
  | zero => simp [limitMoment]
  | succ k' =>
    set k := k' + 1
    rw [limitMoment_one_eq_1D]
    unfold limitMoment
    simp only [show k ≠ 0 by omega, ↓reduceIte]
    have hprod_bound : ∀ a : Fin k → ZMod σ,
        ∫ t : Fin k → ℝ, integrand σ a x t ≤ ∏ i : Fin k, ∫ y : ℝ, integrand1D σ (a i) x y := by
      intro a
      rw [← integral_fin_nat_prod_volume_eq_prod (fun i y => integrand1D σ (a i) x y)]
      refine integral_mono (integrand_integrable σ a hx)
        (Integrable.fin_nat_prod (μ := fun _ : Fin k => (volume : Measure ℝ))
          fun i => integrand1D_integrable σ (a i) hx) (fun t => ?_)
      unfold integrand
      split_ifs with hall
      · have hprod_eq : ∏ i : Fin k, integrand1D σ (a i) x (t i) =
            Real.exp (-evenDelta σ * (∑ i : Fin k, t i) - (σ : ℝ) / 2 * (∑ i : Fin k, (t i) ^ 2)) *
              ∏ i : Fin k, (t i)⁻¹ := by
          have h1 : ∀ i : Fin k, integrand1D σ (a i) x (t i) =
              Real.exp (-evenDelta σ * t i - (σ : ℝ) / 2 * (t i) ^ 2) * (t i)⁻¹ := fun i => by
            unfold integrand1D; exact if_pos (hall i)
          simp_rw [h1, Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_sub_distrib,
            ← Finset.mul_sum]
        rw [hprod_eq]
        have ht_nn : ∀ i : Fin k, 0 ≤ t i := fun i =>
          le_of_lt (lt_trans (div_pos hx (by exact_mod_cast addOrderOf_zmod_pos (a i))) (hall i))
        have hsq_le : ∑ i : Fin k, (t i) ^ 2 ≤ (∑ i : Fin k, t i) ^ 2 := by
          have : ∀ S : Finset (Fin k), ∑ i ∈ S, (t i) ^ 2 ≤ (∑ i ∈ S, t i) ^ 2 := by
            intro S
            induction S using Finset.induction_on with
            | empty => simp
            | insert b S hb ih =>
              rw [Finset.sum_insert hb, Finset.sum_insert hb]
              have hS_nn : 0 ≤ ∑ i ∈ S, t i := Finset.sum_nonneg fun i _ => ht_nn i
              nlinarith [ht_nn b, hS_nn]
          exact this Finset.univ
        have hσ_nn : (0 : ℝ) ≤ (σ : ℝ) / 2 := by positivity
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
          (Finset.prod_nonneg fun i _ => inv_nonneg.mpr (ht_nn i))
        nlinarith
      · refine Finset.prod_nonneg fun i _ => ?_
        unfold integrand1D
        split_ifs with hi
        · exact mul_nonneg (le_of_lt (Real.exp_pos _))
            (inv_nonneg.mpr (le_of_lt (lt_trans (div_pos hx (Nat.cast_pos.mpr (addOrderOf_zmod_pos (a i)))) hi)))
        · exact le_rfl
    have hsum_le : ∑ a : Fin k → ZMod σ, ∫ t : Fin k → ℝ, integrand σ a x t ≤
        (∑ a : ZMod σ, ∫ y : ℝ, integrand1D σ a x y) ^ k := by
      calc ∑ a : Fin k → ZMod σ, ∫ t : Fin k → ℝ, integrand σ a x t
          ≤ ∑ a : Fin k → ZMod σ, ∏ i : Fin k, ∫ y : ℝ, integrand1D σ (a i) x y :=
            Finset.sum_le_sum fun a _ => hprod_bound a
        _ = (∑ a : ZMod σ, ∫ y : ℝ, integrand1D σ a x y) ^ k := by
            rw [← Fintype.prod_sum (fun (_ : Fin k) (a : ZMod σ) => ∫ y : ℝ, integrand1D σ a x y)]
            simp
    rw [mul_pow, div_eq_inv_mul]
    calc ((k.factorial : ℝ)⁻¹) * ((σ : ℝ)⁻¹) ^ k * ∑ a : Fin k → ZMod σ, ∫ t : Fin k → ℝ, integrand σ a x t
        ≤ ((k.factorial : ℝ)⁻¹) * ((σ : ℝ)⁻¹) ^ k * (∑ a : ZMod σ, ∫ y : ℝ, integrand1D σ a x y) ^ k := by
          gcongr
      _ = ((k.factorial : ℝ)⁻¹) * (((σ : ℝ)⁻¹) ^ k * (∑ a : ZMod σ, ∫ y : ℝ, integrand1D σ a x y) ^ k) := by
          ring

private lemma limitMoment_one_pos (σ : ℕ) [NeZero σ] {x : ℝ} (hx : 0 < x) :
    0 < limitMoment σ 1 x := by
  rw [limitMoment_one_eq_1D]
  have hσ_pos : (0 : ℝ) < (σ : ℝ) := by exact_mod_cast NeZero.pos σ
  refine mul_pos (inv_pos.mpr hσ_pos) ?_
  have h0_pos : 0 < ∫ y : ℝ, integrand1D σ 0 x y := by
    have hord0 : addOrderOf (0 : ZMod σ) = 1 := addOrderOf_zero
    let c : ℝ := Real.exp (-evenDelta σ * (x + 2) - (σ : ℝ) / 2 * (x + 2) ^ 2) * (x + 2)⁻¹
    have hc_pos : 0 < c := mul_pos (Real.exp_pos _) (inv_pos.mpr (by linarith))
    have hind_int : Integrable ((Set.Icc (x + 1) (x + 2)).indicator (fun _ => c)) volume :=
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)).integrable_indicator
        measurableSet_Icc
    have hle : ∫ y : ℝ, (Set.Icc (x + 1) (x + 2)).indicator (fun _ => c) y ≤
        ∫ y : ℝ, integrand1D σ 0 x y := by
      refine integral_mono hind_int (integrand1D_integrable σ 0 hx) fun y => ?_
      by_cases hy : y ∈ Set.Icc (x + 1) (x + 2)
      · rw [Set.indicator_of_mem hy]
        unfold integrand1D
        have hy_gt : x / (addOrderOf (0 : ZMod σ) : ℝ) < y := by
          rw [hord0]; simp; linarith [hy.1]
        rw [if_pos hy_gt]
        have hδ_nn : 0 ≤ evenDelta σ := by unfold evenDelta; split_ifs <;> norm_num
        have hy_pos : 0 < y := by linarith [hy.1]
        have hy_le : y ≤ x + 2 := hy.2
        have hexp : Real.exp (-evenDelta σ * (x + 2) - (σ : ℝ) / 2 * (x + 2) ^ 2) ≤
            Real.exp (-evenDelta σ * y - (σ : ℝ) / 2 * y ^ 2) := by
          refine Real.exp_le_exp.mpr ?_
          have hsq_le : y ^ 2 ≤ (x + 2) ^ 2 := by nlinarith [hy_pos, hy_le]
          nlinarith [hy_pos, hy_le, hδ_nn, hσ_pos, hsq_le]
        have hinv : (x + 2)⁻¹ ≤ y⁻¹ := inv_anti₀ hy_pos hy_le
        exact mul_le_mul hexp hinv (inv_nonneg.mpr (by linarith)) (le_of_lt (Real.exp_pos _))
      · rw [Set.indicator_of_notMem hy]
        unfold integrand1D
        split_ifs with hgt
        · exact mul_nonneg (le_of_lt (Real.exp_pos _))
            (inv_nonneg.mpr (le_of_lt (lt_trans (by rw [hord0]; simpa using hx) hgt)))
        · exact le_rfl
    have hval : ∫ y : ℝ, (Set.Icc (x + 1) (x + 2)).indicator (fun _ => c) y = c := by
      rw [integral_indicator_const _ measurableSet_Icc, Measure.real_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
      ring
    linarith
  have hsum_ge : ∫ y : ℝ, integrand1D σ 0 x y ≤ ∑ a : ZMod σ, ∫ y : ℝ, integrand1D σ a x y :=
    Finset.single_le_sum (f := fun a : ZMod σ => ∫ y : ℝ, integrand1D σ a x y)
      (fun a _ => integral_nonneg fun y => by
        unfold integrand1D
        split_ifs with hi
        · exact mul_nonneg (le_of_lt (Real.exp_pos _))
            (inv_nonneg.mpr (le_of_lt (lt_trans (div_pos hx (Nat.cast_pos.mpr (addOrderOf_zmod_pos a))) hi)))
        · exact le_rfl) (Finset.mem_univ (0 : ZMod σ))
  linarith

private lemma limitMoment_one_le (σ : ℕ) [NeZero σ] {x : ℝ} (hx : 0 < x) :
    limitMoment σ 1 x ≤ (σ : ℝ) / x ^ 2 := by
  have hσ_pos : (0 : ℝ) < (σ : ℝ) := by exact_mod_cast NeZero.pos σ
  set L : ℝ := x / (σ : ℝ)
  have hL_pos : 0 < L := div_pos hx hσ_pos
  have hf'_int : IntegrableOn (fun y : ℝ => y * Real.exp (-((σ : ℝ) / 2) * y ^ 2)) (Set.Ioi L) volume := by
    have hσ4 : (0 : ℝ) < (σ : ℝ) / 4 := by linarith
    have hg0 : Integrable (fun y : ℝ => Real.exp (-((σ : ℝ) / 4) * y ^ 2)) volume := by
      simpa [neg_mul] using integrable_exp_neg_mul_sq hσ4
    have hg : Integrable (fun y : ℝ => (1 + 4 / (σ : ℝ)) * Real.exp (-((σ : ℝ) / 4) * y ^ 2)) volume :=
      hg0.const_mul _
    refine hg.integrableOn.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy_pos : 0 < y := lt_trans hL_pos hy
    rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt hy_pos) (le_of_lt (Real.exp_pos _)))]
    have hsub : y ≤ (1 + 4 / (σ : ℝ)) * Real.exp (((σ : ℝ) / 4) * y ^ 2) := by
      have h1 : 1 + ((σ : ℝ) / 4) * y ^ 2 ≤ Real.exp (((σ : ℝ) / 4) * y ^ 2) := by
        linarith [Real.add_one_le_exp (((σ : ℝ) / 4) * y ^ 2)]
      have h2 : y ≤ (1 + 4 / (σ : ℝ)) * (1 + ((σ : ℝ) / 4) * y ^ 2) := by
        have hmul : (1 + 4 / (σ : ℝ)) * (1 + ((σ : ℝ) / 4) * y ^ 2) =
            1 + 4 / (σ : ℝ) + ((σ : ℝ) / 4) * y ^ 2 + y ^ 2 := by
          field_simp [ne_of_gt hσ_pos]; ring
        rw [hmul]
        have hpos1 : 0 ≤ 4 / (σ : ℝ) := by positivity
        have hpos2 : 0 ≤ ((σ : ℝ) / 4) * y ^ 2 := by positivity
        nlinarith [sq_nonneg (y - 1)]
      have hpos3 : 0 ≤ 1 + 4 / (σ : ℝ) := by positivity
      exact le_trans h2 (mul_le_mul_of_nonneg_left h1 hpos3)
    calc y * Real.exp (-((σ : ℝ) / 2) * y ^ 2)
        ≤ ((1 + 4 / (σ : ℝ)) * Real.exp (((σ : ℝ) / 4) * y ^ 2)) * Real.exp (-((σ : ℝ) / 2) * y ^ 2) :=
          mul_le_mul_of_nonneg_right hsub (le_of_lt (Real.exp_pos _))
      _ = (1 + 4 / (σ : ℝ)) * Real.exp (-((σ : ℝ) / 4) * y ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hint_gauss : ∫ y in Set.Ioi L, y * Real.exp (-((σ : ℝ) / 2) * y ^ 2) =
      (σ : ℝ)⁻¹ * Real.exp (-((σ : ℝ) / 2) * L ^ 2) := by
    let F : ℝ → ℝ := fun y => -((σ : ℝ)⁻¹) * Real.exp (-((σ : ℝ) / 2) * y ^ 2)
    have hderiv : ∀ y ∈ Set.Ici L, HasDerivAt F (y * Real.exp (-((σ : ℝ) / 2) * y ^ 2)) y := by
      intro y _
      have h1 : HasDerivAt (fun t : ℝ => -((σ : ℝ) / 2) * t ^ 2) (-(σ : ℝ) * y) y := by
        have hm := (hasDerivAt_pow 2 y).const_mul (-((σ : ℝ) / 2))
        have hval : -((σ : ℝ) / 2) * ((2 : ℕ) * y ^ (2 - 1)) = -(σ : ℝ) * y := by
          push_cast; ring
        rwa [hval] at hm
      have h2 := (Real.hasDerivAt_exp _).comp y h1
      have h3 := h2.const_mul (-((σ : ℝ)⁻¹))
      have hval2 : -((σ : ℝ)⁻¹) * (Real.exp (-((σ : ℝ) / 2) * y ^ 2) * (-(σ : ℝ) * y)) =
          y * Real.exp (-((σ : ℝ) / 2) * y ^ 2) := by
        have hne : (σ : ℝ) ≠ 0 := ne_of_gt hσ_pos
        field_simp [hne]
      rwa [hval2] at h3
    have htend : Tendsto F atTop (𝓝 0) := by
      have h1 : Tendsto (fun y : ℝ => -((σ : ℝ) / 2) * y ^ 2) atTop atBot := by
        have hsq : Tendsto (fun y : ℝ => y ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
        exact Filter.Tendsto.const_mul_atTop_of_neg (by linarith) hsq
      have h2 := (Real.tendsto_exp_atBot.comp h1).const_mul (-((σ : ℝ)⁻¹))
      simpa [F] using h2
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hf'_int htend
    simpa [F] using hftc
  have hterm : ∀ a : ZMod σ, ∫ y : ℝ, integrand1D σ a x y ≤ (σ : ℝ) / x ^ 2 := by
    intro a
    have ha_le : (addOrderOf a : ℝ) ≤ (σ : ℝ) := by exact_mod_cast addOrderOf_zmod_le a
    have ha_pos : (0 : ℝ) < (addOrderOf a : ℝ) := by exact_mod_cast addOrderOf_zmod_pos a
    have hL_le : L ≤ x / (addOrderOf a : ℝ) := by
      dsimp [L]; exact div_le_div_of_nonneg_left (le_of_lt hx) ha_pos ha_le
    have hdom_int : Integrable ((Set.Ioi L).indicator
        (fun y => L⁻¹ ^ 2 * (y * Real.exp (-((σ : ℝ) / 2) * y ^ 2)))) volume :=
      IntegrableOn.integrable_indicator (hf'_int.const_mul (L⁻¹ ^ 2)) measurableSet_Ioi
    have hle : ∫ y : ℝ, integrand1D σ a x y ≤
        ∫ y : ℝ, (Set.Ioi L).indicator (fun y => L⁻¹ ^ 2 * (y * Real.exp (-((σ : ℝ) / 2) * y ^ 2))) y := by
      refine integral_mono (integrand1D_integrable σ a hx) hdom_int fun y => ?_
      unfold integrand1D
      by_cases hy : x / (addOrderOf a : ℝ) < y
      · have hyL : L < y := lt_of_le_of_lt hL_le hy
        rw [if_pos hy, Set.indicator_of_mem (Set.mem_Ioi.mpr hyL)]
        have hδ_nn : 0 ≤ evenDelta σ := by unfold evenDelta; split_ifs <;> norm_num
        have hexp : Real.exp (-evenDelta σ * y - (σ : ℝ) / 2 * y ^ 2) ≤
            Real.exp (-((σ : ℝ) / 2) * y ^ 2) :=
          Real.exp_le_exp.mpr (by nlinarith [lt_trans hL_pos hyL])
        have hinv : y⁻¹ ≤ L⁻¹ ^ 2 * y := by
          have hy_pos : 0 < y := lt_trans hL_pos hyL
          rw [inv_pow, inv_mul_eq_div, le_div_iff₀ (pow_pos hL_pos 2),
            inv_mul_le_iff₀ hy_pos]
          nlinarith [hL_pos, hyL]
        calc Real.exp (-evenDelta σ * y - (σ : ℝ) / 2 * y ^ 2) * y⁻¹
            ≤ Real.exp (-((σ : ℝ) / 2) * y ^ 2) * (L⁻¹ ^ 2 * y) :=
              mul_le_mul hexp hinv (inv_nonneg.mpr (le_of_lt (lt_trans hL_pos hyL)))
                (le_of_lt (Real.exp_pos _))
          _ = L⁻¹ ^ 2 * (y * Real.exp (-((σ : ℝ) / 2) * y ^ 2)) := by ring
      · rw [if_neg hy]
        by_cases hyL : L < y
        · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hyL)]
          exact mul_nonneg (by positivity) (mul_nonneg (le_of_lt (lt_trans hL_pos hyL))
            (le_of_lt (Real.exp_pos _)))
        · rw [Set.indicator_of_notMem (Set.mem_Ioi.not.mpr hyL)]
    rw [integral_indicator measurableSet_Ioi, integral_const_mul, hint_gauss] at hle
    have hexp1 : Real.exp (-((σ : ℝ) / 2) * L ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg L])
    calc ∫ y : ℝ, integrand1D σ a x y
        ≤ L⁻¹ ^ 2 * ((σ : ℝ)⁻¹ * Real.exp (-((σ : ℝ) / 2) * L ^ 2)) := hle
      _ ≤ L⁻¹ ^ 2 * ((σ : ℝ)⁻¹ * 1) := by gcongr
      _ = (σ : ℝ) / x ^ 2 := by
          dsimp [L]; field_simp [ne_of_gt hx, ne_of_gt hσ_pos]
  rw [limitMoment_one_eq_1D]
  calc (σ : ℝ)⁻¹ * ∑ a : ZMod σ, ∫ y : ℝ, integrand1D σ a x y
      ≤ (σ : ℝ)⁻¹ * ∑ _a : ZMod σ, ((σ : ℝ) / x ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hterm a) (inv_nonneg.mpr (le_of_lt hσ_pos))
    _ = (σ : ℝ) / x ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ (ne_of_gt hσ_pos), one_mul]

private lemma limitMoment_continuousOn (σ k : ℕ) [NeZero σ] :
    ContinuousOn (fun x : ℝ => limitMoment σ k x) (Set.Ioi 0) := by
  cases k with
  | zero =>
    have : (fun x : ℝ => limitMoment σ 0 x) = fun _ => 1 := funext fun _ => by simp [limitMoment]
    rw [this]; exact continuousOn_const
  | succ k' =>
    set k := k' + 1
    have hfun : (fun x : ℝ => limitMoment σ k x) =
        fun x => ((k.factorial : ℝ)⁻¹) * ((σ : ℝ)⁻¹) ^ k *
          ∑ a : Fin k → ZMod σ, ∫ t : Fin k → ℝ, integrand σ a x t := by
      funext x; simp [limitMoment, k]
    rw [hfun]
    refine ContinuousOn.mul continuousOn_const (continuousOn_finsetSum Finset.univ fun a _ => ?_)
    intro x₀ hx₀
    have hx₀_pos : 0 < x₀ := hx₀
    refine ContinuousAt.continuousWithinAt ?_
    have hmeas : ∀ᶠ x : ℝ in 𝓝 x₀, AEStronglyMeasurable (integrand σ a x) volume := by
      filter_upwards [Ioi_mem_nhds hx₀_pos] with x hx
      exact (integrand_integrable σ a hx).aestronglyMeasurable
    have hbound : ∀ᶠ x : ℝ in 𝓝 x₀, ∀ᵐ t : Fin k → ℝ ∂volume,
        ‖integrand σ a x t‖ ≤ domFn σ a (x₀ / 2) t := by
      filter_upwards [Ioi_mem_nhds (by linarith : x₀ / 2 < x₀)] with x hx
      have hx_gt : x₀ / 2 < x := hx
      refine Filter.Eventually.of_forall fun t => ?_
      have hx_pos : 0 < x := by linarith
      have hx2_pos : 0 < x₀ / 2 := by linarith
      have hdom_nn : 0 ≤ domFn σ a (x₀ / 2) t := by
        unfold domFn
        refine mul_nonneg (le_of_lt (Real.exp_pos _)) (Finset.prod_nonneg fun i _ => ?_)
        by_cases hi : t i ∈ Set.Ioi ((x₀ / 2) / (addOrderOf (a i) : ℝ))
        · rw [Set.indicator_of_mem hi]
          have ha_pos : (0 : ℝ) < (addOrderOf (a i) : ℝ) := by exact_mod_cast addOrderOf_zmod_pos (a i)
          exact mul_nonneg (inv_nonneg.mpr (div_nonneg (le_of_lt hx2_pos) (le_of_lt ha_pos)))
            (le_of_lt (Real.exp_pos _))
        · rw [Set.indicator_of_notMem hi]
      rw [Real.norm_of_nonneg (integrand_nonneg σ a hx_pos t)]
      unfold integrand
      split_ifs with hall
      · have hall2 : ∀ i : Fin k, (x₀ / 2) / (addOrderOf (a i) : ℝ) < t i := fun i => by
          have ha_pos : (0 : ℝ) < (addOrderOf (a i) : ℝ) := by exact_mod_cast addOrderOf_zmod_pos (a i)
          exact lt_of_le_of_lt (div_le_div_of_nonneg_right (le_of_lt hx) (le_of_lt ha_pos)) (hall i)
        have ht_nn : ∀ i : Fin k, 0 ≤ t i := fun i =>
          le_of_lt (lt_trans (div_pos hx_pos (by exact_mod_cast addOrderOf_zmod_pos (a i))) (hall i))
        have hsq_le : ∑ i : Fin k, (t i) ^ 2 ≤ (∑ i : Fin k, t i) ^ 2 := by
          have : ∀ S : Finset (Fin k), ∑ i ∈ S, (t i) ^ 2 ≤ (∑ i ∈ S, t i) ^ 2 := by
            intro S
            induction S using Finset.induction_on with
            | empty => simp
            | insert b S hb ih =>
              rw [Finset.sum_insert hb, Finset.sum_insert hb]
              have hS_nn : 0 ≤ ∑ i ∈ S, t i := Finset.sum_nonneg fun i _ => ht_nn i
              nlinarith [ht_nn b, hS_nn]
          exact this Finset.univ
        have hδ_nn : 0 ≤ evenDelta σ := by unfold evenDelta; split_ifs <;> norm_num
        have hσ_pos : (0 : ℝ) < (σ : ℝ) := by exact_mod_cast NeZero.pos σ
        have hexp : Real.exp (-evenDelta σ * (∑ i : Fin k, t i) - (σ : ℝ) / 2 * (∑ i : Fin k, t i) ^ 2) ≤
            Real.exp ((σ : ℝ) / 2) * ∏ i : Fin k, Real.exp (-((σ : ℝ) / 16) * (t i) ^ 2) := by
          rw [← Real.exp_sum, ← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          rw [← Finset.mul_sum]
          have hsum_nn : 0 ≤ ∑ i : Fin k, t i := Finset.sum_nonneg fun i _ => ht_nn i
          have hsq_nn : 0 ≤ ∑ i : Fin k, (t i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (t i)
          nlinarith
        have hprod : ∏ i : Fin k, (t i)⁻¹ ≤ ∏ i : Fin k, ((x₀ / 2) / (addOrderOf (a i) : ℝ))⁻¹ := by
          refine Finset.prod_le_prod (fun i _ => inv_nonneg.mpr (ht_nn i)) fun i _ => ?_
          have ha_pos : (0 : ℝ) < (addOrderOf (a i) : ℝ) := by exact_mod_cast addOrderOf_zmod_pos (a i)
          exact inv_anti₀ (div_pos hx2_pos ha_pos) (le_of_lt (hall2 i))
        unfold domFn
        have hdom_eq : ∏ i : Fin k,
              (Set.Ioi ((x₀ / 2) / (addOrderOf (a i) : ℝ))).indicator
                (fun y => ((x₀ / 2) / (addOrderOf (a i) : ℝ))⁻¹ * Real.exp (-((σ : ℝ) / 16) * y ^ 2)) (t i) =
            (∏ i : Fin k, ((x₀ / 2) / (addOrderOf (a i) : ℝ))⁻¹) *
              ∏ i : Fin k, Real.exp (-((σ : ℝ) / 16) * (t i) ^ 2) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => by rw [Set.indicator_of_mem (Set.mem_Ioi.mpr (hall2 i))]
        rw [hdom_eq]
        calc Real.exp (-evenDelta σ * (∑ i : Fin k, t i) - (σ : ℝ) / 2 * (∑ i : Fin k, t i) ^ 2) *
              ∏ i : Fin k, (t i)⁻¹
            ≤ (Real.exp ((σ : ℝ) / 2) * ∏ i : Fin k, Real.exp (-((σ : ℝ) / 16) * (t i) ^ 2)) *
              ∏ i : Fin k, ((x₀ / 2) / (addOrderOf (a i) : ℝ))⁻¹ :=
              mul_le_mul hexp hprod (Finset.prod_nonneg fun i _ => inv_nonneg.mpr (ht_nn i))
                (mul_nonneg (le_of_lt (Real.exp_pos _)) (Finset.prod_nonneg fun i _ => le_of_lt (Real.exp_pos _)))
          _ = Real.exp ((σ : ℝ) / 2) *
                ((∏ i : Fin k, ((x₀ / 2) / (addOrderOf (a i) : ℝ))⁻¹) *
                  ∏ i : Fin k, Real.exp (-((σ : ℝ) / 16) * (t i) ^ 2)) := by ring
      · exact hdom_nn
    have hae_lim : ∀ᵐ t : Fin k → ℝ ∂volume,
        Tendsto (fun x : ℝ => integrand σ a x t) (𝓝 x₀) (𝓝 (integrand σ a x₀ t)) := by
      have hnull : (volume : Measure (Fin k → ℝ))
          (⋃ i : Fin k, {t : Fin k → ℝ | t i = x₀ / (addOrderOf (a i) : ℝ)}) = 0 :=
        measure_iUnion_null fun i => volume_coord_eq_zero i _
      filter_upwards [compl_mem_ae_iff.mpr hnull] with t ht
      simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at ht
      by_cases hall : ∀ i : Fin k, x₀ / (addOrderOf (a i) : ℝ) < t i
      · refine tendsto_const_nhds.congr' ?_
        have hev_i : ∀ i : Fin k, ∀ᶠ x : ℝ in 𝓝 x₀, x / (addOrderOf (a i) : ℝ) < t i := fun i => by
          have ha_pos : (0 : ℝ) < (addOrderOf (a i) : ℝ) := by exact_mod_cast addOrderOf_zmod_pos (a i)
          filter_upwards [Iio_mem_nhds ((div_lt_iff₀ ha_pos).mp (hall i))] with x hx
          exact (div_lt_iff₀ ha_pos).mpr hx
        filter_upwards [Filter.eventually_all.mpr hev_i] with x hx
        unfold integrand; rw [if_pos hall, if_pos hx]
      · refine tendsto_const_nhds.congr' ?_
        push Not at hall
        obtain ⟨i₀, hi₀⟩ := hall
        have hi₀_lt : t i₀ < x₀ / (addOrderOf (a i₀) : ℝ) := lt_of_le_of_ne hi₀ (ht i₀)
        have ha_pos : (0 : ℝ) < (addOrderOf (a i₀) : ℝ) := by exact_mod_cast addOrderOf_zmod_pos (a i₀)
        filter_upwards [Ioi_mem_nhds ((lt_div_iff₀ ha_pos).mp hi₀_lt)] with x hx
        have hnot : ¬ ∀ i : Fin k, x / (addOrderOf (a i) : ℝ) < t i := fun h => by
          have h1 := (div_lt_iff₀ ha_pos).mp (h i₀)
          linarith [Set.mem_Ioi.mp hx]
        unfold integrand
        rw [if_neg (fun h => not_lt_of_ge hi₀ (h i₀)), if_neg hnot]
    exact continuousAt_of_dominated hmeas hbound (domFn_integrable σ a) hae_lim

/-! #### Bonferroni inclusion-exclusion and limiting Stieltjes probability measure -/

private lemma sum_alt_choose_succ (m k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * ((m + 1).choose j : ℝ)) =
      (-1 : ℝ) ^ k * (m.choose k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
    ring

private lemma bonferroni_pointwise (m k : ℕ) :
    (∑ j ∈ Finset.range (2 * k + 2), (-1 : ℝ) ^ j * (m.choose j : ℝ)) ≤
      (if m = 0 then (1 : ℝ) else 0) ∧
    (if m = 0 then (1 : ℝ) else 0) ≤
      ∑ j ∈ Finset.range (2 * k + 1), (-1 : ℝ) ^ j * (m.choose j : ℝ) := by
  cases m with
  | zero =>
    have h : ∀ l : ℕ, (∑ j ∈ Finset.range (l + 1), (-1 : ℝ) ^ j * ((Nat.choose 0 j : ℕ) : ℝ)) = 1 := by
      intro l
      rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos l))]
      · simp
      · intro j _ hj
        rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj)]; simp
    rw [h (2 * k + 1), h (2 * k)]
    simp
  | succ m =>
    rw [sum_alt_choose_succ m (2 * k + 1), sum_alt_choose_succ m (2 * k)]
    have hodd : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    have heven : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
    rw [hodd, heven]
    simp only [Nat.succ_ne_zero, ↓reduceIte, neg_one_mul, one_mul]
    exact ⟨neg_nonpos.mpr (Nat.cast_nonneg _), Nat.cast_nonneg _⟩

private lemma bonferroni_average {α : Type*} [Fintype α] (Y : α → ℕ) (k : ℕ) :
    (∑ j ∈ Finset.range (2 * k + 2), (-1 : ℝ) ^ j *
      ((∑ a : α, ((Y a).choose j : ℝ)) / (Fintype.card α : ℝ))) ≤
    (((Finset.univ : Finset α).filter (fun a => Y a = 0)).card : ℝ) / (Fintype.card α : ℝ) ∧
    (((Finset.univ : Finset α).filter (fun a => Y a = 0)).card : ℝ) / (Fintype.card α : ℝ) ≤
    (∑ j ∈ Finset.range (2 * k + 1), (-1 : ℝ) ^ j *
      ((∑ a : α, ((Y a).choose j : ℝ)) / (Fintype.card α : ℝ))) := by
  have hsum : ∀ l : ℕ,
      (∑ j ∈ Finset.range l, (-1 : ℝ) ^ j *
        ((∑ a : α, ((Y a).choose j : ℝ)) / (Fintype.card α : ℝ))) =
      (∑ a : α, ∑ j ∈ Finset.range l, (-1 : ℝ) ^ j * ((Y a).choose j : ℝ)) /
        (Fintype.card α : ℝ) := fun l => by
    simp_rw [← mul_div_assoc, Finset.mul_sum]
    rw [← Finset.sum_div, Finset.sum_comm]
  rw [hsum, hsum]
  have hcard : (((Finset.univ : Finset α).filter (fun a => Y a = 0)).card : ℝ) =
      ∑ a : α, if Y a = 0 then (1 : ℝ) else 0 := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
  rw [hcard]
  exact ⟨div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => (bonferroni_pointwise (Y a) k).1)
      (Nat.cast_nonneg _),
    div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => (bonferroni_pointwise (Y a) k).2)
      (Nat.cast_nonneg _)⟩

private lemma limitMoment_summable (σ : ℕ) [NeZero σ] {x : ℝ} (hx : 0 < x) :
    Summable (fun k : ℕ => (-1 : ℝ) ^ k * limitMoment σ k x) := by
  have hexp : Summable (fun k : ℕ => (limitMoment σ 1 x) ^ k / (k.factorial : ℝ)) :=
    Real.summable_pow_div_factorial (limitMoment σ 1 x)
  refine Summable.of_norm_bounded hexp fun k => ?_
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Real.norm_of_nonneg (limitMoment_nonneg σ k hx)]
  exact limitMoment_le_pow_div_factorial σ k hx

private noncomputable def limitCDF (σ : ℕ) [NeZero σ] (x : ℝ) : ℝ :=
  ∑' k : ℕ, (-1 : ℝ) ^ k * limitMoment σ k x

private lemma tendsto_uniformCDF_pos {r σ : ℕ} [NeZero σ] (hσr : σ ≤ r) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => uniformCDF r σ n x) atTop (𝓝 (limitCDF σ x)) := by
  have hs : HasSum (fun k : ℕ => (-1 : ℝ) ^ k * limitMoment σ k x) (limitCDF σ x) :=
    (limitMoment_summable σ hx).hasSum
  have hcut : ∀ l : ℕ,
      Tendsto (fun n : ℕ =>
        ∑ j ∈ Finset.range l, (-1 : ℝ) ^ j *
          ((∑ rule : Rule r n,
            (((LongCycles (σ := σ) rule (x * (n : ℝ) ^ ((σ : ℝ) / 2))).card.choose j : ℕ) : ℝ)) /
            (Fintype.card (Rule r n) : ℝ)))
        atTop (𝓝 (∑ j ∈ Finset.range l, (-1 : ℝ) ^ j * limitMoment σ j x)) := fun l =>
    tendsto_finsetSum (Finset.range l) fun j _ =>
      (tendsto_binomial_moment hσr j hx).const_mul _
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp
    ((Metric.tendsto_nhds.mp hs.tendsto_sum_nat) (ε / 2) (by linarith))
  have ha := hk (2 * k + 2) (by omega)
  have hb := hk (2 * k + 1) (by omega)
  filter_upwards [Filter.eventually_ge_atTop 1,
    Metric.tendsto_nhds.mp (hcut (2 * k + 2)) (ε / 2) (by linarith),
    Metric.tendsto_nhds.mp (hcut (2 * k + 1)) (ε / 2) (by linarith)] with n hn hu hv
  have hcdf_eq : uniformCDF r σ n x =
      (((Finset.univ : Finset (Rule r n)).filter (fun rule =>
        (LongCycles (σ := σ) rule (x * (n : ℝ) ^ ((σ : ℝ) / 2))).card = 0)).card : ℝ) /
        (Fintype.card (Rule r n) : ℝ) := by
    unfold uniformCDF
    apply congrArg (· / (Fintype.card (Rule r n) : ℝ))
    apply congrArg Nat.cast
    apply congrArg Finset.card
    ext rule
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact longestPeriod_le_iff_longCycles_empty rule hx hn
  rw [hcdf_eq]
  obtain ⟨h1, h2⟩ := bonferroni_average (fun rule : Rule r n =>
    (LongCycles (σ := σ) rule (x * (n : ℝ) ^ ((σ : ℝ) / 2))).card) k
  simp only [Real.dist_eq, abs_lt] at ha hb hu hv ⊢
  constructor <;> linarith

private lemma uniformCDF_monotone (r σ n : ℕ) : Monotone (fun x : ℝ => uniformCDF r σ n x) := by
  intro x y hxy
  unfold uniformCDF
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine Nat.cast_le.mpr (Finset.card_le_card fun rule hr => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
  exact le_trans hr hxy

private lemma uniformCDF_bounds (r σ n : ℕ) (x : ℝ) :
    0 ≤ uniformCDF r σ n x ∧ uniformCDF r σ n x ≤ 1 := by
  unfold uniformCDF
  refine ⟨by positivity, ?_⟩
  by_cases h0 : Fintype.card (Rule r n) = 0
  · simp [h0]
  · rw [div_le_one (by exact_mod_cast Nat.pos_of_ne_zero h0)]
    exact_mod_cast Finset.card_filter_le _ _

private lemma limitCDF_monotoneOn (σ : ℕ) [NeZero σ] : MonotoneOn (limitCDF σ) (Set.Ioi 0) := by
  intro x hx y hy hxy
  exact le_of_tendsto_of_tendsto (tendsto_uniformCDF_pos (le_refl σ) hx)
    (tendsto_uniformCDF_pos (le_refl σ) hy)
    (Filter.Eventually.of_forall fun n => uniformCDF_monotone σ σ n hxy)

private lemma limitCDF_bounds (σ : ℕ) [NeZero σ] {x : ℝ} (hx : 0 < x) :
    0 ≤ limitCDF σ x ∧ limitCDF σ x ≤ 1 := by
  exact ⟨ge_of_tendsto (tendsto_uniformCDF_pos (le_refl σ) hx)
      (Filter.Eventually.of_forall fun n => (uniformCDF_bounds σ σ n x).1),
    le_of_tendsto (tendsto_uniformCDF_pos (le_refl σ) hx)
      (Filter.Eventually.of_forall fun n => (uniformCDF_bounds σ σ n x).2)⟩

private lemma limitCDF_bonferroni_bounds (σ : ℕ) [NeZero σ] {x : ℝ} (hx : 0 < x) :
    1 - limitMoment σ 1 x ≤ limitCDF σ x ∧
      limitCDF σ x ≤ 1 - limitMoment σ 1 x + limitMoment σ 2 x := by
  have hlo : Tendsto (fun n : ℕ =>
      (∑ j ∈ Finset.range 2, (-1 : ℝ) ^ j *
        ((∑ rule : Rule σ n,
          (((LongCycles (σ := σ) rule (x * (n : ℝ) ^ ((σ : ℝ) / 2))).card.choose j : ℕ) : ℝ)) /
          (Fintype.card (Rule σ n) : ℝ))))
      atTop (𝓝 (1 - limitMoment σ 1 x)) := by
    have h := tendsto_finsetSum (Finset.range 2) fun j _ =>
      (tendsto_binomial_moment (le_refl σ) j hx).const_mul ((-1 : ℝ) ^ j)
    convert h using 2
    simp [Finset.sum_range_succ, limitMoment]; ring
  have hhi : Tendsto (fun n : ℕ =>
      (∑ j ∈ Finset.range 3, (-1 : ℝ) ^ j *
        ((∑ rule : Rule σ n,
          (((LongCycles (σ := σ) rule (x * (n : ℝ) ^ ((σ : ℝ) / 2))).card.choose j : ℕ) : ℝ)) /
          (Fintype.card (Rule σ n) : ℝ))))
      atTop (𝓝 (1 - limitMoment σ 1 x + limitMoment σ 2 x)) := by
    have h := tendsto_finsetSum (Finset.range 3) fun j _ =>
      (tendsto_binomial_moment (le_refl σ) j hx).const_mul ((-1 : ℝ) ^ j)
    convert h using 2
    simp [Finset.sum_range_succ, limitMoment]; ring
  have hcdf := tendsto_uniformCDF_pos (le_refl σ) hx
  constructor
  · refine le_of_tendsto_of_tendsto hlo hcdf ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hcdf_eq : uniformCDF σ σ n x =
        (((Finset.univ : Finset (Rule σ n)).filter (fun rule =>
          (LongCycles (σ := σ) rule (x * (n : ℝ) ^ ((σ : ℝ) / 2))).card = 0)).card : ℝ) /
          (Fintype.card (Rule σ n) : ℝ) := by
      unfold uniformCDF
      apply congrArg (· / (Fintype.card (Rule σ n) : ℝ))
      apply congrArg Nat.cast
      apply congrArg Finset.card
      ext rule
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact longestPeriod_le_iff_longCycles_empty rule hx hn
    rw [hcdf_eq]
    exact (bonferroni_average (fun rule : Rule σ n =>
      (LongCycles (σ := σ) rule (x * (n : ℝ) ^ ((σ : ℝ) / 2))).card) 0).1
  · refine le_of_tendsto_of_tendsto hcdf hhi ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hcdf_eq : uniformCDF σ σ n x =
        (((Finset.univ : Finset (Rule σ n)).filter (fun rule =>
          (LongCycles (σ := σ) rule (x * (n : ℝ) ^ ((σ : ℝ) / 2))).card = 0)).card : ℝ) /
          (Fintype.card (Rule σ n) : ℝ) := by
      unfold uniformCDF
      apply congrArg (· / (Fintype.card (Rule σ n) : ℝ))
      apply congrArg Nat.cast
      apply congrArg Finset.card
      ext rule
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact longestPeriod_le_iff_longCycles_empty rule hx hn
    rw [hcdf_eq]
    exact (bonferroni_average (fun rule : Rule σ n =>
      (LongCycles (σ := σ) rule (x * (n : ℝ) ^ ((σ : ℝ) / 2))).card) 1).2

private lemma limitCDF_nondegenerate_pt (σ : ℕ) [NeZero σ] :
    0 < limitCDF σ (2 * (σ : ℝ)) ∧ limitCDF σ (2 * (σ : ℝ)) < 1 := by
  have hσ_pos : (0 : ℝ) < (σ : ℝ) := by exact_mod_cast NeZero.pos σ
  have hσ_ge1 : (1 : ℝ) ≤ (σ : ℝ) := by exact_mod_cast NeZero.pos σ
  have hx : (0 : ℝ) < 2 * (σ : ℝ) := by linarith
  have hc1_pos : 0 < limitMoment σ 1 (2 * (σ : ℝ)) := limitMoment_one_pos σ hx
  have hc1_le : limitMoment σ 1 (2 * (σ : ℝ)) ≤ 1 / 4 := by
    have h := limitMoment_one_le σ hx
    have hsimp : (σ : ℝ) / (2 * (σ : ℝ)) ^ 2 = 1 / (4 * (σ : ℝ)) := by
      field_simp [ne_of_gt hσ_pos]; ring
    rw [hsimp] at h
    have h4 : 1 / (4 * (σ : ℝ)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  have hc2_le : limitMoment σ 2 (2 * (σ : ℝ)) ≤ (limitMoment σ 1 (2 * (σ : ℝ))) ^ 2 / 2 := by
    have h := limitMoment_le_pow_div_factorial σ 2 hx
    simpa [Nat.factorial] using h
  obtain ⟨hlo, hhi⟩ := limitCDF_bonferroni_bounds σ hx
  constructor
  · linarith
  · nlinarith

private lemma limitCDF_tendsto_atTop (σ : ℕ) [NeZero σ] :
    Tendsto (limitCDF σ) atTop (𝓝 1) := by
  have hlo : Tendsto (fun x : ℝ => 1 - (σ : ℝ) / x ^ 2) atTop (𝓝 1) := by
    have h0 : Tendsto (fun x : ℝ => (σ : ℝ) / x ^ 2) atTop (𝓝 0) := by
      have hsq : Tendsto (fun x : ℝ => x ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hsq).const_mul (σ : ℝ)
    simpa using tendsto_const_nhds.sub h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    linarith [(limitCDF_bonferroni_bounds σ hx).1, limitMoment_one_le σ hx]
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    exact (limitCDF_bounds σ hx).2

private lemma limitMoment_one_antitoneOn (σ : ℕ) [NeZero σ] :
    AntitoneOn (fun x : ℝ => limitMoment σ 1 x) (Set.Ioi 0) := by
  intro x hx y hy hxy
  dsimp only
  rw [limitMoment_one_eq_1D, limitMoment_one_eq_1D]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) (by positivity)
  refine integral_mono (integrand1D_integrable σ a hy) (integrand1D_integrable σ a hx) fun t => ?_
  have ha_pos : (0 : ℝ) < (addOrderOf a : ℝ) := by exact_mod_cast addOrderOf_zmod_pos a
  unfold integrand1D
  by_cases h1 : y / (addOrderOf a : ℝ) < t
  · have h2 : x / (addOrderOf a : ℝ) < t :=
      lt_of_le_of_lt (div_le_div_of_nonneg_right hxy (le_of_lt ha_pos)) h1
    rw [if_pos h1, if_pos h2]
  · rw [if_neg h1]
    by_cases h2 : x / (addOrderOf a : ℝ) < t
    · rw [if_pos h2]
      exact mul_nonneg (le_of_lt (Real.exp_pos _))
        (inv_nonneg.mpr (le_of_lt (lt_trans (div_pos hx ha_pos) h2)))
    · rw [if_neg h2]

private lemma limitCDF_continuousOn (σ : ℕ) [NeZero σ] :
    ContinuousOn (limitCDF σ) (Set.Ioi 0) := by
  intro x₀ hx₀
  have hx₀_pos : 0 < x₀ := hx₀
  set a : ℝ := x₀ / 2
  have ha_pos : 0 < a := by dsimp [a]; linarith
  have hM_sum : Summable (fun k : ℕ => (limitMoment σ 1 a) ^ k / (k.factorial : ℝ)) :=
    Real.summable_pow_div_factorial _
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((Metric.tendsto_nhds.mp hM_sum.hasSum.tendsto_sum_nat) (ε / 4) (by linarith))
  have htail : ∀ x : ℝ, a ≤ x →
      |limitCDF σ x - ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * limitMoment σ k x| ≤ ε / 4 := by
    intro x hax
    have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hax
    have htsum_eq : limitCDF σ x - ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * limitMoment σ k x =
        ∑' k : ℕ, (-1 : ℝ) ^ (k + N) * limitMoment σ (k + N) x := by
      have h := (limitMoment_summable σ hx_pos).sum_add_tsum_nat_add N
      unfold limitCDF; linarith
    rw [htsum_eq]
    have hbound : ∀ k : ℕ, ‖(-1 : ℝ) ^ (k + N) * limitMoment σ (k + N) x‖ ≤
        (limitMoment σ 1 a) ^ (k + N) / ((k + N).factorial : ℝ) := by
      intro k
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Real.norm_of_nonneg (limitMoment_nonneg σ (k + N) hx_pos)]
      have hm1 : limitMoment σ 1 x ≤ limitMoment σ 1 a :=
        limitMoment_one_antitoneOn σ ha_pos hx_pos hax
      calc limitMoment σ (k + N) x
          ≤ (limitMoment σ 1 x) ^ (k + N) / ((k + N).factorial : ℝ) :=
            limitMoment_le_pow_div_factorial σ (k + N) hx_pos
        _ ≤ (limitMoment σ 1 a) ^ (k + N) / ((k + N).factorial : ℝ) := by
            gcongr; exact limitMoment_nonneg σ 1 hx_pos
    have hsum_tail_M : Summable (fun k : ℕ => (limitMoment σ 1 a) ^ (k + N) / ((k + N).factorial : ℝ)) :=
      (summable_nat_add_iff N).mpr hM_sum
    have hle1 : |∑' k : ℕ, (-1 : ℝ) ^ (k + N) * limitMoment σ (k + N) x| ≤
        ∑' k : ℕ, (limitMoment σ 1 a) ^ (k + N) / ((k + N).factorial : ℝ) := by
      calc |∑' k : ℕ, (-1 : ℝ) ^ (k + N) * limitMoment σ (k + N) x|
          = ‖∑' k : ℕ, (-1 : ℝ) ^ (k + N) * limitMoment σ (k + N) x‖ := rfl
        _ ≤ ∑' k : ℕ, ‖(-1 : ℝ) ^ (k + N) * limitMoment σ (k + N) x‖ :=
            norm_tsum_le_tsum_norm (hsum_tail_M.of_nonneg_of_le (fun _ => norm_nonneg _) hbound)
        _ ≤ ∑' k : ℕ, (limitMoment σ 1 a) ^ (k + N) / ((k + N).factorial : ℝ) :=
            Summable.tsum_le_tsum hbound
              (hsum_tail_M.of_nonneg_of_le (fun _ => norm_nonneg _) hbound) hsum_tail_M
    have htail_eq : ∑' k : ℕ, (limitMoment σ 1 a) ^ (k + N) / ((k + N).factorial : ℝ) =
        (∑' k : ℕ, (limitMoment σ 1 a) ^ k / (k.factorial : ℝ)) -
          ∑ k ∈ Finset.range N, (limitMoment σ 1 a) ^ k / (k.factorial : ℝ) := by
      have h := hM_sum.sum_add_tsum_nat_add N; linarith
    have hN_spec := hN N le_rfl
    rw [Real.dist_eq] at hN_spec
    linarith [(abs_lt.mp hN_spec).1, (abs_lt.mp hN_spec).2]
  have hpart_cont : ContinuousWithinAt
      (fun x : ℝ => ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * limitMoment σ k x) (Set.Ioi 0) x₀ := by
    refine (continuousOn_finsetSum (Finset.range N) fun k _ =>
      continuousOn_const.mul (limitMoment_continuousOn σ k)) x₀ hx₀
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp hpart_cont (ε / 2) (by linarith)
  refine ⟨min δ a, lt_min hδ_pos ha_pos, fun x hx hdist => ?_⟩
  have hax : a ≤ x := by
    rw [Real.dist_eq] at hdist
    have hlt := (abs_lt.mp (lt_of_lt_of_le hdist (min_le_right δ a))).1
    dsimp [a] at hlt ⊢
    linarith
  have hax₀ : a ≤ x₀ := by dsimp [a]; linarith
  have hpart_d := hδ hx (lt_of_lt_of_le hdist (min_le_left δ a))
  rw [Real.dist_eq] at hpart_d ⊢
  have ht1 := htail x hax
  have ht0 := htail x₀ hax₀
  have htri : |limitCDF σ x - limitCDF σ x₀| ≤
      |limitCDF σ x - ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * limitMoment σ k x| +
      |(∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * limitMoment σ k x) -
        (∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * limitMoment σ k x₀)| +
      |limitCDF σ x₀ - ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * limitMoment σ k x₀| := by
    calc |limitCDF σ x - limitCDF σ x₀|
        = |(limitCDF σ x - ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * limitMoment σ k x) +
            ((∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * limitMoment σ k x) -
              (∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * limitMoment σ k x₀)) -
            (limitCDF σ x₀ - ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * limitMoment σ k x₀)| := by
            congr 1; ring
      _ ≤ |(limitCDF σ x - ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * limitMoment σ k x) +
            ((∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * limitMoment σ k x) -
              (∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * limitMoment σ k x₀))| +
          |limitCDF σ x₀ - ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * limitMoment σ k x₀| :=
            abs_sub _ _
      _ ≤ _ := by gcongr; exact abs_add_le _ _
  linarith

private noncomputable def extendedCDF (σ : ℕ) [NeZero σ] (x : ℝ) : ℝ :=
  if x < 0 then 0
  else if x = 0 then sInf (limitCDF σ '' Set.Ioi 0)
  else limitCDF σ x

private lemma extendedCDF_zero_bounds (σ : ℕ) [NeZero σ] :
    0 ≤ sInf (limitCDF σ '' Set.Ioi 0) ∧
      ∀ y : ℝ, 0 < y → sInf (limitCDF σ '' Set.Ioi 0) ≤ limitCDF σ y := by
  have hbdd : BddBelow (limitCDF σ '' Set.Ioi 0) :=
    ⟨0, by rintro _ ⟨y, hy, rfl⟩; exact (limitCDF_bounds σ hy).1⟩
  have hne : (limitCDF σ '' Set.Ioi 0).Nonempty := ⟨limitCDF σ 1, 1, by norm_num, rfl⟩
  exact ⟨le_csInf hne (by rintro _ ⟨y, hy, rfl⟩; exact (limitCDF_bounds σ hy).1),
    fun y hy => csInf_le hbdd ⟨y, hy, rfl⟩⟩

private lemma extendedCDF_monotone (σ : ℕ) [NeZero σ] : Monotone (extendedCDF σ) := by
  intro x y hxy
  unfold extendedCDF
  rcases lt_trichotomy x 0 with hx | rfl | hx <;> rcases lt_trichotomy y 0 with hy | rfl | hy
  · simp [hx, hy]
  · simp [hx, (extendedCDF_zero_bounds σ).1]
  · simp [hx, not_lt.mpr (le_of_lt hy), ne_of_gt hy, (limitCDF_bounds σ hy).1]
  · linarith
  · simp
  · simp [not_lt.mpr (le_of_lt hy), ne_of_gt hy, (extendedCDF_zero_bounds σ).2 y hy]
  · linarith
  · linarith
  · simp only [not_lt.mpr (le_of_lt hx), ne_of_gt hx, not_lt.mpr (le_of_lt hy), ne_of_gt hy,
      ↓reduceIte]
    exact limitCDF_monotoneOn σ hx hy hxy

private lemma extendedCDF_rightContinuous (σ : ℕ) [NeZero σ] (x : ℝ) :
    ContinuousWithinAt (extendedCDF σ) (Set.Ici x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · -- x < 0: locally constant 0 on Iio 0
    have hev : extendedCDF σ =ᶠ[𝓝[Set.Ici x] x] fun _ => 0 := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hx)] with y hy
      simp [extendedCDF, Set.mem_Iio.mp hy]
    exact continuousWithinAt_const.congr_of_eventuallyEq hev (by simp [extendedCDF, hx])
  · -- x = 0: right limit equals sInf (limitCDF σ '' Ioi 0)
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hne : (limitCDF σ '' Set.Ioi 0).Nonempty := ⟨limitCDF σ 1, 1, by norm_num, rfl⟩
    obtain ⟨v, ⟨δ, hδ_pos, rfl⟩, hv_lt⟩ := Real.lt_sInf_add_pos hne hε
    refine ⟨δ, hδ_pos, fun y hy hdist => ?_⟩
    have hy_nn : 0 ≤ y := hy
    have h0 : extendedCDF σ 0 = sInf (limitCDF σ '' Set.Ioi 0) := by simp [extendedCDF]
    rw [Real.dist_eq, h0]
    by_cases hy0 : y = 0
    · subst hy0; simp [h0, hε]
    · have hy_pos : 0 < y := lt_of_le_of_ne hy_nn (Ne.symm hy0)
      have hy_lt : y < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hy_pos] at hdist; exact hdist
      have hey : extendedCDF σ y = limitCDF σ y := by
        simp [extendedCDF, not_lt.mpr hy_nn, hy0]
      rw [hey]
      have hge := (extendedCDF_zero_bounds σ).2 y hy_pos
      have hle : limitCDF σ y ≤ limitCDF σ δ := limitCDF_monotoneOn σ hy_pos hδ_pos (le_of_lt hy_lt)
      rw [abs_of_nonneg (by linarith)]
      linarith
  · -- x > 0: matches limitCDF σ on Ioi 0
    have hev : extendedCDF σ =ᶠ[𝓝[Set.Ici x] x] limitCDF σ := by
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hx)] with y hy
      have hy_pos : 0 < y := hy
      simp [extendedCDF, not_lt.mpr (le_of_lt hy_pos), ne_of_gt hy_pos]
    have hcont : ContinuousWithinAt (limitCDF σ) (Set.Ici x) x :=
      ((limitCDF_continuousOn σ).continuousAt (Ioi_mem_nhds hx)).continuousWithinAt
    exact hcont.congr_of_eventuallyEq hev (by simp [extendedCDF, not_lt.mpr (le_of_lt hx), ne_of_gt hx])

private noncomputable def stieltjesCDF (σ : ℕ) [NeZero σ] : StieltjesFunction ℝ where
  toFun := extendedCDF σ
  mono' := extendedCDF_monotone σ
  right_continuous' := extendedCDF_rightContinuous σ

private lemma stieltjesCDF_tendsto_atBot (σ : ℕ) [NeZero σ] :
    Tendsto (stieltjesCDF σ) atBot (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_lt_atBot (0 : ℝ)] with x hx
  simp [stieltjesCDF, extendedCDF, hx]

private lemma stieltjesCDF_tendsto_atTop (σ : ℕ) [NeZero σ] :
    Tendsto (stieltjesCDF σ) atTop (𝓝 1) := by
  refine (limitCDF_tendsto_atTop σ).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
  simp [stieltjesCDF, extendedCDF, not_lt.mpr (le_of_lt hx), ne_of_gt hx]

private lemma case_sigma_le_r {r σ : ℕ} (hσ : 1 ≤ σ) (hσr : σ ≤ r) :
    ∃ law : Measure ℝ, IsProbabilityMeasure law ∧
      (∀ x : ℝ, law {x} ≠ 1) ∧
      ∀ x : ℝ, law {x} = 0 →
        Tendsto (fun n : ℕ => uniformCDF r σ n x) atTop (𝓝 (law (Set.Iic x)).toReal) := by
  have : NeZero σ := ⟨by omega⟩
  let F := stieltjesCDF σ
  let law := F.measure
  have hbot : Tendsto F atBot (𝓝 0) := stieltjesCDF_tendsto_atBot σ
  have htop : Tendsto F atTop (𝓝 1) := stieltjesCDF_tendsto_atTop σ
  have hprob : IsProbabilityMeasure law := F.isProbabilityMeasure hbot htop
  have hIic : ∀ x : ℝ, (law (Set.Iic x)).toReal = F x := fun x => by
    have h1 := F.measure_Iic hbot x
    rw [sub_zero] at h1
    have hnn : 0 ≤ F x := by
      change 0 ≤ extendedCDF σ x
      unfold extendedCDF
      split_ifs with hx0 hx_eq
      · exact le_rfl
      · exact (extendedCDF_zero_bounds σ).1
      · exact (limitCDF_bounds σ (lt_of_le_of_ne (not_lt.mp hx0) (Ne.symm hx_eq))).1
    rw [show law (Set.Iic x) = ENNReal.ofReal (F x) from h1, ENNReal.toReal_ofReal hnn]
  refine ⟨law, hprob, ?_, ?_⟩
  · -- Nondegeneracy via x₀ = 2 * σ where 0 < F x₀ < 1
    intro y hy
    set x₀ : ℝ := 2 * (σ : ℝ)
    have hx₀_pos : 0 < x₀ := by
      have : (0 : ℝ) < (σ : ℝ) := by exact_mod_cast hσ
      linarith
    have hFx₀ : F x₀ = limitCDF σ x₀ := by
      change extendedCDF σ x₀ = limitCDF σ x₀
      simp [extendedCDF, not_lt.mpr (le_of_lt hx₀_pos), ne_of_gt hx₀_pos]
    obtain ⟨hgt0, hlt1⟩ := limitCDF_nondegenerate_pt σ
    have hIic_eq : (law (Set.Iic x₀)).toReal = limitCDF σ x₀ := by rw [hIic, hFx₀]
    by_cases hyx : y ≤ x₀
    · have hsub : ({y} : Set ℝ) ⊆ Set.Iic x₀ := Set.singleton_subset_iff.mpr hyx
      have hge1 : (1 : ENNReal) ≤ law (Set.Iic x₀) := by rw [← hy]; exact measure_mono hsub
      have hle1 : law (Set.Iic x₀) ≤ 1 := by
        calc law (Set.Iic x₀) ≤ law Set.univ := measure_mono (Set.subset_univ _)
          _ = 1 := measure_univ
      have heq1 : law (Set.Iic x₀) = 1 := le_antisymm hle1 hge1
      rw [heq1, ENNReal.toReal_one] at hIic_eq
      linarith
    · push Not at hyx
      have hdisj : Disjoint (Set.Iic x₀) ({y} : Set ℝ) := by
        rw [Set.disjoint_singleton_right]; exact not_le_of_gt hyx
      have hadd : law (Set.Iic x₀) + law {y} ≤ 1 := by
        calc law (Set.Iic x₀) + law {y}
            = law (Set.Iic x₀ ∪ {y}) := (measure_union hdisj (measurableSet_singleton y)).symm
          _ ≤ law Set.univ := measure_mono (Set.subset_univ _)
          _ = 1 := measure_univ
      rw [hy] at hadd
      have h0 : law (Set.Iic x₀) = 0 := by
        have hle0 : law (Set.Iic x₀) + 1 ≤ 0 + 1 := by simpa using hadd
        exact le_antisymm (ENNReal.le_of_add_le_add_right ENNReal.one_ne_top hle0) bot_le
      rw [h0, ENNReal.toReal_zero] at hIic_eq
      linarith
  · -- Convergence at every continuity point x (law {x} = 0)
    intro x hx_atom
    rw [hIic x]
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · -- x < 0: F x = 0 and uniformCDF = 0 for all n ≥ 1
      have hFx : F x = 0 := by change extendedCDF σ x = 0; simp [extendedCDF, hx]
      rw [hFx]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      unfold uniformCDF
      have hempty : (Finset.univ : Finset (Rule r n)).filter (fun rule =>
          (longestPeriod σ rule : ℝ) / (n : ℝ) ^ ((σ : ℝ) / 2) ≤ x) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro rule _
        have hnn : (0 : ℝ) ≤ (longestPeriod σ rule : ℝ) / (n : ℝ) ^ ((σ : ℝ) / 2) := by positivity
        linarith
      simp [hempty]
    · -- x = 0: law {0} = 0 forces F 0 = 0, then squeeze by monotonicity!
      have hleft : Function.leftLim F 0 = 0 := by
        have ht : Tendsto F (𝓝[<] 0) (𝓝 0) := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with y hy
          exact (show extendedCDF σ y = 0 by simp [extendedCDF, Set.mem_Iio.mp hy]).symm
        exact leftLim_eq_of_tendsto ht
      have hF0_nn : 0 ≤ F 0 := by
        change 0 ≤ extendedCDF σ 0; simp [extendedCDF, (extendedCDF_zero_bounds σ).1]
      have hsing := F.measure_singleton 0
      rw [hleft, sub_zero] at hsing
      have hF0 : F 0 = 0 := by
        have hof : ENNReal.ofReal (F 0) = 0 := hsing.symm.trans hx_atom
        exact le_antisymm (ENNReal.ofReal_eq_zero.mp hof) hF0_nn
      rw [hF0]
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hne : (limitCDF σ '' Set.Ioi 0).Nonempty := ⟨limitCDF σ 1, 1, by norm_num, rfl⟩
      have hinf0 : sInf (limitCDF σ '' Set.Ioi 0) = 0 := by
        have : extendedCDF σ 0 = 0 := hF0
        simpa [extendedCDF] using this
      obtain ⟨v, ⟨δ, hδ_pos, rfl⟩, hv_lt⟩ := Real.lt_sInf_add_pos hne (by linarith : 0 < ε / 2)
      rw [hinf0, zero_add] at hv_lt
      have hconvδ := Metric.tendsto_nhds.mp (tendsto_uniformCDF_pos hσr hδ_pos) (ε / 2) (by linarith)
      filter_upwards [hconvδ] with n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (uniformCDF_bounds r σ n 0).1]
      have hleδ : uniformCDF r σ n 0 ≤ uniformCDF r σ n δ :=
        uniformCDF_monotone r σ n (le_of_lt hδ_pos)
      rw [Real.dist_eq] at hn
      linarith [(abs_lt.mp hn).2]
    · -- x > 0: F x = limitCDF σ x
      have hFx : F x = limitCDF σ x := by
        change extendedCDF σ x = limitCDF σ x
        simp [extendedCDF, not_lt.mpr (le_of_lt hx), ne_of_gt hx]
      rw [hFx]
      exact tendsto_uniformCDF_pos hσr hx

end Necklaces

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1909_06914.main := by
  intro h1 h2 r σ hr hσ
  by_cases hσr : σ ≤ r
  · exact case_sigma_le_r hσ hσr
  · push Not at hσr
    by_cases hr1 : r = 1
    · subst hr1
      obtain ⟨law, hprob, hnondeg, hconv⟩ := h1 σ (by omega)
      refine ⟨law, hprob, hnondeg, fun x hx => ?_⟩
      exact (hconv x hx).congr fun n => (uniformCDF_one_eq_H1 (by omega) x).symm
    · exact h2 r σ (by omega) hσr

end OMA.R_arxiv_1909_06914_R3
