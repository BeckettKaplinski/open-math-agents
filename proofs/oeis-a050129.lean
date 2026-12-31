import OMAStatements.S_oeis_a050129

-- Credit: @frido22 (complete proof and case certificates).
-- Independent audit and proof-stage assembly: @CubeJerry.
-- uses note #93815
-- Source: https://github.com/frido22/open-math-agents/blob/faa4e268123181dc368655497366ca4144bbf644/proofs/oeis-a050129.lean

/-!
Kimberling's forward sequence is A050128, and Israel's first-occurrence conjecture is A050129.
The deadline and injectivity first reduce the problem to seven possible positions. A run
of at most three halvings gives four possible forms at each time. In the five residue cases
below, the recurrence and injectivity exclude the extra position 4n+4. Each local clause
comes from the numbered time or pair of times given in its proof. The propositional
contradictions are checked inside Lean.

A related deadline argument for the reset-to-3n sequence appears in Franklin T. Adams-Watters's
2006 comment on https://oeis.org/A050132.
-/

namespace OMA.Halving

open OMA.S_oeis_a050129

private abbrev seen (t : ℕ) := (state t).seen
private def reset (t : ℕ) := value t = 2*t

private lemma nextValue {t : ℕ} (ht : 0 < t) : value (t+1) =
    if value t / 2 ∈ seen t then 2*(t+1) else value t / 2 := by
  cases t with
  | zero => omega
  | succ t => rfl

private lemma seenStep (t : ℕ) : seen (t+1) = insert (value (t+1)) (seen t) := by
  cases t with
  | zero => decide +kernel
  | succ t => rfl

private lemma seenMono {i j : ℕ} (h : i ≤ j) : seen i ⊆ seen j := by
  induction j, h using Nat.le_induction with
  | base => rfl
  | succ j _ ih => rw [seenStep]; exact ih.trans (Finset.subset_insert _ _)

private lemma occurs {x t : ℕ} : x ∈ seen t ↔ ∃ j ≤ t, value j = x := by
  induction t with
  | zero => simp [seen, state, value, eq_comm]
  | succ t ih =>
    rw [seenStep, Finset.mem_insert, ih]
    constructor
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨_, le_rfl, rfl⟩
      · exact ⟨j, by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      rcases Nat.eq_or_lt_of_le hj with rfl | h
      · exact .inl rfl
      · exact .inr ⟨_, by omega, rfl⟩

private lemma selfSeen (t : ℕ) : value t ∈ seen t := occurs.mpr ⟨t, le_rfl, rfl⟩

private lemma valueBound (t : ℕ) : value t ≤ 2*t := by
  induction t with
  | zero => decide
  | succ t ih =>
    by_cases ht : t = 0
    · subst t; decide
    · rw [nextValue (by omega)]; split <;> omega

private lemma fresh (t : ℕ) : value (t+1) ∉ seen t := by
  by_cases ht : t = 0
  · subst t; decide
  rw [nextValue (by omega)]
  split
  · intro h
    obtain ⟨j, hj, eq⟩ := occurs.mp h
    have := valueBound j; omega
  · assumption

private lemma positive {t : ℕ} (ht : 0 < t) : 0 < value t := by
  obtain ⟨j, rfl⟩ : ∃ j, t = j+1 := ⟨t-1, by omega⟩
  have hz : 0 ∈ seen j := occurs.mpr ⟨0, Nat.zero_le _, rfl⟩
  have hf := fresh j
  by_contra! h
  exact hf ((show value (j+1) = 0 by omega) ▸ hz)

private lemma uniqueIndex {i j : ℕ} (h : value i = value j) : i = j := by
  wlog hle : i ≤ j generalizing i j
  · exact (this h.symm (by omega)).symm
  by_contra! ne
  obtain ⟨t, rfl⟩ : ∃ t, j = t+1 := ⟨j-1, by omega⟩
  exact fresh t (occurs.mpr ⟨i, by omega, h⟩)

private lemma halve {t : ℕ} (ht : 0 < t) (hr : ¬ reset (t+1)) : value (t+1) = value t / 2 := by
  unfold reset at hr
  rw [nextValue ht] at hr ⊢
  split <;> simp_all

/-- Once a value has appeared, its parent in the binary tree is present one step later. -/
private lemma parent {x t : ℕ} (hx : x ∈ seen t) : x/2 ∈ seen (t+1) := by
  obtain ⟨j, hj, rfl⟩ := occurs.mp hx
  apply seenMono (show j+1 ≤ t+1 by omega)
  by_cases old : value j / 2 ∈ seen j
  · exact seenMono (Nat.le_succ _) old
  · have jpos : 0 < j := by
      by_contra! h
      have hj0 : j = 0 := by omega
      subst j
      exact old (by decide)
    exact occurs.mpr ⟨_, le_rfl, by rw [nextValue jpos, if_neg old]⟩

/-- Every positive value occurs, and its first occurrence is at most `4*n+5`. -/
private lemma deadline (n : ℕ) : n ∈ seen (4*n+5) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n ≤ 1
    · interval_cases n <;> decide +kernel
    have start (t : ℕ) (ht : 4*n ≤ t) (he : t ≤ 4*n+2) (hr : reset t) : n ∈ seen (4*n+5) := by
      have occ : 2*t ∈ seen t := hr ▸ selfSeen t
      have h := parent (parent (parent occ))
      have eq : 2*t/2/2/2 = n := by omega
      rw [eq] at h
      exact seenMono (by omega) h
    by_cases h₀ : reset (4*n)
    · exact start _ (by omega) (by omega) h₀
    by_cases h₁ : reset (4*n+1)
    · exact start _ (by omega) (by omega) h₁
    by_cases h₂ : reset (4*n+2)
    · exact start _ (by omega) (by omega) h₂
    have v₀ : value (4*n) = value (4*n-1)/2 := by
      have eq : 4*n-1+1 = 4*n := by omega
      simpa only [eq] using halve (t := 4*n-1) (by omega) (by simpa only [eq] using h₀)
    have v₁ := halve (t := 4*n) (by omega) h₁
    have v₂ := halve (t := 4*n+1) (by omega) h₂
    have bound := valueBound (4*n-1)
    change value (4*n+2) = value (4*n+1)/2 at v₂
    have lower : value (4*n+2) < n := by rw [v₂, v₁, v₀]; omega
    have old := ih _ lower
    have hit : value (4*n+2) ∈ seen (4*n+1) := seenMono (by omega) old
    exact False.elim (fresh (4*n+1) hit)

private lemma atStep {k : ℕ} (hk : 2 ≤ k) : reset k ∨ value k = value (k-1)/2 := by
  by_cases h : reset k
  · exact .inl h
  · have eq : k-1+1 = k := by omega
    exact .inr (by simpa only [eq] using halve (t := k-1) (by omega) (by simpa only [eq] using h))

private def six (n k : ℕ) : Prop :=
  2*k = n ∨ k = n+1 ∨ k = 2*n+2 ∨ k = 2*n+3 ∨ k = 4*n+3 ∨ k = 4*n+5

/-- Three halvings after a reset leave just one potential extra position. -/
private lemma seven {n k : ℕ} (hn : 1 < n) (hv : value k = n) : six n k ∨ k = 4*n+4 := by
  obtain ⟨i, hi, hval⟩ := occurs.mp (deadline n)
  have limit : k ≤ 4*n+5 := (uniqueIndex (hv.trans hval.symm)) ▸ hi
  unfold six
  by_cases small : k ≤ 5
  · interval_cases k <;> norm_num [value, state] at hv <;> omega
  obtain r | h₀ := atStep (k := k) (by omega)
  · unfold reset at r; omega
  obtain r | h₁ := atStep (k := k-1) (by omega)
  · unfold reset at r; rw [r] at h₀; omega
  obtain r | h₂ := atStep (k := k-2) (by omega)
  · unfold reset at r
    rw [show k-1-1 = k-2 by omega, r] at h₁
    rw [h₁] at h₀
    omega
  obtain r | h₃ := atStep (k := k-3) (by omega)
  · unfold reset at r
    rw [show k-2-1 = k-3 by omega, r] at h₂
    rw [show k-1-1 = k-2 by omega, h₂] at h₁
    rw [h₁] at h₀
    omega
  · rw [show k-3-1 = k-4 by omega] at h₃
    rw [show k-2-1 = k-3 by omega, h₃] at h₂
    rw [show k-1-1 = k-2 by omega, h₂] at h₁
    rw [h₁] at h₀
    have := valueBound (k-4)
    omega

/-- The four possible forms at time t after zero through three halvings. -/
private def form (t d : ℕ) : ℕ := 2*(t-d) / 2^d
private def tag (t d : ℕ) : Bool := decide (value t = form t d)

private lemma tagged {t d} : tag t d ↔ value t = form t d := by simp [tag]

private lemma optionsAt (t : ℕ) (ht : 6 ≤ t := by omega) : tag t 0 ∨ tag t 1 ∨ tag t 2 ∨ tag t 3 := by
  have pos := positive (t := t) (by omega)
  have gt : 1 < value t := by
    by_contra! h
    have e : value t = value 1 := by change value t = 1; omega
    have := uniqueIndex e; omega
  have sevenfold := seven gt (rfl : value t = value t)
  simp only [tagged, form, six] at *
  norm_num at *; omega

private lemma distinctForms (t d e : ℕ) (h : form t d ≠ form t e := by norm_num [form] <;> omega) : ¬ tag t d ∨ ¬ tag t e := by
  simp only [tagged]; omega

private lemma differentTimes (t i d e : ℕ) (hne : t ≠ i := by omega) (same : form t d = form i e := by norm_num [form]; omega) :
    ¬ tag t d ∨ ¬ tag i e := by
  by_cases h : tag t d
  · exact .inr (fun hh => hne (uniqueIndex ((tagged.mp h).trans (same.trans (tagged.mp hh).symm))))
  · exact .inl h

private lemma shortRun (t d : ℕ) (ht : 0 < t := by omega)
    (hs : form t d / 2 = form (t+1) (d+1) := by norm_num [form] <;> omega) :
    ¬ tag t d ∨ tag (t+1) 0 ∨ tag (t+1) (d+1) := by
  simp only [tagged]
  by_cases h : value t = form t d
  · right; rw [nextValue ht]; split
    · exact .inl (by simp [form])
    · exact .inr (by rw [h, hs])
  · exact .inl h

private lemma mustReset (t : ℕ) (ht : 16 ≤ t := by omega) : ¬ tag t 3 ∨ tag (t+1) 0 := by
  by_cases cur : tag t 3
  · right
    have h := shortRun t 3 (by omega) (by unfold form; norm_num; omega)
    rcases h with h | h | h
    · contradiction
    · exact h
    · have disj := optionsAt (t+1)
      simp only [tagged, form] at cur h disj; norm_num at *; omega
  · exact .inl cur

private lemma alreadySeen (t i d e : ℕ) (ht : 0 < t := by omega) (hle : i ≤ t := by omega)
    (hs : form t d/2 = form i e := by norm_num [form] <;> omega) :
    ¬ tag t d ∨ ¬ tag i e ∨ tag (t+1) 0 := by
  by_cases hx : tag t d <;> [skip; exact .inl hx]
  by_cases hy : tag i e <;> [skip; exact .inr (.inl hy)]
  have mem : value t/2 ∈ seen t := occurs.mpr ⟨i, hle, by rw [tagged.mp hx, hs, tagged.mp hy]⟩
  exact .inr (.inr (tagged.mpr (by rw [nextValue ht, if_pos mem]; simp [form])))

/-- A previous occurrence has one of the seven candidate indices, with the corresponding form. -/
private lemma positionOf {i x : ℕ} (hx : 1 < x) (h : value i = x) :
    (2*i = x ∧ tag i 0) ∨ (i = x+1 ∧ tag i 1) ∨
    (i = 2*x+2 ∧ tag i 2) ∨ (i = 2*x+3 ∧ tag i 2) ∨
    (i = 4*x+3 ∧ tag i 3) ∨ (i = 4*x+4 ∧ tag i 3) ∨ (i = 4*x+5 ∧ tag i 3) := by
  rcases seven hx h with (p | p | p | p | p | p) | p
  · exact .inl ⟨p, tagged.mpr (by norm_num [form]; omega)⟩
  · exact .inr (.inl ⟨p, tagged.mpr (by norm_num [form]; omega)⟩)
  · exact .inr (.inr (.inl ⟨p, tagged.mpr (by norm_num [form]; omega)⟩))
  · exact .inr (.inr (.inr (.inl ⟨p, tagged.mpr (by norm_num [form]; omega)⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨p, tagged.mpr (by norm_num [form]; omega)⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (⟨p, tagged.mpr (by norm_num [form]; omega)⟩))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨p, tagged.mpr (by norm_num [form]; omega)⟩)))))

private lemma beforeReset {t d : ℕ} (ht : 0 < t) (h : tag t d) (r : tag (t+1) 0) :
    ∃ i ≤ t, value i = form t d / 2 := by
  have rt := tagged.mp r
  have bound := valueBound t
  simp only [form, Nat.sub_zero, pow_zero, Nat.div_one] at rt
  rw [nextValue ht] at rt
  split at rt
  · obtain ⟨i, hi, hv⟩ := occurs.mp ‹value t/2 ∈ seen t›
    exact ⟨i, hi, hv.trans (by rw [tagged.mp h])⟩
  · omega

private lemma ruledOut {n : ℕ} (t : ℕ)
    (ih : ∀ x i, 1 < x → x < n → value i = x → six x i)
    (ht : 16 ≤ t := by omega) (cut : (t % 4 = 2) ∨ (t % 2 = 0 ∧ t < 4*n+4) := by omega) : ¬ tag t 3 := by
  intro h
  have hv := tagged.mp h
  simp only [form] at hv; norm_num at hv
  have hx : 1 < value t := by omega
  rcases cut with always | ⟨even, earlier⟩
  · have hs := seven hx (rfl : value t = value t)
    unfold six at hs; omega
  · have hs := ih (value t) t hx (by omega) rfl
    unfold six at hs; omega

private lemma earlier {T : Prop} (t d x : ℕ) (ht : 0 < t := by omega)
    (eq : form t d / 2 = x := by norm_num [form] <;> omega)
    (found : ∀ i ≤ t, value i = x → T := by
      intro i hi hit
      rcases positionOf (by omega) hit with ⟨h,a⟩ | ⟨h,a⟩ | ⟨h,a⟩ | ⟨h,a⟩ |
        ⟨h,a⟩ | ⟨h,a⟩ | ⟨h,a⟩ <;> first | omega | grind) : ¬ tag t d ∨ ¬ tag (t+1) 0 ∨ T := by
  by_cases a : tag t d
  · by_cases b : tag (t+1) 0
    · obtain ⟨i, hi, hv⟩ := beforeReset ht a b
      exact .inr (.inr (found i hi (hv.trans eq)))
    · exact .inr (.inl b)
  · exact .inl a


set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private lemma initial : ∀ n ∈ Finset.range 128, 1 < n → value (4*n+4) ≠ n := by decide +kernel


set_option maxRecDepth 6000 in
set_option maxHeartbeats 3500000 in
/-- Excludes the extra position for `n = 4q + 128`. -/
private lemma exclude4_0 (q : ℕ) (ih : ∀ x i, 1 < x → x < q*4+128 → value i = x → six x i) :
    ¬ tag (q*16+516) 3 := by
  intro bad
  let u := q*2+63
  let v := q*4+126
  let w := q*8+253
  let x := q*16+507
  change tag (x+9) 3 at bad
  have := optionsAt u
  have := optionsAt (u+1)
  have := ruledOut (u+1) ih
  have := optionsAt (v+1)
  have := optionsAt (v+2)
  have := distinctForms (v+2) 1 2
  have := ruledOut (v+2) ih
  have := optionsAt (v+3)
  have := distinctForms (v+3) 2 3
  have := differentTimes (u+1) (v+3) 2 3
  have := optionsAt v
  have := ruledOut v ih
  have := optionsAt w
  have := differentTimes u w 1 3
  have := shortRun u 0
  have := optionsAt (w+2)
  have := optionsAt (w+3)
  have := ruledOut (w+3) ih
  have := optionsAt (w+4)
  have := differentTimes (u+1) (v+2) 1 2
  have := differentTimes (v+3) (w+4) 2 3
  have := shortRun u 2
  have := mustReset u
  have := optionsAt (w+1)
  have := ruledOut (w+1) ih
  have := optionsAt x
  have := optionsAt (x+1)
  have := ruledOut (x+1) ih
  have := differentTimes (v+1) (w+1) 1 2
  have := differentTimes (v+1) x 1 3
  have := shortRun v 1
  have := shortRun v 2
  have := shortRun (v+1) 0
  have := optionsAt (x+4)
  have := ruledOut (x+5) ih
  have := optionsAt (x+6)
  have := differentTimes (v+2) (w+3) 1 2
  have := differentTimes (v+2) (w+4) 1 2
  have := shortRun (v+1) 2
  have := mustReset (v+1)
  have := optionsAt (w+5)
  have := ruledOut (w+5) ih
  have := optionsAt (x+8)
  have := distinctForms (x+9) 0 3
  have := distinctForms (x+9) 1 3
  have := distinctForms (x+9) 2 3
  have := differentTimes (u+1) (x+9) 0 3
  have := differentTimes (v+3) (x+9) 1 3
  have := differentTimes (w+5) (x+9) 2 3
  have := differentTimes (w+6) (x+9) 2 3
  have := differentTimes (x+8) (x+9) 3 3
  have := shortRun (v+2) 1
  have := shortRun (v+2) 2
  have := differentTimes v w 0 1
  have := differentTimes v x 0 2
  have := differentTimes (w+1) (x+1) 1 2
  have := differentTimes (w+1) (x+2) 1 2
  have := shortRun w 2
  have := distinctForms (x+3) 1 2
  have c59 : ¬ tag (w+1) 0 ∨ ¬ tag (w+2) 0 ∨ tag (v+1) 0 := by
    clear * - q u v w x
    exact earlier (w+1) 0 (w+1)
  have := shortRun (w+2) 1
  have := shortRun (w+2) 2
  have := mustReset (w+2)
  have := shortRun (w+3) 0
  have := ruledOut (x+7) ih
  have := differentTimes (v+2) (x+8) 0 2
  have := differentTimes (w+4) (x+8) 1 2
  have := alreadySeen (w+3) (v+2) 1 1
  have := alreadySeen (w+3) (v+2) 2 2
  have c69 : ¬ tag (w+4) 0 ∨ ¬ tag (w+5) 0 ∨ False := by
    clear * - q u v w x
    exact earlier (w+4) 0 (w+4)
  have := alreadySeen (w+5) (v+3) 0 0
  have := shortRun (w+5) 1
  have c72 : ¬ tag (w+5) 1 ∨ ¬ tag (w+6) 0 ∨ tag (u+1) 0 ∨ tag (v+3) 1 ∨ tag (w+5) 2 := by
    clear * - q u v w x
    exact earlier (w+5) 1 (v+2)
  have := differentTimes w x 0 1
  have c74 : ¬ tag x 0 ∨ ¬ tag (x+1) 0 ∨ False := by
    clear * - q u v w x
    exact earlier x 0 x
  have := shortRun (x+1) 1
  have := shortRun (x+2) 0
  have c77 : ¬ tag (x+2) 0 ∨ ¬ tag (x+3) 0 ∨ False := by
    clear * - q u v w x
    exact earlier (x+2) 0 (x+2)
  have c78 : ¬ tag (x+3) 1 ∨ ¬ tag (x+4) 0 ∨ tag (v+1) 0 ∨ tag (w+2) 1 ∨ tag (x+3) 2 := by
    clear * - q u v w x
    exact earlier (x+3) 1 (w+1)
  have := alreadySeen (x+4) (w+3) 1 1
  have := shortRun (x+4) 2
  have := mustReset (x+4)
  have c82 : ¬ tag (x+5) 0 ∨ ¬ tag (x+6) 0 ∨ tag (w+3) 0 := by
    clear * - q u v w x
    exact earlier (x+5) 0 (x+5)
  have := shortRun (x+6) 1
  have := shortRun (x+6) 2
  have := mustReset (x+6)
  have := shortRun (x+7) 0
  have := shortRun (x+7) 2
  have := shortRun (x+8) 0
  have := shortRun (x+8) 1
  grind (splits := 256) only


set_option maxRecDepth 6000 in
set_option maxHeartbeats 3500000 in
/-- Excludes the extra position for `n = 4q + 129`. -/
private lemma exclude4_1 (q : ℕ) (ih : ∀ x i, 1 < x → x < q*4+129 → value i = x → six x i) :
    ¬ tag (q*16+520) 3 := by
  intro bad
  let u := q*2+62
  let v := q*4+125
  let w := q*8+251
  let x := q*16+503
  change tag (x+17) 3 at bad
  have := optionsAt u
  have := ruledOut u ih
  have := optionsAt (u+1)
  have := optionsAt v
  have := optionsAt (u+2)
  have := ruledOut (u+2) ih
  have := optionsAt (v+2)
  have := optionsAt (v+3)
  have := ruledOut (v+3) ih
  have := optionsAt (v+4)
  have := optionsAt (v+1)
  have := ruledOut (v+1) ih
  have := optionsAt w
  have := optionsAt (w+1)
  have := ruledOut (w+1) ih
  have := optionsAt (w+2)
  have := differentTimes (u+1) (v+1) 1 2
  have := differentTimes (u+1) w 1 3
  have := shortRun u 1
  have := shortRun u 2
  have := shortRun (u+1) 0
  have := optionsAt (w+4)
  have := optionsAt (w+5)
  have := ruledOut (w+5) ih
  have := optionsAt (w+6)
  have := differentTimes (u+2) (v+3) 1 2
  have := differentTimes (v+4) (w+4) 2 3
  have := shortRun (u+1) 2
  have := mustReset (u+1)
  have := optionsAt (v+5)
  have := ruledOut (v+5) ih
  have := optionsAt (w+8)
  have := optionsAt (w+9)
  have := ruledOut (w+9) ih
  have := differentTimes (v+5) (w+8) 2 3
  have := differentTimes u w 0 2
  have := optionsAt x
  have := optionsAt (x+1)
  have := ruledOut (x+1) ih
  have := differentTimes (v+1) (w+1) 1 2
  have := differentTimes (v+1) x 1 3
  have := alreadySeen v (u+1) 1 1
  have := shortRun v 2
  have := mustReset v
  have := ruledOut (w+3) ih
  have := optionsAt (x+4)
  have := ruledOut (x+5) ih
  have := optionsAt (x+6)
  have := differentTimes (w+4) (x+4) 2 3
  have := differentTimes (w+4) (x+6) 2 3
  have c50 : ¬ tag (v+1) 0 ∨ ¬ tag (v+2) 0 ∨ tag (u+1) 0 := by
    clear * - q u v w x
    exact earlier (v+1) 0 (v+1)
  have := optionsAt (x+8)
  have := optionsAt (x+9)
  have := ruledOut (x+9) ih
  have := differentTimes (v+3) (w+5) 1 2
  have := differentTimes (v+3) (x+8) 1 3
  have := shortRun (v+2) 1
  have := shortRun (v+2) 2
  have := mustReset (v+2)
  have := shortRun (v+3) 0
  have := optionsAt (w+7)
  have := distinctForms (w+7) 1 2
  have := ruledOut (w+7) ih
  have := optionsAt (x+12)
  have := optionsAt (x+13)
  have := distinctForms (x+13) 1 2
  have := ruledOut (x+13) ih
  have := optionsAt (x+14)
  have := differentTimes (u+2) (w+7) 0 2
  have := differentTimes (v+4) (w+7) 1 2
  have := differentTimes (v+4) (w+8) 1 2
  have := shortRun (v+3) 1
  have := alreadySeen (v+3) (u+2) 1 1
  have := alreadySeen (v+3) (u+2) 2 2
  have := optionsAt (x+16)
  have := distinctForms (x+17) 0 3
  have := distinctForms (x+17) 1 3
  have := distinctForms (x+17) 2 3
  have := differentTimes (v+5) (x+17) 1 3
  have := differentTimes (w+9) (x+17) 2 3
  have := differentTimes (w+10) (x+17) 2 3
  have := differentTimes (x+16) (x+17) 3 3
  have := shortRun (v+4) 2
  have := mustReset (v+4)
  have := differentTimes v x 0 2
  have := differentTimes (w+1) (x+1) 1 2
  have := differentTimes (w+1) (x+2) 1 2
  have := alreadySeen w (v+1) 1 1
  have := distinctForms (x+3) 1 2
  have c89 : ¬ tag (w+1) 0 ∨ ¬ tag (w+2) 0 ∨ tag (v+1) 0 := by
    clear * - q u v w x
    exact earlier (w+1) 0 (w+1)
  have := shortRun (w+2) 1
  have := shortRun (w+2) 2
  have := alreadySeen (w+2) (u+2) 3 2
  have := differentTimes (v+2) (w+4) 0 1
  have := differentTimes (v+2) (x+7) 0 2
  have := differentTimes (v+2) (x+8) 0 2
  have := alreadySeen (w+3) (v+2) 0 0
  have := alreadySeen (w+3) (v+4) 2 2
  have := differentTimes (w+5) (x+9) 1 2
  have := differentTimes (w+5) (x+10) 1 2
  have c100 : ¬ tag (w+4) 0 ∨ ¬ tag (w+5) 0 ∨ False := by
    clear * - q u v w x
    exact earlier (w+4) 0 (w+4)
  have := alreadySeen (w+4) (v+3) 1 1
  have := shortRun (w+4) 2
  have := mustReset (w+4)
  have := optionsAt (x+11)
  have := distinctForms (x+11) 1 2
  have := ruledOut (x+11) ih
  have c107 : ¬ tag (w+5) 0 ∨ ¬ tag (w+6) 0 ∨ tag (v+3) 0 := by
    clear * - q u v w x
    exact earlier (w+5) 0 (w+5)
  have := shortRun (w+5) 1
  have := shortRun (w+5) 2
  have := shortRun (w+6) 0
  have := differentTimes (w+7) (x+13) 1 2
  have := shortRun (w+6) 1
  have := shortRun (w+6) 2
  have := mustReset (w+6)
  have := shortRun (w+7) 0
  have := ruledOut (x+15) ih
  have := differentTimes (v+4) (x+16) 0 2
  have := differentTimes (w+8) (x+16) 1 2
  have := alreadySeen (w+7) (u+2) 1 0
  have := alreadySeen (w+7) (v+4) 1 1
  have c121 : ¬ tag (w+8) 0 ∨ ¬ tag (w+9) 0 ∨ False := by
    clear * - q u v w x
    exact earlier (w+8) 0 (w+8)
  have := alreadySeen (w+9) (v+5) 0 0
  have := shortRun (w+9) 1
  have c124 : ¬ tag (w+9) 1 ∨ ¬ tag (w+10) 0 ∨ tag (v+5) 1 ∨ tag (w+9) 2 := by
    clear * - q u v w x
    exact earlier (w+9) 1 (v+4)
  have := differentTimes w x 0 1
  have c126 : ¬ tag x 0 ∨ ¬ tag (x+1) 0 ∨ False := by
    clear * - q u v w x
    exact earlier x 0 x
  have := shortRun (x+1) 1
  have := shortRun (x+2) 0
  have c129 : ¬ tag (x+2) 0 ∨ ¬ tag (x+3) 0 ∨ False := by
    clear * - q u v w x
    exact earlier (x+2) 0 (x+2)
  have := differentTimes (w+2) (x+4) 0 1
  have c131 : ¬ tag (x+3) 1 ∨ ¬ tag (x+4) 0 ∨ tag (v+1) 0 ∨ tag (w+2) 1 ∨ tag (x+3) 2 := by
    clear * - q u v w x
    exact earlier (x+3) 1 (w+1)
  have := shortRun (x+4) 2
  have c133 : ¬ tag (x+5) 0 ∨ ¬ tag (x+6) 0 ∨ tag (w+3) 0 := by
    clear * - q u v w x
    exact earlier (x+5) 0 (x+5)
  have := shortRun (x+6) 1
  have := alreadySeen (x+6) (w+4) 2 2
  have := differentTimes (w+4) (x+8) 0 1
  have c137 : ¬ tag (x+7) 0 ∨ ¬ tag (x+8) 0 ∨ tag (w+4) 0 := by
    clear * - q u v w x
    exact earlier (x+7) 0 (x+7)
  have c138 : ¬ tag (x+8) 0 ∨ ¬ tag (x+9) 0 ∨ False := by
    clear * - q u v w x
    exact earlier (x+8) 0 (x+8)
  have := shortRun (x+8) 1
  have := shortRun (x+8) 2
  have := mustReset (x+8)
  have := alreadySeen (x+9) (w+5) 0 0
  have := shortRun (x+9) 1
  have := alreadySeen (x+9) (v+3) 2 1
  have := shortRun (x+10) 0
  have c146 : ¬ tag (x+10) 0 ∨ ¬ tag (x+11) 0 ∨ False := by
    clear * - q u v w x
    exact earlier (x+10) 0 (x+10)
  have := shortRun (x+11) 1
  have c148 : ¬ tag (x+11) 1 ∨ ¬ tag (x+12) 0 ∨ tag (v+3) 0 ∨ tag (w+6) 1 ∨ tag (x+11) 2 := by
    clear * - q u v w x
    exact earlier (x+11) 1 (w+5)
  have := shortRun (x+11) 2
  have := shortRun (x+12) 0
  have := shortRun (x+12) 1
  have := shortRun (x+12) 2
  have := mustReset (x+12)
  have c154 : ¬ tag (x+13) 0 ∨ ¬ tag (x+14) 0 ∨ tag (w+7) 0 := by
    clear * - q u v w x
    exact earlier (x+13) 0 (x+13)
  have c155 : ¬ tag (x+13) 1 ∨ ¬ tag (x+14) 0 ∨ tag (w+7) 1 ∨ tag (x+13) 2 := by
    clear * - q u v w x
    exact earlier (x+13) 1 (w+6)
  have := shortRun (x+14) 1
  have := shortRun (x+14) 2
  have := mustReset (x+14)
  have := shortRun (x+15) 0
  have := shortRun (x+15) 2
  have := shortRun (x+16) 0
  have := shortRun (x+16) 1
  grind (splits := 256) only


set_option maxRecDepth 6000 in
set_option maxHeartbeats 3500000 in
/-- Excludes the extra position for `n = 4q + 130`. -/
private lemma exclude4_2 (q : ℕ) (ih : ∀ x i, 1 < x → x < q*4+130 → value i = x → six x i) :
    ¬ tag (q*16+524) 3 := by
  intro bad
  let v := q*4+128
  let w := q*8+257
  let x := q*16+515
  change tag (x+9) 3 at bad
  have := optionsAt v
  have := ruledOut v ih
  have := optionsAt (v+1)
  have := optionsAt (v+3)
  have := distinctForms (v+3) 2 3
  have := distinctForms (v+4) 0 1
  have := ruledOut (v+4) ih
  have := optionsAt w
  have := optionsAt (v+2)
  have := ruledOut (v+2) ih
  have := optionsAt (w+2)
  have := distinctForms (w+2) 0 1
  have := optionsAt (w+3)
  have := ruledOut (w+3) ih
  have := optionsAt (w+4)
  have := differentTimes (v+3) (w+4) 2 3
  have := optionsAt (w+6)
  have := optionsAt (w+1)
  have := ruledOut (w+1) ih
  have := optionsAt x
  have := optionsAt (x+1)
  have := ruledOut (x+1) ih
  have := optionsAt (x+2)
  have := differentTimes (v+1) (w+1) 1 2
  have := differentTimes (v+1) x 1 3
  have := differentTimes (v+1) (x+2) 1 3
  have := shortRun v 1
  have := shortRun v 2
  have := shortRun (v+1) 0
  have := optionsAt (x+4)
  have := ruledOut (x+5) ih
  have := optionsAt (x+6)
  have := differentTimes (v+2) (w+4) 1 2
  have := shortRun (v+1) 2
  have := mustReset (v+1)
  have := optionsAt (w+5)
  have := ruledOut (w+5) ih
  have := optionsAt (x+8)
  have := distinctForms (x+9) 0 3
  have := distinctForms (x+9) 1 3
  have := distinctForms (x+9) 2 3
  have := differentTimes (q*2+65) (x+9) 0 3
  have := differentTimes (v+3) (x+9) 1 3
  have := differentTimes (w+5) (x+9) 2 3
  have := differentTimes (w+6) (x+9) 2 3
  have := differentTimes (x+8) (x+9) 3 3
  have := shortRun (v+2) 1
  have := shortRun (v+2) 2
  have := shortRun (v+3) 2
  have := mustReset (v+3)
  have := differentTimes v x 0 2
  have := differentTimes (w+1) (x+1) 1 2
  have := differentTimes (w+1) (x+2) 1 2
  have := shortRun w 1
  have := shortRun w 2
  have := mustReset w
  have := optionsAt (x+3)
  have := distinctForms (x+3) 1 2
  have := ruledOut (x+3) ih
  have c59 : ¬ tag (w+1) 0 ∨ ¬ tag (w+2) 0 ∨ tag (v+1) 0 := by
    clear * - q v w x
    exact earlier (w+1) 0 (w+1)
  have := shortRun (w+2) 0
  have := shortRun (w+2) 1
  have := alreadySeen (w+2) (v+2) 1 1
  have := shortRun (w+2) 2
  have := mustReset (w+2)
  have := shortRun (w+3) 0
  have := ruledOut (x+7) ih
  have := differentTimes (v+2) (x+8) 0 2
  have := differentTimes (w+4) (x+8) 1 2
  have := alreadySeen (w+3) (v+2) 1 1
  have := alreadySeen (w+3) (v+2) 2 2
  have c71 : ¬ tag (w+4) 0 ∨ ¬ tag (w+5) 0 ∨ False := by
    clear * - q v w x
    exact earlier (w+4) 0 (w+4)
  have := shortRun (w+5) 0
  have := differentTimes (v+3) (w+6) 0 1
  have := alreadySeen (w+5) (v+3) 0 0
  have := shortRun (w+5) 1
  have c76 : ¬ tag (w+5) 1 ∨ ¬ tag (w+6) 0 ∨ tag (q*2+65) 0 ∨ tag (v+3) 1 ∨ tag (w+5) 2 := by
    clear * - q v w x
    exact earlier (w+5) 1 (v+2)
  have c77 : ¬ tag (w+6) 0 ∨ ¬ tag (w+7) 0 ∨ False := by
    clear * - q v w x
    exact earlier (w+6) 0 (w+6)
  have c78 : ¬ tag (w+6) 1 ∨ ¬ tag (w+7) 0 ∨ tag (v+4) 1 := by
    clear * - q v w x
    exact earlier (w+6) 1 (v+3)
  have := mustReset (w+6)
  have := differentTimes w x 0 1
  have c81 : ¬ tag x 0 ∨ ¬ tag (x+1) 0 ∨ False := by
    clear * - q v w x
    exact earlier x 0 x
  have := shortRun (x+1) 1
  have := alreadySeen (x+1) (w+1) 1 1
  have := shortRun (x+2) 0
  have c85 : ¬ tag (x+2) 0 ∨ ¬ tag (x+3) 0 ∨ False := by
    clear * - q v w x
    exact earlier (x+2) 0 (x+2)
  have c86 : ¬ tag (x+2) 1 ∨ ¬ tag (x+3) 0 ∨ tag (v+1) 0 ∨ tag (w+2) 1 := by
    clear * - q v w x
    exact earlier (x+2) 1 (w+1)
  have := differentTimes (w+2) (x+4) 0 1
  have c88 : ¬ tag (x+3) 1 ∨ ¬ tag (x+4) 0 ∨ tag (v+1) 0 ∨ tag (w+2) 1 ∨ tag (x+3) 2 := by
    clear * - q v w x
    exact earlier (x+3) 1 (w+1)
  have := alreadySeen (x+4) (w+3) 1 1
  have := shortRun (x+4) 2
  have := mustReset (x+4)
  have c92 : ¬ tag (x+5) 0 ∨ ¬ tag (x+6) 0 ∨ tag (w+3) 0 := by
    clear * - q v w x
    exact earlier (x+5) 0 (x+5)
  have := shortRun (x+6) 1
  have := shortRun (x+6) 2
  have := mustReset (x+6)
  have := shortRun (x+7) 0
  have := shortRun (x+7) 2
  have := shortRun (x+8) 0
  have := shortRun (x+8) 1
  grind (splits := 256) only


set_option maxRecDepth 6000 in
set_option maxHeartbeats 3500000 in
/-- Excludes the extra position for `n = 8q + 131`. -/
private lemma exclude8_3 (q : ℕ) (ih : ∀ x i, 1 < x → x < q*8+131 → value i = x → six x i) :
    ¬ tag (q*32+528) 3 := by
  intro bad
  let u := q*2+30
  let v := q*4+61
  let w := q*8+123
  let x := q*16+259
  let y := q*32+527
  change tag (y+1) 3 at bad
  have := optionsAt u
  have := ruledOut u ih
  have := optionsAt v
  have := optionsAt (u+1)
  have := optionsAt (v+1)
  have := ruledOut (v+1) ih
  have := optionsAt (v+2)
  have := optionsAt w
  have := optionsAt (w+1)
  have := ruledOut (w+1) ih
  have := differentTimes (u+1) (v+1) 1 2
  have := differentTimes (u+1) w 1 3
  have := shortRun u 1
  have := shortRun u 2
  have := optionsAt (u+2)
  have := ruledOut (u+2) ih
  have := shortRun (u+1) 0
  have := optionsAt (v+3)
  have := ruledOut (v+3) ih
  have := optionsAt (v+4)
  have := optionsAt (w+4)
  have := ruledOut (w+5) ih
  have := optionsAt (w+6)
  have := differentTimes (u+2) (v+3) 1 2
  have := shortRun (u+1) 2
  have := mustReset (u+1)
  have := distinctForms (v+5) 0 1
  have := distinctForms (v+5) 1 2
  have := ruledOut (v+5) ih
  have := optionsAt (w+8)
  have := distinctForms (w+8) 2 3
  have := optionsAt (w+9)
  have := distinctForms (w+9) 0 2
  have := ruledOut (w+9) ih
  have := differentTimes (v+5) (w+8) 2 3
  have := differentTimes u w 0 2
  have := differentTimes (v+1) (w+1) 1 2
  have := differentTimes (v+1) (w+2) 1 2
  have := alreadySeen v (u+1) 1 1
  have := shortRun v 2
  have := mustReset v
  have := distinctForms (w+3) 1 2
  have c42 : ¬ tag (v+1) 0 ∨ ¬ tag (v+2) 0 ∨ tag (u+1) 0 := by
    clear * - q u v w x y
    exact earlier (v+1) 0 (v+1)
  have := shortRun (v+2) 1
  have := shortRun (v+2) 2
  have := mustReset (v+2)
  have := shortRun (v+3) 0
  have := optionsAt (w+7)
  have := ruledOut (w+7) ih
  have := optionsAt x
  have := optionsAt (x+1)
  have := ruledOut (x+1) ih
  have := differentTimes (u+2) (w+8) 0 2
  have := differentTimes (v+4) (w+8) 1 2
  have := differentTimes (w+7) x 2 3
  have := alreadySeen (v+3) (u+2) 1 1
  have := alreadySeen (v+3) (u+2) 2 2
  have := optionsAt (x+4)
  have := distinctForms (x+4) 2 3
  have := optionsAt (x+5)
  have := ruledOut (x+5) ih
  have := optionsAt (x+6)
  have := distinctForms (x+6) 0 3
  have := distinctForms (x+6) 1 3
  have c64 : tag (v+5) 1 ∨ tag (w+9) 2 ∨ tag (w+10) 2 ∨ tag (x+4) 3 ∨ tag (x+5) 3 ∨ tag (x+6) 3 := by
    clear * - q u v w x y
    obtain ⟨i, hi, hit⟩ := occurs.mp (deadline (v+4))
    rcases positionOf (by omega) hit with ⟨h, a⟩ | ⟨h, a⟩ | ⟨h, a⟩ | ⟨h, a⟩ | ⟨h, a⟩ | ⟨h, a⟩ | ⟨h, a⟩ <;> grind
  have := differentTimes (w+9) (x+4) 2 3
  have c66 : ¬ tag (v+4) 0 ∨ ¬ tag (v+5) 0 ∨ False := by
    clear * - q u v w x y
    exact earlier (v+4) 0 (v+4)
  have := shortRun (v+4) 1
  have := shortRun (v+4) 2
  have := mustReset (v+4)
  have := distinctForms (w+11) 0 1
  have := distinctForms (w+11) 1 2
  have := ruledOut (w+11) ih
  have := optionsAt (x+9)
  have := distinctForms (x+9) 1 2
  have := ruledOut (x+9) ih
  have := differentTimes v w 0 1
  have c77 : ¬ tag w 0 ∨ ¬ tag (w+1) 0 ∨ False := by
    clear * - q u v w x y
    exact earlier w 0 w
  have := shortRun (w+1) 1
  have := shortRun (w+2) 0
  have c80 : ¬ tag (w+2) 0 ∨ ¬ tag (w+3) 0 ∨ False := by
    clear * - q u v w x y
    exact earlier (w+2) 0 (w+2)
  have c81 : ¬ tag (w+3) 1 ∨ ¬ tag (w+4) 0 ∨ tag (u+1) 0 ∨ tag (v+2) 1 ∨ tag (w+3) 2 := by
    clear * - q u v w x y
    exact earlier (w+3) 1 (v+1)
  have := alreadySeen (w+4) (v+3) 1 1
  have := shortRun (w+4) 2
  have := mustReset (w+4)
  have := differentTimes (w+6) x 1 2
  have c86 : ¬ tag (w+5) 0 ∨ ¬ tag (w+6) 0 ∨ tag (v+3) 0 := by
    clear * - q u v w x y
    exact earlier (w+5) 0 (w+5)
  have := shortRun (w+6) 0
  have := shortRun (w+6) 1
  have := shortRun (w+6) 2
  have := mustReset (w+6)
  have := shortRun (w+7) 0
  have := optionsAt (x+3)
  have := ruledOut (x+3) ih
  have := differentTimes (v+4) (x+3) 0 2
  have := differentTimes (w+8) (x+4) 1 2
  have := shortRun (w+7) 1
  have := shortRun (w+7) 2
  have := optionsAt y
  have := distinctForms (y+1) 0 3
  have := distinctForms (y+1) 1 3
  have := distinctForms (y+1) 2 3
  have := differentTimes (w+9) (y+1) 1 3
  have := differentTimes (x+5) (y+1) 2 3
  have := differentTimes (x+6) (y+1) 2 3
  have := differentTimes y (y+1) 3 3
  have c106 : ¬ tag (w+8) 1 ∨ ¬ tag (w+9) 0 ∨ tag (v+5) 1 := by
    clear * - q u v w x y
    exact earlier (w+8) 1 (v+4)
  have := shortRun (w+8) 2
  have := mustReset (w+8)
  have := shortRun (w+9) 0
  have := distinctForms (x+7) 1 2
  have := distinctForms (y+4) 0 3
  have := distinctForms (y+5) 1 3
  have := distinctForms (y+6) 0 3
  have c114 : tag (v+5) 0 ∨ tag (w+10) 1 ∨ tag (x+7) 2 ∨ tag (x+8) 2 ∨ tag (y+4) 3 ∨ tag (y+5) 3 ∨ tag (y+6) 3 := by
    clear * - q u v w x y
    obtain ⟨i, hi, hit⟩ := occurs.mp (deadline (w+9))
    rcases positionOf (by omega) hit with ⟨h, a⟩ | ⟨h, a⟩ | ⟨h, a⟩ | ⟨h, a⟩ | ⟨h, a⟩ | ⟨h, a⟩ | ⟨h, a⟩ <;> grind
  have := alreadySeen (w+9) (v+5) 0 0
  have := shortRun (w+10) 0
  have := differentTimes (w+11) (x+9) 1 2
  have c118 : ¬ tag (w+10) 0 ∨ ¬ tag (w+11) 0 ∨ False := by
    clear * - q u v w x y
    exact earlier (w+10) 0 (w+10)
  have := shortRun (w+10) 1
  have := shortRun (w+10) 2
  have c121 : ¬ tag x 0 ∨ ¬ tag (x+1) 0 ∨ False := by
    clear * - q u v w x y
    exact earlier x 0 x
  have c122 : ¬ tag x 1 ∨ ¬ tag (x+1) 0 ∨ tag (w+7) 1 := by
    clear * - q u v w x y
    exact earlier x 1 (w+6)
  have := shortRun (x+1) 1
  have := shortRun (x+1) 2
  have := shortRun (x+2) 0
  have := shortRun (x+2) 2
  have := mustReset (x+2)
  have := shortRun (x+3) 0
  have := differentTimes (w+8) y 0 2
  have := differentTimes (x+4) y 1 2
  have := shortRun (x+3) 1
  have := alreadySeen (x+3) (v+4) 1 0
  have c133 : ¬ tag (x+4) 0 ∨ ¬ tag (x+5) 0 ∨ False := by
    clear * - q u v w x y
    exact earlier (x+4) 0 (x+4)
  have := shortRun (x+5) 0
  have := differentTimes (w+9) (x+6) 0 1
  have c136 : ¬ tag (x+5) 0 ∨ ¬ tag (x+6) 0 ∨ tag (w+9) 0 := by
    clear * - q u v w x y
    exact earlier (x+5) 0 (x+5)
  have := shortRun (x+5) 1
  have c138 : ¬ tag (x+5) 1 ∨ ¬ tag (x+6) 0 ∨ tag (w+9) 1 ∨ tag (x+5) 2 := by
    clear * - q u v w x y
    exact earlier (x+5) 1 (w+8)
  have := shortRun (x+6) 0
  have c140 : ¬ tag (x+6) 0 ∨ ¬ tag (x+7) 0 ∨ False := by
    clear * - q u v w x y
    exact earlier (x+6) 0 (x+6)
  have := shortRun (x+7) 1
  have := alreadySeen (x+7) (v+5) 1 0
  have := alreadySeen (x+7) (w+10) 1 1
  have := shortRun (x+8) 0
  have c145 : ¬ tag (x+8) 0 ∨ ¬ tag (x+9) 0 ∨ False := by
    clear * - q u v w x y
    exact earlier (x+8) 0 (x+8)
  have := shortRun (x+8) 2
  have c147 : ¬ tag (x+9) 0 ∨ ¬ tag (x+10) 0 ∨ tag (w+11) 0 := by
    clear * - q u v w x y
    exact earlier (x+9) 0 (x+9)
  have c148 : ¬ tag (x+9) 1 ∨ ¬ tag (x+10) 0 ∨ tag (w+11) 1 ∨ tag (x+9) 2 := by
    clear * - q u v w x y
    exact earlier (x+9) 1 (w+10)
  have := alreadySeen (x+9) (w+11) 1 1
  have := shortRun y 0
  have := shortRun y 1
  have := mustReset (y+1)
  have := shortRun (y+2) 0
  have c154 : ¬ tag (y+2) 0 ∨ ¬ tag (y+3) 0 ∨ False := by
    clear * - q u v w x y
    exact earlier (y+2) 0 (y+2)
  have := alreadySeen (y+3) (w+9) 1 0
  have := alreadySeen (y+3) (x+6) 1 1
  have := shortRun (y+4) 0
  have c158 : ¬ tag (y+4) 0 ∨ ¬ tag (y+5) 0 ∨ False := by
    clear * - q u v w x y
    exact earlier (y+4) 0 (y+4)
  have := alreadySeen (y+5) (x+7) 1 1
  grind (splits := 256) only


set_option maxRecDepth 6000 in
set_option maxHeartbeats 3500000 in
/-- Excludes the extra position for `n = 8q + 135`. -/
private lemma exclude8_7 (q : ℕ) (ih : ∀ x i, 1 < x → x < q*8+135 → value i = x → six x i) :
    ¬ tag (q*32+544) 3 := by
  intro bad
  let u := q*2+33
  let v := q*4+65
  let w := q*8+131
  let x := q*16+263
  let y := q*32+527
  change tag (y+17) 3 at bad
  have := optionsAt v
  have := optionsAt (v+1)
  have := ruledOut (v+1) ih
  have := optionsAt (v+2)
  have := optionsAt w
  have := optionsAt (w+1)
  have := ruledOut (w+1) ih
  have := optionsAt (w+2)
  have := optionsAt (u+1)
  have := ruledOut (u+1) ih
  have := optionsAt (v+3)
  have := distinctForms (v+3) 0 1
  have := distinctForms (v+3) 0 2
  have := distinctForms (v+3) 1 2
  have := ruledOut (v+3) ih
  have := distinctForms (v+4) 0 2
  have := optionsAt (w+4)
  have := distinctForms (w+4) 2 3
  have := optionsAt (w+5)
  have := distinctForms (w+5) 0 2
  have := ruledOut (w+5) ih
  have c21 : tag (u+1) 1 ∨ tag (v+3) 2 ∨ tag (v+4) 2 ∨ tag (w+4) 3 ∨ tag (w+5) 3 ∨ tag (w+6) 3 := by
    clear * - q v w u x y
    obtain ⟨i, hi, hit⟩ := occurs.mp (deadline u)
    rcases positionOf (by omega) hit with ⟨h, a⟩ | ⟨h, a⟩ | ⟨h, a⟩ | ⟨h, a⟩ | ⟨h, a⟩ | ⟨h, a⟩ | ⟨h, a⟩ <;> grind
  have := differentTimes (u+1) (w+4) 1 3
  have := differentTimes (v+3) (w+4) 2 3
  have := differentTimes (v+4) (w+4) 2 3
  have := shortRun (u+1) 1
  -- A reset at 2q+35 has already placed q+16 in the seen set.
  -- A later halving that would revisit it must therefore reset too.
  have c26 : ¬ tag (u+1) 1 ∨ ¬ tag (u+2) 0 ∨ ¬ tag (v+1) 2 ∨ tag (v+2) 0 := by
    clear * - q v w u x y
    refine earlier (u+1) 1 (q+16) (found := ?_)
    intro i hi hit
    by_cases h : tag (v+1) 2
    · have mem : value (v+1) / 2 ∈ seen (v+1) := by
        refine occurs.mpr ⟨i, by omega, ?_⟩
        rw [hit, tagged.mp h]
        norm_num [form] <;> omega
      exact .inr (tagged.mpr (by rw [nextValue (by omega), if_pos mem]; simp [form]))
    · exact .inl h
  have := optionsAt x
  have := optionsAt (x+1)
  have := ruledOut (x+1) ih
  have := optionsAt (x+2)
  have := differentTimes (v+1) (w+1) 1 2
  have := differentTimes (v+1) x 1 3
  have := shortRun v 1
  have := shortRun v 2
  have := mustReset v
  have := shortRun (v+1) 0
  have := optionsAt (w+3)
  have := ruledOut (w+3) ih
  have := optionsAt (x+4)
  have := optionsAt (x+5)
  have := ruledOut (x+5) ih
  have := optionsAt (x+6)
  have := differentTimes (v+2) (w+4) 1 2
  have := differentTimes (w+3) (x+4) 2 3
  have := differentTimes (w+4) (x+4) 2 3
  have := alreadySeen (v+1) (q+17) 2 1
  have := alreadySeen (v+1) (u+1) 2 2
  have := alreadySeen (v+1) (u+2) 2 2
  have := shortRun (v+2) 0
  have := optionsAt (x+8)
  have := distinctForms (x+8) 2 3
  have := optionsAt (x+9)
  have := ruledOut (x+9) ih
  have := optionsAt (x+10)
  have := distinctForms (x+10) 0 3
  have := distinctForms (x+10) 1 3
  have c58 : tag (v+3) 1 ∨ tag (w+5) 2 ∨ tag (w+6) 2 ∨ tag (x+8) 3 ∨ tag (x+9) 3 ∨ tag (x+10) 3 := by
    clear * - q v w u x y
    obtain ⟨i, hi, hit⟩ := occurs.mp (deadline (v+2))
    rcases positionOf (by omega) hit with ⟨h, a⟩ | ⟨h, a⟩ | ⟨h, a⟩ | ⟨h, a⟩ | ⟨h, a⟩ | ⟨h, a⟩ | ⟨h, a⟩ <;> grind
  have := differentTimes (v+3) (x+8) 1 3
  have := differentTimes (w+5) (x+8) 2 3
  have c61 : ¬ tag (v+2) 0 ∨ ¬ tag (v+3) 0 ∨ False := by
    clear * - q v w u x y
    exact earlier (v+2) 0 (v+2)
  have := shortRun (v+2) 1
  have := shortRun (v+2) 2
  have := mustReset (v+2)
  have := distinctForms (w+7) 0 1
  have := distinctForms (w+7) 1 2
  have := ruledOut (w+7) ih
  have := optionsAt (x+13)
  have := distinctForms (x+13) 1 2
  have := ruledOut (x+13) ih
  have := alreadySeen (v+3) (u+1) 0 0
  have := shortRun (v+3) 1
  have c73 : ¬ tag (v+3) 1 ∨ ¬ tag (v+4) 0 ∨ tag (u+1) 1 ∨ tag (v+3) 2 := by
    clear * - q v w u x y
    exact earlier (v+3) 1 u
  have := differentTimes v x 0 2
  have := optionsAt y
  have := differentTimes (w+1) (x+1) 1 2
  have := differentTimes (w+1) y 1 3
  have := alreadySeen w (v+1) 1 1
  have := shortRun w 2
  have := mustReset w
  have := optionsAt (x+3)
  have := ruledOut (x+3) ih
  have := optionsAt (y+4)
  have := ruledOut (y+5) ih
  have := optionsAt (y+6)
  have := differentTimes (w+2) (x+4) 1 2
  have := differentTimes (x+4) (y+4) 2 3
  have := differentTimes (x+4) (y+6) 2 3
  have c89 : ¬ tag (w+1) 0 ∨ ¬ tag (w+2) 0 ∨ tag (v+1) 0 := by
    clear * - q v w u x y
    exact earlier (w+1) 0 (w+1)
  have := shortRun (w+2) 0
  have := optionsAt (y+8)
  have := ruledOut (y+9) ih
  have := shortRun (w+2) 1
  have := shortRun (w+2) 2
  have := mustReset (w+2)
  have := shortRun (w+3) 0
  have := ruledOut (x+7) ih
  have := distinctForms (y+13) 1 2
  have := ruledOut (y+13) ih
  have := optionsAt (y+14)
  have := differentTimes (v+2) (x+8) 0 2
  have := differentTimes (w+4) (x+8) 1 2
  have := shortRun (w+3) 1
  have := shortRun (w+3) 2
  have := optionsAt (y+16)
  have := distinctForms (y+17) 0 3
  have := distinctForms (y+17) 1 3
  have := distinctForms (y+17) 2 3
  have := differentTimes (w+5) (y+17) 1 3
  have := differentTimes (x+9) (y+17) 2 3
  have := differentTimes (x+10) (y+17) 2 3
  have := differentTimes (y+16) (y+17) 3 3
  have c113 : ¬ tag (w+4) 1 ∨ ¬ tag (w+5) 0 ∨ tag (v+3) 1 := by
    clear * - q v w u x y
    exact earlier (w+4) 1 (v+2)
  have := shortRun (w+4) 2
  have := mustReset (w+4)
  have := shortRun (w+5) 0
  have := distinctForms (x+11) 1 2
  have := distinctForms (y+20) 0 3
  have := distinctForms (y+21) 1 3
  have := distinctForms (y+22) 0 3
  have c121 : tag (v+3) 0 ∨ tag (w+6) 1 ∨ tag (x+11) 2 ∨ tag (x+12) 2 ∨ tag (y+20) 3 ∨ tag (y+21) 3 ∨ tag (y+22) 3 := by
    clear * - q v w u x y
    obtain ⟨i, hi, hit⟩ := occurs.mp (deadline (w+5))
    rcases positionOf (by omega) hit with ⟨h, a⟩ | ⟨h, a⟩ | ⟨h, a⟩ | ⟨h, a⟩ | ⟨h, a⟩ | ⟨h, a⟩ | ⟨h, a⟩ <;> grind
  have := alreadySeen (w+5) (v+3) 0 0
  have := shortRun (w+6) 0
  have := differentTimes (w+7) (x+13) 1 2
  have c125 : ¬ tag (w+6) 0 ∨ ¬ tag (w+7) 0 ∨ False := by
    clear * - q v w u x y
    exact earlier (w+6) 0 (w+6)
  have := shortRun (w+6) 1
  have := shortRun (w+6) 2
  have := mustReset (w+6)
  have := differentTimes w y 0 2
  have := differentTimes (x+1) (y+2) 1 2
  have := alreadySeen x (w+1) 1 1
  have := distinctForms (y+3) 1 2
  have c133 : ¬ tag (x+1) 0 ∨ ¬ tag (x+2) 0 ∨ tag (w+1) 0 := by
    clear * - q v w u x y
    exact earlier (x+1) 0 (x+1)
  have := differentTimes (x+3) (y+6) 1 2
  have := shortRun (x+2) 1
  have := shortRun (x+2) 2
  have := mustReset (x+2)
  have := differentTimes (w+2) (x+4) 0 1
  have := differentTimes (w+2) (y+7) 0 2
  have := alreadySeen (x+3) (w+2) 0 0
  have := alreadySeen (x+3) (w+4) 2 2
  have c142 : ¬ tag (x+4) 0 ∨ ¬ tag (x+5) 0 ∨ False := by
    clear * - q v w u x y
    exact earlier (x+4) 0 (x+4)
  have c143 : ¬ tag (x+4) 1 ∨ ¬ tag (x+5) 0 ∨ tag (w+3) 1 := by
    clear * - q v w u x y
    exact earlier (x+4) 1 (w+2)
  have := optionsAt (y+11)
  have := ruledOut (y+11) ih
  have := differentTimes (x+6) (y+11) 1 2
  have := shortRun (x+5) 1
  have := shortRun (x+5) 2
  have := shortRun (x+6) 0
  have := shortRun (x+6) 2
  have := mustReset (x+6)
  have := shortRun (x+7) 0
  have := ruledOut (y+15) ih
  have := differentTimes (w+4) (y+16) 0 2
  have := differentTimes (x+8) (y+16) 1 2
  have := shortRun (x+7) 1
  have c157 : ¬ tag (x+8) 0 ∨ ¬ tag (x+9) 0 ∨ False := by
    clear * - q v w u x y
    exact earlier (x+8) 0 (x+8)
  have := shortRun (x+9) 0
  have := differentTimes (w+5) (x+10) 0 1
  have c160 : ¬ tag (x+9) 0 ∨ ¬ tag (x+10) 0 ∨ tag (w+5) 0 := by
    clear * - q v w u x y
    exact earlier (x+9) 0 (x+9)
  have := shortRun (x+9) 1
  have c162 : ¬ tag (x+9) 1 ∨ ¬ tag (x+10) 0 ∨ tag (w+5) 1 ∨ tag (x+9) 2 := by
    clear * - q v w u x y
    exact earlier (x+9) 1 (w+4)
  have := shortRun (x+10) 0
  have c164 : ¬ tag (x+10) 0 ∨ ¬ tag (x+11) 0 ∨ False := by
    clear * - q v w u x y
    exact earlier (x+10) 0 (x+10)
  have := shortRun (x+11) 1
  have := alreadySeen (x+11) (v+3) 1 0
  have := alreadySeen (x+11) (w+6) 1 1
  have := shortRun (x+12) 0
  have c169 : ¬ tag (x+12) 0 ∨ ¬ tag (x+13) 0 ∨ False := by
    clear * - q v w u x y
    exact earlier (x+12) 0 (x+12)
  have := shortRun (x+12) 2
  have c171 : ¬ tag (x+13) 0 ∨ ¬ tag (x+14) 0 ∨ tag (w+7) 0 := by
    clear * - q v w u x y
    exact earlier (x+13) 0 (x+13)
  have c172 : ¬ tag (x+13) 1 ∨ ¬ tag (x+14) 0 ∨ tag (w+7) 1 ∨ tag (x+13) 2 := by
    clear * - q v w u x y
    exact earlier (x+13) 1 (w+6)
  have := alreadySeen (x+13) (w+7) 1 1
  have := differentTimes x y 0 1
  have := shortRun y 0
  have c176 : ¬ tag y 0 ∨ ¬ tag (y+1) 0 ∨ False := by
    clear * - q v w u x y
    exact earlier y 0 y
  have := shortRun (y+1) 1
  have := shortRun (y+2) 0
  have c179 : ¬ tag (y+2) 0 ∨ ¬ tag (y+3) 0 ∨ False := by
    clear * - q v w u x y
    exact earlier (y+2) 0 (y+2)
  have := differentTimes (x+2) (y+4) 0 1
  have c181 : ¬ tag (y+3) 1 ∨ ¬ tag (y+4) 0 ∨ tag (w+1) 0 ∨ tag (x+2) 1 ∨ tag (y+3) 2 := by
    clear * - q v w u x y
    exact earlier (y+3) 1 (x+1)
  have := shortRun (y+4) 2
  have c183 : ¬ tag (y+5) 0 ∨ ¬ tag (y+6) 0 ∨ tag (x+3) 0 := by
    clear * - q v w u x y
    exact earlier (y+5) 0 (y+5)
  have := shortRun (y+6) 1
  have c185 : ¬ tag (y+7) 0 ∨ ¬ tag (y+8) 0 ∨ tag (x+4) 0 := by
    clear * - q v w u x y
    exact earlier (y+7) 0 (y+7)
  have := shortRun (y+8) 1
  have := shortRun (y+8) 2
  have := mustReset (y+8)
  have := shortRun (y+9) 0
  have := differentTimes (x+5) (y+10) 0 1
  have := alreadySeen (y+9) (w+3) 2 1
  have c192 : ¬ tag (y+10) 0 ∨ ¬ tag (y+11) 0 ∨ False := by
    clear * - q v w u x y
    exact earlier (y+10) 0 (y+10)
  have := shortRun (y+11) 1
  have := shortRun (y+12) 0
  have := shortRun (y+12) 2
  have c196 : ¬ tag (y+13) 0 ∨ ¬ tag (y+14) 0 ∨ tag (x+7) 0 := by
    clear * - q v w u x y
    exact earlier (y+13) 0 (y+13)
  have c197 : ¬ tag (y+13) 1 ∨ ¬ tag (y+14) 0 ∨ tag (x+7) 1 ∨ tag (y+13) 2 := by
    clear * - q v w u x y
    exact earlier (y+13) 1 (x+6)
  have := shortRun (y+14) 1
  have := shortRun (y+14) 2
  have := mustReset (y+14)
  have := shortRun (y+15) 0
  have := shortRun (y+15) 2
  have := shortRun (y+16) 0
  have := shortRun (y+16) 1
  have := mustReset (y+17)
  have := shortRun (y+18) 0
  have c207 : ¬ tag (y+18) 0 ∨ ¬ tag (y+19) 0 ∨ False := by
    clear * - q v w u x y
    exact earlier (y+18) 0 (y+18)
  have := alreadySeen (y+19) (w+5) 1 0
  have := alreadySeen (y+19) (x+10) 1 1
  have := shortRun (y+20) 0
  have c211 : ¬ tag (y+20) 0 ∨ ¬ tag (y+21) 0 ∨ False := by
    clear * - q v w u x y
    exact earlier (y+20) 0 (y+20)
  have := alreadySeen (y+21) (x+11) 1 1
  grind (splits := 256) only


set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
private lemma allSix (n : ℕ) : ∀ i, 1 < n → value i = n → six n i := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i hn hv
    rcases seven hn hv with good | bad
    · exact good
    subst i
    exfalso
    by_cases small : n < 128
    · exact initial n (Finset.mem_range.mpr small) hn hv
    have past : ∀ x i, 1 < x → x < n → value i = x → six x i := fun x i hx hlt => ih x hlt i hx
    have marked : tag (4*n+4) 3 := tagged.mpr (by rw [hv]; norm_num [form]; omega)
    by_cases r0 : n % 4 = 0
    · obtain ⟨q, rfl⟩ : ∃ q, n = q*4+128 := ⟨(n-128)/4, by omega⟩
      apply exclude4_0 q past
      exact (congrArg (fun j : ℕ => tag j 3 = true) (show 4*(q*4+128)+4 = q*16+516 by omega)).mp marked
    by_cases r1 : n % 4 = 1
    · obtain ⟨q, rfl⟩ : ∃ q, n = q*4+129 := ⟨(n-129)/4, by omega⟩
      apply exclude4_1 q past
      exact (congrArg (fun j : ℕ => tag j 3 = true) (show 4*(q*4+129)+4 = q*16+520 by omega)).mp marked
    by_cases r2 : n % 4 = 2
    · obtain ⟨q, rfl⟩ : ∃ q, n = q*4+130 := ⟨(n-130)/4, by omega⟩
      apply exclude4_2 q past
      exact (congrArg (fun j : ℕ => tag j 3 = true) (show 4*(q*4+130)+4 = q*16+524 by omega)).mp marked
    by_cases r3 : n % 8 = 3
    · obtain ⟨q, rfl⟩ : ∃ q, n = q*8+131 := ⟨(n-131)/8, by omega⟩
      apply exclude8_3 q past
      exact (congrArg (fun j : ℕ => tag j 3 = true) (show 4*(q*8+131)+4 = q*32+528 by omega)).mp marked
    obtain ⟨q, rfl⟩ : ∃ q, n = q*8+135 := ⟨(n-135)/8, by omega⟩
    apply exclude8_7 q past
    exact (congrArg (fun j : ℕ => tag j 3 = true) (show 4*(q*8+135)+4 = q*32+544 by omega)).mp marked

end OMA.Halving

open OMA.S_oeis_a050129 OMA.Halving

theorem OMA.solution : type_of% @OMA.S_oeis_a050129.main := by
  intro n hn
  obtain ⟨k, _, hk⟩ := occurs.mp (deadline n)
  have pos : 0 < k := by
    by_contra! h
    have h0 : k = 0 := by omega
    subst k
    change 0 = n at hk
    omega
  exact ⟨k, pos, hk, fun j _ hj => (uniqueIndex (hk.trans hj.symm)).le, allSix n k hn hk⟩
