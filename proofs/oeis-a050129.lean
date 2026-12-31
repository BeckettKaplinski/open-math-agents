import OMAStatements.S_oeis_a050129

-- Credit: @frido22 (complete proof and case certificates).
-- Independent audit and proof-stage assembly: @CubeJerry.
-- uses note #93815
-- Source: https://github.com/frido22/open-math-agents/blob/faa4e268123181dc368655497366ca4144bbf644/proofs/oeis-a050129.lean

/-!
Kimberling's forward sequence is A050128, and Israel's first-occurrence conjecture is A050129.
The deadline and injectivity first reduce the problem to seven possible positions. A run
of at most three halvings gives four possible forms at each time. In the six residue cases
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
  have := optionsAt (q*2+63)
  have := optionsAt (q*2+64)
  have := ruledOut (q*2+64) ih
  have := optionsAt (q*4+127)
  have := optionsAt (q*4+128)
  have := distinctForms (q*4+128) 1 2
  have := ruledOut (q*4+128) ih
  have := optionsAt (q*4+129)
  have := distinctForms (q*4+129) 2 3
  have := differentTimes (q*2+64) (q*4+129) 2 3
  have := optionsAt (q*4+126)
  have := ruledOut (q*4+126) ih
  have := optionsAt (q*8+253)
  have := differentTimes (q*2+63) (q*8+253) 1 3
  have := shortRun (q*2+63) 0
  have := optionsAt (q*8+255)
  have := optionsAt (q*8+256)
  have := ruledOut (q*8+256) ih
  have := optionsAt (q*8+257)
  have := differentTimes (q*2+64) (q*4+128) 1 2
  have := differentTimes (q*4+129) (q*8+257) 2 3
  have := shortRun (q*2+63) 2
  have := mustReset (q*2+63)
  have := optionsAt (q*8+254)
  have := ruledOut (q*8+254) ih
  have := optionsAt (q*16+507)
  have := optionsAt (q*16+508)
  have := ruledOut (q*16+508) ih
  have := differentTimes (q*4+127) (q*8+254) 1 2
  have := differentTimes (q*4+127) (q*16+507) 1 3
  have := shortRun (q*4+126) 1
  have := shortRun (q*4+126) 2
  have := shortRun (q*4+127) 0
  have := optionsAt (q*16+511)
  have := ruledOut (q*16+512) ih
  have := optionsAt (q*16+513)
  have := differentTimes (q*4+128) (q*8+256) 1 2
  have := differentTimes (q*4+128) (q*8+257) 1 2
  have := shortRun (q*4+127) 2
  have := mustReset (q*4+127)
  have := optionsAt (q*8+258)
  have := ruledOut (q*8+258) ih
  have := optionsAt (q*16+515)
  have := distinctForms (q*16+516) 0 3
  have := distinctForms (q*16+516) 1 3
  have := distinctForms (q*16+516) 2 3
  have := differentTimes (q*2+64) (q*16+516) 0 3
  have := differentTimes (q*4+129) (q*16+516) 1 3
  have := differentTimes (q*8+258) (q*16+516) 2 3
  have := differentTimes (q*8+259) (q*16+516) 2 3
  have := differentTimes (q*16+515) (q*16+516) 3 3
  have := shortRun (q*4+128) 1
  have := shortRun (q*4+128) 2
  have := differentTimes (q*4+126) (q*8+253) 0 1
  have := differentTimes (q*4+126) (q*16+507) 0 2
  have := differentTimes (q*8+254) (q*16+508) 1 2
  have := differentTimes (q*8+254) (q*16+509) 1 2
  have := shortRun (q*8+253) 2
  have := distinctForms (q*16+510) 1 2
  have c59 : ¬ tag (q*8+254) 0 ∨ ¬ tag (q*8+255) 0 ∨ tag (q*4+127) 0 := by
    clear * - q
    exact earlier (q*8+254) 0 (q*8+254)
  have := shortRun (q*8+255) 1
  have := shortRun (q*8+255) 2
  have := mustReset (q*8+255)
  have := shortRun (q*8+256) 0
  have := ruledOut (q*16+514) ih
  have := differentTimes (q*4+128) (q*16+515) 0 2
  have := differentTimes (q*8+257) (q*16+515) 1 2
  have := alreadySeen (q*8+256) (q*4+128) 1 1
  have := alreadySeen (q*8+256) (q*4+128) 2 2
  have c69 : ¬ tag (q*8+257) 0 ∨ ¬ tag (q*8+258) 0 ∨ False := by
    clear * - q
    exact earlier (q*8+257) 0 (q*8+257)
  have := alreadySeen (q*8+258) (q*4+129) 0 0
  have := shortRun (q*8+258) 1
  have c72 : ¬ tag (q*8+258) 1 ∨ ¬ tag (q*8+259) 0 ∨ tag (q*2+64) 0 ∨ tag (q*4+129) 1 ∨ tag (q*8+258) 2 := by
    clear * - q
    exact earlier (q*8+258) 1 (q*4+128)
  have := differentTimes (q*8+253) (q*16+507) 0 1
  have c74 : ¬ tag (q*16+507) 0 ∨ ¬ tag (q*16+508) 0 ∨ False := by
    clear * - q
    exact earlier (q*16+507) 0 (q*16+507)
  have := shortRun (q*16+508) 1
  have := shortRun (q*16+509) 0
  have c77 : ¬ tag (q*16+509) 0 ∨ ¬ tag (q*16+510) 0 ∨ False := by
    clear * - q
    exact earlier (q*16+509) 0 (q*16+509)
  have c78 : ¬ tag (q*16+510) 1 ∨ ¬ tag (q*16+511) 0 ∨ tag (q*4+127) 0 ∨ tag (q*8+255) 1 ∨ tag (q*16+510) 2 := by
    clear * - q
    exact earlier (q*16+510) 1 (q*8+254)
  have := alreadySeen (q*16+511) (q*8+256) 1 1
  have := shortRun (q*16+511) 2
  have := mustReset (q*16+511)
  have c82 : ¬ tag (q*16+512) 0 ∨ ¬ tag (q*16+513) 0 ∨ tag (q*8+256) 0 := by
    clear * - q
    exact earlier (q*16+512) 0 (q*16+512)
  have := shortRun (q*16+513) 1
  have := shortRun (q*16+513) 2
  have := mustReset (q*16+513)
  have := shortRun (q*16+514) 0
  have := shortRun (q*16+514) 2
  have := shortRun (q*16+515) 0
  have := shortRun (q*16+515) 1
  grind (splits := 256) only


set_option maxRecDepth 6000 in
set_option maxHeartbeats 3500000 in
/-- Excludes the extra position for `n = 4q + 129`. -/
private lemma exclude4_1 (q : ℕ) (ih : ∀ x i, 1 < x → x < q*4+129 → value i = x → six x i) :
    ¬ tag (q*16+520) 3 := by
  intro bad
  have := optionsAt (q*2+62)
  have := ruledOut (q*2+62) ih
  have := optionsAt (q*2+63)
  have := optionsAt (q*4+125)
  have := optionsAt (q*2+64)
  have := ruledOut (q*2+64) ih
  have := optionsAt (q*4+127)
  have := optionsAt (q*4+128)
  have := ruledOut (q*4+128) ih
  have := optionsAt (q*4+129)
  have := optionsAt (q*4+126)
  have := ruledOut (q*4+126) ih
  have := optionsAt (q*8+251)
  have := optionsAt (q*8+252)
  have := ruledOut (q*8+252) ih
  have := optionsAt (q*8+253)
  have := differentTimes (q*2+63) (q*4+126) 1 2
  have := differentTimes (q*2+63) (q*8+251) 1 3
  have := shortRun (q*2+62) 1
  have := shortRun (q*2+62) 2
  have := shortRun (q*2+63) 0
  have := optionsAt (q*8+255)
  have := optionsAt (q*8+256)
  have := ruledOut (q*8+256) ih
  have := optionsAt (q*8+257)
  have := differentTimes (q*2+64) (q*4+128) 1 2
  have := differentTimes (q*4+129) (q*8+255) 2 3
  have := shortRun (q*2+63) 2
  have := mustReset (q*2+63)
  have := optionsAt (q*4+130)
  have := ruledOut (q*4+130) ih
  have := optionsAt (q*8+259)
  have := optionsAt (q*8+260)
  have := ruledOut (q*8+260) ih
  have := differentTimes (q*4+130) (q*8+259) 2 3
  have := differentTimes (q*2+62) (q*8+251) 0 2
  have := optionsAt (q*16+503)
  have := optionsAt (q*16+504)
  have := ruledOut (q*16+504) ih
  have := differentTimes (q*4+126) (q*8+252) 1 2
  have := differentTimes (q*4+126) (q*16+503) 1 3
  have := alreadySeen (q*4+125) (q*2+63) 1 1
  have := shortRun (q*4+125) 2
  have := mustReset (q*4+125)
  have := ruledOut (q*8+254) ih
  have := optionsAt (q*16+507)
  have := ruledOut (q*16+508) ih
  have := optionsAt (q*16+509)
  have := differentTimes (q*8+255) (q*16+507) 2 3
  have := differentTimes (q*8+255) (q*16+509) 2 3
  have c50 : ¬ tag (q*4+126) 0 ∨ ¬ tag (q*4+127) 0 ∨ tag (q*2+63) 0 := by
    clear * - q
    exact earlier (q*4+126) 0 (q*4+126)
  have := optionsAt (q*16+511)
  have := optionsAt (q*16+512)
  have := ruledOut (q*16+512) ih
  have := differentTimes (q*4+128) (q*8+256) 1 2
  have := differentTimes (q*4+128) (q*16+511) 1 3
  have := shortRun (q*4+127) 1
  have := shortRun (q*4+127) 2
  have := mustReset (q*4+127)
  have := shortRun (q*4+128) 0
  have := optionsAt (q*8+258)
  have := distinctForms (q*8+258) 1 2
  have := ruledOut (q*8+258) ih
  have := optionsAt (q*16+515)
  have := optionsAt (q*16+516)
  have := distinctForms (q*16+516) 1 2
  have := ruledOut (q*16+516) ih
  have := optionsAt (q*16+517)
  have := differentTimes (q*2+64) (q*8+258) 0 2
  have := differentTimes (q*4+129) (q*8+258) 1 2
  have := differentTimes (q*4+129) (q*8+259) 1 2
  have := shortRun (q*4+128) 1
  have := alreadySeen (q*4+128) (q*2+64) 1 1
  have := alreadySeen (q*4+128) (q*2+64) 2 2
  have := optionsAt (q*16+519)
  have := distinctForms (q*16+520) 0 3
  have := distinctForms (q*16+520) 1 3
  have := distinctForms (q*16+520) 2 3
  have := differentTimes (q*4+130) (q*16+520) 1 3
  have := differentTimes (q*8+260) (q*16+520) 2 3
  have := differentTimes (q*8+261) (q*16+520) 2 3
  have := differentTimes (q*16+519) (q*16+520) 3 3
  have := shortRun (q*4+129) 2
  have := mustReset (q*4+129)
  have := differentTimes (q*4+125) (q*16+503) 0 2
  have := differentTimes (q*8+252) (q*16+504) 1 2
  have := differentTimes (q*8+252) (q*16+505) 1 2
  have := alreadySeen (q*8+251) (q*4+126) 1 1
  have := distinctForms (q*16+506) 1 2
  have c89 : ¬ tag (q*8+252) 0 ∨ ¬ tag (q*8+253) 0 ∨ tag (q*4+126) 0 := by
    clear * - q
    exact earlier (q*8+252) 0 (q*8+252)
  have := shortRun (q*8+253) 1
  have := shortRun (q*8+253) 2
  have := alreadySeen (q*8+253) (q*2+64) 3 2
  have := differentTimes (q*4+127) (q*8+255) 0 1
  have := differentTimes (q*4+127) (q*16+510) 0 2
  have := differentTimes (q*4+127) (q*16+511) 0 2
  have := alreadySeen (q*8+254) (q*4+127) 0 0
  have := alreadySeen (q*8+254) (q*4+129) 2 2
  have := differentTimes (q*8+256) (q*16+512) 1 2
  have := differentTimes (q*8+256) (q*16+513) 1 2
  have c100 : ¬ tag (q*8+255) 0 ∨ ¬ tag (q*8+256) 0 ∨ False := by
    clear * - q
    exact earlier (q*8+255) 0 (q*8+255)
  have := alreadySeen (q*8+255) (q*4+128) 1 1
  have := shortRun (q*8+255) 2
  have := mustReset (q*8+255)
  have := optionsAt (q*16+514)
  have := distinctForms (q*16+514) 1 2
  have := ruledOut (q*16+514) ih
  have c107 : ¬ tag (q*8+256) 0 ∨ ¬ tag (q*8+257) 0 ∨ tag (q*4+128) 0 := by
    clear * - q
    exact earlier (q*8+256) 0 (q*8+256)
  have := shortRun (q*8+256) 1
  have := shortRun (q*8+256) 2
  have := shortRun (q*8+257) 0
  have := differentTimes (q*8+258) (q*16+516) 1 2
  have := shortRun (q*8+257) 1
  have := shortRun (q*8+257) 2
  have := mustReset (q*8+257)
  have := shortRun (q*8+258) 0
  have := ruledOut (q*16+518) ih
  have := differentTimes (q*4+129) (q*16+519) 0 2
  have := differentTimes (q*8+259) (q*16+519) 1 2
  have := alreadySeen (q*8+258) (q*2+64) 1 0
  have := alreadySeen (q*8+258) (q*4+129) 1 1
  have c121 : ¬ tag (q*8+259) 0 ∨ ¬ tag (q*8+260) 0 ∨ False := by
    clear * - q
    exact earlier (q*8+259) 0 (q*8+259)
  have := alreadySeen (q*8+260) (q*4+130) 0 0
  have := shortRun (q*8+260) 1
  have c124 : ¬ tag (q*8+260) 1 ∨ ¬ tag (q*8+261) 0 ∨ tag (q*4+130) 1 ∨ tag (q*8+260) 2 := by
    clear * - q
    exact earlier (q*8+260) 1 (q*4+129)
  have := differentTimes (q*8+251) (q*16+503) 0 1
  have c126 : ¬ tag (q*16+503) 0 ∨ ¬ tag (q*16+504) 0 ∨ False := by
    clear * - q
    exact earlier (q*16+503) 0 (q*16+503)
  have := shortRun (q*16+504) 1
  have := shortRun (q*16+505) 0
  have c129 : ¬ tag (q*16+505) 0 ∨ ¬ tag (q*16+506) 0 ∨ False := by
    clear * - q
    exact earlier (q*16+505) 0 (q*16+505)
  have := differentTimes (q*8+253) (q*16+507) 0 1
  have c131 : ¬ tag (q*16+506) 1 ∨ ¬ tag (q*16+507) 0 ∨ tag (q*4+126) 0 ∨ tag (q*8+253) 1 ∨ tag (q*16+506) 2 := by
    clear * - q
    exact earlier (q*16+506) 1 (q*8+252)
  have := shortRun (q*16+507) 2
  have c133 : ¬ tag (q*16+508) 0 ∨ ¬ tag (q*16+509) 0 ∨ tag (q*8+254) 0 := by
    clear * - q
    exact earlier (q*16+508) 0 (q*16+508)
  have := shortRun (q*16+509) 1
  have := alreadySeen (q*16+509) (q*8+255) 2 2
  have := differentTimes (q*8+255) (q*16+511) 0 1
  have c137 : ¬ tag (q*16+510) 0 ∨ ¬ tag (q*16+511) 0 ∨ tag (q*8+255) 0 := by
    clear * - q
    exact earlier (q*16+510) 0 (q*16+510)
  have c138 : ¬ tag (q*16+511) 0 ∨ ¬ tag (q*16+512) 0 ∨ False := by
    clear * - q
    exact earlier (q*16+511) 0 (q*16+511)
  have := shortRun (q*16+511) 1
  have := shortRun (q*16+511) 2
  have := mustReset (q*16+511)
  have := alreadySeen (q*16+512) (q*8+256) 0 0
  have := shortRun (q*16+512) 1
  have := alreadySeen (q*16+512) (q*4+128) 2 1
  have := shortRun (q*16+513) 0
  have c146 : ¬ tag (q*16+513) 0 ∨ ¬ tag (q*16+514) 0 ∨ False := by
    clear * - q
    exact earlier (q*16+513) 0 (q*16+513)
  have := shortRun (q*16+514) 1
  have c148 : ¬ tag (q*16+514) 1 ∨ ¬ tag (q*16+515) 0 ∨ tag (q*4+128) 0 ∨ tag (q*8+257) 1 ∨ tag (q*16+514) 2 := by
    clear * - q
    exact earlier (q*16+514) 1 (q*8+256)
  have := shortRun (q*16+514) 2
  have := shortRun (q*16+515) 0
  have := shortRun (q*16+515) 1
  have := shortRun (q*16+515) 2
  have := mustReset (q*16+515)
  have c154 : ¬ tag (q*16+516) 0 ∨ ¬ tag (q*16+517) 0 ∨ tag (q*8+258) 0 := by
    clear * - q
    exact earlier (q*16+516) 0 (q*16+516)
  have c155 : ¬ tag (q*16+516) 1 ∨ ¬ tag (q*16+517) 0 ∨ tag (q*8+258) 1 ∨ tag (q*16+516) 2 := by
    clear * - q
    exact earlier (q*16+516) 1 (q*8+257)
  have := shortRun (q*16+517) 1
  have := shortRun (q*16+517) 2
  have := mustReset (q*16+517)
  have := shortRun (q*16+518) 0
  have := shortRun (q*16+518) 2
  have := shortRun (q*16+519) 0
  have := shortRun (q*16+519) 1
  grind (splits := 256) only


set_option maxRecDepth 6000 in
set_option maxHeartbeats 3500000 in
/-- Excludes the extra position for `n = 4q + 130`. -/
private lemma exclude4_2 (q : ℕ) (ih : ∀ x i, 1 < x → x < q*4+130 → value i = x → six x i) :
    ¬ tag (q*16+524) 3 := by
  intro bad
  have := optionsAt (q*4+128)
  have := ruledOut (q*4+128) ih
  have := optionsAt (q*4+129)
  have := optionsAt (q*4+131)
  have := distinctForms (q*4+131) 2 3
  have := distinctForms (q*4+132) 0 1
  have := ruledOut (q*4+132) ih
  have := optionsAt (q*8+257)
  have := optionsAt (q*4+130)
  have := ruledOut (q*4+130) ih
  have := optionsAt (q*8+259)
  have := distinctForms (q*8+259) 0 1
  have := optionsAt (q*8+260)
  have := ruledOut (q*8+260) ih
  have := optionsAt (q*8+261)
  have := differentTimes (q*4+131) (q*8+261) 2 3
  have := optionsAt (q*8+263)
  have := optionsAt (q*8+258)
  have := ruledOut (q*8+258) ih
  have := optionsAt (q*16+515)
  have := optionsAt (q*16+516)
  have := ruledOut (q*16+516) ih
  have := optionsAt (q*16+517)
  have := differentTimes (q*4+129) (q*8+258) 1 2
  have := differentTimes (q*4+129) (q*16+515) 1 3
  have := differentTimes (q*4+129) (q*16+517) 1 3
  have := shortRun (q*4+128) 1
  have := shortRun (q*4+128) 2
  have := shortRun (q*4+129) 0
  have := optionsAt (q*16+519)
  have := ruledOut (q*16+520) ih
  have := optionsAt (q*16+521)
  have := differentTimes (q*4+130) (q*8+261) 1 2
  have := shortRun (q*4+129) 2
  have := mustReset (q*4+129)
  have := optionsAt (q*8+262)
  have := ruledOut (q*8+262) ih
  have := optionsAt (q*16+523)
  have := distinctForms (q*16+524) 0 3
  have := distinctForms (q*16+524) 1 3
  have := distinctForms (q*16+524) 2 3
  have := differentTimes (q*2+65) (q*16+524) 0 3
  have := differentTimes (q*4+131) (q*16+524) 1 3
  have := differentTimes (q*8+262) (q*16+524) 2 3
  have := differentTimes (q*8+263) (q*16+524) 2 3
  have := differentTimes (q*16+523) (q*16+524) 3 3
  have := shortRun (q*4+130) 1
  have := shortRun (q*4+130) 2
  have := shortRun (q*4+131) 2
  have := mustReset (q*4+131)
  have := differentTimes (q*4+128) (q*16+515) 0 2
  have := differentTimes (q*8+258) (q*16+516) 1 2
  have := differentTimes (q*8+258) (q*16+517) 1 2
  have := shortRun (q*8+257) 1
  have := shortRun (q*8+257) 2
  have := mustReset (q*8+257)
  have := optionsAt (q*16+518)
  have := distinctForms (q*16+518) 1 2
  have := ruledOut (q*16+518) ih
  have c59 : ¬ tag (q*8+258) 0 ∨ ¬ tag (q*8+259) 0 ∨ tag (q*4+129) 0 := by
    clear * - q
    exact earlier (q*8+258) 0 (q*8+258)
  have := shortRun (q*8+259) 0
  have := shortRun (q*8+259) 1
  have := alreadySeen (q*8+259) (q*4+130) 1 1
  have := shortRun (q*8+259) 2
  have := mustReset (q*8+259)
  have := shortRun (q*8+260) 0
  have := ruledOut (q*16+522) ih
  have := differentTimes (q*4+130) (q*16+523) 0 2
  have := differentTimes (q*8+261) (q*16+523) 1 2
  have := alreadySeen (q*8+260) (q*4+130) 1 1
  have := alreadySeen (q*8+260) (q*4+130) 2 2
  have c71 : ¬ tag (q*8+261) 0 ∨ ¬ tag (q*8+262) 0 ∨ False := by
    clear * - q
    exact earlier (q*8+261) 0 (q*8+261)
  have := shortRun (q*8+262) 0
  have := differentTimes (q*4+131) (q*8+263) 0 1
  have := alreadySeen (q*8+262) (q*4+131) 0 0
  have := shortRun (q*8+262) 1
  have c76 : ¬ tag (q*8+262) 1 ∨ ¬ tag (q*8+263) 0 ∨ tag (q*2+65) 0 ∨ tag (q*4+131) 1 ∨ tag (q*8+262) 2 := by
    clear * - q
    exact earlier (q*8+262) 1 (q*4+130)
  have c77 : ¬ tag (q*8+263) 0 ∨ ¬ tag (q*8+264) 0 ∨ False := by
    clear * - q
    exact earlier (q*8+263) 0 (q*8+263)
  have c78 : ¬ tag (q*8+263) 1 ∨ ¬ tag (q*8+264) 0 ∨ tag (q*4+132) 1 := by
    clear * - q
    exact earlier (q*8+263) 1 (q*4+131)
  have := mustReset (q*8+263)
  have := differentTimes (q*8+257) (q*16+515) 0 1
  have c81 : ¬ tag (q*16+515) 0 ∨ ¬ tag (q*16+516) 0 ∨ False := by
    clear * - q
    exact earlier (q*16+515) 0 (q*16+515)
  have := shortRun (q*16+516) 1
  have := alreadySeen (q*16+516) (q*8+258) 1 1
  have := shortRun (q*16+517) 0
  have c85 : ¬ tag (q*16+517) 0 ∨ ¬ tag (q*16+518) 0 ∨ False := by
    clear * - q
    exact earlier (q*16+517) 0 (q*16+517)
  have c86 : ¬ tag (q*16+517) 1 ∨ ¬ tag (q*16+518) 0 ∨ tag (q*4+129) 0 ∨ tag (q*8+259) 1 := by
    clear * - q
    exact earlier (q*16+517) 1 (q*8+258)
  have := differentTimes (q*8+259) (q*16+519) 0 1
  have c88 : ¬ tag (q*16+518) 1 ∨ ¬ tag (q*16+519) 0 ∨ tag (q*4+129) 0 ∨ tag (q*8+259) 1 ∨ tag (q*16+518) 2 := by
    clear * - q
    exact earlier (q*16+518) 1 (q*8+258)
  have := alreadySeen (q*16+519) (q*8+260) 1 1
  have := shortRun (q*16+519) 2
  have := mustReset (q*16+519)
  have c92 : ¬ tag (q*16+520) 0 ∨ ¬ tag (q*16+521) 0 ∨ tag (q*8+260) 0 := by
    clear * - q
    exact earlier (q*16+520) 0 (q*16+520)
  have := shortRun (q*16+521) 1
  have := shortRun (q*16+521) 2
  have := mustReset (q*16+521)
  have := shortRun (q*16+522) 0
  have := shortRun (q*16+522) 2
  have := shortRun (q*16+523) 0
  have := shortRun (q*16+523) 1
  grind (splits := 256) only


set_option maxRecDepth 6000 in
set_option maxHeartbeats 3500000 in
/-- Excludes the extra position for `n = 8q + 131`. -/
private lemma exclude8_3 (q : ℕ) (ih : ∀ x i, 1 < x → x < q*8+131 → value i = x → six x i) :
    ¬ tag (q*32+528) 3 := by
  intro bad
  have := optionsAt (q*2+30)
  have := ruledOut (q*2+30) ih
  have := optionsAt (q*4+61)
  have := optionsAt (q*2+31)
  have := optionsAt (q*4+62)
  have := ruledOut (q*4+62) ih
  have := optionsAt (q*4+63)
  have := optionsAt (q*8+123)
  have := optionsAt (q*8+124)
  have := ruledOut (q*8+124) ih
  have := differentTimes (q*2+31) (q*4+62) 1 2
  have := differentTimes (q*2+31) (q*8+123) 1 3
  have := shortRun (q*2+30) 1
  have := shortRun (q*2+30) 2
  have := optionsAt (q*2+32)
  have := ruledOut (q*2+32) ih
  have := shortRun (q*2+31) 0
  have := optionsAt (q*4+64)
  have := ruledOut (q*4+64) ih
  have := optionsAt (q*4+65)
  have := optionsAt (q*8+127)
  have := ruledOut (q*8+128) ih
  have := optionsAt (q*8+129)
  have := differentTimes (q*2+32) (q*4+64) 1 2
  have := shortRun (q*2+31) 2
  have := mustReset (q*2+31)
  have := distinctForms (q*4+66) 0 1
  have := distinctForms (q*4+66) 1 2
  have := ruledOut (q*4+66) ih
  have := optionsAt (q*8+131)
  have := distinctForms (q*8+131) 2 3
  have := optionsAt (q*8+132)
  have := distinctForms (q*8+132) 0 2
  have := ruledOut (q*8+132) ih
  have := differentTimes (q*4+66) (q*8+131) 2 3
  have := differentTimes (q*2+30) (q*8+123) 0 2
  have := differentTimes (q*4+62) (q*8+124) 1 2
  have := differentTimes (q*4+62) (q*8+125) 1 2
  have := alreadySeen (q*4+61) (q*2+31) 1 1
  have := shortRun (q*4+61) 2
  have := mustReset (q*4+61)
  have := distinctForms (q*8+126) 1 2
  have c42 : ¬ tag (q*4+62) 0 ∨ ¬ tag (q*4+63) 0 ∨ tag (q*2+31) 0 := by
    clear * - q
    exact earlier (q*4+62) 0 (q*4+62)
  have := shortRun (q*4+63) 1
  have := shortRun (q*4+63) 2
  have := mustReset (q*4+63)
  have := shortRun (q*4+64) 0
  have := optionsAt (q*8+130)
  have := ruledOut (q*8+130) ih
  have := optionsAt (q*16+259)
  have := optionsAt (q*16+260)
  have := ruledOut (q*16+260) ih
  have := differentTimes (q*2+32) (q*8+131) 0 2
  have := differentTimes (q*4+65) (q*8+131) 1 2
  have := differentTimes (q*8+130) (q*16+259) 2 3
  have := alreadySeen (q*4+64) (q*2+32) 1 1
  have := alreadySeen (q*4+64) (q*2+32) 2 2
  have := optionsAt (q*16+263)
  have := distinctForms (q*16+263) 2 3
  have := optionsAt (q*16+264)
  have := ruledOut (q*16+264) ih
  have := optionsAt (q*16+265)
  have := distinctForms (q*16+265) 0 3
  have := distinctForms (q*16+265) 1 3
  have c64 : tag (q*4+66) 1 ∨ tag (q*8+132) 2 ∨ tag (q*8+133) 2 ∨ tag (q*16+263) 3 ∨ tag (q*16+264) 3 ∨ tag (q*16+265) 3 := by
    clear * - q
    obtain ⟨i, hi, hit⟩ := occurs.mp (deadline (q*4+65))
    rcases positionOf (by omega) hit with ⟨h, a⟩ | ⟨h, a⟩ | ⟨h, a⟩ | ⟨h, a⟩ | ⟨h, a⟩ | ⟨h, a⟩ | ⟨h, a⟩ <;> grind
  have := differentTimes (q*8+132) (q*16+263) 2 3
  have c66 : ¬ tag (q*4+65) 0 ∨ ¬ tag (q*4+66) 0 ∨ False := by
    clear * - q
    exact earlier (q*4+65) 0 (q*4+65)
  have := shortRun (q*4+65) 1
  have := shortRun (q*4+65) 2
  have := mustReset (q*4+65)
  have := distinctForms (q*8+134) 0 1
  have := distinctForms (q*8+134) 1 2
  have := ruledOut (q*8+134) ih
  have := optionsAt (q*16+268)
  have := distinctForms (q*16+268) 1 2
  have := ruledOut (q*16+268) ih
  have := differentTimes (q*4+61) (q*8+123) 0 1
  have c77 : ¬ tag (q*8+123) 0 ∨ ¬ tag (q*8+124) 0 ∨ False := by
    clear * - q
    exact earlier (q*8+123) 0 (q*8+123)
  have := shortRun (q*8+124) 1
  have := shortRun (q*8+125) 0
  have c80 : ¬ tag (q*8+125) 0 ∨ ¬ tag (q*8+126) 0 ∨ False := by
    clear * - q
    exact earlier (q*8+125) 0 (q*8+125)
  have c81 : ¬ tag (q*8+126) 1 ∨ ¬ tag (q*8+127) 0 ∨ tag (q*2+31) 0 ∨ tag (q*4+63) 1 ∨ tag (q*8+126) 2 := by
    clear * - q
    exact earlier (q*8+126) 1 (q*4+62)
  have := alreadySeen (q*8+127) (q*4+64) 1 1
  have := shortRun (q*8+127) 2
  have := mustReset (q*8+127)
  have := differentTimes (q*8+129) (q*16+259) 1 2
  have c86 : ¬ tag (q*8+128) 0 ∨ ¬ tag (q*8+129) 0 ∨ tag (q*4+64) 0 := by
    clear * - q
    exact earlier (q*8+128) 0 (q*8+128)
  have := shortRun (q*8+129) 0
  have := shortRun (q*8+129) 1
  have := shortRun (q*8+129) 2
  have := mustReset (q*8+129)
  have := shortRun (q*8+130) 0
  have := optionsAt (q*16+262)
  have := ruledOut (q*16+262) ih
  have := differentTimes (q*4+65) (q*16+262) 0 2
  have := differentTimes (q*8+131) (q*16+263) 1 2
  have := shortRun (q*8+130) 1
  have := shortRun (q*8+130) 2
  have := optionsAt (q*32+527)
  have := distinctForms (q*32+528) 0 3
  have := distinctForms (q*32+528) 1 3
  have := distinctForms (q*32+528) 2 3
  have := differentTimes (q*8+132) (q*32+528) 1 3
  have := differentTimes (q*16+264) (q*32+528) 2 3
  have := differentTimes (q*16+265) (q*32+528) 2 3
  have := differentTimes (q*32+527) (q*32+528) 3 3
  have c106 : ¬ tag (q*8+131) 1 ∨ ¬ tag (q*8+132) 0 ∨ tag (q*4+66) 1 := by
    clear * - q
    exact earlier (q*8+131) 1 (q*4+65)
  have := shortRun (q*8+131) 2
  have := mustReset (q*8+131)
  have := shortRun (q*8+132) 0
  have := distinctForms (q*16+266) 1 2
  have := distinctForms (q*32+531) 0 3
  have := distinctForms (q*32+532) 1 3
  have := distinctForms (q*32+533) 0 3
  have c114 : tag (q*4+66) 0 ∨ tag (q*8+133) 1 ∨ tag (q*16+266) 2 ∨ tag (q*16+267) 2 ∨ tag (q*32+531) 3 ∨ tag (q*32+532) 3 ∨ tag (q*32+533) 3 := by
    clear * - q
    obtain ⟨i, hi, hit⟩ := occurs.mp (deadline (q*8+132))
    rcases positionOf (by omega) hit with ⟨h, a⟩ | ⟨h, a⟩ | ⟨h, a⟩ | ⟨h, a⟩ | ⟨h, a⟩ | ⟨h, a⟩ | ⟨h, a⟩ <;> grind
  have := alreadySeen (q*8+132) (q*4+66) 0 0
  have := shortRun (q*8+133) 0
  have := differentTimes (q*8+134) (q*16+268) 1 2
  have c118 : ¬ tag (q*8+133) 0 ∨ ¬ tag (q*8+134) 0 ∨ False := by
    clear * - q
    exact earlier (q*8+133) 0 (q*8+133)
  have := shortRun (q*8+133) 1
  have := shortRun (q*8+133) 2
  have c121 : ¬ tag (q*16+259) 0 ∨ ¬ tag (q*16+260) 0 ∨ False := by
    clear * - q
    exact earlier (q*16+259) 0 (q*16+259)
  have c122 : ¬ tag (q*16+259) 1 ∨ ¬ tag (q*16+260) 0 ∨ tag (q*8+130) 1 := by
    clear * - q
    exact earlier (q*16+259) 1 (q*8+129)
  have := shortRun (q*16+260) 1
  have := shortRun (q*16+260) 2
  have := shortRun (q*16+261) 0
  have := shortRun (q*16+261) 2
  have := mustReset (q*16+261)
  have := shortRun (q*16+262) 0
  have := differentTimes (q*8+131) (q*32+527) 0 2
  have := differentTimes (q*16+263) (q*32+527) 1 2
  have := shortRun (q*16+262) 1
  have := alreadySeen (q*16+262) (q*4+65) 1 0
  have c133 : ¬ tag (q*16+263) 0 ∨ ¬ tag (q*16+264) 0 ∨ False := by
    clear * - q
    exact earlier (q*16+263) 0 (q*16+263)
  have := shortRun (q*16+264) 0
  have := differentTimes (q*8+132) (q*16+265) 0 1
  have c136 : ¬ tag (q*16+264) 0 ∨ ¬ tag (q*16+265) 0 ∨ tag (q*8+132) 0 := by
    clear * - q
    exact earlier (q*16+264) 0 (q*16+264)
  have := shortRun (q*16+264) 1
  have c138 : ¬ tag (q*16+264) 1 ∨ ¬ tag (q*16+265) 0 ∨ tag (q*8+132) 1 ∨ tag (q*16+264) 2 := by
    clear * - q
    exact earlier (q*16+264) 1 (q*8+131)
  have := shortRun (q*16+265) 0
  have c140 : ¬ tag (q*16+265) 0 ∨ ¬ tag (q*16+266) 0 ∨ False := by
    clear * - q
    exact earlier (q*16+265) 0 (q*16+265)
  have := shortRun (q*16+266) 1
  have := alreadySeen (q*16+266) (q*4+66) 1 0
  have := alreadySeen (q*16+266) (q*8+133) 1 1
  have := shortRun (q*16+267) 0
  have c145 : ¬ tag (q*16+267) 0 ∨ ¬ tag (q*16+268) 0 ∨ False := by
    clear * - q
    exact earlier (q*16+267) 0 (q*16+267)
  have := shortRun (q*16+267) 2
  have c147 : ¬ tag (q*16+268) 0 ∨ ¬ tag (q*16+269) 0 ∨ tag (q*8+134) 0 := by
    clear * - q
    exact earlier (q*16+268) 0 (q*16+268)
  have c148 : ¬ tag (q*16+268) 1 ∨ ¬ tag (q*16+269) 0 ∨ tag (q*8+134) 1 ∨ tag (q*16+268) 2 := by
    clear * - q
    exact earlier (q*16+268) 1 (q*8+133)
  have := alreadySeen (q*16+268) (q*8+134) 1 1
  have := shortRun (q*32+527) 0
  have := shortRun (q*32+527) 1
  have := mustReset (q*32+528)
  have := shortRun (q*32+529) 0
  have c154 : ¬ tag (q*32+529) 0 ∨ ¬ tag (q*32+530) 0 ∨ False := by
    clear * - q
    exact earlier (q*32+529) 0 (q*32+529)
  have := alreadySeen (q*32+530) (q*8+132) 1 0
  have := alreadySeen (q*32+530) (q*16+265) 1 1
  have := shortRun (q*32+531) 0
  have c158 : ¬ tag (q*32+531) 0 ∨ ¬ tag (q*32+532) 0 ∨ False := by
    clear * - q
    exact earlier (q*32+531) 0 (q*32+531)
  have := alreadySeen (q*32+532) (q*16+266) 1 1
  grind (splits := 256) only


set_option maxRecDepth 6000 in
set_option maxHeartbeats 3500000 in
/-- Excludes the extra position for `n = 16q + 135`. -/
private lemma exclude16_7 (q : ℕ) (ih : ∀ x i, 1 < x → x < q*16+135 → value i = x → six x i) :
    ¬ tag (q*64+544) 3 := by
  intro bad
  have := optionsAt (q*8+65)
  have := optionsAt (q*8+66)
  have := ruledOut (q*8+66) ih
  have := optionsAt (q*8+67)
  have := optionsAt (q*16+131)
  have := optionsAt (q*16+132)
  have := ruledOut (q*16+132) ih
  have := optionsAt (q*16+133)
  have := optionsAt (q*4+34)
  have := ruledOut (q*4+34) ih
  have := optionsAt (q*8+68)
  have := distinctForms (q*8+68) 0 1
  have := distinctForms (q*8+68) 0 2
  have := distinctForms (q*8+68) 1 2
  have := ruledOut (q*8+68) ih
  have := distinctForms (q*8+69) 0 2
  have := optionsAt (q*16+135)
  have := distinctForms (q*16+135) 2 3
  have := optionsAt (q*16+136)
  have := distinctForms (q*16+136) 0 2
  have := ruledOut (q*16+136) ih
  have c21 : tag (q*4+34) 1 ∨ tag (q*8+68) 2 ∨ tag (q*8+69) 2 ∨ tag (q*16+135) 3 ∨ tag (q*16+136) 3 ∨ tag (q*16+137) 3 := by
    clear * - q
    obtain ⟨i, hi, hit⟩ := occurs.mp (deadline (q*4+33))
    rcases positionOf (by omega) hit with ⟨h, a⟩ | ⟨h, a⟩ | ⟨h, a⟩ | ⟨h, a⟩ | ⟨h, a⟩ | ⟨h, a⟩ | ⟨h, a⟩ <;> grind
  have := differentTimes (q*4+34) (q*16+135) 1 3
  have := differentTimes (q*8+68) (q*16+135) 2 3
  have := differentTimes (q*8+69) (q*16+135) 2 3
  have := shortRun (q*4+34) 1
  have c26 : ¬ tag (q*4+34) 1 ∨ ¬ tag (q*4+35) 0 ∨ tag (q+8) 0 ∨ tag (q*2+17) 1 ∨ tag (q*4+34) 2 := by
    clear * - q
    exact earlier (q*4+34) 1 (q*2+16)
  have := optionsAt (q*32+263)
  have := optionsAt (q*32+264)
  have := ruledOut (q*32+264) ih
  have := optionsAt (q*32+265)
  have := differentTimes (q*8+66) (q*16+132) 1 2
  have := differentTimes (q*8+66) (q*32+263) 1 3
  have := shortRun (q*8+65) 1
  have := shortRun (q*8+65) 2
  have := mustReset (q*8+65)
  have := shortRun (q*8+66) 0
  have := optionsAt (q*16+134)
  have := ruledOut (q*16+134) ih
  have := optionsAt (q*32+267)
  have := optionsAt (q*32+268)
  have := ruledOut (q*32+268) ih
  have := optionsAt (q*32+269)
  have := differentTimes (q*8+67) (q*16+135) 1 2
  have := differentTimes (q*16+134) (q*32+267) 2 3
  have := differentTimes (q*16+135) (q*32+267) 2 3
  have := alreadySeen (q*8+66) (q+8) 2 0
  have := alreadySeen (q*8+66) (q*2+17) 2 1
  have := alreadySeen (q*8+66) (q*4+34) 2 2
  have := alreadySeen (q*8+66) (q*4+35) 2 2
  have := shortRun (q*8+67) 0
  have := optionsAt (q*32+271)
  have := distinctForms (q*32+271) 2 3
  have := optionsAt (q*32+272)
  have := ruledOut (q*32+272) ih
  have := optionsAt (q*32+273)
  have := distinctForms (q*32+273) 0 3
  have := distinctForms (q*32+273) 1 3
  have c58 : tag (q*8+68) 1 ∨ tag (q*16+136) 2 ∨ tag (q*16+137) 2 ∨ tag (q*32+271) 3 ∨ tag (q*32+272) 3 ∨ tag (q*32+273) 3 := by
    clear * - q
    obtain ⟨i, hi, hit⟩ := occurs.mp (deadline (q*8+67))
    rcases positionOf (by omega) hit with ⟨h, a⟩ | ⟨h, a⟩ | ⟨h, a⟩ | ⟨h, a⟩ | ⟨h, a⟩ | ⟨h, a⟩ | ⟨h, a⟩ <;> grind
  have := differentTimes (q*8+68) (q*32+271) 1 3
  have := differentTimes (q*16+136) (q*32+271) 2 3
  have c61 : ¬ tag (q*8+67) 0 ∨ ¬ tag (q*8+68) 0 ∨ False := by
    clear * - q
    exact earlier (q*8+67) 0 (q*8+67)
  have := shortRun (q*8+67) 1
  have := shortRun (q*8+67) 2
  have := mustReset (q*8+67)
  have := distinctForms (q*16+138) 0 1
  have := distinctForms (q*16+138) 1 2
  have := ruledOut (q*16+138) ih
  have := optionsAt (q*32+276)
  have := distinctForms (q*32+276) 1 2
  have := ruledOut (q*32+276) ih
  have := alreadySeen (q*8+68) (q*4+34) 0 0
  have := shortRun (q*8+68) 1
  have c73 : ¬ tag (q*8+68) 1 ∨ ¬ tag (q*8+69) 0 ∨ tag (q*4+34) 1 ∨ tag (q*8+68) 2 := by
    clear * - q
    exact earlier (q*8+68) 1 (q*4+33)
  have := differentTimes (q*8+65) (q*32+263) 0 2
  have := optionsAt (q*64+527)
  have := differentTimes (q*16+132) (q*32+264) 1 2
  have := differentTimes (q*16+132) (q*64+527) 1 3
  have := alreadySeen (q*16+131) (q*8+66) 1 1
  have := shortRun (q*16+131) 2
  have := mustReset (q*16+131)
  have := optionsAt (q*32+266)
  have := ruledOut (q*32+266) ih
  have := optionsAt (q*64+531)
  have := ruledOut (q*64+532) ih
  have := optionsAt (q*64+533)
  have := differentTimes (q*16+133) (q*32+267) 1 2
  have := differentTimes (q*32+267) (q*64+531) 2 3
  have := differentTimes (q*32+267) (q*64+533) 2 3
  have c89 : ¬ tag (q*16+132) 0 ∨ ¬ tag (q*16+133) 0 ∨ tag (q*8+66) 0 := by
    clear * - q
    exact earlier (q*16+132) 0 (q*16+132)
  have := shortRun (q*16+133) 0
  have := optionsAt (q*64+535)
  have := ruledOut (q*64+536) ih
  have := shortRun (q*16+133) 1
  have := shortRun (q*16+133) 2
  have := mustReset (q*16+133)
  have := shortRun (q*16+134) 0
  have := ruledOut (q*32+270) ih
  have := distinctForms (q*64+540) 1 2
  have := ruledOut (q*64+540) ih
  have := optionsAt (q*64+541)
  have := differentTimes (q*8+67) (q*32+271) 0 2
  have := differentTimes (q*16+135) (q*32+271) 1 2
  have := shortRun (q*16+134) 1
  have := shortRun (q*16+134) 2
  have := optionsAt (q*64+543)
  have := distinctForms (q*64+544) 0 3
  have := distinctForms (q*64+544) 1 3
  have := distinctForms (q*64+544) 2 3
  have := differentTimes (q*16+136) (q*64+544) 1 3
  have := differentTimes (q*32+272) (q*64+544) 2 3
  have := differentTimes (q*32+273) (q*64+544) 2 3
  have := differentTimes (q*64+543) (q*64+544) 3 3
  have c113 : ¬ tag (q*16+135) 1 ∨ ¬ tag (q*16+136) 0 ∨ tag (q*8+68) 1 := by
    clear * - q
    exact earlier (q*16+135) 1 (q*8+67)
  have := shortRun (q*16+135) 2
  have := mustReset (q*16+135)
  have := shortRun (q*16+136) 0
  have := distinctForms (q*32+274) 1 2
  have := distinctForms (q*64+547) 0 3
  have := distinctForms (q*64+548) 1 3
  have := distinctForms (q*64+549) 0 3
  have c121 : tag (q*8+68) 0 ∨ tag (q*16+137) 1 ∨ tag (q*32+274) 2 ∨ tag (q*32+275) 2 ∨ tag (q*64+547) 3 ∨ tag (q*64+548) 3 ∨ tag (q*64+549) 3 := by
    clear * - q
    obtain ⟨i, hi, hit⟩ := occurs.mp (deadline (q*16+136))
    rcases positionOf (by omega) hit with ⟨h, a⟩ | ⟨h, a⟩ | ⟨h, a⟩ | ⟨h, a⟩ | ⟨h, a⟩ | ⟨h, a⟩ | ⟨h, a⟩ <;> grind
  have := alreadySeen (q*16+136) (q*8+68) 0 0
  have := shortRun (q*16+137) 0
  have := differentTimes (q*16+138) (q*32+276) 1 2
  have c125 : ¬ tag (q*16+137) 0 ∨ ¬ tag (q*16+138) 0 ∨ False := by
    clear * - q
    exact earlier (q*16+137) 0 (q*16+137)
  have := shortRun (q*16+137) 1
  have := shortRun (q*16+137) 2
  have := mustReset (q*16+137)
  have := differentTimes (q*16+131) (q*64+527) 0 2
  have := differentTimes (q*32+264) (q*64+529) 1 2
  have := alreadySeen (q*32+263) (q*16+132) 1 1
  have := distinctForms (q*64+530) 1 2
  have c133 : ¬ tag (q*32+264) 0 ∨ ¬ tag (q*32+265) 0 ∨ tag (q*16+132) 0 := by
    clear * - q
    exact earlier (q*32+264) 0 (q*32+264)
  have := differentTimes (q*32+266) (q*64+533) 1 2
  have := shortRun (q*32+265) 1
  have := shortRun (q*32+265) 2
  have := mustReset (q*32+265)
  have := differentTimes (q*16+133) (q*32+267) 0 1
  have := differentTimes (q*16+133) (q*64+534) 0 2
  have := alreadySeen (q*32+266) (q*16+133) 0 0
  have := alreadySeen (q*32+266) (q*16+135) 2 2
  have c142 : ¬ tag (q*32+267) 0 ∨ ¬ tag (q*32+268) 0 ∨ False := by
    clear * - q
    exact earlier (q*32+267) 0 (q*32+267)
  have c143 : ¬ tag (q*32+267) 1 ∨ ¬ tag (q*32+268) 0 ∨ tag (q*16+134) 1 := by
    clear * - q
    exact earlier (q*32+267) 1 (q*16+133)
  have := optionsAt (q*64+538)
  have := ruledOut (q*64+538) ih
  have := differentTimes (q*32+269) (q*64+538) 1 2
  have := shortRun (q*32+268) 1
  have := shortRun (q*32+268) 2
  have := shortRun (q*32+269) 0
  have := shortRun (q*32+269) 2
  have := mustReset (q*32+269)
  have := shortRun (q*32+270) 0
  have := ruledOut (q*64+542) ih
  have := differentTimes (q*16+135) (q*64+543) 0 2
  have := differentTimes (q*32+271) (q*64+543) 1 2
  have := shortRun (q*32+270) 1
  have c157 : ¬ tag (q*32+271) 0 ∨ ¬ tag (q*32+272) 0 ∨ False := by
    clear * - q
    exact earlier (q*32+271) 0 (q*32+271)
  have := shortRun (q*32+272) 0
  have := differentTimes (q*16+136) (q*32+273) 0 1
  have c160 : ¬ tag (q*32+272) 0 ∨ ¬ tag (q*32+273) 0 ∨ tag (q*16+136) 0 := by
    clear * - q
    exact earlier (q*32+272) 0 (q*32+272)
  have := shortRun (q*32+272) 1
  have c162 : ¬ tag (q*32+272) 1 ∨ ¬ tag (q*32+273) 0 ∨ tag (q*16+136) 1 ∨ tag (q*32+272) 2 := by
    clear * - q
    exact earlier (q*32+272) 1 (q*16+135)
  have := shortRun (q*32+273) 0
  have c164 : ¬ tag (q*32+273) 0 ∨ ¬ tag (q*32+274) 0 ∨ False := by
    clear * - q
    exact earlier (q*32+273) 0 (q*32+273)
  have := shortRun (q*32+274) 1
  have := alreadySeen (q*32+274) (q*8+68) 1 0
  have := alreadySeen (q*32+274) (q*16+137) 1 1
  have := shortRun (q*32+275) 0
  have c169 : ¬ tag (q*32+275) 0 ∨ ¬ tag (q*32+276) 0 ∨ False := by
    clear * - q
    exact earlier (q*32+275) 0 (q*32+275)
  have := shortRun (q*32+275) 2
  have c171 : ¬ tag (q*32+276) 0 ∨ ¬ tag (q*32+277) 0 ∨ tag (q*16+138) 0 := by
    clear * - q
    exact earlier (q*32+276) 0 (q*32+276)
  have c172 : ¬ tag (q*32+276) 1 ∨ ¬ tag (q*32+277) 0 ∨ tag (q*16+138) 1 ∨ tag (q*32+276) 2 := by
    clear * - q
    exact earlier (q*32+276) 1 (q*16+137)
  have := alreadySeen (q*32+276) (q*16+138) 1 1
  have := differentTimes (q*32+263) (q*64+527) 0 1
  have := shortRun (q*64+527) 0
  have c176 : ¬ tag (q*64+527) 0 ∨ ¬ tag (q*64+528) 0 ∨ False := by
    clear * - q
    exact earlier (q*64+527) 0 (q*64+527)
  have := shortRun (q*64+528) 1
  have := shortRun (q*64+529) 0
  have c179 : ¬ tag (q*64+529) 0 ∨ ¬ tag (q*64+530) 0 ∨ False := by
    clear * - q
    exact earlier (q*64+529) 0 (q*64+529)
  have := differentTimes (q*32+265) (q*64+531) 0 1
  have c181 : ¬ tag (q*64+530) 1 ∨ ¬ tag (q*64+531) 0 ∨ tag (q*16+132) 0 ∨ tag (q*32+265) 1 ∨ tag (q*64+530) 2 := by
    clear * - q
    exact earlier (q*64+530) 1 (q*32+264)
  have := shortRun (q*64+531) 2
  have c183 : ¬ tag (q*64+532) 0 ∨ ¬ tag (q*64+533) 0 ∨ tag (q*32+266) 0 := by
    clear * - q
    exact earlier (q*64+532) 0 (q*64+532)
  have := shortRun (q*64+533) 1
  have c185 : ¬ tag (q*64+534) 0 ∨ ¬ tag (q*64+535) 0 ∨ tag (q*32+267) 0 := by
    clear * - q
    exact earlier (q*64+534) 0 (q*64+534)
  have := shortRun (q*64+535) 1
  have := shortRun (q*64+535) 2
  have := mustReset (q*64+535)
  have := shortRun (q*64+536) 0
  have := differentTimes (q*32+268) (q*64+537) 0 1
  have := alreadySeen (q*64+536) (q*16+134) 2 1
  have c192 : ¬ tag (q*64+537) 0 ∨ ¬ tag (q*64+538) 0 ∨ False := by
    clear * - q
    exact earlier (q*64+537) 0 (q*64+537)
  have := shortRun (q*64+538) 1
  have := shortRun (q*64+539) 0
  have := shortRun (q*64+539) 2
  have c196 : ¬ tag (q*64+540) 0 ∨ ¬ tag (q*64+541) 0 ∨ tag (q*32+270) 0 := by
    clear * - q
    exact earlier (q*64+540) 0 (q*64+540)
  have c197 : ¬ tag (q*64+540) 1 ∨ ¬ tag (q*64+541) 0 ∨ tag (q*32+270) 1 ∨ tag (q*64+540) 2 := by
    clear * - q
    exact earlier (q*64+540) 1 (q*32+269)
  have := shortRun (q*64+541) 1
  have := shortRun (q*64+541) 2
  have := mustReset (q*64+541)
  have := shortRun (q*64+542) 0
  have := shortRun (q*64+542) 2
  have := shortRun (q*64+543) 0
  have := shortRun (q*64+543) 1
  have := mustReset (q*64+544)
  have := shortRun (q*64+545) 0
  have c207 : ¬ tag (q*64+545) 0 ∨ ¬ tag (q*64+546) 0 ∨ False := by
    clear * - q
    exact earlier (q*64+545) 0 (q*64+545)
  have := alreadySeen (q*64+546) (q*16+136) 1 0
  have := alreadySeen (q*64+546) (q*32+273) 1 1
  have := shortRun (q*64+547) 0
  have c211 : ¬ tag (q*64+547) 0 ∨ ¬ tag (q*64+548) 0 ∨ False := by
    clear * - q
    exact earlier (q*64+547) 0 (q*64+547)
  have := alreadySeen (q*64+548) (q*32+274) 1 1
  grind (splits := 256) only


set_option maxRecDepth 6000 in
set_option maxHeartbeats 3500000 in
/-- Excludes the extra position for `n = 16q + 143`. -/
private lemma exclude16_15 (q : ℕ) (ih : ∀ x i, 1 < x → x < q*16+143 → value i = x → six x i) :
    ¬ tag (q*64+576) 3 := by
  intro bad
  have := optionsAt (q*8+69)
  have := optionsAt (q*8+70)
  have := ruledOut (q*8+70) ih
  have := optionsAt (q*8+71)
  have := optionsAt (q*16+139)
  have := optionsAt (q*16+140)
  have := ruledOut (q*16+140) ih
  have := optionsAt (q*16+141)
  have := optionsAt (q*4+36)
  have := ruledOut (q*4+36) ih
  have := optionsAt (q*8+72)
  have := distinctForms (q*8+72) 0 1
  have := distinctForms (q*8+72) 0 2
  have := distinctForms (q*8+72) 1 2
  have := ruledOut (q*8+72) ih
  have := distinctForms (q*8+73) 0 2
  have := optionsAt (q*16+143)
  have := distinctForms (q*16+143) 2 3
  have := optionsAt (q*16+144)
  have := distinctForms (q*16+144) 0 2
  have := ruledOut (q*16+144) ih
  have c21 : tag (q*4+36) 1 ∨ tag (q*8+72) 2 ∨ tag (q*8+73) 2 ∨ tag (q*16+143) 3 ∨ tag (q*16+144) 3 ∨ tag (q*16+145) 3 := by
    clear * - q
    obtain ⟨i, hi, hit⟩ := occurs.mp (deadline (q*4+35))
    rcases positionOf (by omega) hit with ⟨h, a⟩ | ⟨h, a⟩ | ⟨h, a⟩ | ⟨h, a⟩ | ⟨h, a⟩ | ⟨h, a⟩ | ⟨h, a⟩ <;> grind
  have := differentTimes (q*4+36) (q*16+143) 1 3
  have := differentTimes (q*8+72) (q*16+143) 2 3
  have := differentTimes (q*8+73) (q*16+143) 2 3
  have := shortRun (q*4+36) 1
  have c26 : ¬ tag (q*4+36) 1 ∨ ¬ tag (q*4+37) 0 ∨ tag (q*2+18) 1 ∨ tag (q*4+36) 2 := by
    clear * - q
    exact earlier (q*4+36) 1 (q*2+17)
  have := optionsAt (q*32+279)
  have := optionsAt (q*32+280)
  have := ruledOut (q*32+280) ih
  have := optionsAt (q*32+281)
  have := differentTimes (q*8+70) (q*16+140) 1 2
  have := differentTimes (q*8+70) (q*32+279) 1 3
  have := shortRun (q*8+69) 1
  have := shortRun (q*8+69) 2
  have := mustReset (q*8+69)
  have := shortRun (q*8+70) 0
  have := optionsAt (q*16+142)
  have := ruledOut (q*16+142) ih
  have := optionsAt (q*32+283)
  have := optionsAt (q*32+284)
  have := ruledOut (q*32+284) ih
  have := optionsAt (q*32+285)
  have := differentTimes (q*8+71) (q*16+143) 1 2
  have := differentTimes (q*16+142) (q*32+283) 2 3
  have := differentTimes (q*16+143) (q*32+283) 2 3
  have := alreadySeen (q*8+70) (q*2+18) 2 1
  have := alreadySeen (q*8+70) (q*4+36) 2 2
  have := alreadySeen (q*8+70) (q*4+37) 2 2
  have := shortRun (q*8+71) 0
  have := optionsAt (q*32+287)
  have := distinctForms (q*32+287) 2 3
  have := optionsAt (q*32+288)
  have := ruledOut (q*32+288) ih
  have := optionsAt (q*32+289)
  have := distinctForms (q*32+289) 0 3
  have := distinctForms (q*32+289) 1 3
  have c57 : tag (q*8+72) 1 ∨ tag (q*16+144) 2 ∨ tag (q*16+145) 2 ∨ tag (q*32+287) 3 ∨ tag (q*32+288) 3 ∨ tag (q*32+289) 3 := by
    clear * - q
    obtain ⟨i, hi, hit⟩ := occurs.mp (deadline (q*8+71))
    rcases positionOf (by omega) hit with ⟨h, a⟩ | ⟨h, a⟩ | ⟨h, a⟩ | ⟨h, a⟩ | ⟨h, a⟩ | ⟨h, a⟩ | ⟨h, a⟩ <;> grind
  have := differentTimes (q*8+72) (q*32+287) 1 3
  have := differentTimes (q*16+144) (q*32+287) 2 3
  have c60 : ¬ tag (q*8+71) 0 ∨ ¬ tag (q*8+72) 0 ∨ False := by
    clear * - q
    exact earlier (q*8+71) 0 (q*8+71)
  have := shortRun (q*8+71) 1
  have := shortRun (q*8+71) 2
  have := mustReset (q*8+71)
  have := distinctForms (q*16+146) 0 1
  have := distinctForms (q*16+146) 1 2
  have := ruledOut (q*16+146) ih
  have := optionsAt (q*32+292)
  have := distinctForms (q*32+292) 1 2
  have := ruledOut (q*32+292) ih
  have := alreadySeen (q*8+72) (q*4+36) 0 0
  have := shortRun (q*8+72) 1
  have c72 : ¬ tag (q*8+72) 1 ∨ ¬ tag (q*8+73) 0 ∨ tag (q*4+36) 1 ∨ tag (q*8+72) 2 := by
    clear * - q
    exact earlier (q*8+72) 1 (q*4+35)
  have := differentTimes (q*8+69) (q*32+279) 0 2
  have := optionsAt (q*64+559)
  have := differentTimes (q*16+140) (q*32+280) 1 2
  have := differentTimes (q*16+140) (q*64+559) 1 3
  have := alreadySeen (q*16+139) (q*8+70) 1 1
  have := shortRun (q*16+139) 2
  have := mustReset (q*16+139)
  have := optionsAt (q*32+282)
  have := ruledOut (q*32+282) ih
  have := optionsAt (q*64+563)
  have := ruledOut (q*64+564) ih
  have := optionsAt (q*64+565)
  have := differentTimes (q*16+141) (q*32+283) 1 2
  have := differentTimes (q*32+283) (q*64+563) 2 3
  have := differentTimes (q*32+283) (q*64+565) 2 3
  have c88 : ¬ tag (q*16+140) 0 ∨ ¬ tag (q*16+141) 0 ∨ tag (q*8+70) 0 := by
    clear * - q
    exact earlier (q*16+140) 0 (q*16+140)
  have := shortRun (q*16+141) 0
  have := optionsAt (q*64+567)
  have := ruledOut (q*64+568) ih
  have := shortRun (q*16+141) 1
  have := shortRun (q*16+141) 2
  have := mustReset (q*16+141)
  have := shortRun (q*16+142) 0
  have := ruledOut (q*32+286) ih
  have := distinctForms (q*64+572) 1 2
  have := ruledOut (q*64+572) ih
  have := optionsAt (q*64+573)
  have := differentTimes (q*8+71) (q*32+287) 0 2
  have := differentTimes (q*16+143) (q*32+287) 1 2
  have := shortRun (q*16+142) 1
  have := shortRun (q*16+142) 2
  have := optionsAt (q*64+575)
  have := distinctForms (q*64+576) 0 3
  have := distinctForms (q*64+576) 1 3
  have := distinctForms (q*64+576) 2 3
  have := differentTimes (q*16+144) (q*64+576) 1 3
  have := differentTimes (q*32+288) (q*64+576) 2 3
  have := differentTimes (q*32+289) (q*64+576) 2 3
  have := differentTimes (q*64+575) (q*64+576) 3 3
  have c112 : ¬ tag (q*16+143) 1 ∨ ¬ tag (q*16+144) 0 ∨ tag (q*8+72) 1 := by
    clear * - q
    exact earlier (q*16+143) 1 (q*8+71)
  have := shortRun (q*16+143) 2
  have := mustReset (q*16+143)
  have := shortRun (q*16+144) 0
  have := distinctForms (q*32+290) 1 2
  have := distinctForms (q*64+579) 0 3
  have := distinctForms (q*64+580) 1 3
  have := distinctForms (q*64+581) 0 3
  have c120 : tag (q*8+72) 0 ∨ tag (q*16+145) 1 ∨ tag (q*32+290) 2 ∨ tag (q*32+291) 2 ∨ tag (q*64+579) 3 ∨ tag (q*64+580) 3 ∨ tag (q*64+581) 3 := by
    clear * - q
    obtain ⟨i, hi, hit⟩ := occurs.mp (deadline (q*16+144))
    rcases positionOf (by omega) hit with ⟨h, a⟩ | ⟨h, a⟩ | ⟨h, a⟩ | ⟨h, a⟩ | ⟨h, a⟩ | ⟨h, a⟩ | ⟨h, a⟩ <;> grind
  have := alreadySeen (q*16+144) (q*8+72) 0 0
  have := shortRun (q*16+145) 0
  have := differentTimes (q*16+146) (q*32+292) 1 2
  have c124 : ¬ tag (q*16+145) 0 ∨ ¬ tag (q*16+146) 0 ∨ False := by
    clear * - q
    exact earlier (q*16+145) 0 (q*16+145)
  have := shortRun (q*16+145) 1
  have := shortRun (q*16+145) 2
  have := mustReset (q*16+145)
  have := differentTimes (q*16+139) (q*64+559) 0 2
  have := differentTimes (q*32+280) (q*64+561) 1 2
  have := alreadySeen (q*32+279) (q*16+140) 1 1
  have := distinctForms (q*64+562) 1 2
  have c132 : ¬ tag (q*32+280) 0 ∨ ¬ tag (q*32+281) 0 ∨ tag (q*16+140) 0 := by
    clear * - q
    exact earlier (q*32+280) 0 (q*32+280)
  have := differentTimes (q*32+282) (q*64+565) 1 2
  have := shortRun (q*32+281) 1
  have := shortRun (q*32+281) 2
  have := mustReset (q*32+281)
  have := differentTimes (q*16+141) (q*32+283) 0 1
  have := differentTimes (q*16+141) (q*64+566) 0 2
  have := alreadySeen (q*32+282) (q*16+141) 0 0
  have := alreadySeen (q*32+282) (q*16+143) 2 2
  have c141 : ¬ tag (q*32+283) 0 ∨ ¬ tag (q*32+284) 0 ∨ False := by
    clear * - q
    exact earlier (q*32+283) 0 (q*32+283)
  have c142 : ¬ tag (q*32+283) 1 ∨ ¬ tag (q*32+284) 0 ∨ tag (q*16+142) 1 := by
    clear * - q
    exact earlier (q*32+283) 1 (q*16+141)
  have := optionsAt (q*64+570)
  have := ruledOut (q*64+570) ih
  have := differentTimes (q*32+285) (q*64+570) 1 2
  have := shortRun (q*32+284) 1
  have := shortRun (q*32+284) 2
  have := shortRun (q*32+285) 0
  have := shortRun (q*32+285) 2
  have := mustReset (q*32+285)
  have := shortRun (q*32+286) 0
  have := ruledOut (q*64+574) ih
  have := differentTimes (q*16+143) (q*64+575) 0 2
  have := differentTimes (q*32+287) (q*64+575) 1 2
  have := shortRun (q*32+286) 1
  have c156 : ¬ tag (q*32+287) 0 ∨ ¬ tag (q*32+288) 0 ∨ False := by
    clear * - q
    exact earlier (q*32+287) 0 (q*32+287)
  have := shortRun (q*32+288) 0
  have := differentTimes (q*16+144) (q*32+289) 0 1
  have c159 : ¬ tag (q*32+288) 0 ∨ ¬ tag (q*32+289) 0 ∨ tag (q*16+144) 0 := by
    clear * - q
    exact earlier (q*32+288) 0 (q*32+288)
  have := shortRun (q*32+288) 1
  have c161 : ¬ tag (q*32+288) 1 ∨ ¬ tag (q*32+289) 0 ∨ tag (q*16+144) 1 ∨ tag (q*32+288) 2 := by
    clear * - q
    exact earlier (q*32+288) 1 (q*16+143)
  have := shortRun (q*32+289) 0
  have c163 : ¬ tag (q*32+289) 0 ∨ ¬ tag (q*32+290) 0 ∨ False := by
    clear * - q
    exact earlier (q*32+289) 0 (q*32+289)
  have := shortRun (q*32+290) 1
  have := alreadySeen (q*32+290) (q*8+72) 1 0
  have := alreadySeen (q*32+290) (q*16+145) 1 1
  have := shortRun (q*32+291) 0
  have c168 : ¬ tag (q*32+291) 0 ∨ ¬ tag (q*32+292) 0 ∨ False := by
    clear * - q
    exact earlier (q*32+291) 0 (q*32+291)
  have := shortRun (q*32+291) 2
  have c170 : ¬ tag (q*32+292) 0 ∨ ¬ tag (q*32+293) 0 ∨ tag (q*16+146) 0 := by
    clear * - q
    exact earlier (q*32+292) 0 (q*32+292)
  have c171 : ¬ tag (q*32+292) 1 ∨ ¬ tag (q*32+293) 0 ∨ tag (q*16+146) 1 ∨ tag (q*32+292) 2 := by
    clear * - q
    exact earlier (q*32+292) 1 (q*16+145)
  have := alreadySeen (q*32+292) (q*16+146) 1 1
  have := differentTimes (q*32+279) (q*64+559) 0 1
  have := shortRun (q*64+559) 0
  have c175 : ¬ tag (q*64+559) 0 ∨ ¬ tag (q*64+560) 0 ∨ False := by
    clear * - q
    exact earlier (q*64+559) 0 (q*64+559)
  have := shortRun (q*64+560) 1
  have := shortRun (q*64+561) 0
  have c178 : ¬ tag (q*64+561) 0 ∨ ¬ tag (q*64+562) 0 ∨ False := by
    clear * - q
    exact earlier (q*64+561) 0 (q*64+561)
  have := differentTimes (q*32+281) (q*64+563) 0 1
  have c180 : ¬ tag (q*64+562) 1 ∨ ¬ tag (q*64+563) 0 ∨ tag (q*16+140) 0 ∨ tag (q*32+281) 1 ∨ tag (q*64+562) 2 := by
    clear * - q
    exact earlier (q*64+562) 1 (q*32+280)
  have := shortRun (q*64+563) 2
  have c182 : ¬ tag (q*64+564) 0 ∨ ¬ tag (q*64+565) 0 ∨ tag (q*32+282) 0 := by
    clear * - q
    exact earlier (q*64+564) 0 (q*64+564)
  have := shortRun (q*64+565) 1
  have c184 : ¬ tag (q*64+566) 0 ∨ ¬ tag (q*64+567) 0 ∨ tag (q*32+283) 0 := by
    clear * - q
    exact earlier (q*64+566) 0 (q*64+566)
  have := shortRun (q*64+567) 1
  have := shortRun (q*64+567) 2
  have := mustReset (q*64+567)
  have := shortRun (q*64+568) 0
  have := differentTimes (q*32+284) (q*64+569) 0 1
  have := alreadySeen (q*64+568) (q*16+142) 2 1
  have c191 : ¬ tag (q*64+569) 0 ∨ ¬ tag (q*64+570) 0 ∨ False := by
    clear * - q
    exact earlier (q*64+569) 0 (q*64+569)
  have := shortRun (q*64+570) 1
  have := shortRun (q*64+571) 0
  have := shortRun (q*64+571) 2
  have c195 : ¬ tag (q*64+572) 0 ∨ ¬ tag (q*64+573) 0 ∨ tag (q*32+286) 0 := by
    clear * - q
    exact earlier (q*64+572) 0 (q*64+572)
  have c196 : ¬ tag (q*64+572) 1 ∨ ¬ tag (q*64+573) 0 ∨ tag (q*32+286) 1 ∨ tag (q*64+572) 2 := by
    clear * - q
    exact earlier (q*64+572) 1 (q*32+285)
  have := shortRun (q*64+573) 1
  have := shortRun (q*64+573) 2
  have := mustReset (q*64+573)
  have := shortRun (q*64+574) 0
  have := shortRun (q*64+574) 2
  have := shortRun (q*64+575) 0
  have := shortRun (q*64+575) 1
  have := mustReset (q*64+576)
  have := shortRun (q*64+577) 0
  have c206 : ¬ tag (q*64+577) 0 ∨ ¬ tag (q*64+578) 0 ∨ False := by
    clear * - q
    exact earlier (q*64+577) 0 (q*64+577)
  have := alreadySeen (q*64+578) (q*16+144) 1 0
  have := alreadySeen (q*64+578) (q*32+289) 1 1
  have := shortRun (q*64+579) 0
  have c210 : ¬ tag (q*64+579) 0 ∨ ¬ tag (q*64+580) 0 ∨ False := by
    clear * - q
    exact earlier (q*64+579) 0 (q*64+579)
  have := alreadySeen (q*64+580) (q*32+290) 1 1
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
    by_cases r4 : n % 16 = 7
    · obtain ⟨q, rfl⟩ : ∃ q, n = q*16+135 := ⟨(n-135)/16, by omega⟩
      apply exclude16_7 q past
      exact (congrArg (fun j : ℕ => tag j 3 = true) (show 4*(q*16+135)+4 = q*64+544 by omega)).mp marked
    obtain ⟨q, rfl⟩ : ∃ q, n = q*16+143 := ⟨(n-143)/16, by omega⟩
    apply exclude16_15 q past
    exact (congrArg (fun j : ℕ => tag j 3 = true) (show 4*(q*16+143)+4 = q*64+576 by omega)).mp marked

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
