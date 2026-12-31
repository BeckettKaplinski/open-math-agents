import OMAStatements.S_oeis_a394414

-- Reduction oeis-a394414.R1 of A394414: The prime terms in A394413, in order of appearance.
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a394414_R1

open OMA.S_oeis_a394414

/- Write x = b (n+1) and y = b (n+2). A number m outranks p for the
   target x exactly when p < m and m+p < 2x, or m < p and 2x ≤ m+p.
   The asymmetric endpoints account for the smaller-number tie break. -/

-- Each prime above 5 divides at least one term.
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 5 < p → ∃ n : ℕ, p ∣ b (n+2)

-- At a multiple of the unused prime p, count just the unused eligible
-- composites outranking p. Any positive count can decrease at a later
-- multiple. This allows the target to move farther from p.
def H2 : Prop :=
  ∀ p n : ℕ, p.Prime → 5 < p → p ∣ b (n+2) → p ∉ pre n →
    ∀ S : Finset ℕ, S.Nonempty →
      (∀ m : ℕ, m ∈ S ↔ 1 < m ∧ ¬ m.Prime ∧ m ∉ pre n ∧ 1 < Nat.gcd m (b (n+2)) ∧
        ((p < m ∧ m + p < 2 * b (n+1)) ∨ (m < p ∧ 2 * b (n+1) ≤ m + p))) →
      ∃ k : ℕ, n < k ∧ p ∣ b (k+2) ∧ ∃ T : Finset ℕ, T.card < S.card ∧
        ∀ m : ℕ, m ∈ T ↔ 1 < m ∧ ¬ m.Prime ∧ m ∉ pre k ∧ 1 < Nat.gcd m (b (k+2)) ∧
        ((p < m ∧ m + p < 2 * b (k+1)) ∨ (m < p ∧ 2 * b (k+1) ≤ m + p))

-- When two unused prime divisors compete, the less preferred one p has
-- a later multiple with target moved toward p on the same side. Each
-- remaining composite outranking p must share a factor with the old y.
def H3 : Prop :=
  ∀ p q n : ℕ, p.Prime → 5 < p → q.Prime →
    p ∣ b (n+2) → q ∣ b (n+2) → p ∉ pre n → q ∉ pre n →
    ((p < q ∧ q + p < 2 * b (n+1)) ∨ (q < p ∧ 2 * b (n+1) ≤ q + p)) →
    ∃ k : ℕ, n < k ∧ p ∣ b (k+2) ∧
      ((p ≤ b (k+1) ∧ b (k+1) < b (n+1)) ∨ (b (n+1) < b (k+1) ∧ b (k+1) ≤ p)) ∧
      ∀ m : ℕ, 1 < m → ¬ m.Prime → m ∉ pre k → 1 < Nat.gcd m (b (k+2)) →
        ((p < m ∧ m + p < 2 * b (k+1)) ∨ (m < p ∧ 2 * b (k+1) ≤ m + p)) →
        1 < Nat.gcd m (b (n+2))

-- Prefix indices and the greedy choice from the two infima.
lemma pre_length (n : ℕ) : (pre n).length = n + 2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pre, ih, Nat.add_assoc]

lemma cand_exists (L : List ℕ) (hl : 1 < L.getLastD 0) : (cand L).Nonempty := by
  let k := L.sum + 1
  let t := L.getLastD 0
  have ht : 1 < t := hl
  have hk : L.sum < k * t := by
    have : k ≤ k * t := Nat.le_mul_of_pos_right _ (by omega)
    unfold k at *
    omega
  refine ⟨k * t, by omega, ?_, ?_⟩
  · intro hm
    have hh : k*t ≤ L.sum := List.single_le_sum (fun a ha => Nat.zero_le a) _ hm
    omega
  · change 1 < (k*t).gcd t
    simpa using ht

lemma greedy (L : List ℕ) (hl : 1 < L.getLastD 0) :
    OMA.S_oeis_a394414.next L ∈ cand L ∧
    ∀ m ∈ cand L, let x := L.getD (L.length - 2) 0
      Nat.dist (OMA.S_oeis_a394414.next L) x ≤ Nat.dist m x ∧
      (Nat.dist (OMA.S_oeis_a394414.next L) x = Nat.dist m x →
        OMA.S_oeis_a394414.next L ≤ m) := by
  let x := L.getD (L.length - 2) 0
  let f := fun m => Nat.dist m x
  let d := sInf (f '' cand L)
  let S := {m | m ∈ cand L ∧ f m = d}
  have hs : S.Nonempty := by
    obtain ⟨m,hm,he⟩ := Nat.sInf_mem ((cand_exists L hl).image f)
    exact ⟨m,hm,he⟩
  have h : sInf S ∈ cand L ∧ f (sInf S) = d := Nat.sInf_mem hs
  refine ⟨h.1, fun m hm => ?_⟩
  change f (sInf S) ≤ f m ∧ (f (sInf S) = f m → sInf S ≤ m)
  rw [h.2]
  exact ⟨Nat.sInf_le (Set.mem_image_of_mem f hm), fun e => Nat.sInf_le (s := S) ⟨hm,e.symm⟩⟩

lemma last_succ (n : ℕ) : (pre (n+1)).getLastD 0 = OMA.S_oeis_a394414.next (pre n) := by
  rw [pre]
  cases pre n <;> simp [List.getLastD]

lemma last_gt (n : ℕ) : 1 < (pre n).getLastD 0 := by
  induction n with
  | zero => exact Nat.lt_succ_self 1
  | succ n ih =>
    rw [last_succ]
    obtain ⟨hpos, _, hg⟩ := (greedy (pre n) ih).1
    exact hg.trans_le (Nat.gcd_le_left _ hpos)

lemma stable (i n : ℕ) (hi : i < n+2) (m : ℕ) (hm : n ≤ m) :
    (pre m).getD i 0 = (pre n).getD i 0 := by
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [pre, List.getD_append _ _ _ _ (by rw [pre_length]; omega), ih]

lemma index_b (n i : ℕ) (hi : i < n+2) : (pre n).getD i 0 = b (i+1) := by
  simp only [b, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
  by_cases h : n ≤ i+1
  · exact (stable i n hi _ h).symm
  · exact stable i (i+1) (by omega) n (by omega)

lemma mem_b (n m : ℕ) (hm : m ∈ pre n) : ∃ i, 1 ≤ i ∧ i ≤ n+2 ∧ b i = m := by
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hm
  have hi' := hi
  rw [pre_length] at hi'
  exact ⟨i+1, by omega, by omega, (index_b n i hi').symm.trans
    ((List.getD_eq_getElem _ _ hi).trans he)⟩

lemma b_next (n : ℕ) : b (n+3) = OMA.S_oeis_a394414.next (pre n) := by
  rw [← index_b (n+1) (n+2) (by omega), pre,
    List.getD_eq_getElem _ _ (by simp [pre_length]),
    List.getElem_append_right (by rw [pre_length])]
  simp [pre_length]

lemma b_last (n : ℕ) : (pre n).getLastD 0 = b (n+2) := by
  cases n with
  | zero => exact index_b 0 1 (by omega)
  | succ n => exact (last_succ n).trans (b_next n).symm

lemma greedy_b (n m : ℕ) (hm : 0 < m) (hg : 1 < Nat.gcd m (b (n+2)))
    (h : m ∉ pre n) :
    Nat.dist (b (n+3)) (b (n+1)) ≤ Nat.dist m (b (n+1)) ∧
    (Nat.dist (b (n+3)) (b (n+1)) = Nat.dist m (b (n+1)) → b (n+3) ≤ m) := by
  rw [← b_last] at hg
  have hh := (greedy (pre n) (last_gt n)).2 m ⟨hm,h,hg⟩
  have ex : (pre n).getD ((pre n).length - 2) 0 = b (n+1) := by
    rw [pre_length, Nat.add_sub_cancel, index_b n n (by omega)]
  rw [b_next, ← ex]
  exact hh

-- If p stays unused, a step across its multiple stays on one side of p.
lemma avoid {p : ℕ} (hp : 1 < p) (h : ¬ ∃ i, 1 ≤ i ∧ b i = p)
    (n : ℕ) (hd : p ∣ b (n+2)) :
    (b (n+1) < p ∧ b (n+3) < p ∧ 2 * b (n+1) ≤ b (n+3) + p) ∨
    (p < b (n+1) ∧ p < b (n+3) ∧ b (n+3) + p < 2 * b (n+1)) := by
  have hn : p ∉ pre n := by
    intro he
    obtain ⟨i,hi,_,he'⟩ := mem_b n p he
    exact h ⟨i,hi,he'⟩
  have hne : b (n+3) ≠ p := fun e => h ⟨_, by omega, e⟩
  have hg : 1 < Nat.gcd p (b (n+2)) := by rw [Nat.gcd_eq_left hd]; exact hp
  have ha := greedy_b n p (by omega) hg hn
  unfold Nat.dist at ha
  omega

lemma b_mem (n i : ℕ) (h : 1 ≤ i) (h' : i ≤ n + 2) : b i ∈ pre n := by
  obtain _ | i := i
  · omega
  rw [← index_b n i (by omega), List.getD_eq_getElem _ _ (by rw [pre_length]; omega)]
  exact List.getElem_mem _

lemma term_spec (n : ℕ) :
    1 < b (n+3) ∧ b (n+3) ∉ pre n ∧ 1 < Nat.gcd (b (n+3)) (b (n+2)) := by
  have hl := last_gt (n+1)
  rw [b_last] at hl
  refine ⟨hl, ?_⟩
  rw [b_next, ← b_last n]
  exact (greedy (pre n) (last_gt n)).1.2

lemma divides_if_prime (n : ℕ) (hq : (b (n+3)).Prime) : b (n+3) ∣ b (n+2) := by
  have hg := (term_spec n).2.2
  rcases (Nat.dvd_prime hq).mp (Nat.gcd_dvd_left _ (b (n+2))) with h|h
  · omega
  · rw [← h]
    exact Nat.gcd_dvd_right _ _

lemma pre_monotone {n k m : ℕ} (h : n ≤ k) (hm : m ∈ pre n) : m ∈ pre k := by
  obtain ⟨i,hi,his,he⟩ := mem_b n m hm
  rw [← he]
  exact b_mem k i hi (by omega)

-- Moving the target toward p shrinks the interval of competitors.
-- Earlier use persists, so the old and new gcd tests suffice.
lemma transfer {n k p : ℕ} (hnk : n < k)
    (hc : ∀ m : ℕ, 1 < m → ¬ m.Prime → 1 < Nat.gcd m (b (n+2)) →
      ((p < m ∧ m + p < 2 * b (n+1)) ∨ (m < p ∧ 2 * b (n+1) ≤ m + p)) → m ∈ pre n)
    (hx : (p ≤ b (k+1) ∧ b (k+1) < b (n+1)) ∨ (b (n+1) < b (k+1) ∧ b (k+1) ≤ p))
    (hold : ∀ m : ℕ, 1 < m → ¬ m.Prime → m ∉ pre k → 1 < Nat.gcd m (b (k+2)) →
        ((p < m ∧ m + p < 2 * b (k+1)) ∨ (m < p ∧ 2 * b (k+1) ≤ m + p)) →
        1 < Nat.gcd m (b (n+2))) :
    Nat.dist p (b (k+1)) < Nat.dist p (b (n+1)) ∧
    (∀ m : ℕ, 1 < m → ¬ m.Prime → 1 < Nat.gcd m (b (k+2)) →
      ((p < m ∧ m + p < 2 * b (k+1)) ∨ (m < p ∧ 2 * b (k+1) ≤ m + p)) → m ∈ pre k) := by
  constructor
  · unfold Nat.dist
    omega
  · intro m hm hcomp hg he
    by_contra hu
    have hprev := hold m hm hcomp hu hg he
    exact hu (pre_monotone hnk.le (hc m hm hcomp hprev (by omega)))

lemma loss_is_prime {p n : ℕ} (hp : 1 < p)
    (ha : ¬ ∃ i, 1 ≤ i ∧ b i = p) (hd : p ∣ b (n+2))
    (hc : ∀ m : ℕ, 1 < m → ¬ m.Prime → 1 < Nat.gcd m (b (n+2)) →
      ((p < m ∧ m + p < 2 * b (n+1)) ∨ (m < p ∧ 2 * b (n+1) ≤ m + p)) → m ∈ pre n) :
    (b (n+3)).Prime ∧ b (n+3) ∣ b (n+2) ∧
    ((p < b (n+3) ∧ b (n+3) + p < 2 * b (n+1)) ∨ (b (n+3) < p ∧ 2 * b (n+1) ≤ b (n+3) + p)) := by
  have hbound := avoid hp ha n hd
  have hin :
      (p < b (n+3) ∧ b (n+3) + p < 2 * b (n+1)) ∨ (b (n+3) < p ∧ 2 * b (n+1) ≤ b (n+3) + p) := by
    omega
  obtain ⟨hz,hu,hg⟩ := term_spec n
  have hz' : (b (n+3)).Prime := by
    by_contra hcomp
    exact hu (hc _ hz hcomp hg hin)
  exact ⟨hz', divides_if_prime n hz', hin⟩

-- First minimize the number of competing composites over all multiples.
lemma clear_composites (h₁ : H1) (h₂ : H2)
    {p : ℕ} (hp : p.Prime) (hl : 5 < p) (h : ¬ ∃ i, 1 ≤ i ∧ b i = p) :
    ∃ n : ℕ, p ∣ b (n+2) ∧
      ∀ m : ℕ, 1 < m → ¬ m.Prime → 1 < Nat.gcd m (b (n+2)) →
      ((p < m ∧ m + p < 2 * b (n+1)) ∨ (m < p ∧ 2 * b (n+1) ≤ m + p)) → m ∈ pre n := by
  classical
  let C := fun n m : ℕ =>
      1 < m ∧ ¬ m.Prime ∧ m ∉ pre n ∧ 1 < Nat.gcd m (b (n+2)) ∧
        ((p < m ∧ m + p < 2 * b (n+1)) ∨ (m < p ∧ 2 * b (n+1) ≤ m + p))
  let counts : Set ℕ := {d | ∃ n, p ∣ b (n+2) ∧
      ∃ S : Finset ℕ, S.card = d ∧ ∀ m, m ∈ S ↔ C n m}
  have hn : counts.Nonempty := by
    obtain ⟨n,hd⟩ := h₁ p hp hl
    let S := (Finset.range (p + 2 * b (n+1))).filter (C n)
    refine ⟨S.card, n, hd, S, rfl, ?_⟩
    intro m
    simp only [S, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
    unfold C
    omega
  obtain ⟨n, hd, S, hcard, hS⟩ := Nat.sInf_mem hn
  have hu : p ∉ pre n := by
    intro hm
    obtain ⟨i,hi,_,hpi⟩ := mem_b n p hm
    exact h ⟨i,hi,hpi⟩
  refine ⟨n,hd,?_⟩
  intro m hm hcomp hg hr
  by_contra hnew
  have hs : S.Nonempty := ⟨m,(hS m).mpr ⟨hm,hcomp,hnew,hg,hr⟩⟩
  obtain ⟨k,_,hk,T,ht,hT⟩ := h₂ p n hp hl hd hu S hs hS
  have he : T.card ∈ counts := ⟨k,hk,T,rfl,hT⟩
  exact (Nat.sInf_le he).not_gt (ht.trans_eq hcard)

-- Among positions where that count is zero, minimize the distance to p.
-- A different winner would have to be a prime. The return in H3 would
-- preserve the zero count and strictly reduce this second minimum.
lemma descent (h₁ : H1) (h₂ : H2) (h₃ : H3)
    {p : ℕ} (hp : p.Prime) (hl : 5 < p) : ∃ i, 1 ≤ i ∧ b i = p := by
  classical
  by_contra h
  let S : Set ℕ := {d | ∃ n, d = Nat.dist p (b (n+1)) ∧ p ∣ b (n+2) ∧
    (∀ m : ℕ, 1 < m → ¬ m.Prime → 1 < Nat.gcd m (b (n+2)) →
      ((p < m ∧ m + p < 2 * b (n+1)) ∨ (m < p ∧ 2 * b (n+1) ≤ m + p)) → m ∈ pre n)}
  have hs : S.Nonempty := by
    obtain ⟨n,hd,hc⟩ := clear_composites h₁ h₂ hp hl h
    exact ⟨_,n,rfl,hd,hc⟩
  obtain ⟨n,he,hd,hc⟩ := Nat.sInf_mem hs
  obtain ⟨hq,hqd,hinside⟩ := loss_is_prime hp.one_lt h hd hc
  have hpn : p ∉ pre n := by
    intro hm
    obtain ⟨i,hi,_,hpi⟩ := mem_b n p hm
    exact h ⟨i,hi,hpi⟩
  obtain ⟨k,hnk,hpk,hx,hold⟩ :=
    h₃ p _ n hp hl hq hd hqd hpn (term_spec n).2.1 hinside
  obtain ⟨hlt,hck⟩ := transfer hnk hc hx hold
  have hmem : Nat.dist p (b (k+1)) ∈ S := ⟨k,rfl,hpk,hck⟩
  exact (not_lt_of_ge (Nat.sInf_le hmem)) (he.symm ▸ hlt)

-- To certify a proposed next term z we only need to search through
-- x + dist z x. This checks the finite initial segment directly.
lemma extend {n : ℕ} {L : List ℕ} (h : pre n = L) (z : ℕ)
    (hz : 0 < z ∧ z ∉ L ∧ 1 < Nat.gcd z (L.getLastD 0))
    (ht : let x := L.getD (L.length - 2) 0
      ∀ m ∈ List.range (x + Nat.dist z x + 1), 0 < m → m ∉ L →
        1 < Nat.gcd m (L.getLastD 0) → Nat.dist m x ≤ Nat.dist z x →
        (Nat.dist m x = Nat.dist z x → m ≤ z) → m = z) :
    pre (n+1) = L ++ [z] := by
  have hl := last_gt n
  rw [h] at hl
  obtain ⟨⟨ha,hb,hc⟩, hg⟩ := greedy L hl
  obtain ⟨hd,he⟩ := hg z hz
  have hf : OMA.S_oeis_a394414.next L = z :=
    ht _ (List.mem_range.mpr (by unfold Nat.dist at *; omega)) ha hb hc hd he
  rw [pre,h,hf]

lemma early {p : ℕ} (hp : p.Prime) (hl : p ≤ 5) : ∃ i, 1 ≤ i ∧ b i = p := by
  have h0 : pre 0 = [1,2] := rfl
  have h1 := extend h0 4 (by decide +kernel) (by decide +kernel)
  have h2 := extend h1 6 (by decide +kernel) (by decide +kernel)
  have h3 := extend h2 3 (by decide +kernel) (by decide +kernel)
  have h4 := extend h3 9 (by decide +kernel) (by decide +kernel)
  have h5 := extend h4 12 (by decide +kernel) (by decide +kernel)
  have h6 := extend h5 8 (by decide +kernel) (by decide +kernel)
  have h7 := extend h6 10 (by decide +kernel) (by decide +kernel)
  have h8 := extend h7 5 (by decide +kernel) (by decide +kernel)
  have hm : p ∈ pre 8 := by
    rw [h8]
    interval_cases p <;> first | decide | exact (absurd hp (by decide))
  obtain ⟨i,hi,_,he⟩ := mem_b 8 p hm
  exact ⟨i,hi,he⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a394414.main := by
  intro h₁ h₂ h₃ p hp
  rcases le_or_gt p 5 with hl | hl
  · exact early hp hl
  · exact descent h₁ h₂ h₃ hp hl

end OMA.R_oeis_a394414_R1
