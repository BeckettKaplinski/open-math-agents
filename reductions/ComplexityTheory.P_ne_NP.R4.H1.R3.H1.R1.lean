import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R3

-- Reduction ComplexityTheory.P_ne_NP.R4.H1.R3.H1.R1 of step ComplexityTheory.P_ne_NP.R4.H1.R3.H1
-- Credit: @Zauberio

/-!
# Blum–Micali Length-Doubling PRG Reduction (`1`-bit stretch → `2n`-bit stretch)

Reduces `OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R3.H1` (existence of a length-doubling pseudorandom
generator `g : List Bool → List Bool` fooling uniform polynomial-time randomized distinguishers)
to three independent obligations via the Blum–Micali / Goldreich–Goldwasser–Micali iterated
length-extension construction and a uniform hybrid argument (Goldreich, *Foundations of
Cryptography*, Vol. 1, Theorem 3.3.3):

* `H1` (**1-Bit Stretch PRG**, open): existence of a polynomial-time generator
  `G₁ : List Bool → List Bool` with `(G₁ x).length = x.length + 1` fooling uniform polynomial-time
  randomized tests on `(n + 1)`-bit challenges.
* `H2` (**Iterated Generator Polynomial-Time Closure**, provable): iterating the single-bit peel
  step `n = x.length` times (`bmExtend G₁`) preserves `TM2ComputableInPolyTime id id`.
* `H3` (**Uniform Hybrid Distinguisher Polynomial-Time Closure**, provable): given `G₁` and a
  distinguisher `test`, the randomized hybrid distinguisher sampling index `j = u % n` via
  Horner modulo-`n` reduction of `n` random bits, completing the remaining `n - 1 - j` steps from
  the `(n + 1)`-bit challenge, and invoking `test` preserves `TM2ComputableInPolyTime enc`.

Inside `main`, we prove exact length doubling `(bmExtend G₁ x).length = 2 * x.length`, exact
identities connecting the hybrid distinguisher probabilities on `G₁(U_n)` and `U_{n+1}` to the
weighted hybrid averages `∑_{j < n} (c_j / 2^n) * HProb j` and `∑_{j < n} (c_j / 2^n) * HProb (j + 1)`,
the exponential modulo-bias bound `|1 / n - c_j / 2^n| ≤ 1 / 2^n`, and the telescoping bound
yielding advantage `< 1 / (2 * n ^ k)`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R3_H1_R1

open Turing
open scoped BigOperators

private lemma bmStep_len_prefix (G₁ : List Bool → List Bool)
    (hLen : ∀ x, (G₁ x).length = x.length + 1) (t : ℕ) (s p : List Bool) :
    let step := fun st : List Bool × List Bool =>
      let y := G₁ st.1
      (y.tail, st.2 ++ [y.headD false])
    (step^[t] (s, p)).1.length = s.length ∧
    (step^[t] (s, p)).2 = p ++ (step^[t] (s, [])).2 ∧
    (step^[t] (s, [])).2.length = t := by
  intro step
  induction t generalizing s p with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have hstep1 : step (s, p) = ((G₁ s).tail, p ++ [(G₁ s).headD false]) := rfl
    have hstep2 : step (s, []) = ((G₁ s).tail, [(G₁ s).headD false]) := rfl
    rw [hstep1, hstep2]
    have htl : (G₁ s).tail.length = s.length := by
      rw [List.length_tail, hLen s]; omega
    obtain ⟨h1, h2, h3⟩ := ih (G₁ s).tail (p ++ [(G₁ s).headD false])
    obtain ⟨_, h2', _⟩ := ih (G₁ s).tail [(G₁ s).headD false]
    refine ⟨by rw [h1, htl], ?_, ?_⟩
    · rw [h2, h2', List.append_assoc]
    · rw [h2', List.length_append, List.length_singleton, h3]; omega

private lemma bmStep_succ_split (G₁ : List Bool → List Bool)
    (hLen : ∀ x, (G₁ x).length = x.length + 1) (t : ℕ) (s : List Bool) :
    let step := fun st : List Bool × List Bool =>
      let y := G₁ st.1
      (y.tail, st.2 ++ [y.headD false])
    let y := G₁ s
    let res := step^[t] (y.tail, [])
    [y.headD false] ++ res.2 ++ res.1 =
      (step^[t + 1] (s, [])).2 ++ (step^[t + 1] (s, [])).1 := by
  intro step y res
  rw [Function.iterate_succ_apply]
  have hpref := bmStep_len_prefix G₁ hLen t y.tail [y.headD false]
  have hfst : ∀ (u : ℕ) (a b : List Bool), (step^[u] (a, b)).1 = (step^[u] (a, [])).1 := by
    intro u
    induction u with
    | zero => intro a b; rfl
    | succ u ih =>
      intro a b
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      have h1 : step (a, b) = ((G₁ a).tail, b ++ [(G₁ a).headD false]) := rfl
      have h2 : step (a, []) = ((G₁ a).tail, [(G₁ a).headD false]) := rfl
      rw [h1, h2, ih (G₁ a).tail _, ih (G₁ a).tail [(G₁ a).headD false]]
  dsimp only [step, y, res] at hpref ⊢
  rw [List.nil_append]
  rw [hfst t (G₁ s).tail [(G₁ s).headD false], hpref.2.1]

private lemma foldl_mod_eq (n : ℕ) (hn : 0 < n) (bs : List Bool) (acc : ℕ) :
    bs.foldl (fun rem b =>
      let rem2 := 2 * rem + cond b 1 0
      if rem2 < n then rem2 else rem2 - n) (acc % n) =
    (bs.foldl (fun a b => 2 * a + cond b 1 0) acc) % n := by
  induction bs generalizing acc with
  | nil => rfl
  | cons b t ih =>
    simp only [List.foldl_cons]
    have hlt : acc % n < n := Nat.mod_lt acc hn
    have hcb : cond b 1 0 ≤ 1 := by cases b <;> decide
    have hrem2_lt : 2 * (acc % n) + cond b 1 0 < 2 * n := by omega
    have hmod_step : (2 * (acc % n) + cond b 1 0) % n = (2 * acc + cond b 1 0) % n := by
      rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
    have hite : (if 2 * (acc % n) + cond b 1 0 < n then 2 * (acc % n) + cond b 1 0
        else 2 * (acc % n) + cond b 1 0 - n) = (2 * acc + cond b 1 0) % n := by
      rw [← hmod_step]
      have hmod_lt2 : ∀ v : ℕ, v < 2 * n → (if v < n then v else v - n) = v % n := by
        intro v hv
        split_ifs with h
        · exact (Nat.mod_eq_of_lt h).symm
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      exact hmod_lt2 (2 * (acc % n) + cond b 1 0) hrem2_lt
    rw [hite]
    exact ih (2 * acc + cond b 1 0)

private lemma decode_bits_range (n u : ℕ) (hu : u < 2 ^ n) :
    ((List.range n).map (fun i => u.testBit (n - 1 - i))).foldl
      (fun j b => 2 * j + cond b 1 0) 0 = u := by
  induction n generalizing u with
  | zero =>
    simp only [pow_zero] at hu
    simp [show u = 0 by omega]
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append,
        List.foldl_cons, List.foldl_nil]
    have hpref : (List.range k).map (fun i => u.testBit (k + 1 - 1 - i)) =
        (List.range k).map (fun i => (u / 2).testBit (k - 1 - i)) := by
      apply List.map_congr_left
      intro i hi
      have hik : i < k := List.mem_range.mp hi
      rw [show k + 1 - 1 - i = (k - 1 - i) + 1 by omega, Nat.testBit_succ]
    rw [hpref, ih (u / 2) (by rw [pow_succ'] at hu; omega)]
    rw [show k + 1 - 1 - k = 0 by omega, Nat.testBit_zero]
    by_cases h : u % 2 = 1
    · simp [h]; omega
    · have h0 : u % 2 = 0 := by omega
      simp [h0]; omega

private lemma foldl_bits_lt (bs : List Bool) (acc : ℕ) :
    bs.foldl (fun a b => 2 * a + cond b 1 0) acc < (acc + 1) * 2 ^ bs.length := by
  induction bs generalizing acc with
  | nil => simp
  | cons b t ih =>
    simp only [List.foldl_cons, List.length_cons, pow_succ']
    have h1 := ih (2 * acc + cond b 1 0)
    have hcb : cond b 1 0 ≤ 1 := by cases b <;> decide
    have h2 : (2 * acc + cond b 1 0 + 1) * 2 ^ t.length ≤ (acc + 1) * (2 * 2 ^ t.length) := by
      have : 2 * acc + cond b 1 0 + 1 ≤ 2 * (acc + 1) := by omega
      calc (2 * acc + cond b 1 0 + 1) * 2 ^ t.length
          ≤ (2 * (acc + 1)) * 2 ^ t.length := Nat.mul_le_mul_right _ this
        _ = (acc + 1) * (2 * 2 ^ t.length) := by ring
    exact lt_of_lt_of_le h1 h2

private lemma bits_mod_count_bounds (n : ℕ) (hn : 0 < n) (j : Fin n) :
    2 ^ n / n ≤ (Finset.univ.filter fun v : Fin n → Bool =>
      ((List.ofFn v).foldl (fun rem b =>
        let rem2 := 2 * rem + cond b 1 0
        if rem2 < n then rem2 else rem2 - n) 0) = j.val).card ∧
    (Finset.univ.filter fun v : Fin n → Bool =>
      ((List.ofFn v).foldl (fun rem b =>
        let rem2 := 2 * rem + cond b 1 0
        if rem2 < n then rem2 else rem2 - n) 0) = j.val).card ≤ 2 ^ n / n + 1 := by
  let val : (Fin n → Bool) → Fin (2 ^ n) := fun v =>
    ⟨(List.ofFn v).foldl (fun a b => 2 * a + cond b 1 0) 0, by
      have h := foldl_bits_lt (List.ofFn v) 0
      simpa [List.length_ofFn] using h⟩
  let enc : Fin (2 ^ n) → (Fin n → Bool) := fun u i => u.val.testBit (n - 1 - i.val)
  have hval_enc : ∀ u : Fin (2 ^ n), val (enc u) = u := by
    intro u
    apply Fin.ext
    dsimp only [val, enc]
    have hof : List.ofFn (fun i : Fin n => u.val.testBit (n - 1 - i.val)) =
        (List.range n).map (fun i => u.val.testBit (n - 1 - i)) := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp
    rw [hof]
    exact decode_bits_range n u.val u.isLt
  have henc_inj : Function.Injective enc := by
    intro u₁ u₂ h
    have := congrArg val h
    rwa [hval_enc, hval_enc] at this
  have hcard_eq : Fintype.card (Fin (2 ^ n)) = Fintype.card (Fin n → Bool) := by
    simp
  have henc_bij : Function.Bijective enc :=
    (Fintype.bijective_iff_injective_and_card enc).mpr ⟨henc_inj, hcard_eq⟩
  let e : Fin (2 ^ n) ≃ (Fin n → Bool) := Equiv.ofBijective enc henc_bij
  have hval_e : ∀ u : Fin (2 ^ n),
      (List.ofFn (e u)).foldl (fun rem b =>
        let rem2 := 2 * rem + cond b 1 0
        if rem2 < n then rem2 else rem2 - n) 0 = u.val % n := by
    intro u
    have hf := foldl_mod_eq n hn (List.ofFn (e u)) 0
    rw [Nat.zero_mod] at hf
    rw [hf]
    have hve := congrArg Fin.val (hval_enc u)
    exact congrArg (· % n) hve
  have hfilter_eq : (Finset.univ.filter fun v : Fin n → Bool =>
      ((List.ofFn v).foldl (fun rem b =>
        let rem2 := 2 * rem + cond b 1 0
        if rem2 < n then rem2 else rem2 - n) 0) = j.val).card =
      (Finset.univ.filter fun u : Fin (2 ^ n) => u.val % n = j.val).card := by
    symm
    refine Finset.card_bij (fun u _ => e u) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      rw [hval_e u, hu]
    · intro u₁ _ u₂ _ h
      exact e.injective h
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      refine ⟨e.symm v, ?_, e.apply_symm_apply v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hval_e (e.symm v), e.apply_symm_apply v, hv]
  rw [hfilter_eq]
  set q := 2 ^ n / n
  constructor
  · have hcard_q : (Finset.univ : Finset (Fin q)).card = q := by simp
    rw [← hcard_q]
    refine Finset.card_le_card_of_injOn
      (fun t : Fin q => ⟨t.val * n + j.val, by
        have hdm := Nat.div_add_mod (2 ^ n) n
        rw [Nat.mul_comm] at hdm
        have ht : (t.val + 1) * n ≤ q * n := Nat.mul_le_mul_right n t.isLt
        have hj : j.val < n := j.isLt
        dsimp only [q] at ht
        rw [Nat.add_mul, one_mul] at ht
        omega⟩) ?_ ?_
    · intro t _
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
    · intro t₁ _ t₂ _ h
      apply Fin.ext
      have hv := congrArg Fin.val h
      dsimp only at hv
      nlinarith
  · have hcard_q1 : (Finset.univ : Finset (Fin (q + 1))).card = q + 1 := by simp
    rw [← hcard_q1]
    refine Finset.card_le_card_of_injOn
      (fun u : Fin (2 ^ n) => ⟨u.val / n, by
        have hdm := Nat.div_add_mod (2 ^ n) n
        have hr : 2 ^ n % n < n := Nat.mod_lt _ hn
        have hult : u.val < 2 ^ n := u.isLt
        have hu : u.val < (q + 1) * n := by dsimp only [q]; nlinarith
        exact (Nat.div_lt_iff_lt_mul hn).mpr hu⟩) ?_ ?_
    · intro u _; exact Finset.mem_coe.mpr (Finset.mem_univ _)
    · intro u₁ hu₁ u₂ hu₂ h
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
      apply Fin.ext
      have hq : u₁.val / n = u₂.val / n := congrArg Fin.val h
      have h1 := Nat.div_add_mod u₁.val n
      have h2 := Nat.div_add_mod u₂.val n
      rw [← h1, ← h2, hq, hu₁, hu₂]

private lemma fin_append_ofFn {a b : ℕ} (u : Fin a → Bool) (v : Fin b → Bool) :
    List.ofFn (fun i : Fin (a + b) =>
      if h : i.val < a then u ⟨i.val, h⟩ else v ⟨i.val - a, by omega⟩) =
      List.ofFn u ++ List.ofFn v := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_ofFn] at h1
    simp only [List.getElem_ofFn]
    by_cases h : i < a
    · have ha : i < (List.ofFn u).length := by simpa using h
      rw [dif_pos h, List.getElem_append_left ha, List.getElem_ofFn]
    · have hna : (List.ofFn u).length ≤ i := by simp; omega
      rw [dif_neg h, List.getElem_append_right hna, List.getElem_ofFn]
      congr 1; apply Fin.ext; simp [List.length_ofFn]

private lemma fin_append_bij (a b : ℕ) :
    ∃ e : ((Fin a → Bool) × (Fin b → Bool)) ≃ (Fin (a + b) → Bool),
      ∀ u v, List.ofFn (e (u, v)) = List.ofFn u ++ List.ofFn v := by
  let fwd : (Fin a → Bool) × (Fin b → Bool) → (Fin (a + b) → Bool) :=
    fun p i => if h : i.val < a then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - a, by omega⟩
  let bwd : (Fin (a + b) → Bool) → (Fin a → Bool) × (Fin b → Bool) :=
    fun f => (fun i => f ⟨i.val, by omega⟩, fun j => f ⟨a + j.val, by omega⟩)
  refine ⟨⟨fwd, bwd, ?_, ?_⟩, fun u v => fin_append_ofFn u v⟩
  · intro ⟨u, v⟩
    apply Prod.ext
    · funext i; simp [fwd, bwd, i.isLt]
    · funext j; simp [fwd, bwd]
  · intro f
    funext i
    dsimp only [fwd, bwd]
    split_ifs with h
    · rfl
    · congr 1; apply Fin.ext; dsimp only; omega

private lemma fin_cons_bij (n : ℕ) :
    ∃ e : (Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool),
      ∀ b s, (List.ofFn (e (b, s))).headD false = b ∧
        (List.ofFn (e (b, s))).tail = List.ofFn s := by
  let fwd : Bool × (Fin n → Bool) → (Fin (n + 1) → Bool) :=
    fun p i => if h : i.val = 0 then p.1 else p.2 ⟨i.val - 1, by omega⟩
  let bwd : (Fin (n + 1) → Bool) → Bool × (Fin n → Bool) :=
    fun f => (f ⟨0, by omega⟩, fun i => f ⟨i.val + 1, by omega⟩)
  have hof : ∀ b s, List.ofFn (fwd (b, s)) = b :: List.ofFn s := by
    intro b s
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.length_ofFn] at h1
      cases i with
      | zero => simp [fwd]
      | succ k => simp [fwd]
  refine ⟨⟨fwd, bwd, ?_, ?_⟩, fun b s => by
    change (List.ofFn (fwd (b, s))).headD false = b ∧ (List.ofFn (fwd (b, s))).tail = List.ofFn s
    rw [hof b s]; exact ⟨rfl, rfl⟩⟩
  · intro ⟨b, s⟩
    apply Prod.ext
    · simp [fwd, bwd]
    · funext i; simp [fwd, bwd]
  · intro f
    funext i
    dsimp only [fwd, bwd]
    split_ifs with h
    · congr 1; apply Fin.ext; exact h.symm
    · congr 1; apply Fin.ext; dsimp only; omega

private lemma fin_snoc_bij (j : ℕ) :
    ∃ e : ((Fin j → Bool) × Bool) ≃ (Fin (j + 1) → Bool),
      ∀ u b, List.ofFn (e (u, b)) = List.ofFn u ++ [b] := by
  let fwd : (Fin j → Bool) × Bool → (Fin (j + 1) → Bool) :=
    fun p i => if h : i.val < j then p.1 ⟨i.val, h⟩ else p.2
  let bwd : (Fin (j + 1) → Bool) → (Fin j → Bool) × Bool :=
    fun f => (fun i => f ⟨i.val, by omega⟩, f ⟨j, by omega⟩)
  have hof : ∀ u b, List.ofFn (fwd (u, b)) = List.ofFn u ++ [b] := by
    intro u b
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.length_ofFn] at h1
      simp only [List.getElem_ofFn, fwd]
      by_cases h : i < j
      · have hj : i < (List.ofFn u).length := by simpa using h
        rw [dif_pos h, List.getElem_append_left hj, List.getElem_ofFn]
      · have hij : i = j := by omega
        subst hij
        simp [List.length_ofFn]
  refine ⟨⟨fwd, bwd, ?_, ?_⟩, hof⟩
  · intro ⟨u, b⟩
    apply Prod.ext
    · funext i; simp [fwd, bwd, i.isLt]
    · simp [fwd, bwd]
  · intro f
    funext i
    dsimp only [fwd, bwd]
    split_ifs with h
    · rfl
    · congr 1; apply Fin.ext; dsimp only; omega

private lemma fin_sum_telescope (n : ℕ) (f : ℕ → ℚ) :
    ∑ j : Fin n, (f j.val - f (j.val + 1)) = f 0 - f n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    ring

private lemma sparse_tail_4 (k : ℕ) : ∃ N : ℕ, ∀ n ≥ N, 4 * (n : ℚ) ^ (k + 2) < (2 : ℚ) ^ n := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt (k + 2) (by norm_num : (1 : ℝ) < 2)).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h
  refine ⟨N, fun n hn => ?_⟩
  have h' := (div_lt_iff₀ (by positivity : 0 < (2 : ℝ) ^ n)).mp (hN n hn)
  have h'' : 4 * (n : ℝ) ^ (k + 2) < (2 : ℝ) ^ n := by linarith
  exact_mod_cast h''

/-- Existence of a uniform 1-bit-stretch pseudorandom generator fooling polynomial-time randomized
tests. -/
def H1 : Prop :=
  let enc := (fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some)
  ∃ G₁ : List Bool → List Bool, Nonempty (TM2ComputableInPolyTime id id G₁) ∧
    (∀ x, (G₁ x).length = x.length + 1) ∧
    ∀ (test : ℕ × List Bool × List Bool → Bool) (coins : Polynomial ℕ),
      Nonempty (TM2ComputableInPolyTime enc (fun b => [b]) test) →
      ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
        ((Finset.univ.filter fun s : (Fin n → Bool) × (Fin (coins.eval n) → Bool) =>
          test (n, G₁ (List.ofFn s.1), List.ofFn s.2) = true).card : ℚ) /
          (2 : ℚ) ^ (n + coins.eval n) -
        ((Finset.univ.filter fun s : (Fin (n + 1) → Bool) × (Fin (coins.eval n) → Bool) =>
          test (n, List.ofFn s.1, List.ofFn s.2) = true).card : ℚ) /
          (2 : ℚ) ^ (n + 1 + coins.eval n) < 1 / (2 * (n : ℚ) ^ k)

/-- Blum–Micali iteration: iterating a 1-bit-stretch generator `x.length` times preserves
polynomial-time `TM2` computability. -/
def H2 : Prop :=
  ∀ G₁ : List Bool → List Bool,
    Nonempty (TM2ComputableInPolyTime id id G₁) →
    (∀ x, (G₁ x).length = x.length + 1) →
    Nonempty (TM2ComputableInPolyTime id id (fun x =>
      let res := (fun st : List Bool × List Bool =>
        let y := G₁ st.1
        (y.tail, st.2 ++ [y.headD false]))^[x.length] (x, [])
      res.2 ++ res.1))

/-- Uniform hybrid distinguisher closure: sampling a hybrid index via Horner modulo-`n` reduction
of `n` random bits, completing the remaining `n - 1 - j` Blum–Micali steps from the `(n + 1)`-bit
challenge, and invoking `test` preserves polynomial-time `TM2` computability under `enc`. -/
def H3 : Prop :=
  let enc := (fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some)
  ∀ (G₁ : List Bool → List Bool) (test : ℕ × List Bool × List Bool → Bool),
    Nonempty (TM2ComputableInPolyTime id id G₁) →
    (∀ x, (G₁ x).length = x.length + 1) →
    Nonempty (TM2ComputableInPolyTime enc (fun b : Bool => [b]) test) →
    Nonempty (TM2ComputableInPolyTime enc (fun b : Bool => [b]) (fun p =>
      let n := p.1
      let y := p.2.1
      let r := p.2.2
      let j := if n = 0 then 0 else (r.take n).foldl (fun rem b =>
        let rem2 := 2 * rem + cond b 1 0
        if rem2 < n then rem2 else rem2 - n) 0
      let res := (fun st : List Bool × List Bool =>
        let z := G₁ st.1
        (z.tail, st.2 ++ [z.headD false]))^[n - 1 - j] (y.tail, [])
      let w := ((r.drop n).take n).take j ++ [y.headD false] ++ res.2 ++ res.1
      test (n, w, r.drop (2 * n))))

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R3.H1 := by
  rintro ⟨G₁, hG₁, hLen, hSec⟩ hIterPoly hHybPoly
  let step : List Bool × List Bool → List Bool × List Bool := fun st =>
    let y := G₁ st.1
    (y.tail, st.2 ++ [y.headD false])
  let g : List Bool → List Bool := fun x =>
    let res := step^[x.length] (x, [])
    res.2 ++ res.1
  refine ⟨g, hIterPoly G₁ hG₁ hLen, ?_, ?_⟩
  · intro x
    have h := bmStep_len_prefix G₁ hLen x.length x []
    dsimp only [g, step] at h ⊢
    rw [List.length_append, h.2.2, h.1]
    omega
  · intro test coins hTest k
    let hybridTest : ℕ × List Bool × List Bool → Bool := fun p =>
      let n := p.1
      let y := p.2.1
      let r := p.2.2
      let j := if n = 0 then 0 else (r.take n).foldl (fun rem b =>
        let rem2 := 2 * rem + cond b 1 0
        if rem2 < n then rem2 else rem2 - n) 0
      let res := step^[n - 1 - j] (y.tail, [])
      let w := ((r.drop n).take n).take j ++ [y.headD false] ++ res.2 ++ res.1
      test (n, w, r.drop (2 * n))
    let coins' : Polynomial ℕ := Polynomial.C 2 * Polynomial.X + coins
    have hHyb : Nonempty (TM2ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool =>
          List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some)
        (fun b : Bool => [b]) hybridTest) := hHybPoly G₁ test hG₁ hLen hTest
    obtain ⟨N₁, hN₁⟩ := hSec hybridTest coins' hHyb (k + 2)
    obtain ⟨N₂, hN₂⟩ := sparse_tail_4 k
    refine ⟨max 2 (max N₁ N₂), fun n hn => ?_⟩
    have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
    have hn_pos : 0 < n := by omega
    have hgap := hN₁ n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
    have htail := hN₂ n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn)
    set m := coins.eval n
    have hcoins'_eq : coins'.eval n = 2 * n + m := by
      simp [coins', m]
    let hCount : ℕ → ℕ := fun j =>
      (Finset.univ.filter fun u : (Fin j → Bool) × (Fin n → Bool) × (Fin m → Bool) =>
        let res := step^[n - j] (List.ofFn u.2.1, [])
        test (n, List.ofFn u.1 ++ res.2 ++ res.1, List.ofFn u.2.2) = true).card
    let hProb : ℕ → ℚ := fun j => (hCount j : ℚ) / (2 : ℚ) ^ (j + n + m)
    -- Step 1: hProb 0 = PRG acceptance probability
    have hP0 : ((Finset.univ.filter fun s : (Fin n → Bool) × (Fin m → Bool) =>
        test (n, g (List.ofFn s.1), List.ofFn s.2) = true).card : ℚ) /
        (2 : ℚ) ^ (n + m) = hProb 0 := by
      dsimp only [hProb, hCount]
      rw [zero_add]
      congr 1
      norm_cast
      refine Finset.card_bij (fun s _ => (Fin.elim0, s.1, s.2)) ?_ ?_ ?_
      · intro ⟨s1, s2⟩ hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        simpa [g, List.ofFn_zero] using hs
      · intro ⟨a1, a2⟩ _ ⟨b1, b2⟩ _ h
        exact Prod.ext (congrArg (fun u => u.2.1) h) (congrArg (fun u => u.2.2) h)
      · intro ⟨u0, u1, u2⟩ hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        refine ⟨(u1, u2), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          simpa [g, List.ofFn_zero] using hu
        · apply Prod.ext
          · funext i; exact Fin.elim0 i
          · rfl
    -- Step 2: hProb n = Uniform acceptance probability
    have hPn : ((Finset.univ.filter fun s : (Fin (2 * n) → Bool) × (Fin m → Bool) =>
        test (n, List.ofFn s.1, List.ofFn s.2) = true).card : ℚ) /
        (2 : ℚ) ^ (2 * n + m) = hProb n := by
      dsimp only [hProb, hCount]
      rw [show n + n + m = 2 * n + m by omega]
      congr 1
      norm_cast
      obtain ⟨e2n, he2n⟩ := fin_append_bij n n
      let eEq : (Fin (n + n) → Bool) ≃ (Fin (2 * n) → Bool) :=
        Equiv.arrowCongr (finCongr (by omega)) (Equiv.refl Bool)
      have heEq : ∀ f : Fin (n + n) → Bool, List.ofFn (eEq f) = List.ofFn f := by
        intro f
        apply List.ext_getElem
        · simp; omega
        · intro i h1 h2
          simp [eEq]
      symm
      refine Finset.card_bij (fun u _ => (eEq (e2n (u.1, u.2.1)), u.2.2)) ?_ ?_ ?_
      · intro ⟨u1, u2, u3⟩ hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        rw [heEq, he2n]
        simpa [Nat.sub_self] using hu
      · intro ⟨a1, a2, a3⟩ _ ⟨b1, b2, b3⟩ _ h
        dsimp only at h
        rcases Prod.mk.inj h with ⟨h1, h3⟩
        rcases Prod.mk.inj (e2n.injective (eEq.injective h1)) with ⟨h1a, h1b⟩
        subst h1a h1b h3
        rfl
      · intro ⟨s1, s2⟩ hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        let p := e2n.symm (eEq.symm s1)
        refine ⟨(p.1, p.2, s2), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.sub_self,
            Function.iterate_zero, id_eq, List.append_nil]
          have hof : List.ofFn p.1 ++ List.ofFn p.2 = List.ofFn s1 := by
            rw [← he2n p.1 p.2, ← heEq (e2n (p.1, p.2))]
            simp [p]
          rwa [hof]
        · apply Prod.ext
          · simp [p]
          · rfl
    -- Helper: split coins' : Fin (coins'.eval n) → Bool into (rIdx, rPref, rTest)
    obtain ⟨eSplit1, heSplit1⟩ := fin_append_bij n (n + m)
    obtain ⟨eSplit2, heSplit2⟩ := fin_append_bij n m
    let eCoinsEq : (Fin (n + (n + m)) → Bool) ≃ (Fin (coins'.eval n) → Bool) :=
      Equiv.arrowCongr (finCongr (by omega)) (Equiv.refl Bool)
    have heCoinsEq : ∀ f, List.ofFn (eCoinsEq f) = List.ofFn f := by
      intro f; apply List.ext_getElem
      · simp; omega
      · intro i h1 h2; simp [eCoinsEq]
    let eCoins : ((Fin n → Bool) × (Fin n → Bool) × (Fin m → Bool)) ≃ (Fin (coins'.eval n) → Bool) :=
      { toFun := fun p => eCoinsEq (eSplit1 (p.1, eSplit2 (p.2.1, p.2.2)))
        invFun := fun r =>
          let a := eSplit1.symm (eCoinsEq.symm r)
          let b := eSplit2.symm a.2
          (a.1, b.1, b.2)
        left_inv := fun ⟨r1, r2, r3⟩ => by simp
        right_inv := fun r => by simp }
    have heCoins_ofFn : ∀ r1 r2 r3,
        List.ofFn (eCoins (r1, r2, r3)) = List.ofFn r1 ++ List.ofFn r2 ++ List.ofFn r3 := by
      intro r1 r2 r3
      change List.ofFn (eCoinsEq (eSplit1 (r1, eSplit2 (r2, r3)))) = _
      rw [heCoinsEq, heSplit1, heSplit2, List.append_assoc]
    have htake_coins : ∀ r1 r2 r3,
        (List.ofFn (eCoins (r1, r2, r3))).take n = List.ofFn r1 ∧
        (((List.ofFn (eCoins (r1, r2, r3))).drop n).take n) = List.ofFn r2 ∧
        (List.ofFn (eCoins (r1, r2, r3))).drop (2 * n) = List.ofFn r3 := by
      intro r1 r2 r3
      rw [heCoins_ofFn]
      have hl1 : (List.ofFn r1).length = n := List.length_ofFn
      have hl2 : (List.ofFn r2).length = n := List.length_ofFn
      refine ⟨?_, ?_, ?_⟩
      · rw [List.append_assoc, List.take_append_of_le_length hl1.ge, List.take_of_length_le hl1.le]
      · rw [List.append_assoc, List.drop_append_of_le_length hl1.ge,
            List.drop_eq_nil_of_le hl1.le, List.nil_append,
            List.take_append_of_le_length hl2.ge, List.take_of_length_le hl2.le]
      · have hl12 : (List.ofFn r1 ++ List.ofFn r2).length = 2 * n := by
          rw [List.length_append, hl1, hl2]; omega
        rw [List.drop_append_of_le_length hl12.ge, List.drop_eq_nil_of_le hl12.le, List.nil_append]
    let modIdx : (Fin n → Bool) → ℕ := fun r1 =>
      (List.ofFn r1).foldl (fun rem b =>
        let rem2 := 2 * rem + cond b 1 0
        if rem2 < n then rem2 else rem2 - n) 0
    have hmodIdx_lt : ∀ r1, modIdx r1 < n := by
      intro r1
      have hf := foldl_mod_eq n hn_pos (List.ofFn r1) 0
      rw [Nat.zero_mod] at hf
      dsimp only [modIdx]
      rw [hf]
      exact Nat.mod_lt _ hn_pos
    let cJ : Fin n → ℕ := fun j => (Finset.univ.filter fun r1 : Fin n → Bool => modIdx r1 = j.val).card
    -- Step 3: Hybrid distinguisher on G₁(U_n) equals ∑ j, (cJ j / 2^n) * hProb j
    have hHybG :
        ((Finset.univ.filter fun s : (Fin n → Bool) × (Fin (coins'.eval n) → Bool) =>
          hybridTest (n, G₁ (List.ofFn s.1), List.ofFn s.2) = true).card : ℚ) /
          (2 : ℚ) ^ (n + coins'.eval n) =
        ∑ j : Fin n, ((cJ j : ℚ) / (2 : ℚ) ^ n) * hProb j.val := by
      have hcard_split :
          (Finset.univ.filter fun s : (Fin n → Bool) × (Fin (coins'.eval n) → Bool) =>
            hybridTest (n, G₁ (List.ofFn s.1), List.ofFn s.2) = true).card =
          ∑ j : Fin n, cJ j * (2 ^ (n - j.val) * hCount j.val) := by
        have hrew : (Finset.univ.filter fun s : (Fin n → Bool) × (Fin (coins'.eval n) → Bool) =>
              hybridTest (n, G₁ (List.ofFn s.1), List.ofFn s.2) = true).card =
            (Finset.univ.filter fun p : (Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool) × (Fin m → Bool) =>
              let j := modIdx p.2.1
              let res := step^[n - j] (List.ofFn p.1, [])
              test (n, (List.ofFn p.2.2.1).take j ++ res.2 ++ res.1, List.ofFn p.2.2.2) = true).card := by
          refine Finset.card_bij
            (fun s _ => (s.1, eCoins.symm s.2)) ?_ ?_ ?_
          · intro ⟨s1, s2⟩ hs
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
            rcases hsym : eCoins.symm s2 with ⟨r1, r2, r3⟩
            have hs2 : s2 = eCoins (r1, r2, r3) := by
              rw [← hsym, eCoins.apply_symm_apply]
            subst hs2
            have ht := htake_coins r1 r2 r3
            dsimp only [hybridTest] at hs
            rw [if_neg (by omega), ht.1, ht.2.1, ht.2.2] at hs
            have hjlt : modIdx r1 < n := hmodIdx_lt r1
            have hsub : n - 1 - modIdx r1 + 1 = n - modIdx r1 := by omega
            have hsp := bmStep_succ_split G₁ hLen (n - 1 - modIdx r1) (List.ofFn s1)
            rw [hsub] at hsp
            have hw : (List.ofFn r2).take (modIdx r1) ++ [(G₁ (List.ofFn s1)).headD false] ++
                (step^[n - 1 - modIdx r1] ((G₁ (List.ofFn s1)).tail, [])).2 ++
                (step^[n - 1 - modIdx r1] ((G₁ (List.ofFn s1)).tail, [])).1 =
                (List.ofFn r2).take (modIdx r1) ++
                (step^[n - modIdx r1] (List.ofFn s1, [])).2 ++
                (step^[n - modIdx r1] (List.ofFn s1, [])).1 := by
              simp only [List.append_assoc] at hsp ⊢
              rw [hsp]
            change test (n, (List.ofFn r2).take (modIdx r1) ++ [(G₁ (List.ofFn s1)).headD false] ++
                (step^[n - 1 - modIdx r1] ((G₁ (List.ofFn s1)).tail, [])).2 ++
                (step^[n - 1 - modIdx r1] ((G₁ (List.ofFn s1)).tail, [])).1,
                List.ofFn r3) = true at hs
            rw [hw] at hs
            exact hs
          · intro ⟨a1, a2⟩ _ ⟨b1, b2⟩ _ h
            dsimp only at h
            rcases Prod.mk.inj h with ⟨rfl, h2⟩
            exact Prod.ext rfl (eCoins.symm.injective h2)
          · intro ⟨s1, r1, r2, r3⟩ hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
            refine ⟨(s1, eCoins (r1, r2, r3)), ?_, by simp⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have ht := htake_coins r1 r2 r3
            dsimp only [hybridTest]
            rw [if_neg (by omega), ht.1, ht.2.1, ht.2.2]
            have hjlt : modIdx r1 < n := hmodIdx_lt r1
            have hsub : n - 1 - modIdx r1 + 1 = n - modIdx r1 := by omega
            have hsp := bmStep_succ_split G₁ hLen (n - 1 - modIdx r1) (List.ofFn s1)
            rw [hsub] at hsp
            have hw : (List.ofFn r2).take (modIdx r1) ++ [(G₁ (List.ofFn s1)).headD false] ++
                (step^[n - 1 - modIdx r1] ((G₁ (List.ofFn s1)).tail, [])).2 ++
                (step^[n - 1 - modIdx r1] ((G₁ (List.ofFn s1)).tail, [])).1 =
                (List.ofFn r2).take (modIdx r1) ++
                (step^[n - modIdx r1] (List.ofFn s1, [])).2 ++
                (step^[n - modIdx r1] (List.ofFn s1, [])).1 := by
              simp only [List.append_assoc] at hsp ⊢
              rw [hsp]
            change test (n, (List.ofFn r2).take (modIdx r1) ++ [(G₁ (List.ofFn s1)).headD false] ++
                (step^[n - 1 - modIdx r1] ((G₁ (List.ofFn s1)).tail, [])).2 ++
                (step^[n - 1 - modIdx r1] ((G₁ (List.ofFn s1)).tail, [])).1,
                List.ofFn r3) = true
            rw [hw]
            exact hp
        rw [hrew]
        -- Partition by j = modIdx p.2.1
        have hpart : ∀ S : Finset ((Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool) × (Fin m → Bool)),
            S.card = ∑ j : Fin n, (S.filter fun p => modIdx p.2.1 = j.val).card := by
          intro S
          rw [← Finset.card_biUnion]
          · congr 1
            ext p
            simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
            constructor
            · intro hp; exact ⟨⟨modIdx p.2.1, hmodIdx_lt p.2.1⟩, hp, rfl⟩
            · rintro ⟨_, hp, _⟩; exact hp
          · intro j₁ _ j₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro p h1 h2
            simp only [Finset.mem_filter] at h1 h2
            exact hne (Fin.ext (h1.2.symm.trans h2.2))
        rw [hpart]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.filter_filter]
        obtain ⟨eP, heP⟩ := fin_append_bij j.val (n - j.val)
        let ePEq : (Fin (j.val + (n - j.val)) → Bool) ≃ (Fin n → Bool) :=
          Equiv.arrowCongr (finCongr (by omega)) (Equiv.refl Bool)
        have hePEq : ∀ f, List.ofFn (ePEq f) = List.ofFn f := by
          intro f; apply List.ext_getElem
          · simp
          · intro i h1 h2; simp [ePEq]
        let ePref : ((Fin j.val → Bool) × (Fin (n - j.val) → Bool)) ≃ (Fin n → Bool) :=
          eP.trans ePEq
        have hePref_take : ∀ u v, (List.ofFn (ePref (u, v))).take j.val = List.ofFn u := by
          intro u v
          dsimp only [ePref, Equiv.trans_apply]
          rw [hePEq, heP]
          have hlu : (List.ofFn u).length = j.val := List.length_ofFn
          rw [List.take_append_of_le_length hlu.ge, List.take_of_length_le hlu.le]
        let A := Finset.univ.filter fun r1 : Fin n → Bool => modIdx r1 = j.val
        let B : Finset (Fin (n - j.val) → Bool) := Finset.univ
        let C := Finset.univ.filter fun u : (Fin j.val → Bool) × (Fin n → Bool) × (Fin m → Bool) =>
          let res := step^[n - j.val] (List.ofFn u.2.1, [])
          test (n, List.ofFn u.1 ++ res.2 ++ res.1, List.ofFn u.2.2) = true
        have hABC : (A ×ˢ (B ×ˢ C)).card = cJ j * (2 ^ (n - j.val) * hCount j.val) := by
          simp [A, B, C, cJ, hCount, Finset.card_product]
        rw [← hABC]
        symm
        refine Finset.card_bij
          (fun t _ => (t.2.2.2.1, t.1, ePref (t.2.2.1, t.2.1), t.2.2.2.2)) ?_ ?_ ?_
        · intro ⟨r1, unused, u1, u2, u3⟩ ht
          simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, A, B, C] at ht ⊢
          refine ⟨?_, ht.1⟩
          rw [ht.1, hePref_take]
          exact ht.2
        · intro ⟨a1, a2, a3, a4, a5⟩ _ ⟨b1, b2, b3, b4, b5⟩ _ h
          dsimp only at h
          rcases Prod.mk.inj h with ⟨h4, hrest⟩
          rcases Prod.mk.inj hrest with ⟨h1, hrest⟩
          rcases Prod.mk.inj hrest with ⟨hpref, h5⟩
          rcases Prod.mk.inj (ePref.injective hpref) with ⟨h3, h2⟩
          subst h1 h2 h3 h4 h5
          rfl
        · intro ⟨s1, r1, r2, r3⟩ hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          let pr := ePref.symm r2
          refine ⟨(r1, pr.2, pr.1, s1, r3), ?_, ?_⟩
          · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, A, B, C]
            refine ⟨hp.2, ?_⟩
            have htk : (List.ofFn r2).take j.val = List.ofFn pr.1 := by
              rw [← hePref_take pr.1 pr.2]
              simp [pr]
            rw [← htk, ← hp.2]
            exact hp.1
          · simp [pr]
      rw [hcard_split, Nat.cast_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      push_cast
      dsimp only [hProb]
      have hexp : n + coins'.eval n = n + (n - j.val) + (j.val + n + m) := by
        rw [hcoins'_eq]; omega
      rw [hexp, pow_add, pow_add]
      field_simp
    -- Step 4: Hybrid distinguisher on U_{n+1} equals ∑ j, (cJ j / 2^n) * hProb (j + 1)
    have hHybU :
        ((Finset.univ.filter fun s : (Fin (n + 1) → Bool) × (Fin (coins'.eval n) → Bool) =>
          hybridTest (n, List.ofFn s.1, List.ofFn s.2) = true).card : ℚ) /
          (2 : ℚ) ^ (n + 1 + coins'.eval n) =
        ∑ j : Fin n, ((cJ j : ℚ) / (2 : ℚ) ^ n) * hProb (j.val + 1) := by
      obtain ⟨eCons, heCons⟩ := fin_cons_bij n
      have hcard_split :
          (Finset.univ.filter fun s : (Fin (n + 1) → Bool) × (Fin (coins'.eval n) → Bool) =>
            hybridTest (n, List.ofFn s.1, List.ofFn s.2) = true).card =
          ∑ j : Fin n, cJ j * (2 ^ (n - j.val) * hCount (j.val + 1)) := by
        have hrew : (Finset.univ.filter fun s : (Fin (n + 1) → Bool) × (Fin (coins'.eval n) → Bool) =>
              hybridTest (n, List.ofFn s.1, List.ofFn s.2) = true).card =
            (Finset.univ.filter fun p : (Bool × (Fin n → Bool)) × (Fin n → Bool) × (Fin n → Bool) × (Fin m → Bool) =>
              let j := modIdx p.2.1
              let res := step^[n - (j + 1)] (List.ofFn p.1.2, [])
              test (n, (List.ofFn p.2.2.1).take j ++ [p.1.1] ++ res.2 ++ res.1, List.ofFn p.2.2.2) = true).card := by
          refine Finset.card_bij
            (fun s _ => (eCons.symm s.1, eCoins.symm s.2)) ?_ ?_ ?_
          · intro ⟨y, s2⟩ hs
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
            rcases hsym1 : eCons.symm y with ⟨b, s1⟩
            rcases hsym2 : eCoins.symm s2 with ⟨r1, r2, r3⟩
            have hy : y = eCons (b, s1) := by rw [← hsym1, eCons.apply_symm_apply]
            have hs2 : s2 = eCoins (r1, r2, r3) := by rw [← hsym2, eCoins.apply_symm_apply]
            subst hy; subst hs2
            have ht := htake_coins r1 r2 r3
            have hc := heCons b s1
            dsimp only [hybridTest] at hs
            rw [if_neg (by omega), ht.1, ht.2.1, ht.2.2, hc.1, hc.2,
                show n - 1 - modIdx r1 = n - (modIdx r1 + 1) by omega] at hs
            exact hs
          · intro ⟨a1, a2⟩ _ ⟨b1, b2⟩ _ h
            exact Prod.ext (eCons.symm.injective (congrArg Prod.fst h))
              (eCoins.symm.injective (congrArg Prod.snd h))
          · intro ⟨⟨b, s1⟩, r1, r2, r3⟩ hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
            refine ⟨(eCons (b, s1), eCoins (r1, r2, r3)), ?_, by simp⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have ht := htake_coins r1 r2 r3
            have hc := heCons b s1
            dsimp only [hybridTest]
            rw [if_neg (by omega), ht.1, ht.2.1, ht.2.2, hc.1, hc.2,
                show n - 1 - modIdx r1 = n - (modIdx r1 + 1) by omega]
            exact hp
        rw [hrew]
        have hpart : ∀ S : Finset ((Bool × (Fin n → Bool)) × (Fin n → Bool) × (Fin n → Bool) × (Fin m → Bool)),
            S.card = ∑ j : Fin n, (S.filter fun p => modIdx p.2.1 = j.val).card := by
          intro S
          rw [← Finset.card_biUnion]
          · congr 1
            ext p
            simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
            constructor
            · intro hp; exact ⟨⟨modIdx p.2.1, hmodIdx_lt p.2.1⟩, hp, rfl⟩
            · rintro ⟨_, hp, _⟩; exact hp
          · intro j₁ _ j₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro p h1 h2
            simp only [Finset.mem_filter] at h1 h2
            exact hne (Fin.ext (h1.2.symm.trans h2.2))
        rw [hpart]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.filter_filter]
        obtain ⟨eP, heP⟩ := fin_append_bij j.val (n - j.val)
        let ePEq : (Fin (j.val + (n - j.val)) → Bool) ≃ (Fin n → Bool) :=
          Equiv.arrowCongr (finCongr (by omega)) (Equiv.refl Bool)
        have hePEq : ∀ f, List.ofFn (ePEq f) = List.ofFn f := by
          intro f; apply List.ext_getElem
          · simp
          · intro i h1 h2; simp [ePEq]
        let ePref : ((Fin j.val → Bool) × (Fin (n - j.val) → Bool)) ≃ (Fin n → Bool) :=
          eP.trans ePEq
        have hePref_take : ∀ u v, (List.ofFn (ePref (u, v))).take j.val = List.ofFn u := by
          intro u v
          dsimp only [ePref, Equiv.trans_apply]
          rw [hePEq, heP]
          have hlu : (List.ofFn u).length = j.val := List.length_ofFn
          rw [List.take_append_of_le_length hlu.ge, List.take_of_length_le hlu.le]
        obtain ⟨eSnoc, heSnoc⟩ := fin_snoc_bij j.val
        let A := Finset.univ.filter fun r1 : Fin n → Bool => modIdx r1 = j.val
        let B : Finset (Fin (n - j.val) → Bool) := Finset.univ
        let C := Finset.univ.filter fun u : (Fin (j.val + 1) → Bool) × (Fin n → Bool) × (Fin m → Bool) =>
          let res := step^[n - (j.val + 1)] (List.ofFn u.2.1, [])
          test (n, List.ofFn u.1 ++ res.2 ++ res.1, List.ofFn u.2.2) = true
        have hABC : (A ×ˢ (B ×ˢ C)).card = cJ j * (2 ^ (n - j.val) * hCount (j.val + 1)) := by
          simp [A, B, C, cJ, hCount, Finset.card_product]
        rw [← hABC]
        symm
        refine Finset.card_bij
          (fun t _ =>
            let sb := eSnoc.symm t.2.2.1
            ((sb.2, t.2.2.2.1), t.1, ePref (sb.1, t.2.1), t.2.2.2.2)) ?_ ?_ ?_
        · intro ⟨r1, unused, u1, u2, u3⟩ ht
          simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, A, B, C] at ht ⊢
          refine ⟨?_, ht.1⟩
          rw [ht.1, hePref_take]
          have hsn : List.ofFn (eSnoc.symm u1).1 ++ [(eSnoc.symm u1).2] = List.ofFn u1 := by
            rw [← heSnoc, eSnoc.apply_symm_apply]
          rw [hsn]
          exact ht.2
        · intro ⟨a1, a2, a3, a4, a5⟩ _ ⟨b1, b2, b3, b4, b5⟩ _ h
          have hp := ePref.injective (congrArg (fun q => q.2.2.1) h)
          have hb : (eSnoc.symm a3).2 = (eSnoc.symm b3).2 := congrArg (fun q => q.1.1) h
          have ha : (eSnoc.symm a3).1 = (eSnoc.symm b3).1 :=
            congrArg (fun x : (Fin j.val → Bool) × (Fin (n - j.val) → Bool) => x.1) hp
          have hu : a3 = b3 := eSnoc.symm.injective (Prod.ext ha hb)
          exact Prod.ext (congrArg (fun q => q.2.1) h)
            (Prod.ext (congrArg Prod.snd hp)
              (Prod.ext hu
                (Prod.ext (congrArg (fun q => q.1.2) h) (congrArg (fun q => q.2.2.2) h))))
        · intro ⟨⟨b, s1⟩, r1, r2, r3⟩ hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          let pr := ePref.symm r2
          refine ⟨(r1, pr.2, eSnoc (pr.1, b), s1, r3), ?_, ?_⟩
          · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, A, B, C]
            refine ⟨hp.2, ?_⟩
            rw [heSnoc]
            have htk : (List.ofFn r2).take j.val = List.ofFn pr.1 := by
              rw [← hePref_take pr.1 pr.2]; simp [pr]
            rw [← htk, ← hp.2]
            exact hp.1
          · simp [pr]
      rw [hcard_split, Nat.cast_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      push_cast
      dsimp only [hProb]
      have hexp : n + 1 + coins'.eval n = n + (n - j.val) + (j.val + 1 + n + m) := by
        rw [hcoins'_eq]; omega
      rw [hexp, pow_add, pow_add]
      field_simp
    -- Step 5: Combine telescoping sum, modulo-bias bound, and G₁ security
    have hProb_bounds : ∀ j : ℕ, 0 ≤ hProb j ∧ hProb j ≤ 1 := by
      intro j
      dsimp only [hProb, hCount]
      refine ⟨by positivity, ?_⟩
      rw [div_le_one (by positivity)]
      have hcard_le : (Finset.univ.filter fun u : (Fin j → Bool) × (Fin n → Bool) × (Fin m → Bool) =>
          let res := step^[n - j] (List.ofFn u.2.1, [])
          test (n, List.ofFn u.1 ++ res.2 ++ res.1, List.ofFn u.2.2) = true).card ≤
          2 ^ (j + n + m) := by
        calc _ ≤ (Finset.univ : Finset ((Fin j → Bool) × (Fin n → Bool) × (Fin m → Bool))).card :=
              Finset.card_filter_le _ _
          _ = 2 ^ (j + n + m) := by
              simp [pow_add, mul_assoc]
      exact_mod_cast hcard_le
    have hbias : ∀ j : Fin n,
        (1 / (n : ℚ) - (cJ j : ℚ) / (2 : ℚ) ^ n) * (hProb j.val - hProb (j.val + 1)) ≤
          1 / (2 : ℚ) ^ n := by
      intro j
      obtain ⟨hlo, hhi⟩ := bits_mod_count_bounds n hn_pos j
      have hdm := Nat.div_add_mod (2 ^ n) n
      have hrm : 2 ^ n % n < n := Nat.mod_lt _ hn_pos
      have hq_le : n * (2 ^ n / n) ≤ 2 ^ n := by omega
      have h2_le : 2 ^ n ≤ n * (2 ^ n / n) + n := by omega
      have hcj_lo : n * (2 ^ n / n) ≤ n * cJ j := Nat.mul_le_mul_left n hlo
      have hcj_hi : n * cJ j ≤ n * (2 ^ n / n) + n := by
        have h1 : n * cJ j ≤ n * (2 ^ n / n + 1) := Nat.mul_le_mul_left n hhi
        linarith [Nat.mul_add n (2 ^ n / n) 1]
      have habs_num : |(2 : ℚ) ^ n - (n : ℚ) * (cJ j : ℚ)| ≤ (n : ℚ) := by
        rw [abs_le]
        have hq1 : ((n : ℚ) * (2 ^ n / n : ℕ)) ≤ (2 : ℚ) ^ n := by exact_mod_cast hq_le
        have hq2 : (2 : ℚ) ^ n ≤ (n : ℚ) * (2 ^ n / n : ℕ) + (n : ℚ) := by exact_mod_cast h2_le
        have hc1 : (n : ℚ) * (2 ^ n / n : ℕ) ≤ (n : ℚ) * (cJ j : ℚ) := by exact_mod_cast hcj_lo
        have hc2 : (n : ℚ) * (cJ j : ℚ) ≤ (n : ℚ) * (2 ^ n / n : ℕ) + (n : ℚ) := by
          exact_mod_cast hcj_hi
        constructor <;> linarith
      have habs_bias : |1 / (n : ℚ) - (cJ j : ℚ) / (2 : ℚ) ^ n| ≤ 1 / (2 : ℚ) ^ n := by
        have hnq : (0 : ℚ) < (n : ℚ) := by positivity
        have h2q : (0 : ℚ) < (2 : ℚ) ^ n := by positivity
        have hsub : 1 / (n : ℚ) - (cJ j : ℚ) / (2 : ℚ) ^ n =
            ((2 : ℚ) ^ n - (n : ℚ) * (cJ j : ℚ)) / ((n : ℚ) * (2 : ℚ) ^ n) := by
          field_simp
        rw [hsub, abs_div, abs_of_pos (mul_pos hnq h2q)]
        rw [div_le_div_iff₀ (mul_pos hnq h2q) h2q]
        nlinarith
      have hdiff_abs : |hProb j.val - hProb (j.val + 1)| ≤ 1 := by
        obtain ⟨h1, h2⟩ := hProb_bounds j.val
        obtain ⟨h3, h4⟩ := hProb_bounds (j.val + 1)
        rw [abs_le]; constructor <;> linarith
      calc (1 / (n : ℚ) - (cJ j : ℚ) / (2 : ℚ) ^ n) * (hProb j.val - hProb (j.val + 1))
          ≤ |(1 / (n : ℚ) - (cJ j : ℚ) / (2 : ℚ) ^ n) * (hProb j.val - hProb (j.val + 1))| :=
            le_abs_self _
        _ = |1 / (n : ℚ) - (cJ j : ℚ) / (2 : ℚ) ^ n| * |hProb j.val - hProb (j.val + 1)| :=
            abs_mul _ _
        _ ≤ (1 / (2 : ℚ) ^ n) * 1 :=
            mul_le_mul habs_bias hdiff_abs (abs_nonneg _) (by positivity)
        _ = 1 / (2 : ℚ) ^ n := mul_one _
    have htele : (1 / (n : ℚ)) * (hProb 0 - hProb n) -
        (∑ j : Fin n, ((cJ j : ℚ) / (2 : ℚ) ^ n) * hProb j.val -
         ∑ j : Fin n, ((cJ j : ℚ) / (2 : ℚ) ^ n) * hProb (j.val + 1)) ≤
        (n : ℚ) / (2 : ℚ) ^ n := by
      rw [← fin_sum_telescope n hProb, Finset.mul_sum, ← Finset.sum_sub_distrib,
          ← Finset.sum_sub_distrib]
      calc ∑ j : Fin n, (1 / (n : ℚ) * (hProb j.val - hProb (j.val + 1)) -
            (((cJ j : ℚ) / (2 : ℚ) ^ n) * hProb j.val -
             ((cJ j : ℚ) / (2 : ℚ) ^ n) * hProb (j.val + 1)))
          = ∑ j : Fin n, (1 / (n : ℚ) - (cJ j : ℚ) / (2 : ℚ) ^ n) *
              (hProb j.val - hProb (j.val + 1)) := by
            apply Finset.sum_congr rfl; intro j _; ring
        _ ≤ ∑ _j : Fin n, (1 / (2 : ℚ) ^ n) := Finset.sum_le_sum (fun j _ => hbias j)
        _ = (n : ℚ) / (2 : ℚ) ^ n := by
            simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    rw [hHybG, hHybU] at hgap
    rw [hP0, hPn]
    have hnq : (0 : ℚ) < (n : ℚ) := by positivity
    have hmain_le : hProb 0 - hProb n ≤
        (n : ℚ) * (∑ j : Fin n, ((cJ j : ℚ) / (2 : ℚ) ^ n) * hProb j.val -
          ∑ j : Fin n, ((cJ j : ℚ) / (2 : ℚ) ^ n) * hProb (j.val + 1)) +
        (n : ℚ) ^ 2 / (2 : ℚ) ^ n := by
      have hmul := mul_le_mul_of_nonneg_left htele hnq.le
      have h1 : (n : ℚ) * (1 / (n : ℚ) * (hProb 0 - hProb n)) = hProb 0 - hProb n := by
        field_simp
      have h2 : (n : ℚ) * ((n : ℚ) / (2 : ℚ) ^ n) = (n : ℚ) ^ 2 / (2 : ℚ) ^ n := by ring
      linarith
    have hterm1 : (n : ℚ) * (∑ j : Fin n, ((cJ j : ℚ) / (2 : ℚ) ^ n) * hProb j.val -
        ∑ j : Fin n, ((cJ j : ℚ) / (2 : ℚ) ^ n) * hProb (j.val + 1)) <
        1 / (4 * (n : ℚ) ^ k) := by
      have h1 : (n : ℚ) * (∑ j : Fin n, ((cJ j : ℚ) / (2 : ℚ) ^ n) * hProb j.val -
          ∑ j : Fin n, ((cJ j : ℚ) / (2 : ℚ) ^ n) * hProb (j.val + 1)) <
          (n : ℚ) * (1 / (2 * (n : ℚ) ^ (k + 2))) :=
        mul_lt_mul_of_pos_left hgap hnq
      have h2 : (n : ℚ) * (1 / (2 * (n : ℚ) ^ (k + 2))) ≤ 1 / (4 * (n : ℚ) ^ k) := by
        have hn2q : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn2
        rw [show (n : ℚ) * (1 / (2 * (n : ℚ) ^ (k + 2))) = 1 / (2 * (n : ℚ) ^ (k + 1)) by
          rw [pow_succ, pow_succ]; field_simp]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        rw [pow_succ]
        nlinarith [pow_pos hnq k]
      exact lt_of_lt_of_le h1 h2
    have hterm2 : (n : ℚ) ^ 2 / (2 : ℚ) ^ n < 1 / (4 * (n : ℚ) ^ k) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      rw [one_mul]
      calc (n : ℚ) ^ 2 * (4 * (n : ℚ) ^ k) = 4 * (n : ℚ) ^ (k + 2) := by
            rw [pow_add]; ring
        _ < (2 : ℚ) ^ n := htail
    have hsum : 1 / (4 * (n : ℚ) ^ k) + 1 / (4 * (n : ℚ) ^ k) = 1 / (2 * (n : ℚ) ^ k) := by ring
    linarith

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R3_H1_R1
