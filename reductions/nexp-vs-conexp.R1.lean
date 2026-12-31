import OMAStatements.S_nexp_vs_conexp

-- Reduction nexp-vs-conexp.R1 of NEXP versus coNEXP
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_nexp_vs_conexp_R1

open OMA.S_nexp_vs_conexp Turing

/- The classical census argument uses the exact number of positive strings at a
   length as advice. See R. Ryan Williams, Some Estimated Likelihoods For
   Computational Complexity, section 2.12, crediting Buhrman, Fortnow and
   Santhanam. Here a filter may give many wrong answers. Count the distinct
   supported guesses after expanding each guess by a polynomial interval.
   One length-only threshold test detects whether this count can increase. -/

/-- A filter for the remaining languages. Read an integer in n+1 bits, low bit
    first. At least one guess is within p(n) below the actual census. At most
    p(n)+1 guesses at or below that census pass. Overestimates are unrestricted. -/
def H1 : Prop :=
  ∀ L : Lang, InNEXP L →
    ¬ (∃ (Q : Type) (_ : Fintype Q) (A : DFA Bool Q), ∀ x, L x ↔ A.eval x ∈ A.accept) →
    (∀ q : Polynomial ℕ, ∃ (n : ℕ) (s : Finset (List Bool)),
      q.eval n < s.card ∧ ∀ z ∈ s, z.length = n ∧ L z) →
    ∃ (R : Lang) (p : Polynomial ℕ), InNEXP R ∧
      ∀ n : ℕ, ∃ D : Finset (List Bool),
        (∀ z, z ∈ D ↔ z.length = n ∧ L z) ∧
        (∃ j, j ≤ D.card ∧ D.card ≤ j+p.eval n ∧
          R (List.ofFn fun i : Fin (n+1) => j.testBit i.val)) ∧
        ∀ u : Finset ℕ, (∀ k ∈ u, k ≤ D.card ∧
          R (List.ofFn fun i : Fin (n+1) => k.testBit i.val)) → u.card ≤ p.eval n+1

/-- Closure for languages with a single truth value per input length. -/
def H2 : Prop :=
  ∀ F : ℕ → Prop, InNEXP (fun x => F x.length) → InNEXP (fun x => ¬ F x.length)

/-- Positive projection. Decode a length and a threshold. Witness enough
    distinct totals by supplying accepted words and accepted lower estimates. -/
def H3 : Prop :=
  ∀ (L R : Lang) (p : Polynomial ℕ), InNEXP L → InNEXP R →
    InNEXP (fun y =>
      let n := (Nat.unpair y.length).1
      let j := (Nat.unpair y.length).2
      ∃ (s : Finset (List Bool)) (u : Finset ℕ),
        (∀ z ∈ s, z.length = n ∧ L z) ∧
        (∀ k ∈ u, k ≤ s.card ∧ ∃ r, r ≤ k ∧ k ≤ r+p.eval n ∧
          R (List.ofFn fun i : Fin (n+1) => r.testBit i.val)) ∧
        j ≤ u.card)

/-- Positive projection with one excluded word and a polynomially bounded
    query to a third language. All three verifier calls require acceptance. -/
def H4 : Prop :=
  ∀ (L R G : Lang) (p q : Polynomial ℕ), InNEXP L → InNEXP R → InNEXP G →
    InNEXP (fun x =>
      ∃ (s : Finset (List Bool)) (u : Finset ℕ),
        (∀ z ∈ s, z.length = x.length ∧ L z) ∧
        (∀ k ∈ u, k ≤ s.card ∧ ∃ r, r ≤ k ∧ k ≤ r+p.eval x.length ∧
          R (List.ofFn fun i : Fin (x.length+1) => r.testBit i.val)) ∧
        x ∉ s ∧ Nat.pair x.length (u.card+1) ≤ q.eval x.length ∧
        G (List.replicate (Nat.pair x.length (u.card+1)) false))

lemma halt_unique {C : Type} (g : C → Option C) {c d d' : C} {k m : ℕ}
    (h : (flip bind g)^[k] (some c) = some d)
    (h' : (flip bind g)^[m] (some c) = some d')
    (hd : g d = none) (hd' : g d' = none) : d = d' := by
  have more {y : C} {t : ℕ} (finish : (flip bind g)^[t] (some c) = some y)
      (stop : g y = none) (u : ℕ) :
      (flip bind g)^[t+1+u] (some c) = none := by
    rw [Nat.add_comm (t+1), Function.iterate_add_apply, Function.iterate_succ_apply', finish]
    change (flip bind g)^[u] (g y) = _
    rw [stop]
    exact Function.iterate_fixed (show (flip bind g) none = none by rfl) _
  rcases lt_trichotomy k m with hl | he | hg
  · obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le hl
    rw [hu, more h hd u] at h'
    contradiction
  · subst m
    exact Option.some.inj (h.symm.trans h')
  · obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le hg
    rw [hu, more h' hd' u] at h
    contradiction

/-- Compile a finite automaton into the exact machine model. Read two bits at
    a time. After the separator, the output is the answer followed by the
    untouched witness, so only the empty witness can give a singleton. -/
lemma realize_dfa {Q : Type} [Fintype Q] (A : DFA Bool Q) (f : Q → Bool) :
    InNEXP (fun x => f (A.eval x) = true) := by
  let M : FinTM2 :=
    { K := Unit, k₀ := (), k₁ := (), Γ := fun _ => Bool,
      Λ := Unit, main := (), σ := Q × Bool, initialState := (A.start,false),
      m := fun _ =>
        .pop () (fun s b => (s.1, b.getD false))
          (.pop () (fun s b =>
            if s.2 == b.getD false then (A.step s.1 s.2,false) else (s.1,true))
            (.branch Prod.snd
              (.push () (fun s => f s.1) (.load (fun _ => (A.start,false)) .halt))
              (.goto (fun _ => ())))) }
  let state (q : Q) (z : List Bool) : M.Cfg :=
    ⟨some (), (q,false), fun _ => z⟩

  have step_dup (q : Q) (b : Bool) (z : List Bool) :
      M.step (state q (b :: b :: z)) = some (state (A.step q b) z) := by
    cases b <;> rfl

  have step_end (q : Q) (w : List Bool) :
      M.step (state q (false :: true :: w)) =
        some (haltList M (f q :: w)) := by
    rfl

  have scan (q : Q) (x w : List Bool) :
      (flip bind M.step)^[x.length+1] (some (state q (pair x w))) =
        some (haltList M (f (A.evalFrom q x) :: w)) := by
    induction x generalizing q with
    | nil => exact step_end q w
    | cons b xs ih =>
      rw [List.length_cons, DFA.evalFrom_cons, Function.iterate_succ_apply]
      change (flip bind M.step)^[xs.length+1]
        (M.step (state q (b :: b :: pair xs w))) = _
      rw [step_dup]
      exact ih (A.step q b)

  have accept_iff (x w : List Bool) :
      AcceptsIn M (Equiv.refl Bool) (Equiv.refl Bool) (pair x w) (2^x.length) ↔
      f (A.eval x) = true ∧ w = [] := by
    change Nonempty (TM2OutputsInTime M (@List.map Bool Bool id (pair x w)) (some [true]) (2^x.length)) ↔ _
    rw [List.map_id (pair x w)]
    have hr : (flip bind M.step)^[x.length+1] (some (initList M (pair x w))) =
        some (haltList M (f (A.eval x) :: w)) := scan A.start x w
    constructor
    · rintro ⟨r⟩
      have ho : (flip bind M.step)^[r.steps] (some (initList M (pair x w))) =
          some (haltList M [true]) := r.evals_in_steps
      have he := halt_unique _ hr ho rfl rfl
      have hx : f (A.eval x) :: w = [true] := congrArg (fun d => d.stk ()) he
      exact List.cons.inj hx
    · rintro ⟨hf,rfl⟩
      rw [hf] at hr
      exact ⟨⟨⟨x.length+1,hr⟩, Nat.lt_two_pow_self⟩⟩
  refine ⟨M,Equiv.refl Bool,Equiv.refl Bool,Polynomial.X,fun _ => inferInstanceAs (Finite Bool),?_⟩
  intro x
  rw [Polynomial.eval_X]
  constructor
  · intro h
    exact ⟨[], Nat.zero_le _, (accept_iff x []).mpr ⟨h,rfl⟩⟩
  · rintro ⟨w, -, hw⟩
    exact ((accept_iff x w).mp hw).1

lemma all_yes : InNEXP (fun _ => True) := by
  let A : DFA Bool Unit := { start := (), step := fun _ _ => (), accept := Set.univ }
  simpa using realize_dfa A (fun _ => true)

/-- Among supported totals choose as many different ones as possible. If the
    omitted word is positive, every proposed total lies strictly below the
    true count. Adjoining the true count then witnesses a larger family. -/
lemma rank_criterion {α : Type} [DecidableEq α] (D : Finset α)
    (C : ℕ → Prop) (hit : C D.card) (allowed : ℕ → Prop)
    (width : ∀ u : Finset ℕ, (∀ k ∈ u, k ≤ D.card ∧ C k) → allowed u.card) (x : α) :
    x ∉ D ↔
      ∃ (s : Finset α) (u : Finset ℕ),
        s ⊆ D ∧ (∀ k ∈ u, k ≤ s.card ∧ C k) ∧ x ∉ s ∧ allowed u.card ∧
        ¬ ∃ (a : Finset α) (v : Finset ℕ), a ⊆ D ∧
          (∀ k ∈ v, k ≤ a.card ∧ C k) ∧ u.card + 1 ≤ v.card := by
  classical
  let ts : Finset ℕ := (Finset.range (D.card+1)).filter C
  have ht (k : ℕ) : k ∈ ts ↔ k ≤ D.card ∧ C k := by simp [ts]
  have ht' := fun k hk => (ht k).mp hk
  constructor
  · intro hx
    refine ⟨D,ts,Finset.Subset.refl _,ht',hx,width ts ht',?_⟩
    rintro ⟨a,v,ha,hv,hbig⟩
    have sub : v ⊆ ts := fun k hk =>
      (ht k).mpr ⟨(hv k hk).1.trans (Finset.card_le_card ha), (hv k hk).2⟩
    exact (Nat.not_succ_le_self _ (hbig.trans (Finset.card_le_card sub)))
  · rintro ⟨s,u,hs,hu,hxs,-,hmax⟩ hx
    have lt : s.card < D.card :=
      Finset.card_lt_card ⟨hs,fun h => hxs (h hx)⟩
    have fresh : D.card ∉ u := fun h => (Nat.not_le_of_lt lt) (hu D.card h).1
    refine hmax ⟨D,insert D.card u,Finset.Subset.refl _,?_,?_⟩
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hm
      · exact ⟨le_rfl,hit⟩
      · exact ⟨(hu k hm).1.trans lt.le,(hu k hm).2⟩
    · rw [Finset.card_insert_of_notMem fresh]

/-- Each supported lower estimate yields at most a+1 corrected values.
    The actual census is one of them, including when it is zero. -/
lemma expand_filter (c a : ℕ) (P : ℕ → Prop)
    (near : ∃ j, j ≤ c ∧ c ≤ j+a ∧ P j)
    (few : ∀ u : Finset ℕ, (∀ j ∈ u, j ≤ c ∧ P j) → u.card ≤ a+1) :
    (∃ j, j ≤ c ∧ c ≤ j+a ∧ P j) ∧
    (∀ v : Finset ℕ, (∀ k ∈ v, k ≤ c ∧ ∃ j, j ≤ k ∧ k ≤ j+a ∧ P j) →
      v.card ≤ (a+1)*(a+1)) := by
  classical
  refine ⟨near, ?_⟩
  intro v hv
  let u := (Finset.range (c+1)).filter P
  have mem (j : ℕ) : j ∈ u ↔ j ≤ c ∧ P j := by simp [u]
  have hu := few u (fun j hj => (mem j).mp hj)
  have hs : v ⊆ (u ×ˢ Finset.range (a+1)).image (fun jd => jd.1 + jd.2) := by
    intro k hk
    obtain ⟨hc,j,hj,hk',hP⟩ := hv k hk
    refine Finset.mem_image.mpr ⟨(j,k-j), Finset.mem_product.mpr ⟨?_,?_⟩,?_⟩
    · exact (mem j).mpr ⟨hj.trans hc,hP⟩
    · exact Finset.mem_range.mpr (by change k-j < a+1; omega)
    · exact Nat.add_sub_of_le hj
  have hn := (Finset.card_le_card hs).trans Finset.card_image_le
  rw [Finset.card_product,Finset.card_range] at hn
  exact hn.trans (Nat.mul_le_mul_right _ hu)

lemma index_bound (p : Polynomial ℕ) :
    ∃ q : Polynomial ℕ, ∀ n j : ℕ, j ≤ (p.eval n+1)*(p.eval n+1) →
      Nat.pair n (j+1) ≤ q.eval n := by
  refine ⟨(Polynomial.X + (p+1)*(p+1) + 1 + 1)^2, ?_⟩
  intro n j hj
  simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_mul]
  apply (Nat.pair_lt_max_add_one_sq n (j+1)).le.trans
  apply Nat.pow_le_pow_left
  omega

/-- In the polynomially sparse case take all guesses. The machine above
    recognizes this filter, and there are at most q(n)+1 supported values. -/
lemma get_filter (h1 : H1) (L : Lang) (hL : InNEXP L)
    (hn : ¬ (∃ (Q : Type) (_ : Fintype Q) (A : DFA Bool Q), ∀ x, L x ↔ A.eval x ∈ A.accept)) :
    ∃ (R : Lang) (p : Polynomial ℕ), InNEXP R ∧
      ∀ n : ℕ, ∃ D : Finset (List Bool),
        (∀ z, z ∈ D ↔ z.length = n ∧ L z) ∧
        (∃ j, j ≤ D.card ∧ D.card ≤ j+p.eval n ∧
          R (List.ofFn fun i : Fin (n+1) => j.testBit i.val)) ∧
        ∀ u : Finset ℕ, (∀ k ∈ u, k ≤ D.card ∧
          R (List.ofFn fun i : Fin (n+1) => k.testBit i.val)) → u.card ≤ p.eval n+1 := by
  classical
  by_cases hu : ∀ q : Polynomial ℕ, ∃ (n : ℕ) (s : Finset (List Bool)),
      q.eval n < s.card ∧ ∀ z ∈ s, z.length = n ∧ L z
  · exact h1 L hL hn hu
  obtain ⟨q,hq⟩ := not_forall.mp hu
  refine ⟨fun _ => True,q,all_yes,?_⟩
  intro n
  let D : Finset (List Bool) :=
    (Finset.univ.image fun a : Fin n → Bool => List.ofFn a).filter L
  have hs (z : List Bool) : z ∈ D ↔ z.length = n ∧ L z := by
    unfold D
    rw [Finset.mem_filter]
    refine and_congr ?_ Iff.rfl
    constructor
    · intro hz
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hz
      exact List.length_ofFn
    · intro hz
      subst n
      exact Finset.mem_image.mpr ⟨z.get,Finset.mem_univ _,List.ofFn_get z⟩
  refine ⟨D,hs,⟨D.card,le_rfl,Nat.le_add_right _ _,trivial⟩,?_⟩
  intro u h
  have hc : D.card ≤ q.eval n := by
    by_contra! hh
    exact hq ⟨n,D,hh,fun z hz => (hs z).mp hz⟩
  have ht : u ⊆ Finset.range (D.card+1) :=
    fun k hk => Finset.mem_range.mpr (Nat.lt_succ_of_le (h k hk).1)
  exact (Finset.card_le_card ht).trans (by rw [Finset.card_range]; omega)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_nexp_vs_conexp.main := by
  intro h1 h2 h3 h4 L hL
  classical
  by_cases hd : (∃ (Q : Type) (_ : Fintype Q) (A : DFA Bool Q), ∀ x, L x ↔ A.eval x ∈ A.accept)
  · obtain ⟨Q,hQ,A,hA⟩ := hd
    let _ : Fintype Q := hQ
    have hr := realize_dfa A (fun q => decide (q ∉ A.accept))
    have he : (fun x => ¬ L x) = (fun x => decide (A.eval x ∉ A.accept) = true) := by
      funext x
      exact propext (by simp [hA x])
    rw [he]
    exact hr
  obtain ⟨R,p,hR,hp⟩ := get_filter h1 L hL hd
  let P (n k : ℕ) := R (List.ofFn fun i : Fin (n+1) => k.testBit i.val)
  let C (n k : ℕ) := ∃ j, j ≤ k ∧ k ≤ j + p.eval n ∧ P n j
  let F (m : ℕ) := ∃ (s : Finset (List Bool)) (u : Finset ℕ),
    (∀ z ∈ s, z.length = (Nat.unpair m).1 ∧ L z) ∧
    (∀ k ∈ u, k ≤ s.card ∧ C (Nat.unpair m).1 k) ∧ (Nat.unpair m).2 ≤ u.card
  have hF : InNEXP (fun y => F y.length) := h3 L R p hL hR
  have hG := h2 F hF
  obtain ⟨q,hq⟩ := index_bound p
  have hB := h4 L R _ p q hL hR hG
  suffices e : (fun x => ¬ L x) = (fun x : List Bool =>
      ∃ (s : Finset (List Bool)) (u : Finset ℕ),
        (∀ z ∈ s, z.length = x.length ∧ L z) ∧
        (∀ k ∈ u, k ≤ s.card ∧ C x.length k) ∧
        x ∉ s ∧ Nat.pair x.length (u.card+1) ≤ q.eval x.length ∧
        ¬ F (List.replicate (Nat.pair x.length (u.card+1)) false).length) by
    rw [e]
    exact hB
  funext x
  apply propext
  obtain ⟨D,hD,hit,hw⟩ := hp x.length
  have sub (s : Finset (List Bool)) :
      (∀ z ∈ s, z.length = x.length ∧ L z) ↔ s ⊆ D :=
    ⟨fun h z hz => (hD z).mpr (h z hz),fun h z hz => (hD z).mp (h hz)⟩
  have mem : L x ↔ x ∈ D := by simp [hD x]
  have hcov := expand_filter D.card (p.eval x.length) (P x.length) hit hw
  rw [mem, rank_criterion D (C x.length) hcov.1
    (fun j => Nat.pair x.length (j+1) ≤ q.eval x.length)
    (fun u hu => hq x.length _ (hcov.2 u hu)) x]
  simp only [F,List.length_replicate,Nat.unpair_pair,sub]

end OMA.R_nexp_vs_conexp_R1
