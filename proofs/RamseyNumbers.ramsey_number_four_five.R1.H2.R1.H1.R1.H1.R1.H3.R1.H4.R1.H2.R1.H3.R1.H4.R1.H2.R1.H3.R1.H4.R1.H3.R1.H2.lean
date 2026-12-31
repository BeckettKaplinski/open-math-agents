import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1

-- Credit: @ordinarybob

/-!
Linear resolution refutation certificate for `RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H3.R1.H4.R1.H2.R1.H3.R1.H4.R1.H3.R1.H2`.
Decomposes `cube2 ++ baseF` via `R45Leaf.split_var` into compact sub-cubes,
each verified independently in the Lean kernel using an 8-ary `OTree` resolution checker.
-/

namespace R45Leaf

private def sat (a : Nat → Bool) (p n : Nat) : Prop :=
  ∃ v, (p.testBit v = true ∧ a v = true) ∨ (n.testBit v = true ∧ a v = false)

private def validCl (a : Nat → Bool) (c : Nat × Nat) : Prop :=
  (c.1 &&& c.2 = 0) ∧ sat a c.1 c.2

private lemma land_comm_local (x y : Nat) : x &&& y = y &&& x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_and, Bool.and_comm]

private lemma lor_comm_local (x y : Nat) : x ||| y = y ||| x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_or, Bool.or_comm]

private lemma testBit_eq_false_of_land_zero {x y : Nat} (h : x &&& y = 0) {v : Nat}
    (hx : x.testBit v = true) : y.testBit v = false := by
  have h0 : (x &&& y).testBit v = false := by rw [h]; simp
  rw [Nat.testBit_and, hx, Bool.true_and] at h0
  exact h0

private lemma exists_pow_two_of_land_pred_zero :
    ∀ d : Nat, d ≠ 0 → d &&& (d - 1) = 0 → ∃ v : Nat, d = 2 ^ v := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd hland
    by_cases h1 : d = 1
    · exact ⟨0, h1⟩
    have hmod : d % 2 = 0 := by
      by_contra hodd
      let k := d / 2
      have hdk : d = 2 * k + 1 := by omega
      have hpred : d - 1 = 2 * k := by omega
      have heq : d &&& (d - 1) = 2 * k := by
        apply Nat.eq_of_testBit_eq
        intro i
        cases i with
        | zero =>
          rw [Nat.testBit_and, hpred]
          simp [Nat.testBit_zero]
        | succ j =>
          rw [Nat.testBit_and, hpred, hdk, Nat.testBit_succ, Nat.testBit_succ]
          have h1' : (2 * k + 1) / 2 = k := by omega
          have h2' : (2 * k) / 2 = k := by omega
          rw [h1', h2', Bool.and_self]
      rw [hland] at heq
      omega
    let k := d / 2
    have hdk : d = 2 * k := by omega
    have hknz : k ≠ 0 := by omega
    have hkland : k &&& (k - 1) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      have hi : (d &&& (d - 1)).testBit (i + 1) = false := by rw [hland]; simp
      rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ] at hi
      have hd1 : d / 2 = k := by omega
      have hd2 : (d - 1) / 2 = k - 1 := by omega
      rw [hd1, hd2] at hi
      rw [Nat.testBit_and, Nat.zero_testBit]
      exact hi
    obtain ⟨v, hv⟩ := ih k (by omega) hknz hkland
    refine ⟨v + 1, ?_⟩
    rw [hdk, hv, pow_succ']

private lemma resDir_sound {a : Nat → Bool} {c1 c2 : Nat × Nat}
    (h1 : validCl a c1) (h2 : validCl a c2)
    (hd2 : c1.2 &&& c2.1 = 0) (hd1ne : c1.1 &&& c2.2 ≠ 0)
    (hpow : (c1.1 &&& c2.2) &&& ((c1.1 &&& c2.2) - 1) = 0) :
    validCl a ((c1.1 ||| c2.1) ^^^ (c1.1 &&& c2.2), (c1.2 ||| c2.2) ^^^ (c1.1 &&& c2.2)) := by
  set d1 := c1.1 &&& c2.2 with hd1def
  obtain ⟨v, hv⟩ := exists_pow_two_of_land_pred_zero d1 hd1ne hpow
  have hdv : ∀ w, d1.testBit w = decide (v = w) := by
    intro w; rw [hv, Nat.testBit_two_pow]
  have hp1v : c1.1.testBit v = true := by
    have h : d1.testBit v = true := by rw [hdv]; simp
    rw [hd1def, Nat.testBit_and, Bool.and_eq_true] at h
    exact h.1
  have hn2v : c2.2.testBit v = true := by
    have h : d1.testBit v = true := by rw [hdv]; simp
    rw [hd1def, Nat.testBit_and, Bool.and_eq_true] at h
    exact h.2
  have hn1v : c1.2.testBit v = false := testBit_eq_false_of_land_zero h1.1 hp1v
  have hp2v : c2.1.testBit v = false := by
    have h0 : (c2.1 &&& c2.2).testBit v = false := by rw [h2.1]; simp
    rw [Nat.testBit_and, hn2v, Bool.and_true] at h0; exact h0
  constructor
  · apply Nat.eq_of_testBit_eq
    intro w
    rw [Nat.zero_testBit, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_xor,
        Nat.testBit_or, Nat.testBit_or, hdv]
    by_cases hvw : v = w
    · subst hvw
      simp [hp1v, hn2v, hn1v, hp2v]
    · simp only [decide_eq_false hvw, Bool.xor_false]
      have h12 : (c1.1 &&& c1.2).testBit w = false := by rw [h1.1]; simp
      have h22 : (c2.1 &&& c2.2).testBit w = false := by rw [h2.1]; simp
      have h12' : (c1.1 &&& c2.2).testBit w = false := by rw [← hd1def, hdv]; simp [hvw]
      have h21' : (c1.2 &&& c2.1).testBit w = false := by rw [hd2]; simp
      rw [Nat.testBit_and] at h12 h22 h12' h21'
      revert h12 h22 h12' h21'
      cases c1.1.testBit w <;> cases c2.1.testBit w <;>
        cases c1.2.testBit w <;> cases c2.2.testBit w <;> simp
  · cases hav : a v
    · obtain ⟨w, hw⟩ := h1.2
      have hne : v ≠ w := by
        rintro rfl
        rcases hw with ⟨_, ha⟩ | ⟨hn, _⟩
        · rw [hav] at ha; cases ha
        · rw [hn1v] at hn; cases hn
      refine ⟨w, ?_⟩
      rcases hw with ⟨hp, ha⟩ | ⟨hn, ha⟩
      · left; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hp]; simp
      · right; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hn]; simp
    · obtain ⟨w, hw⟩ := h2.2
      have hne : v ≠ w := by
        rintro rfl
        rcases hw with ⟨hp, _⟩ | ⟨_, ha⟩
        · rw [hp2v] at hp; cases hp
        · rw [hav] at ha; cases ha
      refine ⟨w, ?_⟩
      rcases hw with ⟨hp, ha⟩ | ⟨hn, ha⟩
      · left; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hp]; simp
      · right; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hn]; simp

private def resStep (p1 n1 p2 n2 : Nat) : Nat × Nat :=
  let d1 := Nat.land p1 n2
  let d2 := Nat.land n1 p2
  match Nat.beq d2 0 with
  | true =>
    match Nat.beq d1 0 with
    | false =>
      match Nat.beq (Nat.land d1 (Nat.sub d1 1)) 0 with
      | true => (Nat.xor (Nat.lor p1 p2) d1, Nat.xor (Nat.lor n1 n2) d1)
      | false => (p1, n1)
    | true => (p1, n1)
  | false =>
    match Nat.beq d1 0 with
    | true =>
      match Nat.beq (Nat.land d2 (Nat.sub d2 1)) 0 with
      | true => (Nat.xor (Nat.lor p1 p2) d2, Nat.xor (Nat.lor n1 n2) d2)
      | false => (p1, n1)
    | false => (p1, n1)

private theorem resStep_sound {a : Nat → Bool} {p1 n1 p2 n2 : Nat}
    (h1 : validCl a (p1, n1)) (h2 : validCl a (p2, n2)) :
    validCl a (resStep p1 n1 p2 n2) := by
  unfold resStep
  dsimp only
  cases he1 : Nat.beq (Nat.land n1 p2) 0 with
  | true =>
    cases he2 : Nat.beq (Nat.land p1 n2) 0 with
    | true => exact h1
    | false =>
      cases he3 : Nat.beq (Nat.land (Nat.land p1 n2) (Nat.sub (Nat.land p1 n2) 1)) 0 with
      | false => exact h1
      | true =>
        exact resDir_sound h1 h2 (Nat.eq_of_beq_eq_true he1)
          (Nat.ne_of_beq_eq_false he2) (Nat.eq_of_beq_eq_true he3)
  | false =>
    cases he2 : Nat.beq (Nat.land p1 n2) 0 with
    | false => exact h1
    | true =>
      cases he3 : Nat.beq (Nat.land (Nat.land n1 p2) (Nat.sub (Nat.land n1 p2) 1)) 0 with
      | false => exact h1
      | true =>
        have hcomm : p2 &&& n1 = n1 &&& p2 := land_comm_local _ _
        have hsym := resDir_sound h2 h1
          (by rw [land_comm_local]; exact Nat.eq_of_beq_eq_true he2)
          (by rw [hcomm]; exact Nat.ne_of_beq_eq_false he1)
          (by rw [hcomm]; exact Nat.eq_of_beq_eq_true he3)
        rw [lor_comm_local p2 p1, lor_comm_local n2 n1, hcomm] at hsym
        exact hsym

private inductive OTree (α : Type) where
  | leaf (v : α)
  | node (c0 c1 c2 c3 c4 c5 c6 c7 : OTree α)

private def OTree.mkD {α : Type} (a : α) : Nat → OTree α
  | 0 => .leaf a
  | d + 1 => let s := OTree.mkD a d; .node s s s s s s s s

private def OTree.get {α : Type} : OTree α → Nat → α
  | .leaf v, _ => v
  | .node c0 c1 c2 c3 c4 c5 c6 c7, k =>
    let k' := Nat.div k 8
    match Nat.mod k 8 with
    | 0 => c0.get k'
    | 1 => c1.get k'
    | 2 => c2.get k'
    | 3 => c3.get k'
    | 4 => c4.get k'
    | 5 => c5.get k'
    | 6 => c6.get k'
    | _ => c7.get k'

private def OTree.set {α : Type} : OTree α → Nat → α → OTree α
  | .leaf _, _, x => .leaf x
  | .node c0 c1 c2 c3 c4 c5 c6 c7, k, x =>
    let k' := Nat.div k 8
    match Nat.mod k 8 with
    | 0 => .node (c0.set k' x) c1 c2 c3 c4 c5 c6 c7
    | 1 => .node c0 (c1.set k' x) c2 c3 c4 c5 c6 c7
    | 2 => .node c0 c1 (c2.set k' x) c3 c4 c5 c6 c7
    | 3 => .node c0 c1 c2 (c3.set k' x) c4 c5 c6 c7
    | 4 => .node c0 c1 c2 c3 (c4.set k' x) c5 c6 c7
    | 5 => .node c0 c1 c2 c3 c4 (c5.set k' x) c6 c7
    | 6 => .node c0 c1 c2 c3 c4 c5 (c6.set k' x) c7
    | _ => .node c0 c1 c2 c3 c4 c5 c6 (c7.set k' x)

private def OTree.All {α : Type} (P : α → Prop) : OTree α → Prop
  | .leaf v => P v
  | .node c0 c1 c2 c3 c4 c5 c6 c7 =>
    c0.All P ∧ c1.All P ∧ c2.All P ∧ c3.All P ∧ c4.All P ∧ c5.All P ∧ c6.All P ∧ c7.All P

private lemma OTree.all_mkD {α : Type} {P : α → Prop} {a : α} (ha : P a) :
    ∀ d, (OTree.mkD a d).All P
  | 0 => ha
  | d + 1 =>
    let h := OTree.all_mkD ha d
    ⟨h, h, h, h, h, h, h, h⟩

private lemma OTree.get_all {α : Type} {P : α → Prop} :
    ∀ (t : OTree α), t.All P → ∀ k, P (t.get k)
  | .leaf v, hv, _ => hv
  | .node c0 c1 c2 c3 c4 c5 c6 c7, ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩, k => by
    unfold OTree.get
    dsimp only
    match Nat.mod k 8 with
    | 0 => exact c0.get_all h0 _
    | 1 => exact c1.get_all h1 _
    | 2 => exact c2.get_all h2 _
    | 3 => exact c3.get_all h3 _
    | 4 => exact c4.get_all h4 _
    | 5 => exact c5.get_all h5 _
    | 6 => exact c6.get_all h6 _
    | _ + 7 => exact c7.get_all h7 _

private lemma OTree.set_all {α : Type} {P : α → Prop} :
    ∀ (t : OTree α), t.All P → ∀ k x, P x → (t.set k x).All P
  | .leaf _, _, _, _, hx => hx
  | .node c0 c1 c2 c3 c4 c5 c6 c7, ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩, k, x, hx => by
    unfold OTree.set
    dsimp only
    match Nat.mod k 8 with
    | 0 => exact ⟨c0.set_all h0 _ _ hx, h1, h2, h3, h4, h5, h6, h7⟩
    | 1 => exact ⟨h0, c1.set_all h1 _ _ hx, h2, h3, h4, h5, h6, h7⟩
    | 2 => exact ⟨h0, h1, c2.set_all h2 _ _ hx, h3, h4, h5, h6, h7⟩
    | 3 => exact ⟨h0, h1, h2, c3.set_all h3 _ _ hx, h4, h5, h6, h7⟩
    | 4 => exact ⟨h0, h1, h2, h3, c4.set_all h4 _ _ hx, h5, h6, h7⟩
    | 5 => exact ⟨h0, h1, h2, h3, h4, c5.set_all h5 _ _ hx, h6, h7⟩
    | 6 => exact ⟨h0, h1, h2, h3, h4, h5, c6.set_all h6 _ _ hx, h7⟩
    | _ + 7 => exact ⟨h0, h1, h2, h3, h4, h5, h6, c7.set_all h7 _ _ hx⟩

private def filterMaskAux {α : Type} : Nat → List α → List α → List α
  | _, [], acc => acc.reverse
  | m, c :: cs, acc =>
    match Nat.beq (Nat.mod m 2) 0 with
    | true => filterMaskAux (Nat.div m 2) cs acc
    | false => filterMaskAux (Nat.div m 2) cs (c :: acc)

private def filterMask {α : Type} (m : Nat) (cs : List α) : List α :=
  filterMaskAux m cs []

private lemma mem_filterMaskAux {α : Type} :
    ∀ (cs acc : List α) (m : Nat) (x : α),
      x ∈ filterMaskAux m cs acc → x ∈ cs ∨ x ∈ acc
  | [], acc, _, x, hx => by
    simp [filterMaskAux] at hx
    exact Or.inr hx
  | c :: cs, acc, m, x, hx => by
    unfold filterMaskAux at hx
    cases h : Nat.beq (Nat.mod m 2) 0
    · rw [h] at hx
      rcases mem_filterMaskAux cs (c :: acc) _ x hx with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem c h1)
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact Or.inl List.mem_cons_self
        · exact Or.inr h3
    · rw [h] at hx
      rcases mem_filterMaskAux cs acc _ x hx with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem c h1)
      · exact Or.inr h2

private lemma mem_filterMask {α : Type} {m : Nat} {cs : List α} {x : α}
    (hx : x ∈ filterMask m cs) : x ∈ cs := by
  rcases mem_filterMaskAux cs [] m x hx with h | h
  · exact h
  · cases h

private def loadTreeAux {α : Type} : OTree α → Nat → List α → OTree α
  | t, _, [] => t
  | t, idx, c :: cs => loadTreeAux (t.set idx c) (idx + 1) cs

private lemma loadTreeAux_all {α : Type} {P : α → Prop} :
    ∀ (cs : List α) (t : OTree α) (idx : Nat),
      t.All P → (∀ c ∈ cs, P c) → (loadTreeAux t idx cs).All P
  | [], _t, _, ht, _ => ht
  | c :: cs, t, idx, ht, hcs =>
    loadTreeAux_all cs (t.set idx c) (idx + 1)
      (t.set_all ht idx c (hcs c List.mem_cons_self))
      (fun x hx => hcs x (List.mem_cons_of_mem c hx))

private def loadTree (depth : Nat) (cs : List (Nat × Nat)) : Option (OTree (Nat × Nat)) :=
  match cs with
  | [] => none
  | c0 :: _ => some (loadTreeAux (OTree.mkD c0 depth) 0 cs)

private lemma loadTree_all {P : (Nat × Nat) → Prop} {depth : Nat} {cs : List (Nat × Nat)}
    {t : OTree (Nat × Nat)} (hcs : ∀ c ∈ cs, P c) (hload : loadTree depth cs = some t) :
    t.All P := by
  cases cs with
  | nil => simp [loadTree] at hload
  | cons c0 rest =>
    simp only [loadTree, Option.some.injEq] at hload
    subst hload
    exact loadTreeAux_all (c0 :: rest) (OTree.mkD c0 depth) 0
      (OTree.all_mkD (hcs c0 List.mem_cons_self) depth) hcs

private def runChain (radix perChunkM1 : Nat) (t : OTree (Nat × Nat))
    (cur rem : Nat) (chunks : List Nat) (p n : Nat) : Nat → ((Nat × Nat) × Nat × Nat × List Nat)
  | 0 => ((p, n), cur, rem, chunks)
  | f + 1 =>
    match rem with
    | 0 =>
      match chunks with
      | [] => ((p, n), 0, 0, [])
      | w :: ws =>
        match Nat.mod w radix with
        | 0 => ((p, n), Nat.div w radix, perChunkM1, ws)
        | sl + 1 =>
          let q := t.get sl
          let r := resStep p n q.1 q.2
          runChain radix perChunkM1 t (Nat.div w radix) perChunkM1 ws r.1 r.2 f
    | r' + 1 =>
      match Nat.mod cur radix with
      | 0 => ((p, n), Nat.div cur radix, r', chunks)
      | sl + 1 =>
        let q := t.get sl
        let r := resStep p n q.1 q.2
        runChain radix perChunkM1 t (Nat.div cur radix) r' chunks r.1 r.2 f

private lemma runChain_sound {a : Nat → Bool} {radix perChunkM1 : Nat}
    {t : OTree (Nat × Nat)} (ht : t.All (validCl a)) :
    ∀ fuel cur rem chunks p n, validCl a (p, n) →
      validCl a (runChain radix perChunkM1 t cur rem chunks p n fuel).1
  | 0, _, _, _, _, _, hacc => hacc
  | f + 1, cur, rem, chunks, p, n, hacc => by
    unfold runChain
    cases rem with
    | zero =>
      cases chunks with
      | nil => exact hacc
      | cons w ws =>
        dsimp only
        cases htok : Nat.mod w radix with
        | zero => exact hacc
        | succ sl =>
          exact runChain_sound ht f _ _ _ _ _ (resStep_sound hacc (t.get_all ht sl))
    | succ r' =>
      dsimp only
      cases htok : Nat.mod cur radix with
      | zero => exact hacc
      | succ sl =>
        exact runChain_sound ht f _ _ _ _ _ (resStep_sound hacc (t.get_all ht sl))

private def runSteps (radix perChunkM1 : Nat) (t : OTree (Nat × Nat))
    (cur rem : Nat) (chunks : List Nat) (steps chainFuel : Nat) : Bool :=
  match steps with
  | 0 => false
  | s + 1 =>
    let (dstTok, cur1, rem1, ch1) :=
      match rem with
      | 0 => match chunks with | [] => (0, 0, 0, []) | w :: ws => (Nat.mod w radix, Nat.div w radix, perChunkM1, ws)
      | r' + 1 => (Nat.mod cur radix, Nat.div cur radix, r', chunks)
    match dstTok with
    | 0 => false
    | dst + 1 =>
      let (firstTok, cur2, rem2, ch2) :=
        match rem1 with
        | 0 => match ch1 with | [] => (0, 0, 0, []) | w :: ws => (Nat.mod w radix, Nat.div w radix, perChunkM1, ws)
        | r' + 1 => (Nat.mod cur1 radix, Nat.div cur1 radix, r', ch1)
      match firstTok with
      | 0 => false
      | h0 + 1 =>
        let q0 := t.get h0
        let res := runChain radix perChunkM1 t cur2 rem2 ch2 q0.1 q0.2 chainFuel
        let (p, n) := res.1
        match Nat.beq p 0, Nat.beq n 0 with
        | true, true => true
        | _, _ =>
          let (cur3, rem3, ch3) := res.2
          runSteps radix perChunkM1 (t.set dst (p, n)) cur3 rem3 ch3 s chainFuel

private theorem runSteps_sound {a : Nat → Bool} {radix perChunkM1 : Nat} :
    ∀ steps t cur rem chunks cf, t.All (validCl a) →
      runSteps radix perChunkM1 t cur rem chunks steps cf = true → False
  | 0, _, _, _, _, _, _, h => by simp [runSteps] at h
  | s + 1, t, cur, rem, chunks, cf, ht, h => by
    unfold runSteps at h
    dsimp only at h
    generalize hst1 : (match rem with
      | 0 => match chunks with | [] => (0, 0, 0, []) | w :: ws => (Nat.mod w radix, Nat.div w radix, perChunkM1, ws)
      | r' + 1 => (Nat.mod cur radix, Nat.div cur radix, r', chunks)) = p1 at h
    rcases p1 with ⟨dstTok, cur1, rem1, ch1⟩
    cases dstTok with
    | zero => cases h
    | succ dst =>
      dsimp only at h
      generalize hst2 : (match rem1 with
        | 0 => match ch1 with | [] => (0, 0, 0, []) | w :: ws => (Nat.mod w radix, Nat.div w radix, perChunkM1, ws)
        | r' + 1 => (Nat.mod cur1 radix, Nat.div cur1 radix, r', ch1)) = p2 at h
      rcases p2 with ⟨firstTok, cur2, rem2, ch2⟩
      cases firstTok with
      | zero => cases h
      | succ h0 =>
        dsimp only at h
        have hcl : validCl a (runChain radix perChunkM1 t cur2 rem2 ch2 (t.get h0).1 (t.get h0).2 cf).1 :=
          runChain_sound ht cf cur2 rem2 ch2 (t.get h0).1 (t.get h0).2 (t.get_all ht h0)
        generalize hres : runChain radix perChunkM1 t cur2 rem2 ch2 (t.get h0).1 (t.get h0).2 cf = res at h hcl
        rcases res with ⟨⟨p, n⟩, cur3, rem3, ch3⟩
        dsimp only at h hcl
        cases hb1 : Nat.beq p 0 <;> cases hb2 : Nat.beq n 0
        · rw [hb1, hb2] at h; exact runSteps_sound s _ cur3 rem3 ch3 cf (t.set_all ht dst (p, n) hcl) h
        · rw [hb1, hb2] at h; exact runSteps_sound s _ cur3 rem3 ch3 cf (t.set_all ht dst (p, n) hcl) h
        · rw [hb1, hb2] at h; exact runSteps_sound s _ cur3 rem3 ch3 cf (t.set_all ht dst (p, n) hcl) h
        · have hc1 : p = 0 := Nat.eq_of_beq_eq_true hb1
          have hc2 : n = 0 := Nat.eq_of_beq_eq_true hb2
          obtain ⟨v, hv⟩ := hcl.2
          rw [hc1, hc2] at hv
          simp at hv

private def checkRef (depth _tokBits tokMask perChunkM1 steps chainFuel fMask : Nat)
    (F : List (Nat × Nat)) (chunks : List Nat) : Bool :=
  match loadTree depth (filterMask fMask F) with
  | none => false
  | some t => runSteps (Nat.add tokMask 1) perChunkM1 t 0 0 chunks steps chainFuel

private theorem checkRef_sound {depth _tokBits tokMask perChunkM1 steps chainFuel fMask : Nat}
    {F : List (Nat × Nat)} {chunks : List Nat}
    (h : checkRef depth _tokBits tokMask perChunkM1 steps chainFuel fMask F chunks = true)
    (a : Nat → Bool) (hF : ∀ cl ∈ F, validCl a cl) : False := by
  unfold checkRef at h
  cases hload : loadTree depth (filterMask fMask F) with
  | none => rw [hload] at h; cases h
  | some t =>
    rw [hload] at h
    exact runSteps_sound steps t 0 0 chunks chainFuel
      (loadTree_all (fun cl hcl => hF cl (mem_filterMask hcl)) hload) h

private lemma testBit_bit_local (v : Nat) : (Nat.shiftLeft 1 v).testBit v = true := by
  change (1 <<< v).testBit v = true
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
  simp

private lemma validCl_pos_unit (a : Nat → Bool) (v : Nat) (hv : a v = true) :
    validCl a (Nat.shiftLeft 1 v, 0) :=
  ⟨Nat.and_zero _, v, Or.inl ⟨testBit_bit_local v, hv⟩⟩

private lemma validCl_neg_unit (a : Nat → Bool) (v : Nat) (hv : a v = false) :
    validCl a (0, Nat.shiftLeft 1 v) :=
  ⟨Nat.zero_and _, v, Or.inr ⟨testBit_bit_local v, hv⟩⟩

private lemma split_var {F : List (Nat × Nat)} {a : Nat → Bool} (v : Nat)
    (hT : (∀ cl ∈ (Nat.shiftLeft 1 v, 0) :: F, validCl a cl) → False)
    (hF : (∀ cl ∈ (0, Nat.shiftLeft 1 v) :: F, validCl a cl) → False)
    (h : ∀ cl ∈ F, validCl a cl) : False := by
  cases hav : a v with
  | true =>
    exact hT (fun cl hcl => by
      rcases List.mem_cons.mp hcl with rfl | hmem
      · exact validCl_pos_unit a v hav
      · exact h cl hmem)
  | false =>
    exact hF (fun cl hcl => by
      rcases List.mem_cons.mp hcl with rfl | hmem
      · exact validCl_neg_unit a v hav
      · exact h cl hmem)

private def eqCl : List (Nat × Nat) → List (Nat × Nat) → Bool
  | [], [] => true
  | (p1, n1) :: r1, (p2, n2) :: r2 =>
    match Nat.beq p1 p2 with
    | false => false
    | true =>
      match Nat.beq n1 n2 with
      | false => false
      | true => eqCl r1 r2
  | _, _ => false

private theorem eqCl_sound : ∀ (l1 l2 : List (Nat × Nat)), eqCl l1 l2 = true → l1 = l2
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [eqCl] at h
  | _ :: _, [], h => by simp [eqCl] at h
  | (p1, n1) :: r1, (p2, n2) :: r2, h => by
    unfold eqCl at h
    cases hp : Nat.beq p1 p2 with
    | false => rw [hp] at h; cases h
    | true =>
      rw [hp] at h
      dsimp only at h
      cases hn : Nat.beq n1 n2 with
      | false => rw [hn] at h; cases h
      | true =>
        rw [hn] at h
        dsimp only at h
        rw [Nat.eq_of_beq_eq_true hp, Nat.eq_of_beq_eq_true hn, eqCl_sound r1 r2 h]

private theorem refute_base_cube {F1 F2 C1 C2 : List (Nat × Nat)} {a : Nat → Bool}
    (heqF : eqCl F1 F2 = true) (heqC : eqCl C1 C2 = true)
    (href : (∀ cl ∈ C2 ++ F2, validCl a cl) → False)
    (hF : ∀ cl ∈ F1, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false))
    (hC : ∀ cl ∈ C1, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)) : False := by
  have h1 : F1 = F2 := eqCl_sound F1 F2 heqF
  have h2 : C1 = C2 := eqCl_sound C1 C2 heqC
  subst h1
  subst h2
  apply href
  intro cl hcl
  rcases List.mem_append.mp hcl with hc | hf
  · exact hC cl hc
  · exact hF cl hf

private def g16Mask : Nat := 0xcb94e332f53ae143a3b6933356490b
private def edgeBit (mask i j : Nat) : Bool := mask.testBit (j * (j - 1) / 2 + i)
private def bit (v : Nat) : Nat := Nat.shiftLeft 1 v
private def cliquesAux (mask : Nat) (c : Bool) : Nat → Nat → Nat → List Nat → List (List Nat)
  | 0, _, _, acc => [acc.reverse]
  | _ + 1, 0, _, _ => []
  | k + 1, rem + 1, start, acc =>
    let withStart :=
      if acc.all (fun prev => edgeBit mask prev start == c) then
        cliquesAux mask c k rem (start + 1) (start :: acc)
      else []
    withStart ++ cliquesAux mask c (k + 1) rem (start + 1) acc
private def rowBits (i : Nat) : List Nat → Nat
  | [] => 0
  | j :: js => Nat.lor (bit (i * 16 + j)) (rowBits i js)
private def crossBits : List Nat → List Nat → Nat
  | [], _ => 0
  | i :: is, T => Nat.lor (rowBits i T) (crossBits is T)
private def ramseyColorClauses (n mask : Nat) (c : Bool) (sizes : List (Nat × Nat)) : List (Nat × Nat) :=
  sizes.flatMap fun (sl, tl) =>
    let ss := cliquesAux mask c sl n 0 []
    let ts := cliquesAux g16Mask c tl 16 0 []
    ss.flatMap fun S =>
      ts.map fun T =>
        let bits := crossBits S T
        if c then (0, bits) else (bits, 0)
private def ramseyClauses (n mask : Nat) : List (Nat × Nat) :=
  ramseyColorClauses n mask true [(1, 3), (2, 2), (3, 1)] ++
  ramseyColorClauses n mask false [(1, 4), (2, 3), (3, 2), (4, 1)]
private def colOrderNat (n : Nat) : List (Nat × Nat) :=
  (List.range 16).flatMap (fun j => (List.range n).map (fun i => (i, j)))
private def getAt (p : List Nat) (i : Nat) : Nat := p.getD i 0
private def diffPairsAux (al ag : List Nat) : List (Nat × Nat) → Nat → List (Nat × Nat)
  | [], _ => []
  | (i, j) :: rest, d =>
    match d with
    | 0 => []
    | d' + 1 =>
      let u := i * 16 + j
      let v := getAt al i * 16 + getAt ag j
      if u == v then diffPairsAux al ag rest (d' + 1)
      else (u, v) :: diffPairsAux al ag rest d'
private def symChainClauses : Option Nat → List (Nat × Nat) → Nat → List (Nat × Nat) × Nat
  | _, [], nv => ([], nv)
  | prev, (u, v) :: rest, nv =>
    let pneg := match prev with | none => 0 | some e => bit e
    let cIneq := (bit u, Nat.lor pneg (bit v))
    match rest with
    | [] => ([cIneq], nv)
    | _ :: _ =>
      let e := nv
      let cEq1 := (bit e, Nat.lor (Nat.lor pneg (bit u)) (bit v))
      let cEq2 := (Nat.lor (Nat.lor (bit u) (bit v)) (bit e), pneg)
      let (more, nv') := symChainClauses (some e) rest (nv + 1)
      (cIneq :: cEq1 :: cEq2 :: more, nv')
private def symClausesAux (n : Nat) (autsL autsG : List (List Nat)) :
    List (Nat × Nat × Nat) → Nat → List (Nat × Nat)
  | [], _ => []
  | (ai, gi, d) :: specs, nv =>
    let al := autsL.getD ai []
    let ag := autsG.getD gi []
    let pairs := diffPairsAux al ag (colOrderNat n) d
    let (cls, nv') := symChainClauses none pairs nv
    cls ++ symClausesAux n autsL autsG specs nv'

private def autsL_g : List (List Nat) := [[0,1,2,3,4,5,6], [0,1,2,3,4,6,5], [0,1,2,3,5,4,6], [0,1,2,3,5,6,4], [0,1,2,3,6,4,5], [0,1,2,3,6,5,4], [0,1,3,2,4,5,6], [0,1,3,2,4,6,5], [0,1,3,2,5,4,6], [0,1,3,2,5,6,4], [0,1,3,2,6,4,5], [0,1,3,2,6,5,4], [0,2,1,3,4,5,6], [0,2,1,3,4,6,5], [0,2,1,3,5,4,6], [0,2,1,3,5,6,4], [0,2,1,3,6,4,5], [0,2,1,3,6,5,4], [0,2,3,1,4,5,6], [0,2,3,1,4,6,5], [0,2,3,1,5,4,6], [0,2,3,1,5,6,4], [0,2,3,1,6,4,5], [0,2,3,1,6,5,4], [0,3,1,2,4,5,6], [0,3,1,2,4,6,5], [0,3,1,2,5,4,6], [0,3,1,2,5,6,4], [0,3,1,2,6,4,5], [0,3,1,2,6,5,4], [0,3,2,1,4,5,6], [0,3,2,1,4,6,5], [0,3,2,1,5,4,6], [0,3,2,1,5,6,4], [0,3,2,1,6,4,5], [0,3,2,1,6,5,4], [1,0,2,3,4,5,6], [1,0,2,3,4,6,5], [1,0,2,3,5,4,6], [1,0,2,3,5,6,4], [1,0,2,3,6,4,5], [1,0,2,3,6,5,4], [1,0,3,2,4,5,6], [1,0,3,2,4,6,5], [1,0,3,2,5,4,6], [1,0,3,2,5,6,4], [1,0,3,2,6,4,5], [1,0,3,2,6,5,4], [1,2,0,3,4,5,6], [1,2,0,3,4,6,5], [1,2,0,3,5,4,6], [1,2,0,3,5,6,4], [1,2,0,3,6,4,5], [1,2,0,3,6,5,4], [1,2,3,0,4,5,6], [1,2,3,0,4,6,5], [1,2,3,0,5,4,6], [1,2,3,0,5,6,4], [1,2,3,0,6,4,5], [1,2,3,0,6,5,4], [1,3,0,2,4,5,6], [1,3,0,2,4,6,5], [1,3,0,2,5,4,6], [1,3,0,2,5,6,4], [1,3,0,2,6,4,5], [1,3,0,2,6,5,4], [1,3,2,0,4,5,6], [1,3,2,0,4,6,5], [1,3,2,0,5,4,6], [1,3,2,0,5,6,4], [1,3,2,0,6,4,5], [1,3,2,0,6,5,4], [2,0,1,3,4,5,6], [2,0,1,3,4,6,5], [2,0,1,3,5,4,6], [2,0,1,3,5,6,4], [2,0,1,3,6,4,5], [2,0,1,3,6,5,4], [2,0,3,1,4,5,6], [2,0,3,1,4,6,5], [2,0,3,1,5,4,6], [2,0,3,1,5,6,4], [2,0,3,1,6,4,5], [2,0,3,1,6,5,4], [2,1,0,3,4,5,6], [2,1,0,3,4,6,5], [2,1,0,3,5,4,6], [2,1,0,3,5,6,4], [2,1,0,3,6,4,5], [2,1,0,3,6,5,4], [2,1,3,0,4,5,6], [2,1,3,0,4,6,5], [2,1,3,0,5,4,6], [2,1,3,0,5,6,4], [2,1,3,0,6,4,5], [2,1,3,0,6,5,4], [2,3,0,1,4,5,6], [2,3,0,1,4,6,5], [2,3,0,1,5,4,6], [2,3,0,1,5,6,4], [2,3,0,1,6,4,5], [2,3,0,1,6,5,4], [2,3,1,0,4,5,6], [2,3,1,0,4,6,5], [2,3,1,0,5,4,6], [2,3,1,0,5,6,4], [2,3,1,0,6,4,5], [2,3,1,0,6,5,4], [3,0,1,2,4,5,6], [3,0,1,2,4,6,5], [3,0,1,2,5,4,6], [3,0,1,2,5,6,4], [3,0,1,2,6,4,5], [3,0,1,2,6,5,4], [3,0,2,1,4,5,6], [3,0,2,1,4,6,5], [3,0,2,1,5,4,6], [3,0,2,1,5,6,4], [3,0,2,1,6,4,5], [3,0,2,1,6,5,4], [3,1,0,2,4,5,6], [3,1,0,2,4,6,5], [3,1,0,2,5,4,6], [3,1,0,2,5,6,4], [3,1,0,2,6,4,5], [3,1,0,2,6,5,4], [3,1,2,0,4,5,6], [3,1,2,0,4,6,5], [3,1,2,0,5,4,6], [3,1,2,0,5,6,4], [3,1,2,0,6,4,5], [3,1,2,0,6,5,4], [3,2,0,1,4,5,6], [3,2,0,1,4,6,5], [3,2,0,1,5,4,6], [3,2,0,1,5,6,4], [3,2,0,1,6,4,5], [3,2,0,1,6,5,4], [3,2,1,0,4,5,6], [3,2,1,0,4,6,5], [3,2,1,0,5,4,6], [3,2,1,0,5,6,4], [3,2,1,0,6,4,5], [3,2,1,0,6,5,4]]
private def autsG_g : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15], [1,5,0,7,2,6,3,4,14,15,11,8,13,10,9,12], [2,0,4,6,7,1,5,3,11,14,13,10,15,12,8,9], [3,7,6,0,5,4,2,1,12,10,9,15,8,14,13,11], [4,2,7,5,3,0,1,6,10,8,12,13,9,15,11,14], [5,6,1,4,0,3,7,2,9,12,8,14,10,11,15,13], [6,3,5,2,1,7,4,0,15,13,14,9,11,8,12,10], [7,4,3,1,6,2,0,5,13,11,15,12,14,9,10,8]]
private def specs_g : List (Nat × Nat × Nat) := [(0,1,12), (0,2,12), (0,3,12), (0,4,12), (0,5,12), (0,6,12), (0,7,12), (1,0,12), (2,0,12), (3,0,12), (4,0,12), (5,0,12), (6,0,12), (7,0,12), (8,0,12), (9,0,12), (10,0,12), (11,0,12), (12,0,12), (13,0,12), (14,0,12), (15,0,12), (16,0,12), (17,0,12), (18,0,12), (19,0,12), (20,0,12), (21,0,12), (22,0,12), (23,0,12), (24,0,12), (25,0,12), (26,0,12), (27,0,12), (28,0,12), (29,0,12), (30,0,12), (31,0,12), (32,0,12), (33,0,12)]
private def localBaseF : List (Nat × Nat) :=
  ramseyClauses 7 507840 ++ symClausesAux 7 autsL_g autsG_g specs_g (7 * 16)
private def localCube : List (Nat × Nat) := [(2 ^ 98, 0), (0, 2 ^ 66), (2 ^ 82, 0), (0, 2 ^ 81), (0, 2 ^ 97), (0, 2 ^ 65), (2 ^ 0, 0), (0, 2 ^ 96), (0, 2 ^ 80), (2 ^ 64, 0), (2 ^ 16, 0), (0, 2 ^ 48), (0, 2 ^ 32)]
private def F_0 : List (Nat × Nat) := localCube ++ localBaseF


private def ch_0_0 : List Nat := [
0x1784d03d5b579ab0ac518febc001ee7b09caec00048144feba001ec7946b1cc7a251a569dcc11eb9,
0x2318f6bb1cc7a1c1e96c5b87a0a22984324dcc76047af400aea318f6bb1ac731e9a969dea6e233,
0x986a609650b2bf002bd058148ce3caf9cd10c458adb55042a0985c6095e062bd002bb2886f7a6be,
0x579fa17abc002c010c456d4757bebb8f412afec1001c9735ceaec4f11c7a6b6c0000431162b6d42a,
0x1eabbb080003c164f2bd002bcaf6c16e23310c0f059c9735ce8c6bb11c441cdaf555e90b89c288a6,
0xaf8701bd850a16a5b1820bec1002c1b0ec47bebbafdcdafc001e8706eac400044115ceb0c008c63d,
0x52bf4d6c5062c6aeec11d6c05b8560ae34af000735bd15aae8d05c0a96eb1800609870a2c5002bb,
0x6f8486b452135c9afc001e875b01ba7ac56a90939aea3252a1616a00c574afc00af034af633b0812,
0x1354cb04004fe390d0894d80fafebe1bd8509545128466cabf001e5afdb89f222298691adf06e880,
0x1d5b810dc97384d11dadafc000d1360623f15843691b86d45cb1c00af8701be3c615b56c03109446,
0x2bab0d410bd65b05efaec6a735b510ec8000691adbab04008f6bbafec350ac1b1e3c289e91cdba,
0xb2c00b0ec9aeec1595640ac2f8eeca7a4a22809c662c900073169a3b2800735bd10eae6e1b5172c9,
0xcac80d2c94d418b31efaedbdab85e17572af000b2d72b29e97a9e82805e9f1a31eacc000751a622,
0xb2400ab9a36f86b16624b20007bebb8f5bd04814b16ae4d45e1741806572afc00af013056bf05ac5,
0x8fca21763c69056b380058ecab2561b2017b200004814b153506019b22c9591721a6cd002ca179ea,
0x8c6c21aec8b400004e31b09711cc1d7a56b7a1872989308591b3c001d469b20138c5711cc1d7a5ea,
0x380fb3acf8e4897aea4a8ed0b46c81e9ba68c53b263e59031afc00b046b14ea18faa00c574b4400,
0x163b2ac97a561ab8286f58528acf00136508188fd8261c4305c1e089b558070b3800afecd8f536,
0x7582ca3591a32bf002bc0d6bfb0ece7bebb735bd10eae6d45daf000b06ce05812052cf1e8756eace,
0x1ec5d179857b6550c493280198d253646c608ebf002c310dcb6d4932805d799a1a38340d43f5467f,
0x615f07b42824ca04fa7c11a4108825b1ac6001ee7bdecaec987363d05812052bf4fc34159bd4d5a4,
0x802ce00218aae18002c6265850a13e11945088255ba335a82a1e86f8d1ad1584f73ac6001bd1ec7c,
0x614284face6eac11e873586ce00053151be1f07d7c19824c2a79a3440d0c2fc319fc4d9961849d26,
0xc6d0585651e82a9a67849d249c61a7f9312e11a45a06458001ad0a9a67249cdc9c6d000097265eb,
0x8f85945800b1ace6f47b1f1857c1ed0a093a913e79aa3119034306f75a6e8604d3f9b5a86a05a8bf,
0x60c5324dbe7c07cb380058d5fb2821586c6000162f812052ba8e535458751a6cb58eca584170a224,
0xa48596a1ce15ad20001307ac28ce31508731ac54a516b6a291a4ad0000751c069796c604c1e8cd42,
0x6e831a8574a82d2002d209431b45608906f16694585cea4456a49a8b44008c4731ae945ac17a4624,
0xb916001168f53625c990380f8f185b39eba92a3b42d2b467c8ce221f425b05be51448458001eac2,
0xb0a341f5b8145fa9b05eb4000458340d6ba8f4972663c0567bb0a318cc73ae6946c470a4a915a96c,
0xb4415b0ac20013603818616ce8fdb510ece002c78ce3c056d10000f0b42e4d9855dc340d415ab9ca,
0xb40991edcd6f4430d5b8458008f1850d028b2961b40001d47a6eace0023d50897266d0b38340d63c,
0x8aa3a85456ec4b0fdceafc0004d710763f61c3e07942af000af295afd16b0ec1b081604814b3963,
0x264a25c5e9074738fd82160178cabf000359f0a67c080af13f88a39b2c150386b225eb5cd77a92a0,
0x7c1d12d6e1c069696d10013f8f013264a27a4735745a6a4695cc1e07d87b0800afd360393f8f013,
0x998006a5ab178519b2d4000701a5a5b4c000b4335083e73a3f15c4b0c232530730856cb480061e3e,
0x4c154febf002bf03d360d6c2056d28f977b445712eae8e489b4deba907da8e66b506b5cdbba82a1,
0xe43baea3daee661d47aafd73a82c207c1e61d160013f8e40e225367aea4a8ea16ec3f15dceb0800,
0x9c4b43ee72b5000739cc1603e6e45a179ea2647b5dad20004b139454f820b440007c1e61e6600116,
0xfaa1726a31f2a47b6d6001b91685e7a87b1f1ca7c09379d034326e860feb51279465625ed500200,
0x5b87ca81eda86a4a8ed7000751e973a82664fe390395d4d6d215c4b13ad14f82d081875dd460b2d5,
0xb9878f9775785712c4e6e53e1682069d461ac2cb56d50003e73a3f15c4b1393e72420518330b177,
0x73a3e16033892d5002d8b56d188ad21ad5db5400b5ed5b54005cd6e1cc6b5a9a709c3d892d80002d,
0x7a5ea2885e5daaeb68005b03061982266da0015d59c5a090205b2d90013f8e40e4d6d51a6cbb4c4b,
0x5aa3f09c586ae2e156d500069b4da912dce730586ac495040eb68731695db680069edaa4692a5295,
0x15dceb4400038305785e176d19981d5bad100135b4857b45b9b5ed1002d6b5666b69735b8731ac1d,
0x6101d2822b141a40f9ce76048b4800382d57bebb61ad14fe66075415b86a1755b03d511419f6ac3e,
0x264a21cde9b4800b4a336e00f131b1b54701cde75745db48007bebb17576abad500075171eeaed86,
0x262da002d85cc7ab5c00999735b81d61abb1cc7a6c5b8132d60013f8f26625141b49735b81d61abb,
0x818f24edb002d7a82da6d44c1413e6c234080731bc3059d870a6db0003ea85cea8c4ea91c97b5eb,
0x6c4731695d45800b5935b6dee7bdecaed865d830aba34178506d62b6dc3eb682c139c9a813e26184,
0x6122b2804c73dd1a347ba317663c19b44004583c37c380eabfaead19eed203adbb54751a5b86a44c,
0x38301355e9a05d169eab6c0011443509dfb1ec7001c7745cf11ad20003c0e03a71e392898607c1d,
0x270a2b6c35af53603a3c601982f01d3263f6461a158b835634818c1b4400b4ac78fdc9760468f1df,
0xf1368f40e03c8d2963c6f0a2ab9f0170a7962db0027b29c8e259f0799034328e9ba18b463d268a6,
0xb74008f49a234a5745c78e4a27c1e929e9396692a45936080f0b81d4d94256c3e1745c9b2dc00035,
0x234a2609c67a691a4e92b7c0056c5d1726c5c4580f8556ae381a47b7a85a5c2300cede0009f29584,
0x38a378d8332ec000f8558e27e8dc7b288336113722c4e71ae00023cb7c1f07541b76deb78006189a,
0x2ec00b7c1d0c15b1745c9b171160c0b823b22c9297dcf79c6912d034326e860cc848d736a0c2ee06,
0x171761edea7205a131b6b800071c8d2388b671caa82a19b00061adf235c784800b74bb71c8d22d84,
0x236392f2de2ecbd2ec005d984ab87b22c5d171ea7185a131b6b8400a801f0602fa86395788d22c5d,
0x84a6cb82dd2ec0e03c194fc1d5444c7458422c92719cf26de663e8ea328d2ec002688d745d1002e1,
0x7a4a7a4e6ba49da72435150514d9426840f0605d1725a2ec00afe390e88d8f6d1002d10e43bb6edc,
0x6017f28a917c1e929e939ae92151c96d451b7000a88bb04c15b44380e63d2688d295805fca2a45f0,
0x1b9eab1c000d5360380fb7013a1e7ba20a725a897c1e62889c8f1f76606e075ea8fc5e159a47dc00,
0x5fd80a44a27c1e929e9376a927dc009eca7259f0798a2272c78fdc9760468f1df038301355e9a05e,
0x6dede0009a234a58e413b1edf84ad20ec969eedc0001f0756eb1c000e0398f49a234a57dec704c15,
0x7a85e2ec008f5860eabfb1d3f8e40e0c08e22d3557a567b5eb261e816873b79c97203eb80001304e,
0x98285c1f7000bb7dee02688db7239718350f0136f136b1eae03adf849820ee9105e7ba48a7a4e55,
0x6f5359a5cbabadca885da86a060c7b7a981168737dedc001ed7ac98201f8168737dd9560418b7000,
0xd43f544265fc9b799d6a3a8db7c006f5a11ec5d7a97f79c5a1bdf7b7c00aea390e83b0d08d2388b,
0x60026a44a27c1e929e939ae92769c90d443159a18a85ab80007344510dcb22c9227d886028cb7c34,
0x68dea16916001cdb7c4510db545800458bb05812052dc0e039b81cdb7c4510db52ec002688d2957f,
0x7a83fb2adf001ba6d4775bd63a5ac1a5deca669ab7000b70380e5162688d2957f9f0260d56f1dc79,
0xb80001d9ef79c69b2d63b36d0242d0000380e6c3b70767bde71a69057d63a3e8c1ded0a34906b9ad,
0x1e6c97bee00007b1f1857b4281f6531dc7916a697bd615acbfb82e0002ab866190010a49e1f9c4dc,
0x7ae70a92a3a86a0b2499616c636d0a85916002c5b3419889721aec968ec9001bdabae0b141806572,
0x61c195c9741dec9002c61ad745cc31b2400058be0481445adfaea390e83b0d2d04d6dcb8089499ec,
0xb71ba6d54203c2d1dc434d977614341edb97244db24004fe390d0894d5ec7ac0fa92dca8ea1a82c9,
0x58d5f1de8c08a8d61dae6b4180fd36b7c004fc344d40f88ac6b2185266c8000390ed3fb4000b26c3,
0xe03a4fec80023db24767bde71a690a3ec8b0d42b7c0f0b57761d85ab87b251ea9ec5a0c964b2000,
0x8f141b24767bde71a6d3240956a448125ea7385a0faae715c500173b1c7761e2f5c833b2400b42c8,
0x5c827af0001d9ef79dea1a4941cebc169a96a853161ceaf000ab95d7d00f226bc6f2bc0003c0e03a,
0x8f18325c347eabd1f6336f85371400b1d6e5c8276096a25c737b2c90003b8f099af173b1d6e1dd82,
0xb2000509360d43e8fdceb1c481d9afaf000b2013999c58f542b0ebc9ee311dec91d9ef79c73251ea,
0xaf03c0e03ab21735b877a59a96d86ba5deca669aaf0001d9ef79c69b4da91dd5d169ea69c9011dcc,
0x822c9001b6132c9a82da6e43f739c915e330b5771edca99c7db2400b616e7b296a6a97a66c900266,
0x1dc6b6a6c2002c26eac20003c37c380e935b24771e55d7bde7169ea241cc139a76c50a3821f3e8fb,
0x2c98f5360d035b0839b0e316e07710db90f5b17247325decb08008e4897b1ebb5ea4a82a3a86c2,
0x1c50540eaf2c21d9ef79ec90f0380eac8714004d8340d6c80e67b8c5b82507310dcc6c5af11ec9,
0x609946042fb0800af23d236395fe91a49c972045af0000e03a8e6d12358495aa01dc73a86de722bc,
0x9629de6b08001daa279c91258927aa93af0139ec390ee6c256c2a4692721c6a848da8184af000,
0x3803b8f6567b61f0f0df1dd346a617424b2802c900013b1e7b618392688d295c6609f9a4693a4ac8,
0x1846586516716bcb0ac8b24380e63d2688d2957f7e691a4e9272443115b52ec00b46399ec8d22d28,
0xa4a937a5e827092796c80000e05d64af00079dea24a93a49c9720457140041d1087916000bb41d10,
0x6dac8001ed26ca97a1da1683d6aade1b2c9000388f49a234a55fe917146d1e2bc4d9750d6ae7685d,
0x24a2a79c78b2400b22392348b8f5866103c0eaa0061355f2aeb26a21745c9b2a179c90721ea1305a,
0x7a892a4e92a45826041fb44000f0380ea6c8481d07edd9180fb849a744a2131e9a4e92a459460430,
0xa463ab6000ab9f17c8922889c8f1ca038459263f07649001c6b446d176ae6f1f20d0a29b2d7001e7,
0x7209c249e5a2400a8ac98f49a234a5b5e88a26d8176ae925f20d09caf65c668430763f92400716d1,
0xa4ed7a469272443115b4a2456a24006081d07d6d64830249947949cb5c007a5e827092796c9001db,
0x741fb75da91ad11300f1b4784e9aa0f6d80008db25c6a4ed1a4878a46d7b60000e23d26ad81e2c9,
0x72c8b2489f5fde7918261b4780d6bc4ea8900012a1e49b6289924002449b79ada002d88f5860f03a,
0x2a45a64ebc7dc6cb60000e289234a5b257f6329309a9128a92715db72478158518aad8001cd10c45,
0x8e6ba2348b0e8346f5cbabaa11745ca81ea6045a0996fb7c00b6239ae88d22c3a0d1bd7b5e84d6ae,
0x6b83f149a0a2400b0ada926c805814b62a2b7c38a248d2957f91a910d5c51b478176bcaba7592400,
0x6dadf000787a85a1cec861d6808ad8000180bd58b20000581457d63a307879deaa405a1ce8fa35ad,
0x60987af02255ee1001e77a894a4c73b7d828e8184d8340f5cc6b447b8000a46bca4936724340d443,
0xb80001b06d7bedf002bb1d469a2542b62e1175e77aae0a4edf608180bd36650342889372a89002c8,
0x66e4000346a83f0f5c9b8c0005814b1563590190b2e0b86ba4d434b88000e043b02e10013a8a834,
0x15855c2408d41b9800b8ae4b9438b0e3d4da890d1b46e4430f5c9b8800b8d35b940003abc59182,
0x92890003467d9e12ad800038b0ed80d1bd6fa896ec4f725c81589397a89002e603941b6018b16d8,
0xa6220003e0fd426ec2d1ea228880056157092e2002e21e1e77a9ef1cc5aaba89b613fae80e56958,
0x59e200a4485ddca1f0937c2220023d8888988800172d369c47b9c007ac937c07c5de228fc3059562,
0x8804f089be60c7c24df0888006a13e12821882e70013fae9cc039350d6e216ae78884e4f9a70807a,
0x4613c4d895be0887c60df024ee800142060225a1691eae70023988834b61351680e616e7119a6,
0xb9c285847316aae6f489970438fdae060465025c001615887a1d42a6eee853c596f87c7c1ed24d61,
0x7c07c5dc2d0896057c291e9625a02f584008e2bd4daae0505a8f18558428584000380f8f18560034,
0x8fc7c0c1775942d0882957d4f1e84789a220007879def242220e2c3971610d23cb99ca0505a24d42,
0x5ddca1f0937c22200038b0d368883588800799e52625c0023d50899aec978f1cc729e59909310df0,
0x13503abc6153e119a68804f089be60c7c24df0b98008f1cc0500e889356a83d4f820582200a448,
0x1bd6fabb25c7a1d6506ec2a13d50ba4008f542aec970887a1d5eb899bb24c467c14f1f0596fae8,
0xb9ac3af2384daae1f0147c16324c5c7b5610000eaf16458d850663f15ae8ba6ae1f05c7c1ed24ebc,
0x8f542af40eaeec360ed824df01f1be14c48699a513c5c1e94f5d01788800a2561970908883a0d2bd,
0x9fabc002ae1f05c7c1ed24e89002228f1cc03a384daae1f03c0e1f024dca7b448171a5888000e936,
0x13abc8ed4024c207c1ee1f1770a5671cc7a69d400003e1223f69430076895dabb25c757ae7824c50,
0x695a70025c242220d0358f1cc039408f542aeec3121a66943da247a1d577899740803353d4000038,
0xe2e31e1e77bdeaa407316a8f8883f0f9a65068d03a8c569a7001ce7244e8880050ac30f9ceb0048,
0x22660b98008ed4103a38ababc24de71e05d6a9b414abc001e97b85a6a5aa1d4526d2bc000340d5a7,
0x85671cc7a7a9a91e2bc0000e03e3c25095919f071080ba40079de51e2e66181d8a93a03ae80009c,
0x6f9db2029264e91ba000ba455126c0696e80003c0e03a88abc155ab14ae8ba53a0758761982aec29,
0x9c1960aea001a59f048201beba4008f0a27c1e9a4ee879de51e2e615454b01a9ba000252e814c54,
0x8f9abb98529e01d608215a478176ea2ec001d47a5d2ec0001905d82bac009f2e9299f0ba4005c96d,
0xbb4150e182712fce045a49b7d6104a66501a7af1368f542af40eaeec3ba2d8baeecba453151ce,
0x999648802261c2c0c93a9240003961584001785a7a9a7002eab926658400100e63c9ab3a4f584540,
0x50154eabcba18761982086bb59c7a584000c01d596e80002c09d82af000925725b42c09d8292400,
0x3a0f487aed002490c2e85962599820bb1817b8a0bb40061d8660821aed671ea490019e171a758649,
0x481d926f0000160b576bb2bbbbc00af22a545a70ceae5deee00014056edaf22b895054382009150,
0xbb400584340fc3d772edbc6f2baeee58400bc2ef03ef2002ae1f480171edbc4005deefbbc0052151,
0xbceaebc45c69dda5b44f0f4224eef4002ed0e8344e9c304c899daf30022a545a705a755d83d295d1,
0x69dda0f53a4f2e80eade6087a08167bd400baebc9e225bd01405420091944e89c0f57676af1bd000,
0xbcd640741261982295d1b2691a4e92bcc000501503a7b4150ebd576295e1b98e83d21ebd400abaf1,
0xabaf1171a7769645c81207d8660ac9a4693a4af6002f30d03d768a55d81604948bcc00679c1171a7,
0x3ef704964521a7b6161002eab619e521510fc1d91d86296f70005c69eea5901f04d86918a5ba800,
0x255d8398f2842f40010543a71bcc009e1510d1a070c402725e97800501a669442586c2bd2f5bdaf3,
0x6109222df1ba800296dd61818bd40004964595a70aa5e1044239cf310e7f2a6462fef39ae5d0d243,
0xbd164ab9a7bd00003eebbaa7cbd412bd164ab9a7ba800bdaf4baaf5918bf04ef3595607d5f408c9c,
0x2f4bd976234a55d5da04ed19ed3c1e0340f630bd000abaf669d6404d3c0d1b68c042bd80005812,
0x28a937a6f60027bb8105438e73ce1cbdc005d88d2957576813b467b4f0784150e0d22a39cf3872f6,
0x1eaf9002ae69ef75bcbf0c831bc6f391d70116cebe000bdaae69ef704c3261982234a5a458076a92,
0x4af85d48d22de3116f969d595602360efa2a64691c32560007c1e6256fa002f75bcbf0c6f35c269,
0x271e139cf387158001a7b5d7fa4692a4deab245db5c00b445db5ec9a4693a4ad7002eabd2bcbd816,
0xbe0001eaec59c22bd000af03354eea000e73ce1cb5c00b0958050159ee454150e234a576ad7ab9f2,
0xbe07abed7761ef10c1da7843d271ad9f840bec00baaf4bec006d9ac69c7879deaa4073a3d5aa368c,
0x398f2846fe002ec92418bf4004f034be2eebb2490bc1f596fc000140540e9ed3c9150543834aeed7,
0x3ca10bfc009ed0543ad7bf81604ac554c2baf165bf800916bbbf00fbae46299e91ce323a4f5bf5ac,
0x9a584108a055a7c1107a9f65e00016b143259165581a70a825ab9f4979857d4e73cc432709575ce6,
0xc83161efe002fbbf8bf04ef3bfe5e0c83161e5e001645956069c23096ae7d17761df503c2b2725e,
0xbb841bff018d15b0bda75ba791749479eee0010543ad7c04008d15b0bc5c5bb000018760829bfc00,
0x10f018de320bc2bc080f8cc7a7babb6109375ce63ca10c08004f15b0d1a78c302002ebaf2fe4f034,
0x581671ce877a68829a8a7da8bc0800c0b038ad5303efcb81ef1e2fc0002b07565c0c001044239cf3,
0xbc25ab9855dc9403de57c4899e9841c9e92827c1ea7d11156109a154434bb80061d8292586086bb,
0x5966655444bf301c12ecbe2f8001ef6dc78c10008d22b106fc002eec0b03bf0bf04ef359165581a7,
0xd2f8af2ff0c2fcc0678ba977ab9a76daf1171b411444773040f47a9e9ad270409faee00302ba030,
0x6916e0d075551eeaec449f4286049375ce63ca10bf000baebcbf95310701c0171be000bb8150393c,
0xbf0bf096f361494795f122702685510d158000e73cc4375ce63ca10c080054c41108e73cc43c0571,
0x585510a82b6189c298a277e5e0000fbbd61001610e15897aee05812052c5be16559160c0c2f69eae,
0x3ce10bb8006e25e8af03b1586aec701beec6d5e8a82a4a86a39780004c15595641b9a77a6ae68434,
0x9ede104c15595641b9a77a6ae6849c0d2fc0582a5465e001865db0303d51bf0003a4f5846ef000e7,
0x5432bf831c10348a9511b8167a58627158001a14eda7171706d46f111e89d88bc100097a7f29ca9,
0x22b05432618165443a0d1d66868d1728c7b59127e5e0015818103432ee6e2ef97aebaf2788ac13,
0x61816048140a9621bc6ec105c68434521b70e044759e4a349fa3191c10006d5ed22c9f9da4711704,
0x7bb05001034306f1baef9b9eeaedec464987583ab7b05002da2449a26c6040d0ca39b8bbe5e0b027,
0xead652305000120a9628d0e83d04086673c165c2518049e1e2e8b64c6173a5a60e0dd6b6051cd19,
0xc18006e22b9ec2c09d870cd4fc141461abb1e8758c5730e2d608940517050030561abb1e8758c438,
0x7b4e63caa0a8aefa85e2c1c000b02761d860cebb25d4fc193c0d03d780476b1ad1eb070003a139e0,
0xaec97c1b086b2891e9ad0f44f70b090004611de0c20000500ec1e784e897260345d9f0a24936b184,
0xc2c987b1c21cc4f6b5c2001f07b493c2c00522790e078168727be801d4456ec3d680e63caefc2800,
0xc1460972902428fc1d850cc2954d4f0b309618120a962709ac57e8da31c200289c283a0d0466805c,
0x182f3971ac2fe90240e63c940a3eef9b838a367f4628c1f098705600d012999e055448c1000c12fe,
0x99838892240025c242895870754c130556061425c1c00c0d87c1586bd2bbc1c000482a59705001b8,
0xbbb040009126b028900070a24b689b40d0c9feef70800c130740d0cbbe7f261ec9e07a1d7055d232,
0x3df256cc42acb62ded781927aaf0a002ee2b8af336d780a014c4ab814ab000e63caeec1c0040d0c,
0xa5aa056d83039580018761430c30008de7f8a07c2602408dec615831cc7a0942124daf5ae7b5a85d,
0xc05ab9bc38374438930497090c1dadc2afe8d30c0ce331e9eeaedec24e9a261ed79299a885ca5ea1,
0x9fb0c89228090235257404b0a002fe0a43353e24001ee7b1ef24c981a9ed70800561c21044239cf3,
0x5b83404c255267d1122e0006bbb1ad058120e03a5230d0025c241c21a46bc2dad260380e84c7ac93,
0xcd6e5c0698b8008de28090238b8691adad5d0380e8125262e001ec7be9a1aa995ca2ea5da7a59a4,
0x1ad86c2c2a26234c23063a0f46b4e93d617be00010442c1307c2a2ebfaebaf2ff8d15bbe0300bda7,
0x7babb7b1ef618981a82a7b5b58d0a015647be0001ac6f5b02a61a3126497c1b090025c251c2c2469,
0x8dd6c100552fcdc61499241bf75c340e1486fc0036cdc820dc002fe8ae7baf0270b1870ce24be309,
0x85dbf00103432189baef9fc7c261617b2781a46b1bcfe429b57ae72a92a3a86a05d0be048140a826,
0xc24003a0f485e72001bf971c21a46b6d70b262787aea424ea3a86a05d0140aa7e3a0f41030d3a4f5,
0x1459dc3837669c28b62de71826172b91a464b07f70a002ef2b8af80671465318170a001eb79493,
0xc36616b6371030a000e93d6728d27e2ff0922661398f2bbe610030a9842525585984000e03abc30d,
0x154df0ea19761dc8c10a0542087e7b5fd1244d2784e1e3c0b6800aa462053c000058120502a0997f,
0x59d770ac1da82aebc6a169ea3a91e87acf03a4f59ca7e2727a0e1380f43f772fd002378c8e83d040,
0x5443468da75c82f061384ec44c3800bb27a0bca29fb0e000380eaf28aaae69f0d0030abf6f4926ec,
0x570dc3a326b416b1440546370d02f68d7269efd000e93d672c3825894e63caefc380061d85c3816,
0x685a7c28009e81604ac5c29535443468da75c1727dc250bd7f8966110237984001a46b6d6fd8ac13,
0x24c956158308b0e00237c382b0aa49c3800c2a490bd7269eae691610d151c380005ac55442f0d172,
0xbbf120007269db26903dc44005daae69f0f0d1394e0251127dc40006def01130f0030e100558a1d7,
0x8d1382fcdd115d7c4cb62de71826172b91a464b07f4b0002ef2b8af8060046509816abc4c00398f2,
0x9870e3a4f59cb115ca66c48b09242f06234c402d6167d2544475d380fcb0000162fac5c3c2f06034,
0x9253c5d8300d03eabaf18d1a73a0f4101b78667375c4446919255d249d24879fe2d9312aa052c000,
0x925a70742bb7a307703f155382c0000501503a495d830abaf18d1a7156de77261000b00501503afb,
0x584000e03a8c1491b81204deab586a92400bf5eeaedec7bc6a6d4b00e03a986f0bcb0d03c16abaf1,
0x701a9ef984008dd610582a5470a0d05c68561002321aebb7bd861a82b0bd7269eae691610d151,
0xaed860c2373a0f410273bc24900249584e83d04015673bc06f7a5e8464a076161001eeaed1975ef0,
0x918651abbaf8481bde07a49c2c00010055518240815e5b1a71bebbb7976772f1770008c93c1ac3e,
0x2c229d034327fbbd46002df8b9b8be1bf2c103432ef9ba616d5610501503a490e03ab59dc8dc30,
0xc1da60a92a462e000e83d21e770003a4f5c4a726b13d0f5da296f15d9bf0018261a912969274561,
0x76abd0f649000140540e9ed0543860c046db69eaa4ddc8b9bf0c18261a912969276a2e0027f8dca9,
0xac2f896ecb742576a2c13d61002f31b4bf7aa93924380e9610ad538a80f69eedab9610024529646,
0xbc576af8000f44f68636170255c939062d6000380e94803d764e2f10f5daaf8005867b9966b27186,
0xbbebe001ac5867eafaf31b4bf79e496fc950e80fbd643584009ee6504c9c61abe9e86bc46d676af5,
0x62a1a89ed2a5da0f44f4e23637445095d8897132d8b7822093651a81eed000380e948b580040d0c,
0xa86bc46255c0255840091953296f1099c353c3dbbc009ee652fc9c9a46bc45f76097f22de3606a0,
0x1e15449c0d0469a5a152c6b69c255c2ed00042c4abe6b161058be04ad6bbcbfbce659ac9cbb669,
0x22dcfc09cf000160482a91ad62fef39aeedc13078a1ad0946b5c1a7ab9a47d0342714890f02256ef,
0x5c9cf0008d2726b7a4601b693b46925fe911b400c0704c1e7b9ae2804c2373c8d2898073c0061092,
0x8c149785a704c6daba465d80f5840073de11b5869142b0bcbf04d84bcc8b9ae6abb40f5d6ae69c5c,
0x9c8b27fa002b1dc000380e9493d4003a4f59c8e900105439dc73c005867f8dca976aef73c380e84c,
0x2fc133a67f2a5da3d61f235dc9a509584005fd80a4692a4dea7a46a255b57605587c004a12487d34,
0x685d769c96be62e000912689b759dc001468b961b689bafa7f58400584e83d040106199cdcf9ee65,
0xc432059526184e295d18b800772ebaf22b9e0130ca2e234a52721f7c1da29e1f00186059510d056,
0x4ad68b8001004173e1f050158aebc0b09a61a1f0021f0e03a8babc0b09a6181604ad687c008ad51,
0x572f969eef0003a8b9860c82c06576aba5e69e2abdf04b0aed002da2449b1828ec125e6e25e00016,
0x15154c342fc314eef36e1a1171a76d6f911048258a7239d04ec00c0704c1ec26b6f69ec6b05831,
0x97860a3a8d0b28c618160a9918d09f0c5e47b4481c2364ec00baebcbbd3b059865d832abae069d3b,
0x13b2688d296bc1b678c0704b09e59ae7b254136013b0009c7c0a71b5da1b400bb53bb689126ddc,
0x619760b2ae97a2b4e9a71806c0d1b6b09b7bc5da9144e4ec00268a5af06d9e06d00301c127bb09d0,
0x2fc32bcd8605a2e9a6f9c446d0027bbaae01b1a75715c00014054246fdbf0021f4ec140540e7406d,
0x9febc0caed61a69058775bd3b00105439162c000560b05853b10b12af8e91b6c2b6aebaf2256fd5c,
0x69c7757561001adaf4770d23057000baefe9ee330cd855dc9479a6220158002c2b69d09a815294a9,
0x45a002d931462056fc005622858413094f56b4775906b5c1eca5a9aa5e99584008cc0f0595c0ea30,
0x4f58254034131ad1de1f529bf5db022009499dbf00266b1d551d83e6be1f0014a5fcdd22527499e5,
0x584140540e9ee336febcbfc3356c305dda74f43487c9479a62201610026899c8087c009fe2809020,
0x570004f550131ad554730f96a6bc7697800bfa3303c33c31774f6ae1f0349a05a1ddb16b44c6fc00,
0xc1e6f2b13b5865c241bf9fe282607c7b15c054256146d0023303c165dc220865e090c45716e0e2d3,
0x530164ec0024099795d62613b00107442172ec002ec360dc6d41d1018465866732c1b81044239cf3,
0x4ef07571498f043265cd4ec001295c570005223c10c997356100034119a46c45b570004ed8509627,
0x9adbf0000f0597697800aec747a49c298a2c267c6146a03c2555dbf003075714910dce7244757000,
0x10343211570004ed5c6fc43145490d1a417c5b7a93b001af17eae6fdcd75e7297a270958525494,
0xfa3fbb40017c5b7aabe002ae5795b5dc2b085829a00004efe4ee670004213452725bf0013b3d53b,
0x8d295759f00fbb400bb41599e670023303c1697a759a1775795baec330b42b1d1b11314c55707,
0x4c15bb65e9f2d627ca9792ef9cb07691d60d0968be699ac72255f860ea2a82a1758006f5cd0faef,
0x9f0130549fb596f1c9b1135dc79307bbddc001bfafaae99dd69ee332580f7955ba6a96a669775800,
0x13056fe4ec42134526c45b1d2aeaee5e736d64ec002449a26de579e9a17e99aba97979f3a5971,
0x2ac008f18339cf3c1c939bdaf532d317cdd56df2310ab2d8b7b5e0649eab2ac0016c74ababb979e4
]

private def ch_0_1 : List Nat := [
0xd16c0b96a556d50f86b2aeae1f07b17f0ca00330c2442ac0097977264970cde52ac240c14c8ff07,
0x1446b5ce664d43e788931f67e9f02e39c006e1d6a55dc4ee7b8cc0f059e46c6941304da4a31af691,
0x225c74ec005dd76266bb7304bb4da51ad730b42289cf3002ae1f07b17e3c731e77bc0e12dafb4da5,
0x3ed08f17107499619d6002beab93b0380fb423c5c41d61abb288747a53b002685d95d92a48ae494,
0x4ec0fbd67c2ac0056d5e0ad3b001d62449a79d7617eae3cc004edd63cc7b7305712ce76b0e70000e,
0x244f3002ae9d5bd03c8d295716f258a5839259a179697a6a9939c002ac360e43baeabf39e123cebe,
0x7be945ae910a292b9db215156001bd6fabb2645316474b05855aec605c28999565580039c5faf9e7,
0xeec655800a55560e43bae93675956002bd5c5568e136ab8260a85b5b1560000e55aae1ec5f16d85,
0xaeec18fecf06142758003cd56afaae8e1bd6f80e03ebb14d711d16b7a426270a2c25428f1851a666,
0x96c65a566b04180ac5460e7e24ddc001bd6fabb26453616c1b19dc002beab9a4686386f4541440f,
0x2449a79dbd17eae77000759dc8e1364d6ae1ec16b0c5f615efb1ac17580003ddcab87b17d8579def,
0x44464198bb570ab0d4370f15604c15b41d6772beab9a46865d8e054144968fdc996c18119411b400,
0x55963b90164d8ab000671a269236395fdc5a4556002386f40f234a56f17f92e911a1c52ac001b508,
0x3c684da5f0d5d600013056d02ae6a2949f2a5e6beb0b8f183a883aa81cba84ab000350f0abab9a7,
0x7583c771f36a5a7aba4a2ac0019c689588d295d18e6d17cc0003ef59f1dc0023d234a58e5c6962d1,
0x9b601000af840b62de092dc002b8af804af0023892ae369ddc001034321075800b08ab9ec390eeba,
0x6aae3b94572f01f075375ce521c49222de993ed24691b0a42163972302013327435cda830cc002ab,
0xd2bf50543110d70027b380390eeba849f32dcad3300e03eebc0d516fce46accc001dcabaf1171a7,
0x10c45785ba468717a51b002385d4342348bafc38bbdcb3680003eebb595659160595a709423aba5d,
0x166746e4f93dcde830d7000cc2fc13054b7b40d736aaebc45c69d1b0e03aafccc00156592e50ca3f,
0xab9a72ac002fc13054b7b40ad558d7b91a7aba5d2b4008e135ab8dd171a7805640c8318fd37114ed,
0x1a0189a5baa008d116402b4002ad0643ccc384350f0ad9ec390eebab6e128f5360608d03aeb6f172,
0x234a2600da0005c69ee45c8671a0186ea80114d7001480d1c3234a5900cc002aebc45c69ee45c867,
0x294a99a6fa9fe55c44e92b4002b4cc35e5d7d43436a6919c71596633103d5467fc08a9256432b400,
0x9a5c3978710d243331e92551ac09e13dc002949f2a5e379afac2d83a8aa0a84d70000fbaed62b66a,
0x170da9a51b19c719d9e822cf70008d3697f7a691a4e92368009a4717a5e8468927870246c005d48d,
0x2dcad3dc380ea2e46ca5369d12ac005d986ab83269d64526791a0e979e6b2551b000d79a9da3deae,
0x3dc000e03a8b8f546c423a66b468a6784da002dab08ab2ac004150e870ad000ab0d8379ecbf04c15,
0x19d64c0da7aba5d9783454548c0956001e99ac71100e96b51b00025580671a0fc59def804dc42a1d,
0xc455a574253d400886791a09479d560027b2fc13bf8b72b0f76158755ad63680f3680046ca225669,
0x1a1647440052156059a7ab9770cd493a712c462657425568000e03a8bad603d5669eae5dc333d4e9,
0x4f153b16bc0af058d067100e96b55a001bf107076adad19df3000bfbf8b72b0f761577252ae79da7,
0xd1401a20979cbf250b7614ac3dd40001645019e69d40000671a2317bec5b301882400569d10d2bd,
0x858128093761f3001ad8c4420a9535680019c687bdaeb04453c800398f2840e6001f35680fbad48,
0x7a5f305a5e554a22984560dd824df30023354c7a105f3690347cc0061d8208582001bf10d541127d,
0x595a708eae60b037ccbf744252dc0f614ac251f196d270d20054526c09d1001f38c55a059f300071,
0x1703f6e4f20004110e340bdd87a18117029ab9778300028093761d8001ad8c442059537cc0059160,
0x610a23d4003d540376013c9d1bfaebaf2ff561f31c47a7a60c4eaea0d1855de7d250a2ab84475da7,
0x5000054e336fc75699ef1a1d1000671c5a67a8e9c45b25c83d175a4500000e23155471115e976183,
0x502ebaf158744671c5a6108e94e9b20f4da001735745c744005017359d82075d103d5d1705db4def,
0xb62ba8f2fc28940001a7171645ca663d400baebcba93a5dee3ab9a73c8000dcda398f204813998f5,
0x6fd35826ea7cc005606879c948f03a0d1a3678006999e0f43f72558000671c5a6695e96fcf23d6ae,
0x1bf145ab7cc00725ce11d9e00140679f3699a53d5bf3c9400006879c948f1850e8348c5adaf412,
0xaea3c99afc575415cca203c3eba4757ba12001e97aa09abad8aea3cbf0a28300069c5d5917299a09,
0x678f519c6879c948f1850e8468c63a0a0f5001f33ca0c1c61269cf5b8da98cc3aaf4f5002aeb613f,
0x8240004ebf592d869d40000f52fc13bfabf2dc3a0d0ac4d4f703d87062cc7bc68826d83d4009ed40,
0x1a5675d182060f5001364d4128300050209ab958b61be1213fae95599940001a7825647a8121c631,
0x5816569d820942fab9855043468dbd1c4a27a58200068b05ef500003d4350f20cbad4019c687becd,
0x8c43505a3360800848348f14128a668f6c8b1612001a46f6bd288a62723c66056c0e3f8480004d64,
0x660da000348f09479c5d6e9b91c43d6c212002ae9d55e0d02f5060900182826ae849e97b871b39a3,
0x16057738f5000da3d438b0d4060afebaebcbfe7b825a784a38af5364e81210d63736cebc5ee2889c,
0x6e43e848008899e6ba09000da0d8390eed0aeabf999413d58219c685cdef1a4da001ab6984960800,
0xbc6e87b986270a277e12000671a15d7bda71a57399a0984a310e03a4d43e0fdb9824000e43b3d535,
0x298a2679df7ccf20003c0ea227ccf2849a7b66ae1c5767a4a62889c77cf2002e3b95a98e13a99aec,
0xb0e3d4da31554341c6667a5eab88a269c5d731b96c04f3c8003ca3d4da310d035b8c7169de95609c,
0x619679dee61c4946c83dc193c56000824f20e43b3d5aa699a712eae579cc77024252483c8003c838,
0x7a9dc69c5d7a1d80f83f6e5dc002ae579760c024270a628aff531df6fddc001a66fce98d030092ff,
0x3c2bcbfc308d0413a6ea54d773021f82d0f3680059c2408a345dce9201b93c0f00013c8c4341c5e9,
0x368140540e3c8360dce69eddc0e03a560671a0fc575e77a9ef805a7250ff1a50a5cf0b8566644913,
0x3a6340c02461a202649799b06745a81c4f2000671a23179def0e0695cf0b9987c5dc220b5453c000,
0x25c3e10e3377ece299ee3c800a4429a49776c68977000090205b158000e90f5b23fc000e1a569842,
0x9e585178337be331ea09000140540e3c0f24f2310d071a50ff699589dd4c241dc5b030c318653433,
0x5a983114eb762147b914874cd2d610870b63340082433aba3390d761e8a67ba090007b2657684800,
0x1c4cd334000e8344f0eb00279824cd0e1a56987a3a4ff7bda4178cd0013c3fda68a0dd0842280555,
0x60c23824006b55a3a63456800849853ae793355d8c45e0e1e77bda569a89bd0425da2425f0633400,
0x882f538cd0007b264947021f001488247b264945df020a1535882a824006167990c28178a058957,
0x60c220bd4e824003341604a2e8cd5a1c47a7bdee8243487d850a14f5882a4e84d105a6690431756a,
0x8840004a2e568711e9ee824992521f75c345204354c2a0996c87c006142853d620a953135a610dd8,
0x3745658a01690c449d26174b7872707b51d2e9314ce0e92c006181806584bb3037b9537605210da6,
0x90c4229b067ba24bd0cd0015a400711e9ef7b8a690d980d296a5dd524d8399822061805822053417,
0x9eccd19c687bc6987c168b95a334003c2315cc0fb5a6687c003340f8ce1f8849925d8592c380e9a6,
0x504343c8000d837398f2334bf04efe2dcac3dd8561c7b264905de5e062d675dc00d03e0fd5433400,
0x8cc1d1a15388582120527395a000bf04c15bf8b72b0f7615871ec995de5e060f20f2d63dc00bbdbd,
0x49927174b79c21cc2d1d4cd302ea0e5880012b086c9c0000380ea2e4fe3c84a662649003d41619e7,
0x25e3c614343aebd8cc7a7bdee29998a5a97701d524d83998220618058220534173745658a01690c4,
0x88f20023c6142853c46701ad19c711ea097b9c00004d13d537382a15a34700008c63d400671c499,
0x171610007b265bd5680056962058128cdc01ec99240f2bbdcb6f540b38347b96128153c142c61d91,
0x6f459698dd804ec49a159c0db36c001f1e67c093a258357c225880012846692294f85a1c6c358dba,
0x3b4b787274474ba4c4f9834ed000be0482836d8036c001a14079def14c696fb0b1f18700161589be,
0x601626f85914d42088185815f8fc174190fb38565b1617bdee691ab9dd01174a63770b6620131127,
0x1a0db0027b3c8e10d43caf55a8f1853798736e318f4eb1c4973b6665558314dbe1f1e67c09336c00,
0xe43b3d4b7730ac12da619c683f1ad7be0142a153e8fb820ed000db0e43bb40f58f2662414179d82,
0x77cf20002909f0c54e34140f2000671a23179def0f04ea40693c28fc2e8d1f28c5dd67890f0000e0,
0x120ee72a2d855253ea149c114499ef9785dab8f90014f8cc203c9671c47a6a1ee14153ba18625ca6,
0x12029729771f1e67c093138002f26680527870b64c61a814f9695d11c47a561ee9dd19460b73e400,
0x49d0f9c20087130460b6828f900047121b16c1421726655cf20003c37c38139c73c8f94f82088160,
0x2f0e4804cb4992785670870d64ccba8384e000c03e5600cddcc316c3e4002f26680555b0dc769526,
0x3adcc3c04e8c63d4f1001c4970d694560f29dcf98cc7aa25ee5dc93299ca77ec3608e5135c7881b2,
0x71dcd49d26872002d931462051b4001b46218d04436989bdd62b4ab36a95334f736c1403a123b67b,
0x7281f24e5c645950806d00104434711b66f4006d002f1298a0bbdcb2ac00039584f27724dcab0c3e,
0x679cd25c6d0006db885c178cd735d8aedca1c6c3562201b4000fc3e6e4cd000bc8046daedcd0f955,
0xb0cabb39ee1b4008c47a7bdee2ae430393c1b4471214f555ca080936443007ec85945c1781c3358e,
0x71cd36945b0ece7b8ab2719836c00314d1844da000c734c1a580c835217358007306d0481452243,
0x655391c521b4000601e91e541585e690f0000d68d1651581991ce500012050d68d1651584a320d4,
0x1f0db0011a24d996581e36c008cc661b43436ceb8c40e1e9ef7b8ab394f0556c360ad81705e5c81c,
0x8504a451a6874ec39400b0d8214c546f9ce8d05231cd30681b9ce2b4110d1c66f6c8469dcdb7c1e9,
0x68c534634159cd27199318d2840f0001f07b87a1cd6b7a691a547c262946f999a4859318d26c1b2,
0x3ae318040e36d550601e328e53c0f212846691b216873950db0014d9dc5624e3472c1b271993c800,
0x8d0561294d36c0036cd659634320d407056150da7355fb39ee270a6660db00014038eb39400048bc,
0x17c7211e14ab9a16c1bd146bb679142621d794ee4ca113c000394db4211118c663696657c1b07412,
0x851274521c874b63ba1a3b8004211118c663696657c1b070c63481d048bc8d244551698c54c804ca,
0x86d334c2063c8003b893281913b8007c1ee7a47aa547c2616b5a6946669105c5ea48c634a287c9b0,
0x804720601e328ee068c5346345b26e05e443c9e926199318d2840ee0009379c5eaba5b7c5bd38926,
0x728ee0500e4f06d002793c0ee35965320d43695fb39ef7b85e24ca055d91064ee000122f2314f155,
0x164736c14c118f2000c5346103c0001e4777be31b28265acee000140393c36c001b43536dcc14c59,
0x188658cd710d41c318d236cee9e56394c12076313c1691d8f2421112ec6d002555c880079be95053,
0x62194791d9e58cd7158ec7a6835318d2a5812a64f064297938896d5a1b0c5f6f1e6200f20006d,
0x3dc1a8d056129ce735c92884f7b9e96b4733dc009dc4a11a34691b23585d04a311c473aeec7640f7,
0x605d17972400007b9e91cc730006317de5ab9f16f4893e4000d15a3dd084445f369a49dc4a3dc00,
0x350da404009dd9e400123596057e3407049146ce4e9ee05c192ad95400008c53c1cca26f590ab819,
0x7345154cc6348f040000568f94001a8d101594128c473289bd736ae15451175b54110d3c0f9000c8,
0x546ce145ee734a23c8008c47a7b8a2735900f95507ec81745e335060001a40634594128c47a7b8a2,
0x3c8001b49479cf2050e536c358cc65199004186d000f23dcf90d63319900418123596552234072c3,
0x3de2b64443201bc6f48940000124516d4f90001b0bd6e3dc000d43e8cec16d62d7b8512ae346442f,
0x798681a9e59719e3e63406cf78ad9110c806f1bd2250600094be9e79dc681a9e59719e3c8f98d01b,
0x2a9188151d00119468ab65691a49c6491279be1e7f92f2d8aa8151d002c17babb24dcb4500079e77,
0x94279a8052262a1a8ea47a293475ee1cd0a8c5ad858be1184844913719be84d272021e654b633a00,
0x739ae12125000681ab0b452c3475ce120535154eb1d1d000558d1a431cd306cf717a199cd665ba2b,
0x84e1e338b680205460ce000f78ac526b4486f87c201ea6558c44d2784e1e338b6800aa462054bc00,
0x42a164492f4110d9bcfc4c1be1f0ce69c2f5c8c8352172f80012053515300007c201ea6558c44d27,
0xb0c3e4c1c7734122263119eb93380036d06475ef1ac69b063168f0bb0cbe049251563431cd306e19,
0x19a335c41b8d054b05147bebb9dc6a734f92f800400be0d035730ce502c1451efaec6a734f22f800,
0x25c6b7ae316b6a413ea353ea109aa05b8f900140b05efaec6a735b5144f200108444da338002f863,
0x644943e4007bd691a4185c8f9000be06a34338f21504915633739cd3e5ef4946b2f8001a06ab02bb,
0x400f9421112ec6d002c17bdec1aa9a6d699a5d000005414d3d6f8f91a972a8018a86a3a91ed20253,
0x178c734c1b3de735bd19bc5913b80042111570be0006d2f862196335c43506c1c318d2a58ee36cf0,
0x8c41205130738550fa34691be31c1b3dc5e8096fbc591466897a4ee001eeaedcdbbc550faae8d0db,
0x7bc6f1adea8c69504a944c1ce1543e8d1b26fa921f291c2ded5a87d0bd913b8001a0ee1bc6b428fe,
0x1a2bb1bc6b5b2310996ea82a1a8ea47ade825cee001ef1bc6b561ea5b23125c9909828664f9000ee,
0x6d5cd14443149ab3c800984ee502c13ca2d451eeaee3472c1a0bca0644ee002c33b81a8d055734f9,
0x318d275900001ef7babb3c9cd72c5d24ca0ab9916f53b0d03f03819061543c8004110d758f9002bb,
0xaed4e1c2c71b400144526ad0a0001a4063459455049cd8c6bb1e906002c4aecf27341a146343c800,
0x531213089c121ea263b8009ec6d185034326e860be3b8f94022b5c4f2b0d06429ce7345312130,
0xb0d823b9ce1485588d12048ee00104434ad4500059a781eae69e912000c6348ad4180031cd3878f2,
0x494001483f159539e0db8a859261be69eae474002af09271cd72e7a1483f24c124e9915801944800,
0x8a83536d12000751e8ee6ed127c27e475ce736c01644f25c991f14f4956705c295f8ee000140a199,
0x5c16d078ee001cb24e5c6451d0481458223066e1b811d001550601fb213c3ac5c3351d0005115953,
0x9fa782727a9151879c781756f5c87a0797047400598ee7bdeeaec782adcd4491db0c3e88d9f36c5c,
0x1649c25e321cc3f0027e8dc520fd539e0db1649c9f67a72c7a2816f968780fc00b0c3e1559f428db,
0x16f038db0803553e7c13ca69fd7e2004f0011d5541f0783f14456449539e0780d5e736d1854a45,
0x345019b9650483f739cdaec4f556ecb0c53121a50fc0007c1ea007813ec097097266899417b0384f,
0x48309e45a1c95959c171b400b7dc28d069068f75384f0006d1910543860bcedf2c0f2419143b8c5,
0x34679039591730bc249813c00168725656705cd100101080219e643664722989895cc50001a3594e,
0xa4090a3c4f1228d72a8c24d667b9f09f87a260c734d2559cc83521713c0013da56a06d9fa23048c5,
0x8884f18103432336ca349b86f31cd37babb7b273261191b46d000148b8c50018f64017c006d0025c,
0x9fc6bae509261ee46a70718f84926f1b400320d485cd600103432611be6e3ddeeaed19640d1001ce,
0x54c50132378d14f149bf181ce13c4f000652c233344001b45242adf9edb28d0c734e199ccd135967,
0x3b8556d46ac0d9025093728ee001ce88a5c241c224f037294e120ee0001a404ce13cc6348f013c00,
0x359671b40013cee54c501314f1b44f0006419a334600006c1c401069ee338d066141671e9ef7babb,
0x8d1671e8677bb03474943b9cc120555383f00190644a64740025093728ee00050132346c8c734c71,
0xc0c4f1cc90265901b4004749513c000fc3c37c380e8c53451813d04434f9450f09ee331b55306c1c,
0x468952898e6f480494001ce596b55612da76faae4940031cd3358ee0001c1b412051491b40059c67,
0x9dc6812daa17aae579be03835544800011a254a213d8e064805e4800001205148524350f15a3b925,
0x429aa6092f1cda72544faba480600e5506d000901f0995e5be038355452f000ee2027e964e4251e7,
0x145f38dc6a3dced001b75445e0395920000188634110d3e4b79bcf03b6fa1b5252022859c4b19dce,
0x1e9ce731be7bc4f56aae3b45e6dced0022859c4b1e9ce731ef7b9ec13c983b5b72005e0d5a220000,
0x4952f8ddab3de6149400144507352f0027852d512600e0c15e8dda7170496e525000350f14c8c84b,
0x494902659020000731c7b5127494003b5257304b52d4c142376acc734e619ccf74651d3b4002884f,
0x335383f800144504bec0264ed0027f20103432189b8ed7b86f1e8753f9e98c89837e78944509f8f7,
0x4c611814af464af000ab4e6430393200019b1d5e17125000ed9f84f2541979e779715e1759e69ec7,
0x141ad2bc0024dca14d302f2014954e0f93237caf944894925642670800f83e8b585489001279c4b6,
0x934191e95e6dda7200007ba7e1cc75125b46eda70f1595440e2d8003f9cc71c4b9dda6225ee9f87a,
0x2d800964732525c2d8002551a794af0017119466200c8350ee570af9e22512dccbe8982d8952704f,
0x1d0e47a4947304b6b14c0f094000942658f79498250008a16712dcc2bcb61ddaa1adec6de9aa5e99,
0x7b8930008006c1c318d2a59009bcb72d908444662ec94468af795cc24c4b72a2714c80001ee9fa59,
0x250ab254a2645bd066ae4e1a7170543b5b4064007ba7e1cc75151bb250007304b4c2776b5ca1e893,
0x318d23c094001a7171b424c000481452480000800481452548320d4070ee0d43c2ed5c5c46624d5a,
0x1ea321427825498064004be78260957345524eae579bd03835544af0003c889511540e24d5e25400,
0x9fe8d161d70f1517600e7b55e1703f0003f380390ecf5bcc6d0641a404ce9fc8025171196372bebb,
0x2703f1b62a545a70d43cab9bd0fc00038205785c24d6ea82a1a8ea47b4a72a5931b400b68982468e,
0xa49e9a4c6d002780fc60bceda381530d43c36e2a1e1a779da0a428da3c3f0022b0fe597c0a70fc00,
0x31457762576747a08a36068008de7f4bca79665127095002dab09bf8de7f1452f2a5c964d9aa449c,
0x95149bf2449a26dcd63c3c3143f0001aa31012503f1b460a3a8d254526fc9a26d2f735f08d03c,
0x1e84b8d8290003c3144c959c97187a22d9c722a00faa1a89ed2a64205c294e23607c4b13d1d22489,
0x4bc3f0003f320d4572dab09bf9ee59944e00e49c4bdab225cd2ad9305c29579a7170cd4e0129e939,
0x380899f9947a451a4693726920a4000fca9280abbe9ed0f0383166ca88890019366a4605c9c0d53d,
0x380b746b09172ae7d08900029070c63490041a6fb6ac29edbf382372dce40a4000a460bcedab086d,
0x5baa0a86a3a91ed29dfc1e9b712c5352c93002ae5780e544350f1bd25400318d2401069bec29ee59,
0x234a56f193716912bc008ac982709524c5c2449b7b58f22c1262495002597c0a726000255a717093,
0xf08900029226782be2b26095270c835093572da0a400182f3b6ac2381530d43c36e2a69c78ab9bd,
0xa4d93a4692725c61608d4a08085a564d07a1ca176dcb23ee711c8002449a26e7f63c580481473548,
0x350f1cd6f458ab8805323269c4b1e9b7254005454b0500e12e5656c7a69db724c007c1e929ca9,
0x249e77a86e1a8006404f465c7491fe7f4ae224002be788ace00e4891c89c2555124c14258a763c72,
0x12f959ab4246a225e9a4e92719244a2164d2172ca007f8ac1a80046889224000bcf70c19c1aa30,
0x736d60f01a001bf9fca72a65164c6aa446a00105438f2224009ece00e4801a88d271c67a692a4c6a,
0xe67fbe9ed162a27366c0f0c50a4001981a0a4c734c1b3ba199cc722246a2449a26e7f63c5204814,
0x1aa4e29472002599ece02dd1a79491afaae7d0720009629c8e63d890486a00098b0a589eca52a4a0,
0x743c0f5b6b2da269c720001a1c864181062bc895986d4041a0017106c1c318d2400949bc291c896,
0x690744061194b03597125072421112ec1a002dab0a589eca52a49f0e5ed9fc766fc5815d69735c9,
0x1bd4bef19f83f24c009eca71cac24022b24e7f320d457072001bf1489a73493000662f8f31c800,
0x16645048285962c1b0930010105d66651932ac6d0006d4056624ca564c3fa45e99fa93146927243f,
0x1b493895a069d6f1716d089701b16504a452949cb25939fa93a4512a49c906800128469fa375409c,
0xfc007a5f01c4a995993050800a057548280001a0e83b0d0e51c864180b041889b0ada0fd534ea78,
0xa884f0008d289c71b4000fd1a7a5f00a2932a48d64dc6a46920a000668a927efa7b59772aa2a82a1,
0x7a4801c5670a00006c980a44f2a4ab79afac2c3ca88c59b029001930996719c71c0d9113c929b1e8,
0xa12850641a188634110d3e5149bcf0b0ada9ece00e43b2dc28070ee0fc9846819000290fc28469bf,
0x1a0a029194b05c41a001f0276510fc600a400278a966828000623e43f2749e7c01a0004e04011,
0x61169650230a4009fc29a82a1721cb1343c315b6958770a4006759209829001ca9b2a109aa064828,
0x26d007c2ba274a1291eb9b2a20fc00184652c2da9627b294a927c397b6a21d828290290702c09eba,
0x13c009ec390fc4e7c1e9278a920693961937d691172927adc62303f0009d284a47ac28a884e002da,
0x41ada3804f2904e8f038050db8f435296460a4007c1e9278a9206937959391892a4435a49c472054,
0x8cc290001a0a4624110d3e5149beda9ece00e4b731098284a41b428a89f87f071068000a43f182f3,
0x180613e5c77c0380e49d285ed72aa2116a1a8029401716585c0395b068008f014038db5113b0d45c,
0x2ce417ea043845a42cf13bd6b86e0309d159fe0d38c3f00196662a0296a172c290001a29c8eb08a3,
0x3f42940183602a0048bc074c932aa18f631511d6268a5158b82e4d57223469206570463045c3111e,
0x9dde72dd93ac4d234189fd44204436f01a0009629c8eb08a31806140d0c3e5f09ba18274a17b6a2,
0xfc000eceb0a4000683a0ecde0d0e50fe7b180b0452da13c9d284a4c26a20a50660cd7a8193a8426,
0x3809276981a4a9113800274a1291eb72aa2a866ca80380e445671365109a234350742c925759fc81,
0x7c09e26ca9205e98e1765f6930d48d0b82b13a7b929fb744391685c1e9c6336de5104e00060bcde5,
0x2c2da9ec3913e9a22a9971e971fe385da4a0d4a56d9f91683f001e57ec92295eb5daa21fe6c13c00,
0x5fc200fc000fc624110d3e5149beda9ece00e4b731098284a41b66c95aa21c5f80fc000fc4e18465,
0x5321b33cd045603834c313800a583f258a723ac228c618f1c77c0382863d4d9ca2683e5101d0b189,
0x8adeb7289a294350f8eaa885c511d6a85fa0c0b82e4f6a805a8d206571816c5587d849478b30f509,
0x291eb65dcaa8aa0a844f000a723ac228c6018503430f98f1c77c21856cbd0e0393749d2863d4da31,
0x1fe385f4350f42e7523b124556bc1a000623e514be9e69ef0b0e6a29b0720009e2057a1b400274a1,
0x5dc3d0ce7f0fc00068c003c11058290fc4e1b47213df0184652c2da79a7b944920e48a7b5c771876,
0xa868c1e1d9a344c6b855001f26f283a084e00061194b05c67b9440f044392788a799c72407f71a38,
0x1c8757ac8c7ca83a09be710ec391ff154005996fa3078a35ae1c8004284e231eb65ea21d6a05996f,
0x3ca7e1c84e231eb65dcaa8aa0a843f000ea3b0ad7fcb83d8e48187200073154383a8432b4b83da06,
0x5dc1e13c0013c3f7c1ee278811b6519e00e03e814150e182f31b102794aa382908068f154907323c,
0x1f2a0e82a057d5dd750a82b079445083e1c8006f9c171072154007323c11014039ca5088c1f975,
0x1ca8b2328a7ae881d6870800f0597d0b82b509440f8200015fa328d6b1ad10c4d6be3a1e0208bc20,
0x200007323c71c0e232387adca0d475b4c481c8000e04f292fa1fdee2786c409e5a4090a3c7315435,
0x200350f1c15110a138008e17d5dc350ac801d6f47ac272323a7c83d169aa224006a5a51e28d5a28c,
0xc25ec731ca1d4691205369420001f07b89e2046c79690a3c72241e91cc8903a814fc4e0748c7ac75,
0x15c2150c800009d284a4c25ec731ca1d46912c536944e00060bccb0418aa38201082ba1389d284a4,
0xa347716a8c93d6709c8e001cc7284b14da5224007c2592042b1c9f42405d7a4735a05a090236a981,
0x6a8692000041d109ccc49bdfe2e4b22ec8e001eb1a4802247f241f4238356f84b15da620000b4da9,
0x6502724c007b1e5a428f2008c1f9c78e5bc7d0902f28371a01a083d326815dd7d0788e7a47316973,
0xa80231c9bc7d2a3a85682405e719b90f45e0009e229f0799c78e5074407f242196f1c63243d23a7f,
0x5f5be038358bd481dc1259c5e0004b15e2820000ae8937b1e5200651e8757c2597ad732042b232a4,
0x1c020001f07b89e204701bdf41c9eb7a683232126f281a08720004e178112501b07259194807307f,
0x9649d284a4729cc14c4b15ddf698a619e566b4c50fc000fc209ece00e45e18500ae872274a17b1eb,
0xbc236b5680f0c508000274a1291ca65dcca804b15ea169aa219ded7f06d2980f6685e0029631297,
0x80624110da60f94526f9ece00e4b70fc5e7c259278811b5f5a0683a09be6f04b15c8c699971a067,
0x4198383185060225a42300197665660882f001f07b89e2046c711be6f04a231a67ac591d6d308c00,
0x7b89e205021544b0009d284a4c25ec60d851d4690782257c3f00023274a1293097b0751a6d81742f,
0x6656608822000200e83b0d0e59eebd182f32c1142aa0108c4b274a1293090fdec1d5060bc20001f0,
0x1ec1d46908c23001cc728440bc000d0e5af43f089062501c8cd5f9fc1d165696f85dab82300196,
0x8c624110d4504b3c04a65998a80a6a85cb08c0006c1c8d18d128560481d5344a00183615800784b,
0x1f9be110599fc1c615800481e5082f001ed12c76250d65a59b6341f0bc00274a17b6a20bc34396bd,
0x716966d8d07c1f000380e4237c10744062194b00bdcc13c11358d19fc5908c000d0e5af4d15c42f,
0xd0e56f2bd1faae7b44b1745ca881f088627c09d65998a80a6a85cb07c0008971274b07c02200094,
0x3e67b6e0a87c09d285ec7b47507c000682023ca32a01f184f97c09d285ec7b4700680008dc70e83b,
0x7744808c009ee336e08f05842c1c4112dd38d0240c03810d4d088000e834396bd0fc200006018704,
0x6bc20000207c1ee278a8205eb9ec75c04237043408000277097b07508023c067b088a8080006b1e0,
0xaf6311c5583fe2878833115776beae1742300020194b03467b6e00f0588f2a042c1c297b5d31d843,
0x172ae57675579775d87109030298ff8a1df7483310d4e080008cc23749d3298e9612340b82300038,
0x11281555775d41e09000189147c27b2a02300020189044351439a7b23ca812ded7c014038e527423,
0x194b03467b6e00f2a0425de7f0cc20001f07b89e2a27bc05cf1b278706609f9f20d0380aa8378282
]

private def ch_0_2 : List Nat := [
0xe1ada368c5a0786d8757ac8c7c97fa0cc9a08ada04b835577818cb311ff07c000808c2847e08c24,
0x1fe7b08ef32c30173caa7c1ee9f9c48049e4086c0d1e59e2902402b0aa8f1cde976e930f6926ae91,
0xb7424001e177aa1a82dd60c1405000278a82a5e108c0028ca49ecb07c09e2a5e10800007c2028ca4,
0x9ec1a00024194b06e024001f0274a19e1eba881451ac209c606e05c6843477e647746ea856ca802a,
0xe05b8f5e926820000379c9186e2340582ec1edd9881f0001a0d837a168407dd008023090f9452c2,
0x369719381c2946a07c0007c200d43c39ebd16d715ade9098978f41f001186e00f05a970a69671d5b,
0x229bca0a815f0160a97107c0071c8a23c8c796517ac91a8828080009ec8f28c967949da6a9907c11,
0x1d2837a490265e5229bca0a815f0160a9710800007c360e43b080a32907f965f5a0c5b7a491265e5,
0x6f94211012001c713c38098000d8390ec4e71dee2288c7ac891a424000a32907f9ee597b9f50d839,
0x7b86b17df20480004811369718cc1c0d43c36c4a7324416412000260e8343944b601851f812079bc,
0x18c64198be2ec1f080249ec8f2a0120de85461b8a100f059e410b070a5b174c22130432847e8c5af,
0xb41a18d04434f95826f2dc673f0ac59e013721d2d0b58001a001ec7ac701d46957c1a0001a42111,
0xb401f0026b391c10d682a05755dc8c09431779600f8491a0676b9673141c001806148a230250c583,
0x8e575112816fa82088001a47558d6403c315dc200006218d04434f9be9f59bcb727a830701c00036,
0x1ee7d66ba0c221d1e9241e522a395d438a055aa0822002fa27a6579450241e91cc5a081eb6e88c,
0xa5c4d0d2966c65d5bc5a098000d4596f828001b88be9710c771e6966b966a368c09800421112ec24,
0x8e5753aa81a09c43926f7f8b92c8bb0a000a689e22a9979a395d6902403803e8f5fc179fc286e026,
0x196199cc24099ec995e57d29024283a3c28231eb1a4201dc5a98c4d131ada3447a323e5803108000,
0x65091b810442c1dc40d0225d40fb5a2f6b477098002288c7b1f47ac5db4daf10c220002241d10,
0x7d66b7c0701be83279eb7a66523099c10505d5bda0682068000803709a6b10041995ac27866be820,
0x7c09e26ca9995e97ec511406f1685c7ac8c5d57f05df75c944060180001a28ca41fc1c080612f9ee,
0xdf0408df0274a49958023c18000186023c2288f2308d0e9eb78d83a8aa1a8018000a32907f7d66b,
0x28ca49ac26002dab081c292fa9ac2310420001802288c236657ad83a8aa0a85e37644c070002f818,
0x171eb06000241e5229758e6810e2825682800037080e83d10844617080006008a23de50709107000,
0x978200f2d6080009a5bd1dc340d62f080000601c28ca41fc267d683080287a45bbe89e2a5e57ec92,
0xddb89aad633043c1ca927daf7b47606000234a5bb57f7edf90d69127a937129279854249d90a000,
0x7883a0500097ad635dc390c3408000292fa0991b08c50070000606119424072dab08a41fc2897820,
0x2308d0e83460dcb6f6a0a8481a89e6c2c1c00037071802288c23583a8020205e6c2ea2052a1109e3,
0x48bf04013056f307c1a0606218d04434f9b6ac29bcb70501c1fefa0989e3902370435048006023c,
0x279234b9e547d298441400001008030100501807020090280b0300da96a6a1aacab6a7aa2a9aa819,
0x3905b6e1e90f05425de30600047d2984419000844812a9adf59bcb716ce47a5b825c350f1c306000,
0x1224b617070007c1e620c1a00014061f079883060004211119819794844812a0626b9bcb71faae,
0x1214aec225863795204aa1c08c009ecbf060634110d9bcb70689e48d2e2041c9ace408dc10d420,
0x99f04892d274a121deb0a1214ae1e080007ec5cab9f40a00048d2e5702600023080644501a05020,
0xa82a000380eabf0ac0070e6978c340f877a862fa8016675440c82a000350f1c30a400080602f8f9,
0xac6b20b4534dc0f58d693058bad2b60bc000b4e2145af0b40076c4d119af115d4696b4ad82d00029,
0x4c159b9eda88760bd204aa10050007ee65296ee0ae6978c770a87fabaaf9e650956b00d0270c831,
0x11446751a6ad2b60c0004812a8402f0002041d1018462194b00927308eda051e69ec8347d29ae092,
0xac2a9a5e3abaaf1dea1ac2a0ac6b20c02dafe2f10c16a019d0c82a00053151db1367f0c831a0143,
0x65e717eae7d42a0010744062194b0092739eeda7981520d1f4a6b824a6e7b6a21d82f7ee65296ee,
0x2ec1c065e979de54110d450719be7b9acbf9c8b70ace478435151a36e85d0a8000a81a421111901c,
0x5e36528590b400758b9a7d5ca78b27f8aca7200a6d09a664ca5c31a59700b4000a9234b89b2a485,
0xc00069c2da8453a816d5c83109d376280f0b400b11ba0b4b13a95c4d4b92e80f83d88628e4094c1,
0x75e8d0a4000b4160c1440d043afc2d0024091c430b400384350c18c28829ab87b0b4290000f05936,
0x9ee189b82f995f02fc13056ee4892d20c870ae737ec2843deba908ba8c290b4329fd8963452a30a2,
0xa814000601867b080100a420000864852b08d162f9f04892d878230002a1806140d0ca38be3e426,
0x1f16369c23000642c114069234b885065e50800008c20050100467b190b04181a2a4856681400014,
0x17eae7d418001234b885220bb070199adee796724110d0ae6f2dce47843515030705deb3ac11faae,
0xabaaf1f6b07b6b11a6b2aceb5adc2a000e214454b06dc58c761ddae0a400069084446307019061e7,
0x6bcc11e4765e1637aedc1aea46b6a3136a1a817205d473aa6f7f8b92c8bb0b4000d430710290a400,
0x5c00afe2f10c7916a356cc321367f0cc000b5c40d2bf8bc4369c7924235634320c4003885139227,
0x70dc4498e21461b89daf094c11e4765f9635bdebb706ba91ada8c4da86a05c83205d4451cd93aa1a,
0x710e20b42205c00058300d2bf3a843841442e4322ee7f2c84d7f9b13905a76e7924025000310cc34,
0x2fc1004c1508c1841d1018865092199cde620d1f4a6b89b82f7b2657eeee0ac2a7d0290943305c34,
0xa64b2a6d5c2e4ba75a07a769c080004852b878180002005c864852b209e618de54812a870170027b,
0x627b995fb2fc1004c15bb87a0ae696e91c28aa1a8020058305d03e0c94404c006618ca5926a5e00,
0x300da96a6ab2ada9ea8aa6aa0481405c6018503430be3e4268602f7c1ec4892d21c709cdeba92a3,
0x142c69d5729c2e4ba81c14001d62e69f5729e2ca9c7f81400001008030100501807020090280b,
0x2ca1e7f8ac800b4858fb50c1e5cc7a6dc6e5a8c2084d86460b300150000702c130d8390ec10afc10,
0x1d577c17a34a20b28c63c17000350f03007800755dfa34a2a319005c0007cbc074c9758b93555c,
0x2f8f9098148602f7c29b4892d20c87a6673060287ee517ad0fa590028697ae815038170d43c83014,
0x8030100501807020090280b0300da96a6ab2ada9ea8aa6aa04813380360e43bbcc10185034328e,
0x840582e0b935606065082c81a9fdfe41c65238272b1fb5ad948012cb69172d1ec82e1644c1500001,
0x740000803010050180a02c1204ce04852b9c4180006218c1a05c00796782088347d29074c99b944,
0xa368c5a1670b0200001a421111981c06659795204a8b79bcc45c40f0b95b17c5b79de925d7c6707e,
0x5400ae81d41d1019424865e647d29a402fa3e78080e10d43c07a0c0381f2f015038006d9ac1dc79,
0x2102e69f0669e2ca9c7f815000110541a421111981c5c65906c110006509171798d23191f4a61a,
0x380360e43bbcc100501805c11ae80e074247991f4a42f94696a5e99a6c152c69d2ee9c2e4ba81c0e,
0x5e86dab87c79de9174715cc0100001008030100501807020090280b0300da96a6a9ea8aa6aa04813,
0x280b0300dab2ad04813382f3040140600e48d2e21488070192ede596504434b79bcc46680f0582e,
0x100803010050180702009
]

private def chunks_0 : List Nat := List.flatten [ch_0_0, ch_0_1, ch_0_2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_0_ok :
    checkRef 4 10 1023 31 1213 69 0x7749390000000000000000000000000000000000000052924000000d480006ab52000000d4800000352000000d480000005200000014bfd6840000000003f8007341c233002b00077d0c235000b000534004211fc0402f772c27fa000000000000037e2b5c4003a801a6000006000003e8000150c12001363fffffffbffff9c003fffff801ee0003fffdfffff5c003fdfff801fe0003f1bfbbddf5c000810000011bf8000000000003fb80010510081482000000004810021f80000004000029f800002002429020000002a004004398000002000c8679800000001a1000001f002a00500639800200000288679800000000a3000001f000000000fc0000000000617c000000304000000083fffffffffff8003e8e87fffef80393fdef1c3a57ff93fdef1c3a57ffffb
      ((Nat.shiftLeft 1 34, 0) :: F_0) chunks_0 = true := by
  decide +kernel

private def ch_1_0 : List Nat := [
0x17eadf68f349aabdcd00004040d0774f99cde77479fcc00004040d0774f99cde7743a5ce,
0xe7800f880ae744005dd5bed1e6aaf740018dc323c7f5e929ccd4fbe7801a8361fc95b85d,
0x7adf39a3d1cc88c46593bdba3cf1a7408059c373c014ad6948c138e80039fd02c4969456,
0xc869e45de9155b8137c188cbd18145057cf00636628f349aabdd2005e82a0f86c386225,
0x7842f91ec68677855796f5b85ddf09ec51843f4c01cf1d8f06b41a1618ae4b07842517c,
0xe9de82a0f86c3862257adf39a3d1cc88c465e8d724e8927d1a8c001d8f06b41a14ff0c57,
0xde7037bbfe7800f07bc6eac75223199eb7c4e1f0b83053949fa35c24a1689cd0073cf07b,
0xc319c7f2c6f0e79e00e6d82ba70e270f85c1799cf573847f3e58392237b9a0033996075c,
0xa21b90b5b370039e3a9118ccf64e7802c07039ce39e3a911964fd12c528a4516f74c01aa,
0x6f1b8017a928541f0d870c4dc361eb50dc00e68bde7d33c1ef9e733957a4e89401149359,
0x6f580e0738127d4b6fa300198d2b837801462f184dc3b1e0d75586a119c1e5777bc82619,
0xe1f0b8304800768c009351b9aec710668c0009be0e672b0578f07b44c7a3027e68013ca4,
0xc6d5994d063b36ef0100412001de6800763c1aeab0d423383cae4ba31571a7bb0574e1c4,
0x31ef6453f1d4040160ae9c389c3e17079a1507c38390b80b219c67910e474456c49c6c6d,
0x9e50d01960027948dea3000bc61a349602783dc7b781c0ec381fae826bf83c2e1f12b7be,
0x91658c1abcc0f4cd272d131c0e109e5801802c1664e653219a5125820f432df7184c9596,
0xe0761c0fd76a35f46cb6371c3d2ad064a872ec604eec0cbecd26a93d64b45cc0658003a,
0xe087609d3000f4ab252e9aaacc766f3e046f9414b12c8675bfa6004fa96dfcf001e0f71e,
0xc869d7d30027949cf811be50529fb219d6fea002c1d3bf974e725ae95b8928e194784e8,
0x60d9fae006433adfd60006830ffea8035542e9970c074bfc9c7a552d5064a87ac9aba8fb,
0x16898e009a6b18e143a794959e7c0bad1e65343af7761f2f43770025d30c5b85b12493,
0x817640125ae954a93ca19fbb0002e182ffd5bbc9ce86432e624b282a96686e04784f5377,
0x92d77b128e237cadc309cf3847f3f706bf05335dc017fec190d527ab16898c766cc39e62,
0xbb8f6fedf30174276092d74e7c4e1f0b830682874cce828cf0fe7eafddc0177b0764ba73,
0xe0f0f85d9002854f72e9802fe602ed824b5d60f1201c3e0f0a000007ebb51afe9ab47522,
0xa8c61a863e764b860ace0d83382214fa100005835ac1ecce30653ec800ba7392d760dc4,
0x60974d4f980000b86081d650d0d0985604e03116651030030606f93a1aa4f252a40c0100,
0x43ddc006636be1f61e818032d77872814c1b0e69616c86768fa7001b0f70c3a9140ec1d8,
0x3dd1a3d930e076068794c64b42770c0c01d437c08381d81ca7a25ad6b84f07b0989ec512,
0xbb802067339582535e3c1ee8c88c6c7a305a0e89dc3030040f07d20c86a0903005dec078,
0x2b92c1f2881970c074eac925250bbf50dee18174426270e45224783da1ec46e00566bc88,
0x920ccc46581745e92916098a114709e0f627b16450f00001b82501800ec7835d550a8386,
0x42c0000783dd920600be4a0666232c0ba2f41609a28cc691ee20c766dc2020030972f928,
0xe249b87c28080201012f18ccef2817077903aef1387c2934dccbbd7a7477e3213702235c,
0x3c1ee246e000402ed4cb000c66294644015be270f852632bd3a35c13216211200582ba73,
0xe266d0f58344c162b8b8400006e088502cefbd0ec7835a1504ae4bc8e5a00602ebcb8301,
0x3fe7400b35d5ca240066348f07ba8e3484430a05a84ef790d783a8c04e465c27a70ccc72,
0xd4e706a3e21ba1c827ce00028ef33999e832136b72ab45dc4a85af200fb5d4d43a0f3b07,
0xc32cd7442d2baa7ec86721b469d8c8635ab45dc4a32001aea272875a2ec7d4d896fc0141,
0x80582ba73e270e32150b03de70ec37046035e13d6727021cda000079707853acee737f42,
0xab2d176c766dc200000a8581faac6c38f631b0574e7c479bd787c1339c3852d9b10e3200,
0x7971383c3e14dcdaf40f88e10e30cb8c00602ec00723b8cbc9be140feab1af43d998db2d,
0x592e6723f712c5716f8c802fe3b1ad0a82b35d1048457d2cfd90ce3e68d830297a74d55d,
0x581c6150b03e1d86868c44a3596ce08443cd21e9a4d8c978d4fb71800de707acb40043,
0xd1d65826a813c93a1e0cc213a000a8581faac5c3b0c74bb8c46b2dc1ce3a25329112952f,
0x869d0628faf4b70738e894ca54a4e8025f7f1ad0a82b35d1048457d2cc67f83643390c7c,
0x3a0c6ef2d9c744844326d2a8e7844a1ec6e300403567b71984b89d1c8eefe150b03f550e,
0x8761a1a7417ddde8f21a1aa003f203ae00009acc49ab15c4e3ad2d858b200000b6aa1d0d,
0x72f4300000e4772c71c025e147038c00b45dc4a84401f4d6c600198c9eaf432cbc01aa,
0x9c10964b9c78bde46a98ac5716fce000c52d61e72626a79d60607f8467000b15c75edf9c,
0x3de7aa274592e5e82670ac5716fce0031887acd6b3844234e1db2d180ba1f0840670019c,
0x8761a1a7417ddde4ec350fe62b15c75a162c96ce164b9b7e70009b0a3be5ee0564033878,
0x5cac5716f718033835a15070c4121051ad3f77898f07c97bd22865320bde79c006a339aa,
0x5c37ac12d9c2c9736fce000c25c3058dc79c0b6aa1d86869d062251abdaef2d1a4e1c2b2,
0x876185e31128d5eb9c710e65866313da70342110c9bada69e1135cce801d8e21fb8800b1,
0x5d90e2538a11887d4d43e5cf07ba8efc01aac3434cc877a0d300b45d8fa254dd08002daa,
0x5d8fa254de580028ef97e0168bb21c4a7142310fb534d43f0000391dcb351a10a4bdc0b4,
0xd69a2c6d6006a381aa8761a1ba117a1ddeec1ff2f00347a1b662b15c673ac1e85e0000b4,
0x1ad0a8386210502d3f791f05f08978033bbfc00d6858620908ae1498b5a7eef131e25ef4,
0xc005b550ec319c5e3112cb338e21cb5800f2178ba1d0f7a051df0833995007eb2e00003b,
0x77c20cc803f594dc000b43b0d0d178c44af3399cabd6047a20f14ca893632e200358bd2f,
0xe1204db398410c413796a74006e1b8e365b14e8402ee36b1765ee2790bc5d0e87bd02872,
0xaef045e2ee23d3866d3470a67391f2d176d98935800602ed82bb5679713822f1770e1ef4,
0x5d5d632007a43ce88199d147ce300360732c9da06be74321960a2f1743dc400b0558d4f2,
0x791a5e95f1a089032078a2859a0a21108ce66b003586a790b9e8e33a0e6674b1f38c00b3,
0x35876356c365ae2b7180164b9ba38801a8bfb591a1730972af5adba1e15b5db389c62f,
0x4164676446700190ceba320012f793b0d557414f228460f60e5e000c88c3f2d8b453a32f,
0x72600008fbbd70df8000582ac6f35572ba8ab280026ef33999e8297211e7d3d47b8abf5c,
0xc1bd301a9bda3e32e2af571d47096cbc352f001d0db56c1801e96530973ab808b4f84447,
0xe1f0b3a3bce5e826e296cdb3a0080ce9c4bf9eac571a2ce800723b6fe7001abbfe0876ce,
0x8b8033babbfe0a5e3b6760f017bd4b891eeaaf570592d67000c05db0559e55d39f0433c4,
0x8b4f84447bcc5c006fae555026a7956c481f454425e00b055aca6f3564f24f2468b04917,
0x259822f17001beb955409a9e55b1187d151088002c1ac2e12eef3e258022e612e7565f77,
0xe170e2e0030971e328bc864ae47794f4d444abcf1056500580b977bccf88f2f005ee2160,
0x351a1e55de0f1203c37ef08312691eb4de4e9bd9400f48b8a65f10b2d58d4f29357783c4,
0x9404caeef324e8a846a1cf10365001bccb55813bd45744baa2eb6c48b1184c0b36000156,
0x8b80021aed7b38703dbd45f0765b0184b860acbf777b8dd6e669242bb38016530983017b,
0x2e182b3bbdd45c2f656c0f4777a8cb59ac001a8daf4d68cd9401827e8e3717adccd24857,
0x323ca75c1e111b8791e256e2e000ba76f43b1ab613a001c465c4e339a77023b4e802c061,
0x4ec5c70e2c13a8c05d39d75e5c4e0f0f853a9be70e0130f3d53a00bd0ec6ad809bbda665,
0xe270e0e001c465c4e330174e75d79713822e1187f870777e738481414eabe676b00306d6,
0x97e1452d60035af43b1ab632c1314c41a7073097251792211e7a4700558d4f29357783c2,
0x18896b2f1856ef7177dd6e707344e8019c9d7a11ec05c305decad61c465c4e323802f43b,
0x8453c408f765407e4998b8c01ab7523c5a1eafc5104d60060f027237ce19c00b06b0c25c,
0xd4bcc62206b4205c8187b580061304e0df2dd48c5ace3353cc5c2087c2103070055d048d,
0xafb5800d81ab3a0f563557789c36b1cde7c1e14d8e12d1888210814157d9c009c1c0df2d,
0x83c22941e1f425ca216b0010282afc1c00602e9cebaf3e270787c29b1c25a31104210282,
0xe1f0a6d39994b47c316cb58013896608df2d320c5e620174221e8188001ad38384b462d9,
0x2e9cebaf3bdf13823be1c978517000e232e24eb38723b6b60e20602e9cead5d799a389c1,
0x1b1bccaceaacb16b744baf2eb6c48b1184c0b32d4003d1ccce204d88000b868ab1a00060,
0x2452d9c00604cf71b9620006c3d6c30800f17f0c580008bad56a001d8d5b0bc00441b181,
0xab1722000aad70d48192d6c8a49455121400b0184b860aceef74c4c1c9eef0a10de49e50,
0x5a8008e1507b5978c26744306685a91c0127851c0df2d83dec624f84078410979884d579,
0x10e0dc92727940910a381be0f28a29116a004fa96e8ce00608c05d39d764b05e270787c2,
0x85408e06f94440006039c0651c138736140084b6436d900178d5576b0002a0f61425d4b5,
0x7230e0a18ba2fe12c5b5a916a008514ca4446fd282707c0e0e2e001b0f4aa54a1a067846,
0xc41f06687e2fc00b5d4235ad25885fdd46039d5abbc4e1f0b83cd821c22e39ce1364413,
0x4784f526a003a97f02c11c0df839441cae449e2fc00602ec0615c12b94c89cd823669470,
0x9415db26ac1e0426f83249a206a0041e784622499ce6a6b066ac8d7d972381b11f572914,
0x10e0f58e4bbc9ca2502452cde005a8ec6a6a0a83d786a002fcd45d39c9a206a00408e06f,
0xabcfb6fb6dac27ab1609be2226261c1ee8694bc9aea55506b0e0000a83d78c284bab041b,
0xdd1be0473d61c07a517511c00701a95c9724c1ee5fbb83800140a6ba9cc01a8bfa350e36,
0x64b3d9c73746b0a26a001b8f2c9679d7489b482b600c82384b63b2671aac0612e182b3bb,
0x1e8ef3813351b9d05126eb248a05306ca7d3c521d071635000381ecc9adf69e5273cdc00,
0x261665270003a1be132714e1d99eae0f19773780140a60df4e2d8a4394c004e29c909c00,
0x2c1649d2974e0c52fd38000e0a05306ca7d38b1609c8843a1aa0530043b33d5c1dde7d8c,
0x949657e000e06e2270d560cd75eabbecfc7d1846d7e001d1c1c070007561ca05374d6a00,
0x29eab1783bb94c003a298d9be6f3714c00135fc3b59998a6bb07afaf5dcfd3ea09289954,
0xdc6e64923291a71157469b800352b92e4983dcbf7704b002d4a63c1aeaa8383bb94c00bf,
0x8a423aa4b00622384e4552ea84a3780304fd6115430ec8a6303e5a273a4b400c1e09fa55,
0x5af5b9f5e3a6a87988c5138960029b259fa439b3990add612cdd5ebbc1cde8dab9acb413,
0xeeb3326d3a14f4d9025174e5267d0f73813258018ecd6f14c0160301a8967563b350684,
0x72148e86b94cc4904b0043a1a1c4342cd4003c1e61d0b0e168004b3c1e4f689a347abc1c,
0x26882932876118d400aceef744b0a83cb560301a992cf3ae90e6ce642b7590961085d582,
0x250fe8649000541e6a8706c62fb3500192cf4123748736732210ad84b09782175391fe4e,
0x74138a38f5f8003716d3641f68f181bc7a3b741389aeb92124920094125d8ed2c9bc0049,
0xa1148ace7c4865f69e52759ac001d165c18f29159da190fbedd29e52133ad3d628007a3b,
0x6b43a161b3ec449200d735b5ed6000f0e070000f738c5001261daed7afe50d61e3149200,
0xdecfc743c6cbec3cc5704a0b21c00279496f6c800fb140f3ed3ca4eb1c0004909b165070,
0xeac253ca4b81bc011409ea51f1d0f9bdd8461fcec92005a927781c4fa961daed79c2abbe,
0x35002853f6b14650490055eac603507192cf4123748736732238ad37afc93280e00142a7,
0xc7d0c364c709a80052d39a926b6b85e130995f5b6dcc13500348995edc2e2925bd9ed0c1,
0x5a9255a3a1e1a87abf62ba140a60da689ba57cc0256c161f5f461b004a0b2e009ea51e6a,
0x70eac766f5b9f1e85b29a00fd76bc36602ed750a49d693a7f402c06c00a153dc09200,
0x96c7644b389b036783c9ee8c532d47b2155d36bb781d306fb5efade89e7f1826226801b,
0x32c8773b878bb83c4b00075b4150b03deb0e1892400130f3d43a00389cab35e448700011,
0xdce2a4283439962cf6111a8001507c3a1a2cbbbc4cbb890ee4b4003c924e359dda27755e,
0x8696800ad1b8e8784b37924e359ddee8d4162d12c00c967e90de006d04c3cf1be6e05059,
0x6a8e95ebba10b46a0b84c56c5875075daf380021b8b087558b160f3c5ec22350002a0f,
0x47e2b18874d0007c409223c0017138ad8b7978bbb582d32c52bd773f21283531f12a9673,
0x1db68e6004d659480062a7934a1000cc50f1500028541bba18cb3f7b94b7124dca780035,
0x3a3c5f6f6112840010522f184396d079e3b8dcc86666235d554000380502c73502854839,
0x48a5044653a4870534221195cb79ec8d6069b4d5d8c91005dded1611088003d62e083c6b,
0xc124400f1be6e045b932c848cdc919a6aefb4109228940007944f1be5d37097546e6eb6c,
0xeded8a91001c6b360dda47742d000b450f11400140a14d36122941606759147641caa74,
0xaf5de0e8a8b48048238a3d83c8a00244e359b06ecc1ba39b259e7537b21369016c005a00,
0x248005a1607af1848a389b03b7b7a8e458498a1d5055716802b360dd98374c4386ace875,
0xdd310d674aaddcc51610bc5dc1e248003b7b7a8e458d38a23d028283eb61f573a0b8d305,
0xdd9837473398002cc224ea8b50ec30b11ef5d69c4e9772480192cf3ab209271acd837660,
0x248005a1024a28e273acd8192cf3a9bf76606426f74a0168003b7b1c8edb48a001c6b360,
0xaaefb7b3fa70fcfa00d615a4c64af5dcfd5345000ea6f4141d3757331b1fc73001cccb07,
0x48198c8f09d064ac3f233545a00401fa83531fa44015fae1ff7dbd9fd387e900055cfa7f,
0x87f0c4dc4ae982c77dc790492001685c2615138ad8af177450932839a28d87d63b37ac91,
0x63b37ac7345180bb5d429febe730058e638f20a280091481cc00663266de13a4070433c2,
0x77450926b3666eb360d62190e602158e7f8a1a924007d3999893aa24802ac7d30228fa00,
0x3a105dbaa708644d0f48000d66cd5566c1ac0b21cc042b1cff1435428002e15138af38f1,
0x831f85d0f248002c0f8721401a9401f10a7d63b34e690306b568bbb81cc0163456b71e56,
0x4252cfa003ea290657c51f400391db80e6000e925ea2c8a1cc723b42e71c010b1980bb5d,
0xdd9837563380502c733e8b056f1c66e2efb93a4cc92008a6b0827d35ccf73b877196bd77,
0x8c9c3587136076af1441074002c15bc5ebb838d66c022dd980e9ba99ee4e000249c6b360,
0x380037bbeaa9acd903d6070a451941240038895477bbeaa9acd99f168005a3824b259e75,
0x38a1eb22b006f096280eb31a4783c9eca62d386f493be160aeaaf535872061d004fea236,
0x402f0bbd8502c7316800e21cacead121085c321226160006c3dcb50a831e2905a511c,
0x198ac0049269464923a10fc920094498a43fa1124002d8f6ac28162e9ce5126290fe842d,
0xd36f0d0d1fa3cf931a51285a000a059b42c001e0f65338138562c16924bbab0805e16f5,
0x12e84522b15dcc7d000d47edb25800723b160b7546b168002a8518bd492006d04dea20,
0x240723b6d0b026f510069e70b2e8b43400945ec2e1341d086ae86d11120002915dd083,
0x3609060fb1680034361ee5a8541945eca4553e84e7f26431f0bb59ea9b30d0819891f61a,
0x6dbce485d27cc6524a3a50b5a8f0d0006c3dcb50a8328bd948aa7d09cfe4c863e176b314,
0x16800d67498ca49090000e4764f164a7547416800921a16a40723b6d0b027aa7a9ac407d,
0xa0b21039488b40083d667c483035beca000926e7702d486a828ee32d7aef2942140914b,
0x306e8a02d0b03cb50b4306800361ee5a829ebb850e9aa280005a7d280405e2ed643e1c57,
0x2bb98fa00178ba110f489400083a10d5bee8220b400160796a168615800561a38d66c1bb,
0x286b0723b3994466e97b13ccb2b28800fb42cf8d47ee67591068337b194e92e488008456,
0x3100028519aee770f1770ccc46539d7aee894252c82b15c67fac6baa944002d082445e2e,
0x28ea8d66298a112210d720f5f4228802170d432440017098b5080020ac57142eb6be17ae,
0x28802858e1aebc7e30d7399d90b86a44884d3e51ca20038d6777ba15944c01cb00700163,
0x211ea510a0cc5a103ed086a401f9cdd65016800fa5039ad177123e800a2833e8405f0e,
0x298010c8843c33142629c24a200178ba110f401400163e5980baf3178ba110f402272e40,
0x65340fb704924edfa4b525d52aa4b5dae2a3200013099b9db52ac1bc5b9567d002c9736f,
0x2702ef519900e6e0d4ab2005075bcc8a5d9a946b26c98ac570deeb68914af29ba74e70,
0x988c0baf331001d0432894d8a4d098529a9121800d66ccf9f4013198180a60058ae0a651,
0x2d177723e800bb63989ccd869d4ddc8600a10d75fae3e90c2ef53126c284020000c50e,
0x10f54ea3585dea62218002843746706a53c2504d886ac90c00177a8cce643d4bcca043,
0x251e0f93ca523c38000d0e038491690084b35d104fa43086b9d1af1dd067e53431b2b21a,
0xe0003871aceed23ba086e770f02eeadfa7b485803800943cc9e4d2eca5d069084c6170d,
0xfa00fd1f16800922b38d645600be49038851887000da09881b61c1b154a93ca1a00fd1f,
0xaceef743129155cc190fbc5edb832ee64231004f3582d26151b619123c5c21818801bb43,
0x39196572adc9af70fd0f802bd773f47c80000c87de2f6dc1c8cbb99587c00361ededa871,
0x7995a782d27c84c8408fc6cf81a001f8ff5f20000e359dda477410d720f5f3c169303e40,
0xf802f6f31c8edb6569e20a0f5734870001a1b8e8782c0e16456da098c43f7b7a881b64b,
0x15800961f0805f2d840e0e49a5238cf2433483998380041ba8893c4141eaf833660ac060,
0xdc8402fb85e3c1b62b478b4634aa292856001c91534dd1a0c4008283d5cd22d0065b084d,
0x10000401918426102340c3032000e4905671364a2ae3b26a37101c00566c1bb302437582,
0x991a43e000e065e37cdc0802e137507c88356d07000f538d66c1bb306eb73333a3d8442a,
0xf95c406caccd377b9dd07c0156ab981048d7dc4c49d58408000da6e91889889ea349157,
0x2b50e78810f80032f1be6e03ef5611c43159b008b7660c1eeb73342b9b83000098a5ed83,
0x924a0e359b06ecc1badcee1fa7497ca5b6540c0003edb7395c893c838b7077e0f800a846,
0xc002538334b02ae7146ca29239100009e486e5148a1f00353084d0e00038361ee58301f,
0x96b96ad571f181054a1cb8f5219000602a0f84af042f1bc865e02d0e23c3e201fbb1ce4d,
0x6bed4338846d5eb5b7359b37687db4d359ba1f0bf734bdc0e5e14a1681c009d12884e26c,
0xe3ecf91c9e573b61cc2397cb61b0e868f2c9679d4dec84dab430388cb8b4eea0805e12bc,
0x30000203020140c0765b4592cfba81400010100c08050301c10090502c180d077178db4,
0x40604048280ecb68b31a5720c000724dce1cc2e337abd8ca729582c00884656a348b,
0xad44d1633ac3d8bb83cf068018d8584032000a01820c58e52d1806004244d0c0581a9606,
0xdf182ab9ed59acda17b13d118263506400190a018354bce02c5c06002323810174311080,
0x2ceb71460466ae1a100d000e18d270402f0d5e233141a000dc707d381440dbc146f75b87,
0xd55049dbd466b77c60aae4cd61a000e878da0987af859c5631181b00068743c6d04c3d7c,
0xb26acd796bd0d438001b0f72c1b385049dbd466b77c60aad93266b0d80034361ee583670,
0x2282c003a1e0b0380085c78201b006f0501a0a06c38701d0f1b41a0013b7bad39ef8c155,
0xa0e59191c030000c0bd5c54c1b5ab6db6e060004213b5136d817b7cb55c6a8b470b2a4dd,
0x8c0680032d6e54fa8c0e5e87635a0864001b134262a1005800321a0d8503870270186c3d,
0x18b65c343d017bc0c8686e383ee375a3403002f43b1e0d4e141cb6f519becad705488,
0x386a978c2c36f707beaad70d688b1530c03ecd06800373e9c354bcdeefaaa6bb1668c00b,
0x466f0161a1d0f03d4fa46f501beae074d04e030006c3d6a078015c3460c5164d69803a00,
0xd6e1d00602654331bdc1efba20b00164b1293460c9d98a79c87b28058000c150b03cb41b,
0xc3555180f35d8b2a6003000743c0596a2c1313b818a592c4a6506839195ee0b002301749,
0xda6cf9dcc03b2da2763b9e80a180304425b1e986f65bc4fa95b20b386ab1bbd1b0f77d41,
0x386ab7b8333efab87eb0a30178d0805e1a0b000d87b41058000202018101009050301a0e,
0x1b8e879229299cc7c2b2704201507c14a8729382c017ae684000152d4151872a47441e00,
0x403016111b8701e0000808100c0683b9dcc039d8ee7a028600c5e2f986bbc4e186f780b,
0x3b1dcf4050c018bc5f30d7789c305844281677865e4677a704d065e103ce1329d1340200,
0x4040302020120a060341dcee601d96d1
]

private def chunks_1 : List Nat := List.flatten [ch_1_0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_1_ok :
    checkRef 3 9 511 31 468 76 0xef200000000000000000000000000000000000000a5248000001890000006a4000001890000000a4000000000000006240000002937a80000000000057000fe00000000000006f82084000000046e018080001c000a6a000402d0000000480006504038000000024c000001400002600002e0020000007ffff317f007fc00033fdf5ff8000006fb5eb007fc0007bfd94ff8000007fb7307936980000000000003f00000000000003f000010000000000000000000000040000002000000040000002001028000000210000000073000210000000073000000000021000032214000000073000200000000073000000001000000032000000000e0000000100009d00000000000000001007d1d0ffff80001c861fddc07f00727fbde3874afff27fbde3874afffff7
      ((Nat.shiftLeft 1 50, 0) :: (0, Nat.shiftLeft 1 34) :: F_0) chunks_1 = true := by
  decide +kernel

private def ch_2_0 : List Nat := [
0x65c5242cbb30dcf988005fd865f449235666bc66984006f1ba83c661b8820ec355fd621144959a60,
0x154492907d759be06c8d7ce630021059162290550fc4698482215ad1f5be844497581b2e8c27cc8d,
0x9945a9909e291bb98800942526ce5319a54956650015f5d0550fe6199000938822145a839bb6b574,
0x98664002106f4390ec8a2358e6304e12641415d690021560ff04e63002601b2620e43b6258e13a63,
0x11e610018e6308a6bc6659968122660003f15661984000e43b63a0f1385a5d15d18dbe2298c0fc55,
0x441190b2ecc3999230791a18dbe2288d67e67000ba309cf99800986660d4566188d6bc6659968,
0x9900098ca421e64592679845a16dbc83c660d456751666181311c8d3ed0569c188d5218d2318ca61,
0x93a4f16a5194e54956569625a9725e97e0d13848591d606df31445567e63002616ce670006a1b1bc,
0x14452111979a000124486317412c52111979a0000701d2ecc352e660792399c0098c8a2208d29267,
0x42c1c99c9c2993a60e298aa63001895f4359ac00938822145a9a26a000390ed899a40099d0b9a170,
0xe4445926d00269831641126c000bb30e6648d1a07a6a001be6f21198e69841642926a6ce2b9ac44,
0x895e098a429926319a6a42e6c9565494e6f9865193e610024e942529bc00849e22288d081539b800,
0x786410546d9012d9c00014a2807554055dd4b84d90171906700008a219ad98c00969a669c8698800,
0x93c5f1725194e54956569626298daf849bd1986921daa205ad9108290e706810b0ec560701d589dd,
0x6f2116cc8a2345a6ee0e7c8a49c9645804e9cc000fc5561a7200076171b31d80017c7f6ce710024e,
0x69e5396a5495656962760008a235bb839f29c8a49d400592120ec8d63a0f8904e9956016a74001be,
0x556780005a1a60f6e83b9116e90c5213e4142d059001d09d2f9dc005883b63a0f1395f1686894252,
0x4c153fe790027813e375ba361b9247764004e413f64306e44785ba1b67800105574667741509c29,
0x6aa3a8e6780ec4e83d05574665cc6d9e52e9e80f084fc488309c0003fc1f08155488bb30e669e800,
0x79c82215ad9840020c866b6730005c1da4e1d8009c2711da739d2756f4879d8460fc558257f12677,
0x8385f1e1e01f46c845ae1244526d666b0619c000986709a5641d96211a0c9ae4e17e736bc6677413,
0x1c9e01f46e9a90b144521116c599681e04783e740024e9c1af1ee25780822147d6b670000839cdba,
0xe445636780007b194727806e9a90b9d4445c1601204763a77001665a04811d8e9d4006be121ec65,
0x9d2776f2111e0716b89b27dac186781da7083a71124456b55d2984f891671b26100225780a41b275,
0xd562638459c000895e019c796f1b71ba309562f952539bc5d980729d62d8b11c4691d0866000261,
0x9464f0006219ddd4a4150752d9d0000e670179bc83dba1ec35588451197f640839c000939b38247b,
0x9d1b79565494e6f93d7f126513ed2e4bc181b90559c4f9440004c153f52d2e8c22f4c5726510024f,
0x21e549e6554b9dd440629000f6acff9101f90d559041c5d9e1142750020f6e83b0d64458a4390640,
0x9566000261980769c2511edbc17a4e6ce51002756f2511fe51000791e85e93a50949b28266b94c35,
0xc01b41277001664946c9d4001ec655a1668dc6e8d9259c0006e1b922a610024e942526ce5319654,
0x1b56c000781c66017a618ea399c1be22888839ab18655576548de538da4f9d67159d6c1b05549924,
0x87221bd9e0005553803e7500255952539be4f1785a9855d8e84e8e56259237156369d67159d6c,
0x4ba7b9f275074bb30dde9984e3f5d7080691b50457de41567d0002307cfd9f00006c1c3f67507e7b,
0x57c4e9f8009c67d6f9ac2288d8f5bb9f9539d67c9f8008ec1d2ecc38f266681d72906d6ba7e00066,
0x178826ca7f0027e17a4e6cdb29c67d21e7e002789fa4e1685f98673205af6b4669112e90e4090562,
0x9e8002909e6ee8000079178624b9b34b1ab9027d074bb30e441ce6690d029044e57e7d000879e1bb,
0x22a766be7a1992e9d80083a7a4b8661b1be7588d54cbb30e66a04009f27b4ec0f0667a7886d15627,
0x8e6589706d1b1258da375d05589c1b2f0c4979eb96e5d5b0002f4c57365e0025a9725e970009f681,
0x2355854ca42ecc36ba661add69d8009dd6c9fa259fe809da4e93c822145e16a5383a619523a97e56,
0x6258e83e7915c4c5b2421da259de7617a4e6cd6c001be2288863276906409d80018c6a59a77001be,
0x50240905a4235af17a4e6ce7a000117826475a5142cbb30e669d800350db99a5100220046510e83c,
0xa04000fc553f27e0008a235407b40f0943f154fc9f400050167f1424f426758fd1b46a0e5ae2909e,
0x154466067d000130553da0c007f50d2543b1384d68682001404f81503c25504959f90d0ec4e135a1,
0x4c94203e8100079175b793a65994006f1fe1e423089be5c1059f68127c836b9b31e05a7ea83a083f,
0x6de837e50d07823461421c42149e76002309562f9522d94e2c9be4fa04230890d44415169fca1000,
0x450207e466195dd7f43b1384d255a19e80090876896769e9e0991d69f4639dc39995701184442e84,
0x774390ee7c6568120a8400023085fea050593a7a6ddba1986520c82775440e42079e7d0005e169fa,
0x1ec616b9ac5d89a26c4250de10c286000390ee7c655fea048519882781ad1fe85001bc6ddba19865,
0x7e41f081fea054493a7317c7d7828400285a186c198797f9be08dd51e0616b9ac26e86001e077478,
0x7ec7827daea1c00a11167ed0d764390ed9527a86199bc6b878a10006dc781b1ae5987ba1800a1286,
0x7753d1847803dac6b93026e4e6bc5ea2400198676f1fe6f86ca1e8508dd5184786b1ae26e8800116,
0x7c20a054493a7317c7d7828800288782891ed1677685a14006f1fea26876bc5e939b3a2400a141f,
0x6cdb300283a12856ddf9a19fe07e876bc5e939b3a1000a21167ec7b895e02786c1e6865c046a1800,
0x235fb6b2247c81f9f0231b0397585f98e850a514444190c0614ea8098c00755f01e0a46ba850024e,
0x9425294e89000651997b9044690d04910306ec876ac625bc681b526a18006f1fe6cc5e169be22888,
0x2368644c5a1a64e942526ca5321e5495a58969a769462a18009027c08e860e686001119545a9524e,
0x775d51b28b00065199dd7f5160e43b21e883f4ff085051384d6868a00013055fc50829a246519a24,
0x952539be4fa068d458721ed13780221b9d698c00a227c08c39a307b775d51ba8d001e04686ea3000,
0x94d029be4f10c5e16a618ea398de845c9711ec459e1a161035a18001b87d46e840028498e86a2a55,
0x9765b001ad2068d685840d68e0004210de4a3400409fd4584321c19684f90d68a00255a26548d829,
0xc24190e446ec87a387f894a489cd5370426843556d8493c8194e5495a5896deb358dd7365b0025b,
0x97400a18651997b118454128a0a65b7596f1fc5e5ba4e6c95b10c870d5a196c001a06d7e91397e40,
0x7edab8e65d1b46c6ba151184541030a385f89572a023718636a265b001d617d1b75c6110d6f67c46,
0x6b9be27ca66b6860006e1b1bc98c0098c14059fc5093d0c8263f43996db31785a6fa61228882363a,
0x9e759d4006e1a9278917aa8e0024e942526c653956546c4006b5b02449e7aa8a001bc6cc6d1785f,
0xa3a3a258818e68f3f4134b8209ed0478526156365c6379ec000e68b5ec4641275499240c28f00029,
0x3f6220e4355ee41901244b42706101108fc2f0c497a90001dd4b83b902415c44e135a1a3c001b68a,
0x9edba91243a41dd4b8390ee403f6229042003d715e904134d6374404041c3f0d5371cd9ec0004c15,
0x6e87a1795ca48005c641156435ce441e9baa44001384d899011fc1d486900026378224a187b1fc69,
0x4ba409f02041122a4105a4692a4c5a16d215e81d10d01a40009390e9c41848693002410fc5590e44,
0x19c7e5ad2110c1d4047e00122079011084313505a4c5f485670602a199be9cd389e09c26d974e000,
0x16a2b17c5e2468ea29be2989c205f26aca4a14614e43959e2910e2a60c7e001d50e43b3f6904e079,
0x1f1bc6cdae16a2b17c5e2468ea29be2989c205f26aca4975850762a4de29244001f87b1f1bc6cdae,
0x9d1b4144f0f93819d7b56c5e6e92d9124090e414e0005bc465ec666fa73612782709b52d380007b,
0x27696c111fa5142cbb30e661f8009edd68847e04c153f4392453817e719387e0016e10d010741c,
0x8c245080f9f4213f08741435121a196c0005427a0dfc4144811dee6867f4e0009450b2ecc399891,
0x7fa811ec858967d00023089139ec0017c60781a71f5bc7fa8708e76000d436dcf9740042d387f516,
0xa067d1ee25780821f5ad9d8008c65b8ca338d2359fe7b50a819f415939a69da5b000711c9bc9fc00,
0x4448d8d8277ca37291697c0399d8001ec657828c6c6638b01e48c5e6de308be2d5a16a11e7d001fe,
0x7cc8d2994ba140017d2198e86892850027f9da7d6f1b3178786bdae27c9b6a1fb6ae3a07c618e5f9,
0x4f29000263199217e42821d05120476868e001e0a3066a28006f1b37f85e07daf4602d0b285894a4,
0xa287fa39dd0e43b3fc0fa402848469a44876844e125714e00079d30214826b69100105121a121c95,
0x4811da19d800485fd98c691b4875cc4811da196c0042d382ecc373d380025b9d9387f516a1688,
0x5ce8a000879e05e939b2a20009d8fe0e57b125a10d58456e4f1785a94e615ce5497c6d95a5c96285,
0x8e65b0028aa225b96c009fc7b5ca8a00066a12850028a96c731fd7296c0096d1b0a68596c001a46d,
0x9d99f125a10d58493e7394c5f951729565698e58971380028596e76a227f196604445e8da618de3a,
0x952569625c97d9d2922304c293f8fe0013804414059fc5093d0c82696db31785a6be61228882365f,
0x2ecc373e5b002834f5fd03c312913052c856100022888235ac67c491183f686265a1840ec6193e53,
0x1bc7f87948d2708a8e001f94f463190166f1af42e8a1e0616b9ac26e8a001186102da28000450b,
0x2228a0001442c1e9f67d00283a281442de007a639f51819265994009fe8e19a7d995270882150a7d,
0x9f68e8d6348ca3146923a28610b5209f40069c8a2208d9d9a567d74184467528e0011aa14616bdac,
0x98224168e000130511842c1ea28009fe601767d5c9e05e6760501618488509be0986a46a7d00263,
0x9906a5c9bc1a07e0005d191b1190009e276a2a8e18dbc6cdaf169743f8fe001b19551a9525393e81,
0x208469ad3800278235be1a52509c29554fe0016c0dc7e104d336a5d4e0768965b9967d192783fa76,
0x6a895205ad9108290d5490427901243f8003f949291386b869495a909c29255553f8001b46b6e97b,
0x4920c199dd04c1552485209ad4e000956569612400263891dd56c13054fe1d85f5ee8614c695fe73,
0x169086d823255557a00014c541197f7a0852f0c452a5e5b0001d96214c468457f1fe4e93e6294e54,
0x2247755b04c15524a45b17b7a0636f1af8445a2985949667528183e8519b597958009a91a4766c,
0x7a16c001bc6cdaf8445a1665899267529083e81906127994002708529983990001466d6059721658,
0x267554959962e19a2d845891645665e7d001b76d85a994000540f3ede8001492916c58a6518db1,
0x6b07826daea38008413895a560005d178606f1ba889b79103c1986590e745ee40906860024e82609,
0xfe959381996c6be1104e2c14cfb8b50d0657d07d2321a7d2909a550bb30e6695800184656f1af,
0x3e9550642348e5600210590fe4e16c95a0c9aa6c994464209507d555b0008ba56958000e83c6267d,
0x8dd5f5cc6a159af6b98c27e560025c95a59256575fa5493e53958001d87b839af6b89f9b0009a908,
0x8da5c1ee6c844535b0004712549c1398c209710d9645395d7f9524f94e5c0004411a6c95a6349636,
0x1da5614e111ee10590fe4e138001621f26c958009f5e8a196c9fe8e6da0c6de3a97c788e65658237,
0x6319f15a3c8ed5555023291237cc3097c008457f93e53952554928e19a10590fe8925a235a797000,
0x591623fa7897c639566a9515594e4f9b10d04e754751c168fe0002307d1a9b0006bdac2348a8f5ed,
0x5f88797cfb4341949e369b2638908d6f9b91aa3a5c6398dcfe0026a9b1559b00004e754725f00210,
0x8e5674e076958fe0028e18d6259c00576378d92598c7d59d38001e84e25c14cfe9fe8e9565494e4f,
0x14d629fc7b57d1d97c484341f5541d2ecc340a664e0003f83a0f20f6385a164531318c229be6e63a,
0xf620046095b0fe1745e181bc6ea0f9103c90de84e0659d162902411f8009565494e4f5f97f21c59,
0xec819108290d95904876828f10c5a16d7a204006e85a6e095205ad17d721344e684810007e0d838,
0xfe655840790810d96214a6271374e0002348a7b4fe0006518c667f5169002e50a8105a4e77439,
0x5c2637743b139a15b00021c8d228fe6b22454e3d98e3b0b23c9f9745c27659c00050164f54022955,
0x659ed0027e5d1845b09c26dae52c6d8b01e5c22d3e8476583e63800135dd98d7034cda9758400276,
0x2990d0e43b4e0810018e0c42c4f5408b08327e2d7b443109972989c4dca6000fa0d43f5d16c0f89c,
0xfd670004d610fb0fd380010da08395a0a60022e205bc6cdfe1785a0d02ea39186be877f47655567,
0x5c121104224198e000469f9680c45a7f18e001b77e6651682007895299675d16811984001383e96c,
0x93e810d02e45938434fe0e43b5a85a299b9298006393859d6c0b27e4e000639741685b6f1fc1a831,
0x9ea3a8da398dd38001685c83998d0d0b9fea047d93e6294e5495657964fe001fd4618421e5595253,
0xe43b1344e685674c49521e653f80093e53952559959525482505670002e7fa8193e53952556de65,
0x50483209be6567711ca40009559cfb0d595291ae9dcd336a76974a40003b1344e68567000fe4e10d,
0x3ec355b095684426117098c6a785af6b83127d402540034cda97584001315048320a1a5b00029131,
0x59cfb0fc3e29276610950017040a639ee241a88d6bca4001b7994788ea398de36451132903911845,
0xf9029d984254005a1728b6858b0a4000a69fcfe255685d046254004e0959565494e4fa05310d087,
0x1161edbc17a876bca6000951745e181bc6de309562f9525393e814c4340b8874be7f9eca459cfb,
0x8c05e16a890d02e08a2f8d9556f9b92923a8de391f8001d85f2982ea064f9ce5351254082557e4a6,
0x2559564447290000e446434950008922d41204001f81004817880370e0816c4a625414059f97f142,
0x2648f451198e6368dd721b87d698a6000816ddf99945e168142608f5049d894104c56c20da71b172,
0x94e4f4c40f04229065fc8962a50c5e168a76148849c3b60c187bc43290006ddf99945e1681f0823a,
0x67da51348f66cfe001fc6e816909f09043b8597729c4368ca60005d179ba17400290a622c8c95654,
0x4664f0ce534025410d245e46c4e25a221a555400891f01b138221ab3fa4290542001b969c8f4e000,
0x19461174a61694205016555a4906426a1ab2648f221ff69c331b1f15e443298000e43b3fc100b931,
0x140593d63800781dd0bc617857910967001ff6e4200c23a4f63905a3749a36554002248b231fd,
0x658a310dfd5e4616840059c390ec4d6557928c617f567001dd59cfb184780d43e5e616610a366167,
0x5c06c8589d68dba906426f000891e029494041675c85a16da1774fb184355e61710d67000390ed95,
0x99294a7859a21689c6aa3d00043611bc29e166546c111706f0003ede80653d4641f7b40065844,
0x65a2d8b13020da39043f909705d1a81063a262397f637184788d9ab4509b0c227970001003e5d256,
0x29ca3659fd358dd185771b16d34cda724a6000358aa296f23d971778586128dfd8f4001686c4e256,
0x73cae3cdc9728c13040092dce6f0005049d20e254c41059c00900a66396719c668f5ed0e43b655bc,
0x59ca326225655a07e8100e62d2549b3ed0d8b1706a6561153d104d336878460317d8340a1d86f0e7,
0x8949d59c0059da07f51628c63654c10e5dd304001946130579680005de16184a37f5670005a1b138,
0x2562c5b21a4f530260867e8c1084426117040c6c1b431784a40009d28d41680000ec353ede804140,
0x611a37be41062427e9146ac8f1e488661a1298008aca48b8a62058e59da089616654101785a0e62d,
0x3c107f22529c9d28da07f64006465184781c54330579108a6570352900019c6c4652308cc100043,
0x2986119c6c6ad38220a6000390ecff59c0069218904611c6425e5a810d8423d98298002924e6c5f7,
0x5c1305683895fc2248b230a75024059da4906426ec716a23a8e4a66c5d4a245e11a365d23729000,
0x2520c698461147d5948d001d446846116315c1658c87d8d1a68d5a100251611d629800880370e0a4,
0x6308c562400824149e428d9a88de3a8e48d001e01b1389a90b2988d0e44d5a08d0018d684137c08d,
0x90241909bb1c4616a1ab23c8869c6c4952c0a0bb30d4c999a1001b11785a234370e83c9f5d45a279,
0xd6105fa091864f94e547394a074bd315202e8c2725ed00088491a5969ce0003a0f27d9e58c23158,
0xee406324150a42185bb508009a58d841f01e061251a526e679a1205941b156278580004c159e567,
0x50800685420e58d1184559542002106ec3919063509a18580016871939b27b4004e1ed8588c7c158,
0xe83c68679190626a12c23c282ecc353266508008586518542190796a1254b08f09c282ecc353266,
0x65a4123240561a1000a6758d336a5b50800235ed50837245e01b0a6758d336a5b234005086c78125,
0x42d9f0749b531a923d9f0008c25196530430750b858006843b0d5f07a0944a94c075a10017710da3,
0xfd04da1530947c03b5a99f184708159f000d33698496e3d001a1186236f43b859589024168c43,
0x23094649e90e605001f05603b901a3905a30019f0e5a104c1552957232406924167c00531f0251a1,
0x4a8616de55234000dc915086b8f59f0750b10c4281413054fd888440d504068fc2f0c49799f001a3,
0x814004a91d1859f0022529c9d28c8d6ea421919f83c3b0f035636107a2095fa4193e4094d579501d,
0x11820581278de36970004b1ab1b1384809b06e2748000076053f018069271c46f4aa51000bc3125e,
0x14c549455790241909ba7b4786a23a8e65c19461480bb30c1c998fc78da10642949d20002558314a,
0x17520264a721a026e5ed4800027489240835260263c1317a0869c1e0806c2552c83061944001758d,
0x2b8f3725ca36486000bb30e66970006a49a550bb30c1c9990240c4f159e3944005fa1093e5395251,
0x6aa2d3ec189ad892188311d576a02007c6394478a2ddf06cba308566f25c5509a7d85213dd839e66,
0x594582686c496064b0a7074277c486001387389a001e8480a322c9880a655245a17a2e04e2c83600,
0x2648f5308d000a404412234360e03d824860f27d83c8922c8c1685e6317e8405393e539525519461,
0x222546ae531726f364000dc3a0f27d840892307b6308d04c159e50014c58594a4001589024190a61,
0x2248c234d96303755000290f304c15480893654a0014a524a7480007c1a1294f30008c8906c4e09a,
0x1724e528005283d0e43b9e5549a5950dca727559532169008f891a86a86c90877905a93f89b3f800,
0x4e40f8883b0f0f355c005514a0de7d5280004c1548154000f30f4390ee696562229c9d03e166e939,
0x738000e23d7c9ea251570026b82483171ba528003f94a2248c6e85c93957056220ec3c0d5853f800,
0x2348d000a322c986a9b68b9ce480379f520001579a66b8b62c481457a0940d9f24800093883171a8,
0x6b52000089985ad265d80024e6c5b2185ce001ba9846c23e21290000dc3a0f0a49f43d2248c9e58c,
0x235543f8f37383d0e43b1705f655ad29c8d0001d971203f88d7385c17dd8550f30f4390ed9529c9d,
0x8f49460a000005c17db86b4997d8006243855e7929df0859df0003d0e43b9a50b6544329d963f800,
0x8147b800350d9df42c448b62c809344cc8f251aa4dc9b234000601a4150412184596020020961438,
0xe2098080042c919ae099b4440d47b5958c115df0008d28d579ae098b4368b1f25149423400235b2,
0x274908189155c8d0026b8262d110358b2127b94527c0f06d34818000de7d77c003f88d77c8d00036,
0x4e069ad8920c356e612538fb26052069f1818009b4441ed6558048818002455755c00939b18b88d,
0x1646c78d2808e060010b2345f7d89d241f2295a68cd5781a318c9919b4441f2126c09f23400515ea,
0x8417e6987c20c6c8492611a3657e3757c009ad89830836e6124e098264568ce108c87b1f061649e1,
0x4e2c3ed5f818986a9b69ce2e9ae2d234005f8f320c1a53a060023106e068b62e995b78e89826639,
0x4c1559e2280035234008243583d8c1b03f806122215f001df3f88d0d838809e81705f7d89d24149,
0x540f4e4a4001202348922c8c7da4e94252809ce94e542695f0dc918f5578910b364a729043909a3,
0x1ed83c3b0d57e68c000dc3824557274a37b5ba1724e482220540f291362515f0003b0d60048000,
0x1a328c8b261df9ae69804350da0f7b85a1c4680540f9b50e42e5c77c007a209526658b22e8b601,
0xec3c0d5b77a22e524138b0fb8b6012609981a032e8c22f4c57248d001888de36541522941a80e01,
0x276834f41e080997b90b3f9130d4433ec188a0fe000112363857ddf9385c17c5a6ea7383c9d22490,
0x787b260f34642277c001705f6b5a61b5b027dff0781a42e2810ddf0024e1705f16a737d9d87fdb9,
0xa0d3d8b1df28da07f42007c7b465df001ee7c83b0d4a5250fb77db18ba2d6018411d0ba290564c28,
0x7a89f001317dca32605c17c5a7c9aa6a0a52509f699a91b49f001fc3f9df2248b7b5f6365ce36400,
0x414350fa1777c008b01e8b50b645843f80027e4e1705f16a737d9ff4e09d240311b46c499e108441,
0x7c9b74c0948ba2c8b5956459311c9f0024e1705f9cdba7fc9d224907c9b72962e3f9e751439084fb,
0x598e7f1672248b231407b5a4901f69064e73a427ddab064887fc8d000d90540f27ddf4c4a322c98,
0x556415c555001d944e368dd7310455668d900016639fc2248b7b5317da4e27c00236200dc3827c14,
0x7d930994908b22e8b5956459311d550024e1705f16a73761f66a9389109d2423a1b46c90e3936640,
0x8b59564447760007dd31170a322c986e9306dc908b22e8b5956459311d8e001557dd31168a322c98,
0xd4fb234000e4fb0d61710d785d44577c006aa387619c64d9e294393ec3510217760008de364f22c,
0x3ec980008d0401205e200dc3827d5563a4e1705f6ea7327489241b78b9d8260997f47b185df6543b,
0xf973354dc73555001fc6e8150580f27489639b7938671885f890a5261950e5df7746527c000ec35,
0x6644561041425730ac3e78def0c89f0013d5562c8b53d0015c56842570006559628c43358dd7b55a,
0x1ea4e6c5f78b86203c10570357b8a7274a3501bb6aded0647b6e08f4f48c22224855430503f9e567,
0x8f4a7274a3175ba6e1ce938791e88f48224231550e5e96601555043075094f400880370e09f17879,
0x3e5c43c940009d28d8c6ada30fd8f26d405514652d590909b0001d8150f49818500000e09157d57,
0x1ed4a80c1d069294ad4e08c5d0020f178791ea4e6c602826248b8622948c252696262d8b09b7b945,
0x8c5763d0978c50174004f4940ec357a20917c5e1749d224906dd498b867188138b224774988b4a5,
0xe83c9f60f2248b2305e1e47a6ed8c7b5ce93a028247b0fdb8501ab292792648f531597bc889701b,
0x16079000010080301005018080240a0300d03a4591a4c93647922499287e2188d1909f0441217437,
0x76d2b768571301c0765c1f2077ac931e4007b478501b524d4d970ba309096f0e83b5d073cdf63df1,
0x2248b231b2292247e1b41943a222793fd580641f1e49929d527d2360fe0e628648ddb98e07900079,
0x64076000796ce6018db22808725dab6d2442289290da51a5aa6a47a5843f90590900454ba791e400,
0x2181d43d09068447d18f28c76001469701b4254b110a063c8600163584451f8006cc76195620fc45,
0x63c441010b7c41d234002809728da9515471c65c084224ac86000130567959c3a891e0284921d8a5,
0x1450c0641f535e306c940001d9714c534a70794523c000e43a8b5dd891e08b0651f0a1249b329486,
0x7841f78c571319226c000fc401450c649e107c4c78c9b000a5264a789150621910603e1344c63c3f,
0x6d47c1e1da26c0023d0f4b00f1f1093fc9426cbd3141a534ba309c9250005301b26e1263c6414129,
0x615127c0028c90895501de366a2378e09b001b2195b326c9424893291b51f07876894000a1288a4,
0x27e2843c7c1de711fd2e26c1907d921304a58d621b47a1352242a5c43c007692c1b47a99d0f00205,
0x900190fe417d24328e446ce71641a8138481a56e500001b47a69d3d000a1891f86d1b503c9c3fd97,
0x1947c6ce2528c9b000781b47a4f5106e49226e3827db38dc738d9215441b26c007687c1dd104b961,
0x1216e52400501b3194631cc695843f6404e1216e5000028ca5895916c0481fd635000026d4003d10,
0x6a4928e2378d9401a07169d101900f4b8ff0641f548a36cc73525900fd621350a0765c484760004e,
0x4150b09c8f1e400661920e48d000a025ca36a5b31a479002090d4791d88d250a025d880f90f26db5,
0x41571906404b92909c9b000435690b5d83e076414164009d2f25000570796c8656cc8c2948d0f843,
0x1ddb225ca36ce711a5b86aa4490c9426d0f0e43b134fd5e95a42c1e0fd041d8005ee749064043c00,
0x250001e4378243f5956413879001f255ca1826120fc79000760dc918f624780a124a217a8794f47c,
0x588776a6388de36540a12494069c6c438001344e58c6c2510903d0e06d3a2849269d0e0025c07922,
0x438001e50e7c95728492825b969c358e06c8dd638d84851d918b22d438000dc3a0f20979e790f90e,
0x138b22d64d9125e328c53653018440006c8a025ca322e25439930ea2d7c9578b0929b54542e5c,
0x5280028492230a5849a70fc408cd1028c9d2358d8c8398c6794d94c061490011079d451125c42d10,
0x90612908886ad49000396903f11565550009e4ff4e5f05601807d4c9701b42d2b1406c1e22769ca2,
0x2389224188629580fe4084a41222426ad5500105525f228c9d29ca45527952958238939018862a72,
0x145090765c531890004c15c8d57c000fe125944915d5a621922655a00089221586ae4090a4156800,
0xa43fd5a624895618a07c996312b1c46c2695a0001d9714c630006209957d635946c101a728997,
0x8e0718de3651d508b0a124a2d50140001490ea795549722d88524005555a2848c295a757c6c58d55,
0x1b1a7694a22718c65d091455a0004857d9129d5a000a1295a757c6c58d55000a025ca322e251f1a9,
0x4095a000711e1a9624005698929ca57c95a0018c6490b1204d58df01b0a169d89001552915a58d65,
0x1216356800551f2275950009224154638009e55a2389224c904e4a45609f3fc1f625634ac4e1225c,
0x9e4ff5601f269634ac4e1201d97102500001c46c2689a0003a5518e0015a0e98e654a1295a72346c,
0x53c30524009e4ff4e5587c01907d0476d2b1398c2389366e7252400824355243e5015a230892918e,
0x4c71000a452549000711b138884a2239891c400524397c2006903f115045e1db10c296608e24d51,
0x60220a54c1d800044121d867199b3439400dc918f55728c9d29d201c5492488c2344342c1d63146,
0x503209946500002488c294765010505032099465240048184120475e1400008d0f9806083948000,
0x7a8266dc00639955e1a30003b0d5856580013c4e661950004313598638006104811d785680050105,
0x108415e0459e67c681ba0015a6dc8e24c906a6388de364f81907e7c08d0459c46691b7001a329df2,
0x59c49691b70009929d9c76c001d9404148905032099673f5eb6904510d7876000238932419b6719d,
0x2962c5153c0602252d17090631fd2d6e8006c86545d49659da1f1b76e9db1d940761052258405178,
0x117569ea644228b5478b1df0006618c7f455ad900199113f90c18906285d8437600064d9c8b492
]

private def ch_2_1 : List Nat := [
0x6a0776dc00198631fd15901d8295f282c140d43e4f1dc061d8001d86b4a19120b90c350fa415e9d8,
0x891b482c1421c350f93c768189c5dc6e8006dca025ca322e256e9d877c92241f20513c8da378e1a9,
0x8c1f0a5675ed5b9043590dda912936e069760006e8a14fd448d81f8dd678e17b6a241912436e800,
0xfdba001b76cc65198636c91528097900196e9d82859d6d042271765e6419c6436b6446dc004fd44,
0x1674f01876179424274be9306423511df000436116e760006762482db5108410506d1e97659d6f,
0x77c0028c9d7b5b86e8006cc65198636c8a06e8a12493d6a55c1a4730d5a521ddf04d160641f51073,
0x670777ada91a073001b27b5896a8a27b8002849269deb001ba670a12488c67993110465d8671b1a7,
0xd447829ef0006418dee6cca028c8b894776a6381a2377ae367c947051df0007377c647b8a028e25,
0xfd76800002808b6253c79e36062378e1a96a07a241aa695452714b0911609def425841116f7f000,
0x6d5ee001b27b5967b98519478625fa6a0ff19ca224c8951422801997d18410448425e30b1ee00044,
0x21c350f9b559d3c3fc6d1ea36062008dd6f8e1846a979272718a07a001ba7c81459dee281fc1b06d,
0x3f9fc00065199b2281a98e0688dda58d8874fd3c064130512e7b8007b9b3194666ca246d20b28014,
0x77c7a284924f5ee6cdba230a57f2368de386a4a01d9206104111c48425e309c2c50c730013f51c14,
0x1e80050c139e567801987d184104d336848275096f1ab0ace878de1740230c8c8519c83b47a00073,
0x641a7ec9d7c81452c2c424436108d44c00451191d876002378d9130651419d5c0d43e1e8a1289b5,
0x7a44d145c55c5cc3f0d442105096643959e79079431e80019c6c4e114000a1289966d46726876,
0x7c445610d336a32425bc8c42c3a14678dd0230f0328c86d1d23b4ed0004210509079676659810113,
0x2694b0b10910d8466071001144e15c8cc3544d730f90c0fced3b40004c14680813f9b4001673fd99,
0x1cc001c6207dc3703c106dc738e897239b27b4651e2396cc991e8641d819069b459ced284a2659b5,
0x8d82208473285eb6a8681a517044911cc00671f28dc118e1f76a4191dd154586d09def425841116f,
0x2296f4f18409d091cc00285eb6a8691e80004c140812e1d80022ca389473050fe1cc0079d4751439,
0x199b33b40003c314e89a000371cdb3198631d87a82db589035044167dd670657b455fb4583f1b53d,
0x1b328d0e895b51d8773f800285eb1ea126a9b30fc401a0702957a6c06b1a000268ff0e9f2890a3,
0x1b56f96984491094f0273b4003b6240f0ed00010049f71cc001ce20824110d4683b4fe198631d868,
0x881f74f03706636671fb8dc778e1a944c00198636d4763b41105a207dd670dc1956d7b455160d43f,
0x895b57e0791dc0f589611346d424941e4001a0ed6cc9022ca3895137c8370ea2079cfe3b40004414,
0x73dd0590df1e4000f8fe1fdda7886d0fc9458909134fe001dc7786d13494424fe001b322ca343993,
0x439b31e4000dc3c82479198636d5f803c9f3f988835241a65a2512269d092e8c2229bc838e73b83f,
0x10dd87706d37c001e4df6cc66891f80e83c03cff1e40022ca37c9e70e8df000138b1188b47989066,
0x4f0790006618db55ed5b0fc357887f37dfa4f0697616f424d3369bc39cee73dd03207f0001809d09,
0x8cdb38e1ff22ca3294117d1528da3764d100e868000ed1e41105016881f7461670dc7f6cd1922c29,
0x3a4591a4c93647922499285d93a50949b180a538ba541c46273861280971cc79284927ac7a6a868,
0x1e4000e44658873001ff7d152538118da5c8dd930e84442c71000010080301005018080240a0300d,
0x295b0894771c4790dcc8045571c4001fc13081163200051d450842245c7f002121cd936444712163,
0x1e59364447121631e4001cc7e62d9a11c79000378f4917a877001bd280971e9aa6be381685b22ca3,
0x640a569a331ba321da31514790019379d918301311c67584764b952902369063790e38911a832000,
0x1292e9024190e446b4a52159061c3f37c000e4738416228c45640c8000771e4c80e473589f466845,
0x5f588830358a83e19d619e62937c3f4b9929f0a56413b13a05778c800082215ad3b40011c4858679,
0x118445e9755ec401d46e609ae28d0e001803f43537d040fc405e8fe000760786742d6b10cdf000c8,
0x301cb748b139400974a92a9d1391c392cb0301cc2c000394e4700e40017a5ec431b9756b87544000,
0x4e000118454119928d194cc0f0641a4b5190001e1d90b1b8d436dae898b0395190024b86d13000d7,
0x5f0671b84342c1d2ecc34e01388d0d28c1f2fdae899cb360c6748b196dc32a4aa39079001334780f,
0x88c390ecc88316119e414ba403f8000de3d244fe320001e6803b4c80de3d246213f839331134657b,
0x6eca525d444fc29320000447925c806ee4490cfe04c1559e100de3d1dcc884d9960a800d50e1e400,
0x3201388ddd458970801f4fd4428ca5539a60846e45cc8001f94c06703ddd5ed159001990643911ad,
0x8e1b83f80032014059f94c11519e29066405ee2a11845905f490e80911ad29587510410990432000,
0x45da61b8c8001f94f0675eddd118276690b6110e00014059f94f11519e369017b11a4167a438de44,
0x4dfd4581f0814428ca56454e69a318ce32438000e4c8200ed3f90e04ddd4581f0813f53944084a5,
0x454629024190e446edab21cc800079880373210e7e5e7a4467a00ed03e2959e2a5ed806044a1e400,
0x6ad849117690e4143800448150580f458984c96b9f0d6374d3369c9438005ecc805416774c800112,
0x9e4167f51621e406adac696441a64326e411357626c0043867188c80ed679e40f7f5164c8879027c,
0x4d51990643911ab1d5aea10280b53f26c005f1100f91b414284640043a4f94e5495467188c80ed67,
0x6b1190001d06935464008803726c393206795512950150580f94dfd459e82624f2809721e404c823,
0x46115904d4000540f7a0980fd5e6404546c008f4913f62111999410874651e054317751f1b875,
0x911ab46c009565494e4f464390ed5e8f4913f5190011946d1e2f4c54d55e0d57f124fd2e8c272519,
0x46d3543c3b9e52e9024190e446edab21d0f0010f8424321e446ad0f0023d244fd0e44643d9990c87,
0x21c9b0010f4663d1dc91a00fd884395ed7c4406710c3542de80751e43c00585620ed190011919c62,
0x4400019c624ba4090643911bb6ac8743c0026c1143c370e83c46679578671892e9024190e446edab,
0x9555e9503b0f03594e107764f2809721d7f125101d5a96b8698856e9704f42d8b1491b001ac6946e,
0x4e06e8bc758b5ac21e235343b37cdf0011607c205113d0023d1dc91a02216b86e4e000881194d50f,
0xe43b21d385e96b43c7100043358dd42cbb30c1c744ad96caa734dc89c755d9ab9064490d3800067,
0x1e400284921c464178601e6302309b04c142d22c44cef46c374f63d1dc91a022137d2e1d9dd9014d,
0x3b43f5f49b0005e1811957a411890f90d88911ad6adb8272388de36541513b41b0c17d0fd0464049,
0x876209b4660e169b96a4831b57d8aa294e81b0c12226c0090643911b88e05b8ddad8d89c54212,
0x75211c00037c0f8a49f8a9dc5fc5743c004e937070df001198385a6e66120d7d8aa294e93707083,
0x621508da378e1a891243905191789b20c700007926c8390643911ab6e0701690f210ed6f9561a65c,
0x5905020c000f10f20c001785a6e661210df5f6298a879002240dc3a0f2798112e280979007022ca3,
0x3b5f25403c8d95e8dc6664daf22c83000df03e2927e2a5f66116d2d9024190e446ec8b20e7261983,
0x4b4132d020901de44d049044f2e8c290d8b910f16adad728f73a9c9998ab1e40020c846a9bd8e05b,
0x7c860114ed28cdf5fe298a8830007946483180678315e0ec3c0d6107a1f222ced5fcdf9c84927d1e,
0x7c85e19c3a0f15e1e40020c7925c806ee1037c3b8a62a5f48a6f45e19d5e1e4000e43a1cd6458a10,
0x200ed2085b6e083000790ddf2a0083200ed2085b6e079000df8a62a61983108830007928a80281bd,
0x959da8a4154e902814ed000fd26e2a95a2965d3a1081c42c9b001867944203d0b7681e1590426c00,
0x358dd734ed0005f16c60509a9985aa1b5b62722e26c398b62c3b5867944227d0b52c1c26c000d62a,
0x10d0f000ed0d62a8a53a0720542c43109dc67415135023b400619e5354dc03c9f4b419410551597a,
0x8a04326c0061985354dc0e65e9e54c3b40026ced1b10f7cd514e8420610b4842726c000720542dd7,
0x43c001b87da152104ced000378f4917ca8020c9b25c8e25996292211b1da17ced8aa294e81c8150b,
0x1b12104c1559d6458a72128004667243c3b0d5e8619e54b44a06504128001f9639e4494bcfd41020,
0x581645944e12800759232690f46c739c97d3fe560810c46c00581651211b0003512d8643c001285e,
0x8a5628422a28c875f57f1144a0001d8150b7cd3a1409f8409746c003b44a17c5b1827846c6c46672,
0x4bd625903f4bc001344e425632686c4892f00278a20675791b001f2a008346c4a9701b42df34e850,
0x1e49b1283a0f27946e0c19c664bc8021083621b9542388da37128005f62a8a539280974e9880701b,
0x895f26725417c14059671c05e44867321e73f879001b96f6388de364f08b491be988691c00004470,
0x86130904a025e29066439c93c8aa448d9866e1ad6ac418e09c41237099db5109b000802124f20e53,
0x8a62a61841108d5372646b5b09107590e415d43b5b8d6375cd4bc0005016449674546718a403217b,
0x725c82acab0010567442354dc42c270a1de358dd73538001f904d167f64007c9728db64f5fe4c869,
0x410ab001867cc358a83e090308a56b5f1de4c8cc11a410a913412434fcd336a443c5ad6adca3dcea,
0x26c004e0ab2ac0004c15448ea001167f64028c872ac411090b60c358a83e8a56b5f1de4e8460b424,
0xf99d354dc734ab0005e1809b7ca24a00674bcea459fd25ca321cab0e43b4396b07c434c9838a62a,
0x772720cd0741c00358dd734f7001167f518280970c019081304ea78984160cc5b59dde10cd637583,
0x41d3d0f90e22c896ed070018660c424f4000d62a772290c9324380067442354dc60c35424273dd7c,
0x4f441108d537101424f71596f4389c52e280905b455a91b418001ff6e41916915438009e2611685b,
0x22a2a4c22956c00061a87ea617ca24274297e4667f957000a2281bd41c0041d304f22909c188a986,
0x12a200dc7926cab04c1559d0756c97061578e05b4e2378d93c546780ad3d4de2a8a418001bb615bd,
0x7f51825ca36a9a97e9323c46b089d54698434cda18d09729ac324e7720790013a4dc2b0b11812800,
0x23a186f46c228f184da4610d336a72425ca7882732d1187ce91e4006a5fa1ac27425841116f26c00,
0x137e53018e298a98525ca34f1fe0a49b002784f4358aa29128b7050163fdda3305a44c7926c97,
0x4c014a2820890982690d611da9c86c5bc790022906a2a61841108d53728a3ddf94f10218c227f8ab,
0x4e80f2ac00880371e4390ee797f51825c9ba28ff0589a1e400134426749b0007926dfd4609728cab,
0x83063468006220d9e05a37dda03d010001c4e80f59dda2506c324000de3d245428909b4046c071da,
0x54ce933c1987d222b4e22e9ca250002ad011344e46967769092505a1b5a92500003ca437ca39e211,
0x998ab000390ee7925097291396f60459dda8a4c91b0b416a2a424a644d7d1345046cf19b88a57586,
0x2ae2a0f83f8a53a06e0548d0c0c0ab0017f1204f75a5c2e8c2425bc9b6583c67759a78729ac39ce0,
0x291da1e4008416425ca32b4ab03c9a4e81b48c6a1adae2ac000f035159862b4007685a6aa0d6a46b,
0x2008493dbd6e65328c5b951af18c6a9565798a59060001e411250ab0dc9150a241a86b1b1ae28d96,
0xa479000167a094001da5dc1505958902411c4376909b1e4006358a13471000710605c1922541c79,
0x354dc3a0f0879d3328ab0022520c85208a3909b01ae62490790ec3c0d5a4906402512a99d175053e,
0xc8307728d13d78324000f0357c99c0441411e37881177fd15439128da7c08c303e53c332272d913,
0xdc3c08563849611243f3e4ab000ab32437881638496115c5577227814ab001f267011881177fd15,
0x540378d821881638496157a3712455620fd89cb42f0c444ce83c21e74ce1380002ac150580f7c950,
0x2ac006e6381bc5b1c9be1e45c1f0832acce0e43b380c90de2058e1258457155dc89e051e400059f2,
0x3a0f02da1e74cca13c002adf267011881170c9dc10c4f5e04f000370ea2058d5e0445719ddc81e05,
0x879d33844f0004f0ec3c0d5f2670110523711e2045d1544a369f02319d3c548cc8641944cd5370f9,
0x1bc4f0541603df2540370e83c8d821881635855e8dc4919d88678fd81c3f2d0bc310f944cce3a0f0,
0x9504f1e62517c7b1f1ae6c0a513c0020c85191b97ac5b1adb01e4001e464180838947b1f1ae6a638,
0x23d2c184c4000150580f4da31086324808d5d105160bc0005f1ec7c6b9b0294ab000802124f62653,
0x8a5468aa3160a32324007806c7683b0d5825f98412e3d42e277fc2c324000dc3a0f2205560c9e411,
0x8dd258d8ca0017278237044148d911328006b88c294a36c05b181eb8ccbc310c9044147fd674c033,
0x251825f91d6104b8f41342e2750c2c388005a96859847384000dc3a0f15e38000328370ea2057411,
0x25e393287d1b9b07aca51905e380e10e4e2044140591232400389da0540f4d93124535584e200035,
0x59d9f769178ec350c8e119d796123c60a3e28e3f6b0e1001ff6f82c230a552ce1000c9194726a63a,
0x385e019deb6fa331ac8c294a3275ad16cbc7692a0ec35608478c9058c4270a1a10a0000441405a20,
0x2f0e104d8c4a90b03d36260915a8391118f2f0004741503d364d01b384003a9f950da0080bc00065,
0x4d8982457763c443840004ce103d2a07a5c534e1001362601b2456a4ed350e41f434e10008c294a3,
0x261775a87e1123d24443350db299045e8314ece52c0a60011d03d334d01b38800385d4474390540f,
0x39e0c361d22c5c870ca92a9d1390af3d1a6714ec298008f542600d8748b1721c32a4aa390e70000f,
0x7d152a8003849721db616c726bc64388132d113299da4a8cd0d4be9701d30d2d8741f2fe2672cc6,
0x2c5f94748703d362c4002d1132a80f261325dd6a07d84350db0e50d884e52c0b10012a079ff51064,
0x25c8707cc0134d436db6435d28745b394c72c1c8698a93b1d12bcf4714a6001f94748703d312f800,
0x294a357ca600028298140591d0a000780bc440a6880ea2c4be2d0aa44cb503c21261314c9055dd6a,
0x4084d2a800284922ae25324741e0280dc3c382205dc6504563299af6b0678fd2c8fa3b8f0280008c,
0x2a8000540f26898795e25dc401105165cb0000370e83c84679769771305703ca44e89721c1b81588,
0x6f89c220b07692a0d4ad795e20681e0b14b2c000044aa780676f89c220b07692a2b41d071e252c1e,
0x2c400058a42c0006b9ac1e0aa881fe0dcb005016099da2b59643c87759044c06b065152a80078067,
0x781da19d891686c4508e694882c4138b1588b4203054a49cb1001673fd85690468a9545c2298f530,
0x611bf5e4e9274002c4cf0dc3a0f2209e4ff769392d1898a51323a2a3a18c5f92c338e96fcb100196,
0x8b865184aa28c9d29cb02c4b704414881670dd96615da3fe2a17989168cc8a656239134c5983a0b6,
0x8dc275d109110aa00011051d4475677e45e6245aa263a25c8e8da398dcca5d06c119a76908a23800,
0x5e6245a8e8978e5967c0395a04d8dd098d81e49cb1001d4475671798916a3a25d1c8e5967c236,
0x6590f6189728cbc599d68b62f8c1b61bd2a5b65c10a20238001b9ae1d06b4a81e40e5c45d1507cbc,
0x382209e45e6245a0463a25d688e53932a291b22a9a97e4244d23800239e02a8138b0b17683b0d4ad,
0x624e02616a2a9b66a63021c748bdac8b68c8b08e0006f1c977111e2410646107e2a800238370e83c,
0x4457541dc0742a4acaa000162c1f25408b0ea3664e37274008949d238150580f268b04e89728c25,
0x1f1ae6c09929d896a6381bc9d2a9f276c110523745d678d83251c8b659857703e0a0000dc3c88163,
0x692421714c9052a09e404f84f001ea6715a13c00768ff1705f770435e175114450004f0a08e17c7b,
0x3b659f0690839085c9052a9002753c8e0001105220449671946145c260c8456588013c9e20c85,
0x20dad29dbe19caa1f95e2a8002a9f0274ea8f4aa0003959e795602050d4d244aa001a4615990fc9d,
0x7c4f0004f7ca24278aa0ed96239f020c6104c5c4744f001da2a87b2a8006588e2008e001da1705f,
0x8c65c8c9099c050135af5a5f61852c1400013c370e83c382203fdda194611705f58c577701d4ad28,
0xac002249e6fa251ec8e000370e83c880ff9e4114e6298a97e5f4502249e6fa251ec50001580814d,
0x1b23a202391422465811052207fd670cd858aa294c5302389d610414257309c2b0fa897906117d79,
0x7685e169a76e46c8e8808e4ca194616bc99230c4781725e411482206104f0004f1785a1e1a76e633,
0x74444244500220455fe07d673fc450a9054fd5a0b599424442640004414881fe448321844514000,
0x11400264451f8ff9e49d9701e534450012b4a01f274008f491114135341e081281140059cff11599,
0x1326491535360801a4b4aa0011550c20264001f95e1f8006ac96114370ea20844ff15c9d7701d,
0x784fd06c4f0004f1705f1edad295be17850114611bce06e0801f8aa59cff479120763d4259911045,
0x3f0500001113e3d1dd8220c4f0020e5f98f2024f20c46155a894e2579c729507c232556fa1119c49,
0x6f943180296b53f25829001314c0b63bdbf2d80014083608474142953498064b1001ea5384106430,
0x2c4b70c829609ea20c290004134cda6f0e80a48020da88954e16c7c0c1e4358dd72429000b652419,
0x8801d971460a4000c8112441d51832001ff45c2d518224f140200320004f8811544865185176ac23,
0x72432001f1294856fa251807c7904f001e95344906a113cc32000291706467d1d194616bc8c29432,
0x7ada6190852a87d002206357e63c461564f94e540c8658325513c000c81b970ba3090b1484f2f4c5,
0x6a86c2017e608471057307c000a4130509813c7d07e3d245e907c0045d4107c1f0007b895e01b87d,
0x8e445000111dc4f001ff0a5454c2318a6328a982114000502036429000450ec3c0d41f1785a1e1a7,
0x59c501785a115aa200500011245d151864008c50905ea0d5845d4500005e169a7239aa8cc6c8e845,
0x18426901ea516416108e5d8670a4001785a115aa2004500013265431785a69daa1b23a0a6390a400,
0x8152d14000585d9159e106c3053850000350fc405e83f001b6954450003713c2959c501151245d15,
0x43654080455346f9709d0c80059d8f0fd7e93e539505019d1e9560c0744442c77000501564178640,
0x96c32000130c88f1849d0c8001dc130c86119c9d1401e7d03b0007e0ec352618f5f8562024f0ca53,
0x2003b04c8f42c51149e18a2050c80059de75157e1125c0d5090ec000ec8e6be120c9e7514442e8c2,
0x275dc0741f0005e69c8e6be331b20c6448f186324a6310814e0ec000c85e169a7239af849aa1b0a5,
0x2e8c2155e42f4c5724290002b07e4427a251705f1ec7c90c29880110c83a0f0ff9e43b3816318457,
0xc8004167e42c4d63c2b0022517c7b1f02926163584497a99a0967e0a4000f1635844915dea66825,
0x965c2e8c26f02b33c3a0f0e0194613a1636aca66f8606b4960c83f5f97d338ef6fc290018f62c4e,
0x4153608429002419fa40815590c8000f1632984c654b0560809018a9042b0002927883838a44d821,
0x1e1a76a86c20136084254982b000299085c1922569e122786a6bca76302b2610b58c326347113880,
0xec0013e3d2449e885e9535360e483214fd1906a630206bd0b5608c10c8d0c800880290a4001785a,
0x6f9fe9546708de17a8411240027883215419085c19240781a76e6411b86f6bd776104368c8d66c8c,
0x42c8e0787f06000669ea9f8215e9fa10c6f5d44e001841050b7841e0b46747c2d001416b4202947f,
0x6028288a024c1f0541603c2b0a4372603250d310c48093e539503b895f21705f1ec7c1244e6102d,
0x7c5c191776e46f07c003f0fa0b0280001f6a845180651843f5699e07c001bc5b1c95a0fd9e07c00,
0xfd7a3f0d5370f70b4000bc314542b0005c192146e46a1bdaf5dc446448c7c19c134290018410428,
0x216401348d9059b2303b0027e0a49e2158e2359b2303b000830ac1f66a7e0b41f0005b181aa0c800,
0x2024f94e540c81f9085c191a76e46a1ac6f6bd77610431083b0bd6c6802907c0089c3b6696c6649e,
0x6e5ff1a86b8e1af6c0a322ca576e1a8de364f1510801e0c49545d910d184770fa10029001fd50d31,
0xec000ec741f0315a9841959122c876b03b001a98e0728ddae64c8b0ec001d07c5dc310005c191a7,
0x96360edec610316a6381ca376b99e28c3b0003f254fb0eca3209e52ad6a194616b17721c4213594,
0x31ce535e5d72ca92cdd1710f412400194725ae7b0e502124000c5776a46f110000bc2b7ed154593f,
0x20d3a4c8ab0d02e4b4b51118410cdb3528d5e874125be6b23f21e3e4c23c2d23b44d29300677316b,
0x5e9ad9064490c480027e0b42d0004913831111a92ae38671518de361240061042668fc0fc4e000a3,
0x97201310a40007ca025c320a43b125169002e0b44828c834c81f0019a67841121f33f1f50f8a5,
0x368ee3c4d768a1c741ca344d23d8f23d4cb719c487cb22a0eb2b1c7709a53983b00261459300802d,
0x8b22d65c42105085c0550b0002dc14058334c08b21d324f42e09a564010c0e4cc1190244d74610d3,
0x625a94c5181b42d1702c050334c08b21d324f4260d5210ec2d0013a7944a0bc2c95a78271b64c22e,
0x4c0a022c874c8340b8264545c190636b9be6b06b284614853d4605b0ec350d4001785a6a8a128884,
0x8dc48000c84f0fe8d9938dc41001aa6a46419c756a115912400ba43905175d9711944d5ec3b00131,
0x1aca56c0490008b491af9886912000190671891520c2e45c691043912087491a5968410013c64e36,
0x8da3767092295460ec007f4417fc700cc484f0497ad216702220d1718c410006945dbe0b8a34559c,
0xb8264554153064209b96fa38204a54f19c8da37050000ee381047245c340b826454646f9a02053c,
0x5a368dd9c66da090640058004f13e0801600014059120d48493c3294e540eca024dfd50c650cd17,
0x672370b8009085c059af18c721a56a7e65a8d03908259256575be548ca538c64f3b5320d02600090,
0xcc006e5ff8e02e170260cc8b21daf18c729544a9524f94c26001fd7c04426c330002b4e95120e36,
0x28c834bc420cc1f002559525393d317953a22c3f0bc2b4c9164fc220cd8426d030ac00110311edae,
0xcc346104326d0209422771fa16c260003207e352489389026190670adb68e02e50d3f8da376719d,
0x8b50d64672241706e06b098007e93e16c721bc90569910e4950ac9a095030ac0045ddc0d02b00132,
0x77121102315c232040006a42c1ac2b00026204a34c19c8b03e0ae368de386a5b60c47c8b8676109b,
0x509807ca128884891317953a0bc2645a42170644604a26a782702b8e05b6c06b69a3505a344c834,
0xc040140601c080240a02c0c0340e916469324d91e489264a174688ac182e01004817880370a42d,
0x6d9b91ae2e2722d99e2c4214b0642448c140005b7705958d7f18c693b4a39a950428220500000402,
0x28c180011920c545419d8da3705c006e44519c16001e56189f1511917064590ad145839e17d051a9,
0x8da37675881505115a2d629638b090165457725c27cfa0500095d1d8325904c469890d1a4206fa08,
0x6d97d99e2e8b5088b01952d2309014000142124f0ca53950168e01717064590480622e199be28d50,
0x91243906404b528074170005e169aa05800890141785a1b1646e484795869c89f1456260c5c9e09c,
0x4a07507c0061c8c294a35f5b06b4461d64462e438de418da4051d524a01e060006a5b919075465a8,
0x1e41f9024190e446b4a50914e5481b089f506000064303f0240001c970fc53819080004b60507627,
0x7ac7a6f88c294a36c06b464736b4546224465e3790c528da4154a400a12d06814000644645414c18,
0x21186098000c9aa1bc181712a071f389deb1ac1a001284b41d0600084014284920c81605e3806164,
0x5c1f0186a46f0a400284847949f07d9f1705f4b4280001c09d5107c00098320686407c1a000a1,
0x3cc1928e080a4007aca51adb00a00006854434130a0320a59f4741c0742707c654b5481908c6f81a,
0x6f1d1a90b0009701f48c6e1adb0271831456540c5912ddc0ac006a8721bdbe4a81d9702807cfb,
0x5845643d030ac00170644a81d9702916c326a4a12106b7952306429000292848409a247942b06429,
0x65618385643c8a0b52a1ec7c275ae21890098009701f40c2d0005f0c92a2848409a5c07de515019,
0x150195845612d03064001ec7c6a5b06ba3829e37542360b8006758b150565842d000840997e79454,
0x21e3e6223c3317644c673611e730bf38cde72dc8318a9711d13d01f000260b42e4a81c9701f7ccfb,
0x1948c63dac21c14000835f8a35fc53165613341f4081309d1d5206521dac07c0011e0d1c9ac6be3f,
0x611bc4506400051890682c0a42b064a1248ab4aa3b0701d970bb30c1f0814e1501e5851d51456,
0x9050658e4011d4f7988c05000278895141e000830601a150565841a000200912a539521ec224ac1a,
0x50a2280930c8168417e63e4f94e540641a9085c1912a6a81c0765c1c9be3cc1309c1e6345414c46,
0x13161170646f8190540f3e421970ba3092c6f0e987caf724bd8a0a729550068007712a0741900094,
0x1505308cf87d47628d520740019c66849be58c5814c4c7797a3e6050a0215441c000651856314c59,
0x18d614b8549024190e446e1ab8e06921d216217d8163720cf88d9521d81c000250865c4b05c5852e,
0x58c5705c005841814e4058e4119a43911ab21d885f63720e36549471d8180001503c1c074f913163,
0x61611505358c7a546360aa377d59422c18000636f88b0a188546378d8180001c05e380605c18c19,
0x1acac695c97082c2b8af5b9c73980200032058e006a1028017189aa84a3816018771de0541500205,
0x8398a4010c04cb44091306e5c2e8c23b8f12fd5155a1c741ca8d8b93d8f23d637712382a0eb6a5c1,
0x9264a17468040d00d8380f62004412050cf0e83c054a1288845f97d2288b2217f37c531644c03c9f,
0x305d040360e03d008972017e004000040200c040140601c080240a02c0c0340e916469324d91e48,
0x1
]

private def chunks_2 : List Nat := List.flatten [ch_2_0, ch_2_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_2_ok :
    checkRef 4 10 1023 31 1053 97 0x3bef26f200000000000000000000000000000000000000a5248000001a90000006a4000001a90000006a4000001a9000000000000000293f8a000000000001f000c6a000603f92800ee8108003f90805eea001e64010005ffa400e2000000000000004f44638810300000400060000000300000000000ffa43fffbf7f7ffffef8007fffffffb400007f7f7ffffff8007ffff7ff9600003f77b500368000400d04000800000000000000f400000000020040000000000040000000000000000003400000000020280000000310048100330004000000004b300000000000300003e0110048004b30004000000004f300000000000200003e001010880c8000000000000d8000000000000000207fffffffc07f007fb7ffffc07f00727f9de3874afff27fbde3874afffff7
      ((0, Nat.shiftLeft 1 50) :: (0, Nat.shiftLeft 1 34) :: F_0) chunks_2 = true := by
  decide +kernel

private theorem refute_cube_0 (a : Nat → Bool)
    (hF : ∀ cl ∈ F_0, validCl a cl) : False :=
  (split_var 34 (fun hT_34_0 => checkRef_sound leaf_0_ok a hT_34_0) (fun hF_34_1 => (split_var 50 (fun hT_50_1 => checkRef_sound leaf_1_ok a hT_50_1) (fun hF_50_2 => checkRef_sound leaf_2_ok a hF_50_2) hF_34_1)) hF)

end R45Leaf

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1.H2 := by
  intro a hF hC
  exact R45Leaf.refute_base_cube (F2 := R45Leaf.localBaseF) (C2 := R45Leaf.localCube) (by decide +kernel) (by decide +kernel) (R45Leaf.refute_cube_0 a) hF hC
