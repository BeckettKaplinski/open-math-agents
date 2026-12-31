import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1

-- Credit: @ordinarybob

/-!
Linear resolution refutation certificate for `RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H3.R1.H4.R1.H2.R1.H1.R1.H2.R1.H4.R1.H3`.
Refutes `targetCube ++ baseF` via `R45Leaf.split_var` and an 8-ary `OTree` resolution checker.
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
      rw [hp] at h; dsimp only at h
      cases hn : Nat.beq n1 n2 with
      | false => rw [hn] at h; cases h
      | true =>
        rw [hn] at h; dsimp only at h
        rw [Nat.eq_of_beq_eq_true hp, Nat.eq_of_beq_eq_true hn, eqCl_sound r1 r2 h]

private theorem refute_pair {F1 C1 F2 C2 : List (Nat × Nat)} {a : Nat → Bool}
    (heqF : eqCl F1 F2 = true) (heqC : eqCl C1 C2 = true)
    (href : (∀ cl ∈ C2 ++ F2, validCl a cl) → False)
    (hF1 : ∀ cl ∈ F1, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false))
    (hC1 : ∀ cl ∈ C1, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)) : False := by
  have eF := eqCl_sound F1 F2 heqF
  have eC := eqCl_sound C1 C2 heqC
  subst eF; subst eC
  refine href (fun cl hcl => ?_)
  rcases List.mem_append.mp hcl with hc | hf
  · exact hC1 cl hc
  · exact hF1 cl hf


private def g16Mask : Nat := 0xcb94e332f53ae143a3b6933356490b
private def edgeBit (mask i j : Nat) : Bool :=
  mask.testBit (j * (j - 1) / 2 + i)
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
private def baseF : List (Nat × Nat) :=
  ramseyClauses 7 507840 ++ symClausesAux 7 autsL_g autsG_g specs_g (7 * 16)
private def targetCube : List (Nat × Nat) := [(2 ^ 66, 0), (0, 2 ^ 65), (0, 2 ^ 81), (0, 2 ^ 97), (0, 2 ^ 24), (0, 2 ^ 27), (0, 2 ^ 96), (0, 2 ^ 80), (0, 2 ^ 64), (0, 2 ^ 48), (2 ^ 16, 0), (2 ^ 32, 0)]
private def fullF : List (Nat × Nat) := targetCube ++ baseF


private def ch_0_0 : List Nat := [
0xd10005bd709ff430005e181f0b8c1ad0800c641a6f8280eee7c02c9178577c1c304c176e1bc0eb41,
0xabe3a1501a17ae3b946ad14000ac2c3e2c9849b816813718b62df4291c678d46893743c156158a68,
0xb3026e05a04f42d1800b26e20ec1a6fb4500057d11bcd15c37141ad100005c18b25b80ec290de1c,
0x6f1d60b054ad4288985e185f58d468898006e741d124f18745d19bc05dc5069be0a03b7fb440002b,
0x16b4491ee719c288d7011a06a7d6260005e185f58d468d1000d102a8f2c90c319c001a15dbe70c17,
0xd1c00054196f02b0d23c1706e1d6477b467d1800c587c1fc7589814054196f9bc0ac2c8f2126e030,
0x715c306b480002ab27488f3471d747000300d319c01bc0685705dc3d20008f1ba1706e04e477b467,
0xd2800b123a06836ac74900057d2017b24390ee1cabc5406ab1b8c361823a1aae5bbc2914a12b9400,
0x6e6e51706e1d64793c6715dedd2013061ba6f034d1800d2ae56f02b0d23cb940093c5ed24280edfe,
0xd1f4620c791fdf90501aac4366e8137b46ed263c0c43b6e6260007e1e8801c5f97b814d1c00d1b47,
0x26f49001a76aa9ba4c9a2669ca4538d24003429198ce62e680d1c00330c9caf2ccb69acbb4600226,
0xb25f23e42b04c1b6f2b12d746c365e388e13a8cf3229ac134776aaf16ae31834993743220909b66e,
0xb8b4b00075b974993c5e18061c705a8482c6f34a7c9f0076e50001306ee471417d280015f48058b4,
0x3a8cfd349927e93c44aed340098e91419384e67dd340006ab10d9ba3a8cfd1f4c0024f179f90681d,
0xb940015f48058b4b24f90adbc2d746c365e388e13229ad32afd3719878d25be64a04bad38000d9ba,
0xb8b4b002e51e47f7e41a075c5b24b40adbc2d746c365ed30e2b9400d3a4fd2c5cb94196f02b0d23c,
0xc587f1d7496f02b0b2c90581d70f4415e4fb94000674993c5e18061d2df006f4ab8c5ad24000681d,
0x10a2600317b20401084481b15ac226b947e1987a20246c59f994c610685aac6df0d8136e9f9002e5,
0xd2800b14757ca321a1f72d746c365e388ea33f47b940089844b787c202c589800c56b01f041b7a06,
0xb974ad32c78d0181a1f6d28001886791f4c00075181f291c1319ecd0e1bc2d746c365e388ea33f47,
0x97935320d2cae9ca6ce46429acf000cef3ccec001a0738cf4c000140681dd2f191643c0d9c6b8cb4,
0x5366ad48002194998b510033c219495134ed3e95338d29a750000e43a280d3c005bd6b9e34e0030d,
0x42e60320d2cae9ccf0005bd6ba4b520020ebd3505756155f51d496f5ae92d40009d0e86927b9e8ba,
0xcaea1a70b24c275cf000d4564a52615cda05fe81d440057561d47530033c57561483529d0e84c284,
0xeac7055c6058b47cb3ccf000836170ce170003ab1e342df50cf08641149d3b53d45949b0c845cd2,
0x167c875cf2c70633c0006119e47d40006f0380d34c7d1f6b6c5e06e4793c671645015dd314a17,
0xa4b3f000591405785f180f428d41bdcf013cf0007ef3bd033ecff3e001d3cf1c605419c6dd914b3c,
0xd46743a4e5a4b40000852ee62d44003a8edcff403525e214bb9e34000304a48bb35e6bd000034ccf,
0x196ef40218872fb54350cf583095ba783b4e9a3b5500262c10d734cea3968ed5000d030d35cd4,
0xcf000d405ed5f19c001b0e1f01d473903570003c0db56065c66ec4b04e05c6f55d5c006f3440e356,
0xae358002108384cd5c007675611e4fd2800d29dbcfb3c93ee1059b40a357b1475181f18f41b0db19,
0x1306f190f0360cf57d641dd634a06759002e11404785038b374c1864cd64000581d6d1db0a04b,
0x17861ae03d0a242cf0000581d6d028d60196f1d9d283811c3cc034a001bbd62b80da0e167000cb58,
0xcf447cedd99301917861ae03d0a242d2800cf041cf718cef5974c4cd2ae17c85911c751cdd993019,
0x5375b0015dd62a221949d3b58000df34a5fd68003d4e89d7590025e278c89932b2ea9cd3f5800041,
0x7db59d6b102eb58d6d61d4e97d49739d27a2954da72682574a002a2d496b5bd64c1291525a098e81,
0x2d746c165e3a8e233f47d6c007c8751cec5d2b3ed420caac3d0a0b4b1e3482a42054182dc57755d9,
0x4c1bc643c0cdff858286f414b8f5b10447c62140e6cd184789374a002ab828b415f18d42cd0e5bc,
0xcf34a0581daadb41073dc633b0a1b605419764471224fad05e0f1f5c647306df0cf000b84591434a,
0x6f3ed28162d2e11645776f5b6f0348320a0a33c000b5d1b05978ea388cfd1f5b002abab036d2800,
0x2d2deb847515df276e0904c1bd6c28ac9d86f05514a0c82034cf000112decf07f1ac76c62327c441,
0xd76cd05413741f214075c575e0003d0f20dd74001084481b5c0033cc56b01073e81a0baa8420f016,
0x16450831d00a0146f760000751dac5c5750164508335d74039b3415d7c000d038d31f7b6c7fd4054,
0x825b90a35e00059141d0d80006f35ed7800aaf6004c187c9bcd7f5f0003cd760b16761001b80ce0b,
0x143600501576dbd15c2885f5f002b082c570cddb824140a1b9d7c00b8761d7f5e06760ac20b15c33,
0xd8c006f0340e34c7dedb1ff50d5b02068527da5b1d75600014065bcd58340e1f7d336200361d7c59,
0xa5367000f038e81d9800388eda076500274d90c29e8a838e9e2a000c466a3c0b99eb64000862fa62,
0xc20cd30a63d9c0035ccca7b640030d35cccd90a8214a8000862e365d9b679a8cc33694d980035cda,
0x362d5817718a876db412c286e4330cb00bc06bd5800d98a8388edd936736a63308b9d94a80029e,
0xbc06bd9c000a0396f744c00137c476d10006e2ad0544c6e65b0e475d12c5d98000cd19c02f01af62,
0xc369f4091598b6a0036247b6840b69a39324ba78da4004d9339e369003059ad364ccff9e36800300,
0xcf191fec5b2860d980076f660cf448304bd9c326f41504dbbda7084d932da91a989023fe74d1000,
0xaac172d9bcd101406b660a03982b690cead1325b1d4761cdf6d1000c67671d84b96dd013369001b9,
0x3089a13249a70a84844f675db00047d1ec22684c88722270a11174f68fdac000501ad9b6900356,
0xab4b6dad374db119ff62478872226da1d264c28fd8800daf0d21f6cd8a8e4c930a1ea12112697f6b,
0x4db97c4281fe09d084bd0800d103d09c3cd776976c4bd9e05133626f01905db96d032d10000e2ab,
0x76756000461324ec025b74c610f07504ec7d1000cfb5cb7b5ed7e4ed131581a0b1d43c0cf566e015,
0xb1df80f7697e4000cc32c641ab0db41d41796df07644c04c4873f5e00344c02ae0cf440036011c19,
0xb823c6626001b7044127e42489b3cd0840106dec62b01ff5693ae11845ed135eab84c96dd31d413,
0xc4681479223ecfc98f42001bf7044bcf00010041ada0293b18ac2ae1845e1fc4c96e191d42790ac7,
0x4b29ed7800d0b5e47911c226a4e4fb3f27ad0800c34fbd1294489129ab5e001394b281d10004d92b,
0x831b9051b4cf04cc4d79d088641f5e4d92bd7e6b98c9f44a9e27c0047911a7b5f003059e91e44539,
0x31908db80809f6f021daefa902411d75096f1b14b6c000681cde9dac00afabfd43620002b0b712,
0xab41f0876bdb0009063f17b6e0002b0b5b46e414db400db07f1ac7696de8132ad0801fab1bc0af6c,
0x17b018e82edbc00db315aa9c51d42b08e5b6f1b8ac81f08452daef9db000db02edb5bcdb87396c4c,
0xdc76edc02edc0001a0737ae3b18771002f99047fd4240b907514a5bdc000c55c070c751804b8ec7f,
0x7336c000100489f108447009f0020293b6c09c296e4140576fdc02b27f6daac2e081b527c006f022,
0xb109f000196e43bd16c42a345001c0db1bc05c18b51cc1a05adb82e0bf01db0000ac2d831b916815,
0x93f4b1d45e6f9f00b81bac6260022627f17b20421107fc564f1805edb011d15bc0ac2d82db90b814,
0x42ac0ba0a6d04b076d4b886bab000c56aa1d41005b177c84216813733450001104ab3b20441ff15,
0x3bb119fcd3222879b4e737a8fdb000b8b6bb507f04c4b8edc709c146f7450002b0b60cd1444c5c1e,
0x8422076ab71cf912ece5eb407a05e8e8276f76c35cd8c22683b4e9222849c0f43468fa1000c34ed,
0xc5e029381e042840b82fc647f1ac76b15e896c6007c4cb2a1605022712d412e8400221db8681cf45,
0x96e3a1204c0de1527c00ab1bca13151d7457141005ac8b887fa100006c1ec5df2108177034500044,
0x9c13b1eac0001e076e2a100027e26a10401071793b18ac01e0405e1fee2c641d0b9b4b0c2b1d61f,
0x10041c5e0293a21c62b00405e1fc616d014a12ac12dd1ae04c0a65b90875ab0007204c96e1972875,
0x4092e9e370001363c132db694218dadab6f001364ca82db4001d473176c57d85e082426ec35d1400,
0x46b71db4863ee6adbc00d7f11a492b2192ea0b710036fdc086c366b4cd1945692dbc00c2119da303,
0x8304bdbc76d176f0025b1336f6d4308ea3b17b6f00023081c96ec55dbd79b56d21a36f0036f47911,
0x4cb6adb70c219024651598b6a000853ff73daa9f4676a0011e46a62dcc001d45db1f72000216f02d,
0x21b68dcd1adc7710030d9ad3345692dcc00479199af680031147919dc3683fc879e27f5b96e00136,
0xdc400042aa6d2abc48440524edbf716f36e07f6bdbc000b60c12ed41aee208c20735bb72f6a5b885,
0x4ab3dc440a1000ab20adc410dbdb407a846d47f1d8308ee8400317b20441ff1582e4f1d43017a3a,
0x40571604f6d014746b80783971e1f11f6f000401120aac057ab0001f080b14800009f0a832a1011,
0x2954d53e7a5cda06ae92a296c29400c466a9a0a544c95a70a5001d171c1e74400a102a0caacc5e21,
0xc46685bd7344128a5694cad2d63e9a294002194d53f0d98f5265d5e9cd4f0035357752a09319ecfd,
0x5856453d6c2194d98ca50027f4fa883f681685a0a516bd3a9160994c396c0016f5ce9453c002954f,
0x1d4761cec5c56401105914031c5e21be63edb8100485711e47867505f1d1050156d1bd7a8f73e8a5,
0x11e1f60800c56b087ab11d4571534870dc00504271b178082107c2309de9b376b1af509056c0023c,
0x841fb376b9047fd416c0001405422712cd07f6b9047fd4295003187447f05422d42cd6ac0010041,
0xb20301ff00294002956c0c0a50001005ec96ac005b04416450c5e02048276ac578842fa56ba71823,
0x93061179f85b0000c035c06cd1887893462001bc6aca510182bfca5000a5bfc42113157007504a3c,
0xa92634bcfca00620004010717bff18ac0471187f166b8050155b23c0c062c6422079ce118001d473,
0x20c3dcf8a54628845713dd1050156f44f0011143b2bcb32da6b2ea5400c366b4ad334a9154590d,
0x15f48dc400c5c4f8f0751d873b1715d41f616423832c70b3710003513c59162aa884f73e2951884f,
0x36c99a72a43bf7400371bfc4211315aa9c5700753dcf8a54110481a8f0626fb710037110844ac1c0,
0xa570d9ac624ad334a91543622abf04a685a05301ad460dd24dd0c882426d9b8a1dd00069daaa6e93,
0x542371c4f00042111c0ac34815f7500010c5ec8b24441fcb6c56b01d63c0c035c670082c573dcf8,
0xc684211021c56aa715c01d4f73e2950481a8f1be1884600375c5c4f8f0751dac5c57501660c0b2c7,
0x2b071457079c36e4142940027eff10844aa9c00b011899b86e41513c00dbca50b446dd37113eff,
0x6aec98f0160d5b905015abdd6769b80b85414811c6701081f0b4c6adbc0013f75c5ca5164508584f,
0xb44f04317b20421107fc56b01d76f27f1a93f000585e0b9b9b101413c0015f6f0aeac82c2edbc00,
0xa09615ab11d0c00abdda0bb1982e1e06cf96e0fad0f05585629a162000146e6b52d05ad6dccb1000,
0xd0f19b8c6a7af49d19b8c34fa3896f9fe814f8fda23430001b069b8ab5cc7ac293e868893435e705,
0xa10421107fc56b0d407515df207d62052c40eeac870f9153438ea3f1a1ebd27416e0375880017a47,
0x714a527effc6842088217001206a266f9b90bca50037515f17884a50bca5000106ac17060b5c5ec8,
0x164500b6161180013dbc588a5113178089f164508582f0a62115dd1050156f44f0009fbfc9f002b0,
0x2af0ba0b0ae953e1abb270d758b65bd2b4ab08a04ca3f29a98d1213c002004613c401049fac182,
0x661ea522940027dbc0841f6e9f21706e8964609c678dc9f0004f051b90701dac6c90b82b8249f,
0x61cd72df21485c87a4f0b87990c9f000572949f0b42f6f2430841f1e45e6e9f2d42251ba3709c6e,
0xbc6e0009f0b56290c2e82eb10ac2c082c9c001620db98dc141bdf01bc001e45e93d62001bc0841f,
0xa5420189ba1bc001987a1fa46bae4394c610a82e16a04ac6fd080276e86f0006e1bc7a1f87190e38,
0xa4cae2640098ea4304f03be7d27c000ba0bac4f73e295080626e8830006f27d6290c2e82eb13dcf8,
0x8242a3dcf8a55abb270d9acb64ad2a4369a266b1761185be64a04fd13c00081ba4553327cda26711,
0xac03e001f90942611b16bf0111004211315ac1c0042c81b86f15ca513dbc6ac2a0caac1000013c83,
0x87042151c07181113c00c5c420fdabb25c070ca8118000a832ab03f00001018070371d0380f0f83f,
0x4358bcd26cc3d8068b0bcd5ab0032ba6cf16869ca69591bc009ae6d43591caf2ccb69acb86e00221,
0x919ab000751fde9782cc5edab36d907472bcb32da6b2e6ac004358bc0e69c3d452ab10744001bf33,
0xfc00aa9c33dc1413c2e0beca6af16acc7f10acc7001a6ac000442107dc06e842808276aefd18467,
0x6ac17061daac8140fc1107dcc6e84209e0211800c5ab31d4421443f731cf068b4d6dba7cc301fecb,
0x1d105dd7052cab307f7e400b2c811fc6bb29eb055d1000f73e2950b062ac9ba04dab001bc1187d,
0x3298b9c2260032bcb32d8951156499a717a3ed67b5680a056a26400a6b2e89400c366b4ac99a6899,
0x264004014899707366430032bcb32d1be256406f000b689b2bcb32d266254015944b06a70ef26400,
0x264001d5f9081ba09eb2054182deca75c7f0722f5ec99dade9b546f32f093d64397d1656e65c40c1,
0x9971030684000811fefd7e40010a028842e0c9ab83054266eb196fd974356e813081da052cab3079,
0x44512645909b706c3e6fa6cfb4b1ae615afa2b080028437ccbcae9c3d5699d6840030997cf54595b,
0x90cb689b411a308b5500a109900255b4c4dd0400dade9b56844030832f0990cf590c00caf2ccb625,
0xb54990002c6ae2290c00265cc05413060b7b2b1c6e8540c03575a226adf98becc1957b5f01cbf475,
0xa50adc2000c366b4cd1527c9f0007d1c09926400759da062840001a07099c5ab310851732d206068,
0x895114489f40b083d4ef9d67fa512e2a4adc12a5a6ca227c00a730837cc19970800310a209a3c29b,
0x6899c5ec9108b6730132ddba40b2bcb32d27e254011144b06c20ef2640032cca9a1020032bcb32d,
0xc21003f12ca512ba06802b4a9a6ea5268a2a729129b410012c3c2814b000c1a634b0f03ee81c2000,
0x46a87259910b1725800cd66a9a800caf2ccb62544512d0741002c9b2c7d206ca1fc7997743000b6,
0x32b34c44f09a8fb3f27ac192b45912a756a2a4969c088211029a26bac91f1180025a682deb273d37,
0xc34fc3b681264003e2950b062ac9bb04c96000460b6438320aaa8540b832a101426743058b6d0733,
0x9a0ac5454524289544005a70ca015c51666570006ec27d26f91f6cab31f9d24001a17a7774900263,
0x32bcb32d8951256959a717559d5130b064be805154699d510015c73c1308f4926497360d7a6e66,
0x97d10ac81308f4954400254d797f119a8873b4fc9eb6f0008630a6b9e89535ceda665f3b8faac95c,
0x2b204c23b2d5cbf6fc20749000751ade95700007421c5ab51d4545473343734c0d2f5736f97887,
0x9cfa6ec1307f161d63c1f5d1071cfdbf2bcb32d895125669c59d693be80c18fc3bc004351097f6f,
0x6e835dd0001444d74b7100014055da544001181004aaa70dc00a8f70504280a210b82f259bc54749,
0x4c186f371dd8250982fdd03290e0c1531a1f07e296caddc006dc1176c42d72120b3760002509a15,
0x21907d792b4db5f97a633437a0024311a0a0cb790007c1f8a5b2b7800046c6846001c3abdda04284,
0xde4000b778dec2ede41004aaa7002b0b042d2749003796e41cdeb79002098802cdec000bb43d0885,
0xbe4681e1ebde800b2acc1ff7c002b285413135c2127791d55cdade9b32f91b77a002fcbf47d206cc,
0xc82a8244600010049c010a02884280bb78de8ef0cb1ade8006e41ede8276ec1307f16ad449df07d,
0x2218821c10851859ff150276ec1307ec4b93161d63ab287f19de5df4001807d9263a1aa3a00046,
0xa2576e04004410f9a3800032bcb32d8951233190a6da1df8b8a07442b694dfc0098f0d3f0ada077e,
0x3eb80caf2ccb77f8964991648448cc5f179e066397b0d3f0cf3ab44a4645000b82fb44a50e23aa81,
0x9171607dbbb10278577914645002027fc51b10001d77c1807dc5df2b20421441307e15b11ccaa8f9,
0xfc0009426d25bcdea450be21880510a5ff1187c1f8a5c5ae607c5c7cc4600378119b90737d0bb43,
0x38a8013f5b73d5b5a69c914006e9f30d87fb2c4f003162003fb137d0a43f0002ac6ac913c7d0603f,
0xb635b2d04f0006b1fe30b10000a8f7dbf1ab272bcb32d1507d895c6b80cd330182d47598e5ec34b9,
0x1c615049b91fd146e11f465205e589000c6ac91507d1c31c7184f0a6c4b2c37d32248d85ebd84d,
0x98ce22e6815bcadb929b1859088e2300013890b5c3663388b9a04ada6c9aa72642375ba01cf5a744,
0xd6cb413c00718541263ab92ca19c7f7963a003447c87d1c1f388dc615049b65fd13623000182d70d,
0xa7344001cf147171f4707ba3a000b4d6e230007513cf9e032bcb32d894cd3322309c296e9b904e3a,
0xde800060b5d1a3ac34b488ce23865e6e8d03202798dfd2e744a03790004212717b807dd240056d69,
0xb8029151fe0ab798dad01903f0024513f49de5c6b4054de813b7c67196c813c006e8277f451135d4,
0x7f44212600914001444d801d41522000067196c813c0082620dee1c3e9bc0fc4f1f07e1c77829749,
0x6f018ac827de442d2600d240071ad013edf974136e8360d24509c2884842c5c7db2acc1e6c800220,
0xde400caf2ccb62556590a729b4eb4900316b23496e813acadf8e84f88e466f0601843ab2ac800034,
0x62f03c3caa6b9a2de976df66f66190a9d76001856028adf400de48697894a7a975677a0027da0545,
0xb117bb2e6d0dd8b8ce9a645760002c0e835d72066e6b3c5cb40e07dc6a33d0eca8a97c5ef49630c8,
0xbbaf21a37a002247f600145fd001766f0b5d1a23c35b973ce2384280ec5113600c6ac91507d1c251,
0xe0800388e3a50e3000b92e263e0400e069b49524c46664e506c19060013b4ea7da71064a265e0400,
0x38f0fa6e6f6b9afdf783000f9e032bcb32d894cd3338138e814e706a50bc3a8ada02a4a6ca928aa5,
0x5ef83ccd8b44334c3da2e10b92e2659b4d0250d497f51e0c00cd70be1000caf2ccb625334cc64590,
0xdf2cb0edfd00013ac976aa8fa0b1bce0e247f60010976000270a1b9e0ac98cf4c1f4701b2367957c,
0x8d5ef7cc2c3ddbcd6dc61520010851955fd002c8200755d9ba7c87d1c2c47f4370da12acc425d800,
0xb26cb1f4702046cb82df9623504c3a882c800378d0e24000801d71ab2743b2c7d1c0281ac7f2073e,
0xa33e3dec81f871296e07ba200b034ac9ba04c3f001bc88013d6edfb404f88000881f392c5c88000,
0x4e169c1a802e53800316b787d5d813061bb6f0345d800acadf0f081b31760003f5d8320c5fdc5a24,
0x7c8271f6b2df0b70cc36855b92d1fdcaf2ccb538895675669c4e00032cc897dfd0032ba68cd5669c,
0xcb32d894cd5655aa717559e20a00e639706a910733e819aca925e8a9b185568005154699e20001bb,
0xfc006e5cf0c84db2e33968691a4002d35bb947fb2c38ad449b6c6889d7c5e95a3218a9ad5a0032b,
0x1a84600377119b7044120683f0935caaa09cfa060a3785d8754e013ac8270f37c1f4692d35b569bc,
0x1a40009026d733e818286e4320c77c1f44604dbb09c34ad449b6c681e23511800ac9cf09c4d8ce5a,
0x2a01a6f0461a5ba04eb273c3a145b9c5c311f77c118000d035aceb21085184a1590eaa2db412dd02,
0xacc42731c004c186e9bc1a446000216f243aa8b6d04510d6b22dd02144006ea3c0807ddf05100011,
0xd08ef90dba830351270213c51b2a2f1fc46000601f6497c06a14400074466dc250982e0bdb90c851,
0xc8ef3deff2587d6f37c08423ac9cf09c4d868460004670ddaa10172d8136f371ddb74094260b82f,
0x7b87511851002afdee1c6f02105ca8719c01244d0004604012aa9c3701b70901d108250b82f809b9,
0x6ea3a04c69000801d4461180004012aa9c3701b70901d108250bf786e4323bcf7bfc961f4706f021,
0x9a8f06e8fb3f0139e9cc4dc429f2ff222261a400c58256dca8069bc0d069092aad733e5d8281a400,
0x6ac35baf0213c690001d1a411085b76f0250982f6e4323bdabaaaeb7f0b6d044fccccabf734c4427,
0x16c565443f13451118691f871295ef0741670c3f0006970dda05cb604dbcdc77609426d0b746e8ef,
0x11811085b76f0250bc838e04600316b81ee0941670ed07145712c6606e12b29ba0a03b0de0411800,
0x6f3003e780caf2ccb625339913329c9c26d3a0d32e28ed94510002409a0baab3e0cc160a1b913400,
0x44216ddbc0942f20e381a400c5ae07b825059b7aa9c3b41c515c4b13d7b06e1295dba0b0fa1b037,
0x20451002d07144f33ae49629cd64f551e7f9f13914400dd83815f1a13400134697b81d1185111800,
0xdd8186f0510004d6f051d21da0604d0005712f1a84a060a83b3e4fa8e780caf2ccb62514418b7f50,
0x1a800c5ae07b8256dc4d1445712e128182c6f069b286691ad018418b7c4d000280edfe1a400d21da,
0x941c716b12d0366e813d6eb26f1d80b0498184d001b70942e0be0b8e31c6adbc87854125c073418,
0x9026826066dc4b046e0134001184d0902682f3e0f0310a2b28e0130d9bb118001a811c5ae07b84d,
0x5712e068482c3e9bc060b5d1adfc344f20646d405cb29f30a41b7fae20a8f98d9a86a67f1a800,
0xdc273ea043e780caf2ccb62533a9cd64f52f67f9c53b4969b1c4001a851dec1c6f2b188c366e86a,
0x8087e0037b885bc1081873071001b704716b81ee1c4161a86a002aab41c5d204f06c5712edf6ea12,
0x80a2109c4bbf65313c46000711f9bc0b71cb284b730136e835bf5f9d40960001807eb2731ba10827,
0x4012aa9c5701b70901e08c42095eeaca020802909dbb118001184d1a825c5811259c570020109ba,
0x95ee7be020806a0a02e8e31c6ecf71561e3e295188960022115c4b94f1c19c660a6445886a00046,
0x884271a84bb29c294c2d1486587a370c0ef0002e0be38c70831561e3280004012aa9c5701b707842,
0x8dcf00004280a211a85712eca7be530a42d058656f2b78dc1f0a9ba82c301a800715c0080426ea02,
0x253c70650b5bc0841807dba3c2b182e1e149cbb6857172afb981c0a5ef8dc660aacd4dc000dc30,
0x7c207606a001bc4e01f6e93800151911621e95a00081d4151001bc8781f3c04f20646d405c7cd38,
0xd6eaf6f457adc3880029b29517e9621e8ca00025c5811328ef1a93716855884574e02db295a0d5ba,
0x716b1760162d0b5d1b5b32a5ec35db320e13885712e9aade06d34f91a8000d036878ef0001306dd8,
0x81b3e6dc310402804638c71b90d85512dbb76c1b88dd8118002586a6dc11c5ae07b85a154ef6e81b,
0xa20915c4bb8c1a6f413b06c05884d0031c6e5bb1244b06ddb76223134001186a090261360baab5c,
0x2aa861a80006a23b8def1fc96001bc0e8386f61a068527606a0002482eaad7206cf83c0cc36b104d,
0xa73e8002a3e8f914970b13809467fb8e9a5ed3b06d5833a6da6def74263a71996697c51e739d585,
0xb70ca0004212f1c1aab20a43acfa036f02a05ec4b925413c6a0006a05cb5d1b1ac3438384e2259bd,
0x7bcfa54780b929a33a642e8bfa07044ee9b6412595a685806a001bc0e02c8474c8ceb26f46c1481a,
0x88c967bd511fee21521c0e02cb3537000571aa06328172d746c6b0d0a8f9384e23aac4b881a06dbd,
0x6e42a3de33dbf2bcb32d894ce6429ca6d3a4dc001aa09abc1a4ddbc7637b0e0558cee31b06a00017,
0x2ea641a80059db90a5fe3e7805d4003df6f59c00caf2ccb62533990a729b4e9380005516a1e80029,
0xd21c60681b15c4b6f5ef3282c3e9511fd3795d75caf2ccb53889700330ce640f9a729b3913ba04b8,
0x33a9c390caa053ba6d2546e6899a622334fa01b92993f4a69346c002e0ba990ca001ba04c6aaa9c5,
0x4dc001a8340d8ef6f2b182c1aabc5746dbd061c612c558486a000273ea040a8f9e032bcb32d894cc,
0x6def5447fafc320c6cdc001715f484dc004dc17062b215452c72510ec65b3537003487184b15612,
0x5c052c26515957b9b4ef002aad21c615c4b1a5766e41b6e83646da9000320c7675d8004dcef6e813,
0x15c4b5d8696e4ef001db1445a7c000c72540ed7b8ce6d62d91a69da000363be0b3e91b15c5476c51,
0x8986ecaf2ccb56189670644ef0002c0ea0b6e4314dc004dda92d746c34e1388ef6e81b7bc7f769f0,
0x15f5b76d370001a3bdbc0d0386ea3304c1b1b1ef54537afecd0c60bc00f83dc57d21f0758b69517b,
0x4f8afe05234869844000a6991640cd9b69be05866b5af2b68aa048922400d8ab22d0161545ab89d8,
0x4dd106f1d80b0498184d00017d18b5b8b0d15ce1389f088def6e4280ef3e8ccfa2273344334c2784,
0xc5dab1121002b1b8c31b10ef0020bd703cacc6a000256dc110484d1a8ef716b10d8316eac404ee3,
0xc73462d70d384e2145be06896ac5ba0dc510006915cef068514861e5c052c26515957b9b45100037,
0x9be7723851001c5ac4370c5bab1110440006f81a2a1c5ac4180ddba88def546e415c5487121001c6,
0xb12ca6e55106e576e83709f007fcf9e032bcb32d89591640cc33a9ba70ca684acd3e81211474e66d,
0x82eca0b0fa5447f6f21e1530095cf9e037f1a8001a8240b0faacdbc10851169214401a7c0575d869,
0x5f2e495cb689b2bcb32d895916430f9be9b6b9a2df5af1a800484a888c2c7beac1fee2440000b82f,
0x71b1c0bc3a6f9bc06896ac5ba0dc510005a1a9be069c5ac4376e813441bc7602d0b054b2a2a5457b,
0x1a8001ac818d510000186f41a25ae37cc7f258000982d6f9bc06896b8df31fc6a0005109ab31086a,
0x89591484001a8966f039442e39501a1957b6faaf8d42415e0bc68b689b2bcb32d8959133b0fa713c,
0x1957bace3510a121a45748417062cd1a8006f1d63e052b681306ebfb34f71b8b689961caf2ccb670,
0x7830095d7b3e77f43d8b9c121001f012e068482416ab33bc0071b1c1a82f0ec283bd10cf81a95024,
0xd18b506031c35b8384e288cb47ce5e544c88c489484000982f0bab3b2a0b1085a5447fac81306375,
0x48c260bc2eacecaac60b1687f0682bc0057dd454a1121000ef069d81544984923001213bc1a716b1,
0x16ab3092068244b1440009ab36f85a06ab2889c5ac413060577cdba6f07f0c02dd2db94dc00485bc,
0xb531a07c6c6eae2073620a83082d2100042169c0ac8181a800044121446a485373bd23069c5062b2,
0x1a800acc2148dc012c4970e1e070836e523000181facd1542b879230022115c4b7001006017acdbd,
0x264001a9210bc2eb2ab182d5148c1007823701b912c490a8f770e1eb34f8a565ec35164ae63264c2,
0xaa9c57002b3e295078231084b126cdc35e76e62170d2b1a0313dc6eb57009798145a8098d6a30a81,
0x82c710002eac60b0af0015c547581c6e5ab20c5aacd23001c57004212eb3885c320c1c6e52100010,
0x2d01c6f4b77f75ad672ba71370007116ab38842015dba0c20bc002b4dc00ac87104c576eb020c02b,
0x6b9a2df5af1c4001ac817ac6a0006a6f02db29511fc99485234ddd8154541c6e26e416150004ddb9,
0x3e670150002d41805dbd1aae39501c1957b7bde75f07162cc99b4990032bcb32d895916430f9be9b,
0x7cc1b3240062cc99b49900054c702f0b5bc266aa719c007c21109f37a5e08857c5ec571c71a62d0f,
0x808fa109c02d41805dcc1aae3950655edeb2672bcb32d895916430f9bdae689856028b5df7d5f1ef
]

private def ch_0_1 : List Nat := [
0xba0912dcc16855acdd80812100018486b31085a731210001f1f9ba16827809210031c0b4296f1fc,
0x12c4d0004620075134516dc26150c9486aa7002c1084b126218782e11800041216f0350b1ba82c13,
0x1ac811a9e7058510004d04121ac9bd168550bc2eace0b878830ae388e480546bfb341613400701c3,
0x10146af6f5be15c546f02207c7e6e83709e1e80852109cb144000e82c830540002f0bafec0480,
0xbfb011d46b1fc8179de806c4d000543e82909dbcbf82220075c686a8f4f9e02545457b5f1eb1c47e,
0x62d0e9b47e0002d0ba95c047f8f6393dc62144006dc250984d146aa715c070c4215e021f9bd0bc2e,
0x950655eecd8d4162da261a1ec5f07120c00aa9c30902b3e057acc42144695daf0442399517b5f071,
0x76c6515ecdc00160c6bf20c00c58801d47e14483acc247f20c0a07e0002d830f8144510035c0ad10,
0x1a52162d91caf2ccb69acb8420026d9c1614840076e0315d0e0020bcf8310a239324002011020e54,
0xc03620c442002537b46520c0020e531957b7b416b34665f4c9090f86e81bac5d80c6398c42843842,
0x76d7b15eb7058b689883200758ce3d5f071108006f47e094340e042aa9c570c2415dba06c8320110,
0x3240009426acc830002c82c3c1f8250b9be1f8007c20612c7e000421502c0e83509438aab5cd76ed,
0x1fab26f45a155db7605712c833be061a4340e0246e81b325ed13c81d42468f45c0fc002017644362,
0x371dc9f28cbf30ce73a0380fca731cab320fb15ac0411143f1007d1c0460501513411048196f042,
0xd21aade036e84c0a01392ed60581db40657eac71785c8f44200001008030100501807020090280c,
0x9b44d0001c076b70a83b8e5518c46cc674b0d8666ead088c46001db12c69b29517e9621e8450002b,
0x338cc9c29c328d33a365a38ef0018b43e70324005e84d1698b62a6d1f800caf2ccb62516800644cc,
0x12c13060696ead0b28361957b198efc02f01b0420002a3e6311b3191fafa156f4131d43272b16991,
0x6e81bb88177957b5f0c91c521002b784f670da1ad550f0007d2086d8d046000426f0197b84676c45,
0xb287f43c001a576b29b9b115193e311a10f3e52104c186e8369005c7817b3bd0f002c7c6c55be836,
0x5441bc0adc154420001943c2b3e034ade03441bad0028c01b90c50f0010f12c4976e00068a80a2e2,
0xd2b74421a6eb4c130136f41a076dc73c5543c001088043dbc0ac3480d106eb4c0a30004c318e762,
0x58a319085c77d7b5f0c91c537002b7440a8c01bd0d8136e9230002b0d2b76e8a804dbd484006f02b,
0x2046c8c5230008043c1948c2a3e6c493d376f762d2d0f00013061ba0db1906937b15f31713700151,
0xc9303c97264dc000a9233bdbd06b4bc64366ea23b4066192363bc0004c186ead00d8655ecef3bc00,
0x65217bb1e3beb705ca8b41bd194136e8364de35c006c3bc0019864b15f38d85c3df1f92f20c8723,
0x18ec5546c78d0136e8340d9bc900181a2d0108001090f3bdbc0ac34addba86813131bdb581d10800,
0xb281a48f19d2c36199baaf6234840005ca86d04543c001c063b16bc54418b1cef00024acc421c072,
0x38932a7d39000665f6324dd8b636704dc00cac5a644cc134cd9c0b838d25a069b4ed370002811432,
0xcac5a330cde04e3a053b4ca9ba009a495019c5390033362f34c3e706c494494939b66f2e108e127d,
0xd2d234e485219095945a62f0f9b66f6c494492974ed32a0d37000cc3366bc34e333cead1d6500139,
0xc64b5d18b448e6bc3515340e2d1f814ba8043c0088f12d29b51957bb1edf1561d12e051324b17137,
0x330d716a7062d3700085219091345a62f0f9b5a2d913b3a6834840043eb70e1216f41a4ddba0db4a,
0x1fafa156f4131d4485375ab2b168ce6469c32a703a36534e9f48400ccd8bcd30f9b5a22e3845a800,
0xbe9ab001bd6d0186a40043c13061bac48340db4a1957b069b40a2ca199218d7001b10f0003248e31,
0x1370f4113c9be9c491c0001d47cc4c1724b6f80076c4b84c556a428116ca04c666ee350d0361b07e,
0xa6f472adc3002318c350700001957b6ac1a2a31aae4661917d0ce318d9c062d8d9c1ab0032b16991,
0x5ed21114006af12060172d7462d30d9ace1388c8a69c36a4456ac0006ab90cd237004d42a6e2689e,
0x70c3348e31d2c7e19a361f8006d7192d7462d1239b66b45dc3001a90a045b2813061516ef120db4a,
0xd18b4c366b384e23229a7149e9918842b19114002689ea6f472ac9e001c31343370123714001957b,
0xcd50f0032b1687e6387e00055126132ac00c366e4d49aa6c7e000193bdee43dab0e0450687ec48b5,
0x8a5c533dcca52914d4e5a0dab001a039a807300097e60599c5001511eac78a45c6ac00cccc8cd269,
0x76800b29bb8a95104c5cb1dd8001ab04dd65447a8a642171ab002c56f9d6002bb6aec5b29be1710b,
0xc3c8621d7e415ae9c1cc716a5280a0000886050a42d0f7145a1f8d0639046ac7e001511ea299085c,
0xa1dab15d6170138a6bb1f8a063920168c82566097d521f800280c843e5e5f8a00032b168cd6466d,
0x4dd87582876905001bd0a2398a951172c7280000501a7b81dadf1aae43348dc0b7064c4a462d1d8,
0x1b07e002c5172c18f4130a1bd480001985ec69fa0581504db46ec2842800c4aec05ab7c683328015,
0xc58456f0340e0ab1f87018ec59195117ac7908150a1d8114001f9db12e051324bb59205450aba505,
0x205130a0c4c335d9ba6f4132800005b1ab881b6e83383ca015415bc9d80e4a0000703bdf41f800,
0xc4ebf1301504c182ddb9751bc7d0b60e5022af2b16adc6459033a9ba71a16b53c3d70f60586a2cef,
0x7149522a5e1f80021d4b9ef044cd520032b1699133a9c4f34fc3d81428002ddfdd675acae9c41400,
0xc687e001511787e280360c2b33bc162d2e206dd413215156f2428c843f03600ba3a26cc40a354a5f,
0x28d775c5529f1c522cef00239b2976055bd28000c4ae91b068bb24f1fac5480700c2be8e63605839,
0xe4a01fd7cb881b415d4c6dbdb1c4c5da0e700713210f62d8cc0d802eb0f9bce86b9a264198c42a7,
0x5d8a048dc05f06842813062abd28364870028000c6ec715471be96a0db46aad0a00034aac162d31a,
0x21c8ab72709ff0a06cae6ee943d922c69210024f9206c428006f1a95da0fde8553bc003bdbc6a428,
0x59520031b6f6c7154285d871d5f3362d8ccd30f6b9a2e11809bd90662a75dd71aa09559a6d5a886,
0x4e42b00753bc0028205130ef429201fd7c549ab6f57670068484a00001504dbb6ac000a0396d31a,
0xcd30fc25a23d784600ba9be7d6408521a9eda1210031a8d4b689871428008144cc4d0a5d9206f562,
0x428396e766da921bc6561556e1308521ad5da3736291a65b2b16a92a6cce2b29c2b0001c73362ccb,
0x1f8655ec63280ef2b1bdafd761f800055ef1fd625f24f2b0285d9b92b0006a5b4909bc2dc750d2b3,
0x1ff1bd2f19b8855283622a0336f2dcacf4c0e0a0002c5b1d512b0007bd511febfc64302800076c4b,
0xacc42000ab8d6dc1a10a002c57cc753bc002b0701d4a0b29f37bf4b1b1108c839d29bc88ca000151,
0x6adba0f47e000370f1ba1140011842cf8452007e0501a280133bd511fe4fd2ee22a1bc428390e369,
0x4ed21000370d427c65bccf8190911bacd0a0001504c45c641a76c4b1f83509dbc7ec2446eb328000,
0x7957b5f071bc2560a84cc4d21000cea70ca391210ab67bc138484006e7130a44c43aef3e590a069b,
0xaceb66e9bc0652106ee205b40794862e0be5ed37d975433e8e3a4e59e12100175cac5a33121b8817,
0x1c73362f34c3da2e11809bd904ddbcb711d9b4865267024e9d3a4e59e137003402e137000240b0fa,
0x6b9a24f5802e8aa9bf076419828ea7aa2725c56652e7c9808b4dc0006f19b883c05ab36d176bb868,
0xa34980018b62a6d4e0004dc456e9bbb0300c64195d9bcd5eee0e071aad8b630162d0c8c3ee443f0c,
0xc6538cac5a33a9c390eb260bf2ea896bd71a6e776588d9b66b45ce40026e65898a6e6769daf6b550,
0xcac5a6649b388eaa70ca990bfa25af2c29b9dd9a23673a01852aa862c0006f1d9b574c5e838acc3c,
0x73cb0001db7e04b1f4701d521cfa050a44c8a97b5f137c4dcf5d855b01b4390b5d18172666dc36e2,
0x8ca3d1a0290e83d8db3e80c2a328005447f588a0428b006b4bc66e20f0a8acdbc0e34c86adc13055,
0x8073e2046c1c8551242ab7e578c01819ad032800200b0b147d1c0753283709d0a8133eb102a2c000,
0x1b46c131ab8bed67e83c1141688eb76f0383ac000902c6e9bc04dfa7b623390000dc3509d0a811bc,
0x4dc00cac5a334cc4848621d0641800596632f12100205bb84c428001987a296d012ce4cfae981429,
0xc3db138c95350949c351425079bd24c1d0c97e65340e30026d218b89c384488e338c00334cccd781,
0x88db5b403c5ece38744b4293921486425651698bc3e6d9bdb125124a5d324ee8338c0041b3362f34,
0xe085a874cd3304b48649bb97a1323ebbc5c38c00cf8296adfab7ded0501a1574b075bb1b31a0e1bc,
0xadc38800296e4320aa2b390003ad6238c240b0fa391ba6f2d004dfab7ded2a055d2f1a1b0f90ab80,
0x15138c701c86391ca0b405e7eadf0501a156c60f045391bc0b03a0e22badc31059b92800088c17,
0x6e308d85ab7c6c3304fb40b505f0d136e2389816a281108000b03ab2a3d0505c76e4b12c4c814e3,
0x4883134006dc11048422c316328a0b147d1c0e36f019b29ef0a43dcfa03801ba3e8f90ab8015413,
0x2c1b56d02e328003e82a3dd67ae72b16913a713e4c6752c0001c07218de32800020dba07c4f00011,
0x1985e77df8170eb002c5b045c39000c49b4194630b9e7c4e4b1b46c0cb0019ac58f45c33000282f3,
0x93ee23901e5445e7e07017313b0032328003281e330eb1c063b15e19185e32800c4e4b0ab1a39151,
0xafb2b168221fdcdb52e215468646fa44e9c4f8f3c270f598c531a673300007c21cf04c32880c686a,
0x2f800394e99e106000cc8684cab5c9b48f759c551b068cac5abe913a713e4c675330003e42ae01b9,
0x2002c3e84b424cc1c063b15e1588ca0001e2f86ab8909000226ef40218bed50d433d06a7ced3aa78,
0xb0fa425b90a90a3304b8842ec00811b1e7330001c07218ec5c01de5882e1a23e4280032b16aadc4,
0x4daa7aa2852ccb3000652075020a478f45d4840079ed71a055b55090004f040ca051bb07f16aac80,
0x2cc0020dba08122003197d82e172295ed7c1c73362d8ccd30f689aee10fd3ed809b66f44495d7d98,
0x9c36d21539000802cc701c863b162d5882e8acb3001e74246c1a04c93dec869622cd22042abaa420,
0x540004e72b16911645139b70fa70863eda24c670a05194da9f4ec00ccd8bcd30f68b843ee6d2535f,
0x5ec6379c6d1b238541521321a0c93b8871912d22080106fd65002d7b5455548005e938169116466d,
0x200902b22c8f24c9703c99c00001d059b46d42e61400c4aeb05880b89750001e4896e000b3c5aeb,
0x3168e2fec7d3b1644bc831a7364b19855392dc07dcc001ea7ac7d1f0668e23dc7c5cc824b1f000,
0x4dab77580016450c06f50c1cc0016e6ad851f06d1b150c642e885cc202e215c58adb1c040146d058,
0x5f16290871ccd8b63334c3da26bb843f4fb6026d9bd11254946629e9c2a7aa0856bcb2a0e7b39ce9,
0x9bcf23c4c3a21d6001bd6d0b4415f00034241c86d7a6d4db5f7680062d91169d80002e3c03020239,
0x218f230e8826800b15e8171f90006d1b1cc75b190701e20dd8c3d9e689f076b00add7d9c18d3729b,
0x7ec85218c49b66f250dba5cf23a6833c8009c0d33726f30e7d3c8e9a81fb0005aa711126a6da6e6f,
0x75cf200185ae5fb0001b07ab77e466c00f262d9bcae9c6c4f1a1a9b310c3372663c800c3d9e6c49a,
0x34241c86d792b4d9dad7d8b98c5a449da001fb0701b07883adab73c841058218333c1324812c49,
0x7aee204c767a4f2000f276a217c1856d4102d2b61060c12ed42017d8df6adc311478f20001c7c1f0,
0x20c10718ae066055eb3c80016035758f2164508321610430ad810079b5160003c82e3c1f020185,
0xcd3843ee6d4791ad7f514da82468003c859758106d42e8845612b18b50663c800adab7159da885d6,
0x6d42e885b41385612814c62b81997cc693bbcd1a6ae19b9053468000d61515453929ca17a421c733,
0x1853c86d541d8c3da2468591420cc72fe1054211c14057189c24a5f155178717e0f2001d6040e7,
0x15b1b885ab1891a0001e3a0bd20cf130e833c800160f207922ad8351045bbf5f08308076859c0858,
0x11a8dc8047b0216c53ada1a345339788d232639dd125ca2146800164508591e000f79acd1ad85b,
0x189b08dd4200059478f79acd1ad8578842e44862aea636adba13c143f07c33dd7a00d35bca6a487c,
0xa269b581715dcdc9de99234e9a00dc0002e44b19ae6636c48d3f26ba00d13a4a620e87cfcc46ea86,
0xa405800083adab708441074166f41504dab71d33cf04b13255920557e57c5687fc66dc3f50369f04,
0x9b70d62dd84ad2a1689b2729c990f24687c50a21370d1978853dc8c8dc80c681d6f5ab4ce783a4ae,
0x1504cdc7787c1f644b29e51e51a0006d1b1e537000779dd1d47c000655ec63c84580b02b3e295,
0x6d07d052bd69c00832eb12c80b51550002c0ad1a04016add420011ab1dbd1f414b29e51fc799111a,
0x2215542c5088120975b29e554410106b650800050156f5750018569c10ad8415d5551b155002bc,
0x45a633f28039ce9a8c51000751fe398f4f7189b000083ad821106ce556531d4511440012c4975d55,
0x145856d410ad841bac801fc767ade804c510002b3e295ae70d074164adde1f4516c2383de6b344d3,
0xb15e117942000f7189fb001dd1f1de1724675800bb312bac6c058801d9e9508005082ec64811b072,
0x7c1750aeb7058217586d1b2ca7824756b45144000b9420acf8a56b7059d61b46cc0247201fb8e070,
0x7ed6e6af1920472b1c7d965b06c00088457adab80417569c2c508001441c06c1e48883ad83510542,
0x9ae633211216907003126d44107ab650800144591411e5082e6c20c106b60401e6d4510002c3e295,
0xadab716c59478625b9abc6c8120acbbf8801880050810058b4ad84183059adf4241c86d792b4db5f,
0x23c009ad5b33f3f993043a4ad23e8323c003ddfb9adba4351633e633f2804bce5a913600010058b4,
0x4d91e856b71301d0861a7053304c20c6ca020482b1a381d651556ce23c84214bb9b7044199133e9d,
0x2be639d91631a38df0c6000842166d344bba751226e639908d418003a4e7a1cbb00083ad84116c56,
0xc68808e1fb6ae1aaec533180041a6b34cd19b4883a680319811f5de220003a4e7a8ce9002809d4fc,
0x37061920510002e41c2c0acf8a570d4ad2a1888f078a0220c61f46d77862000c6166fe201d131800,
0xb091833e64c114a18800b3a4812061954580002d1605118a211584e12b18ad810079a72802c5d51a,
0x5ec669b4d17625eb50f747862000581b46c371e30557509e1914d6b7345947afe3dc2a200759add1,
0x8e0801fee223c005ee6d3458b7625e168f726d1e9908d98d58b506619236220001584e12b1887c62,
0x609c722000188883187d1b5de1880023cc62c05960857bfa54c607f318005d51a794813180047a39,
0x378eea3ca729a7718800371de1f5e5204c6c5a379101fc7c797e72092d06000801f1eb04cc600059,
0x3f52da04aea40a729a7723000188295d5061957b9b4d17618b97b2b168f726e379929c2008d231eb,
0x3ea7f188003707c23000189b46d414231a741829188005ee6d3458b97b2b168852f09c26e64a708c,
0x16dbfbe84c0c2f241c00c346207585084223b740c588c5ee6d3458b97b2b1688526f6ca1e9c6f4b2,
0x34cf4a7e7f3b536000bead4271644b6f41341dd89c30f34cf4a7e7f3b51a00257924557e61f1fc41,
0x1d476b16c6908301791e93ed4128d10001d084222ef162011a0a5bd4d8d137a9fa3cee2ec009c30f,
0x8314fa502aa0572744fd9f4ee00175c737c1644bb885613a1f155cdbd1ab0c0de001eb04dab7a427,
0x3bae2c648f1658215d648321f53cf759e7fc313e4629c344001584a87e1950453525cd1656447b4e,
0x55ab12eba3c11a000591405722259c60151b4667acee000803446d1b1d89c30f678e7688de09dab,
0x12a5872853344003b91a1b46c8e319b8b1f3c066c80e492cf00011a19a367e71f92f20468007aed4,
0x7d360002a466aba74c06426f46800c5a379101fc7f2092c5e17ec57cc5c3c0003471607cf01584e,
0x87d414d8597181f75452c6e5576270c3d643d14f9fd360031ab51d89c30f39da246a1514c5572dc6,
0x2046c318c6002e2b4582344001957b5e8bb344295d4f020136222e21b06a1d8137a4bb000561384a,
0x129e5c621f050155d4586d0270a619149497351ed382a3dd677472b1699144ea1a70e72ca7516000,
0xc581f758b21b2d1508001054187d36000561384ac621f92dca18452960b200080319e33447d1584e,
0x4d97a9a1c63604b6f5070a4ca2ec00d00d4d8c6200062218872ed365085808422371c6b384b16000,
0x260006eeb509c4b925077e58a659621fd7ccac5aa6e42c65136be9c2612d4d1033f6893280021887,
0x87d575505a37000925f95887f5f242c647d172e3b010762996cac5aa6d136be9c2612d4d1033f689,
0x18800220dc26098001d83a670c3c85219a2a0274600ed9be9e25cbb000bb328980a4980004b71c41,
0xdac75b163e17898221622ec001384a920980001d0842235c62230655ecbb260561384a87dca95452,
0x86452575cd5851ed4f523de7435c00b88572221f5d56109e70864852195d9d352328007ac1504de9,
0x7181f36000734d83d28f370de855199c2992153fa02763f8d8000270a5ab37000050155d5b409c29,
0x2ec6d1b1d8c3ce7688ca1584e12a1f35cd816582585c69c0d62166fa01802ec00c68d814c55121cb,
0x318d178c561287d87de5050155d4d76d0270a4fa864527351e0a9677472b1693144e9c188001957b,
0x270a5bb31800050155d5b40a4b08e07d2086d7a8b0000506085792d42c60613b8bb00080188bb,
0x1c7b884b1b2d42c80056ac51f4706f86200010078a0c845818b160841f2c8bb2c0c6418f019458,
0x7c411585709eb775175130622036b35df00a8ca1c2c58f96216000b88b21a81835c00856f2148ca,
0x3607d5730132800b16401fcd80031a75032130ca328001c072b1a4006f6b35c008845820eb613c21,
0x8dc7d371ea35c00aeafe0547d7a8ca0008035ccac646c1fc6a1d8137a06a0001b07922dac2732859,
0xa6e9c3c4e90017a62b2ba6cf13b29c9ef5a31ce7002b775032132f337800c64811b0ca166b90ca38,
0x6c670a73072909360e5f9c96024c003a70f9bdb130f073b80034995d6b0352d2ec10ed0018b66f2b,
0x358e717c009af0d9b5156a9a567693290003b4ee3589362f2ba70f2d666e21c930026dc3c8621d9e,
0x701e48ab609c41378591411e15e0dbfa4b3ddd21f4821b45f7e6c7bf6522957b5f1e924e405e8a4,
0xc581edf3191f47fb145f0006ac581f17c701c863b17190701e48ab609c412b2460605e7845f000d7,
0x8e059c7cdec801092df917066774930007f1dac5c61e81f45616c1307f7c770141a80017c2108883,
0x24c00c60e416c27aec93000811b072c846ac582107c93054dcbf45316dd587c551a8007adea1f6fe,
0x735dc128ed0036bb644c14ef5bc9cd124e700316bfa3807c59c7c3237b1ac801092c5c24c661e9df,
0xa0c930006ab187d1c2ccc84140542224c80744750c91e39c1f20c103b45b87c55122167104e1a800,
0x30cc09ae64348930009339ea2c1cec52a83c392e4bd90c1277454fc9a493000d236e6c39c003a0f1,
0x7a493358e73b50dcae9ba70f124c00c0e6c3a0c3c40ed000d257ce7c0d804b92f9a691448e700093,
0xb85f1a81c06c1e48883ad827084411585b74b7185432adc59830f724efebf482070002036b36075,
0x7a86a000661e9e1b74701864b17c00b14e41c24b16000bf482bf859adebb08c510031e145bc16028,
0x18e463b40019461918e70007d2086d7a8930005109cdc31922724140404a1605fc6859bf87d2086d,
0x4c14c6a085bc3b427bf46520a2ea54f87ec6a001bb6ac58051c912893bf8497384139edd9605e,
0x87de73b62e5ec667631ac3d9e688f326b33cd3843ed46516859b67e444942ba9e26800a54f87eced,
0xad84116efd208e7b289a00093bf859268658b8ed6f0211445b1561f26800bf6c716c551c318ad9ca,
0x91841aba19130ee000561384a7209a000280c86a269226ee1a8641005057105c11a80009c9a05423,
0x3b827b1ce7106b6ab81013140785ca1261fa54f897b0d649534ad2a98f443f2801a800488107845e,
0xafd030022f1f06f54cf087d365526b3c800a54f8978f0003160806a6e41405493bfa381c063b162e,
0x6e414054936e02040d06204f21305385507001d2041c1106ae729403c8f2002c7afc704180019463,
0x31bb1ecd14c5b1c021c62b6729e76f07f1bcedcce2fcd17b7630f688f3e1145603079bcdb4d000,
0x14dc91bf3343734c0d42605456026c36f103c4aaa193400269cd5420009457557d4f529a67a3f136,
0x4d0001948120a2fc70ed165bcc682155c0024d34194818bcf73b5bc0871adac5914182360757a651,
0x458d97114355a5f55c008bde03b4226f1570013405423ad84116d57c0859c720c1f4ed361bcdac21,
0xb34701d5e755d7b5f1d81c70fccd8c6b9a23cf34e11453f180c1e6f28d5966272a9cff6be834bf06,
0x12055711c6051570013420c1008c93ad05316f187287f55c658bc7c3b46887cd812075b3d34002c7,
0x8093ad08316c10c607f55e1f3b6ab6da2f50c655ec635f2c7b35e7088681c6d5559535025f4d000,
0x1be2f3dd0d3c1bc360211d6c25ac0019463b5d61000501321a5700014c5b865560002741c324d013,
0x3c8655ed61b915c089da6f06a0007c1b0688bcf20b04c363131c0f200032571cf724205847c1b068,
0xa4c61404c19a3805314588757e0f20009a884280b86a20134489ab040935596b6e51e41c1477020,
0x1f06c41c2f0b429419753bc61d424f60907001b94781493ce4178617e1df1d5070006518d03c4ebe,
0x754f2001220402324cf241cee0bc29419757805d91841866ae130ee001b98e0141c2c53b8ee00080,
0x24cf23c800ad84115c6241c00418813c9e07cc10d42b6104f200074176469344160848ab9cd1304b,
0x1c134000f26e51e0501524d068e0811c2c52b0611064fad87a041e13c8000bc2d885756f02141c23,
0x4181508db920eb60bc2d106216f24715c21179d49084c1c3135b8001875093c41142ae5ac00b16be,
0x10414aadf83e4c91c4c90016e04c2024d0620ead09c290405013219106ab950cc0b1bc5b8003b827,
0x5ec635f3131404c588c93b8274181508db920dd40b4216f0c9000130810379c8309c290415c865b9,
0x9bc9b00050131d43b8000bc2d885076f0210bc004d0c9c58203b8273c86518e37324002007f5ad6e,
0x6c9a6a3286239839908e0029b3a4f13b26f30cc0a14a40017a4e0a4cac5a35a9b3c4eca727b26cc3,
0x3dde926e4023b3362d0dcd30fc0d426c52f4b8fc9dd8352f0797cdf23800cac5a290db25e9c3c5b1,
0x66ca4002d2b55555e9381691144a6d98d9b3066e26c006f021060ee92c5e910de166fe831c21f46d,
0x25670214c430a6f36f0731e5f9951630400169114489f98ca43049f0008621f0827d0027c009b664,
0x5ea6dc34a466d2b30e9cdfa866c49b0009fccd8bcd30f6c4c19b4863ee70e112c3692ba509f00094,
0x1da3b7008345927c001b079910ed83459154de0849b1309fcf1552da49b4e261732b169f444512,
0x7bc5e1e96292c5023800054dc08efdad9ba104300bc8eb16ca1f42f0017c1988e26c9f8855a15c8e,
0x270c2fd238280cafe73055c00661917dbe9ec9c021634de168f34469c9b4db3026f190005d644,
0x191220409b8848e0a4c6bf8141644b6d02c0a9bc570cc720410bc000a02e0cafe57059163001989b,
0x3f580c426f36c64000145d5b40b02a3e9bc59c2116a9cb09131d64019000c582f24de71b1d8c3d9e,
0x3f4fe600f7437109fa6f981135e19859aa823800190c67bdbbc6ec75f02d1d471c533314b34beb84,
0x6d02a3eac259c7516a9c9011323800c6ec75d4756b9ef6ef145f07113052cced887efacd041e12ab,
0x79c6c76068c3d9e688f3190280b832c030116464000642382d6ec145d5b40b064001bc238c605022,
0x280c88e238001b07f1d9e826c00c00597307d24c15d82b81049f6f2400876b238004881008c93,
0x304006f018085bfdaed4902fa1b5d87bf0f5f07168b33cd3846026f35a6d219499c11a4b9329e09f,
0xc070012cc2308001f4939082358ab615cc4002c53bc7d30c005f16290875306d2b4c4c308004e471,
0x5d4c3310c26f09f79f1bb1c681d6fa15452b682f0002320eb60844115eb73b89fb604b27c000b5cc,
0x270c31bb1c645d4280c9ccc0064003607bf005f02a306abbe848190000bc80190270c09b23a21,
0x864481316130400be89fc002aaac41122195844c27c0016760c05750a49f000280b832c07001648e,
0x87def7197c58a3e6b871ccd8c43734509803f66fc4190660a3a9e725c57752e7c7148b22c001061f,
0x305b6a54f89b42f000145d5b40b0c1001bc27cc1aac2a3dd5c5848b15e1f8645227c0086b1a14822,
0xc004144ece9b86e31464000655ec630bc130809379c83c586c7606804080c3da23cc6423a2127c2d,
0x184231231b1b8000b4640c3018bc590af00190004881069cc10acf7a54f83c31c5710d1644b7205a,
0x10475c6229588c7003001b82a0a62f1b80009c301b8c20005960a5427c0093f000aaec10718ada1f,
0xc2f103f4dd001a26870fa19916005a9a50d3a4003158136b0744d189a4df001314b68036800c4abc,
0x43591168f2000dd3bf84c2d909bd871c733cd0ef000fd3fb079f918365785d260a59663bc00644dd,
0x3080016b0b435803f66cc1d98668a3366a75c577a5a91254eaa50d9000293bdbd3bc004c4f3c330f,
0x741ef1484b58a1fb48411a23e1d5e037ce93c8ddc3dae3bccc6f4d944d90c426f3f587e1071cd333,
0x1047ac60d90024fc68e40a9628b0c700080191bc27cc24881008c6e31c2a3dd5c42b1a86821089cf,
0x4355c3c0586f09f1e821868dd3e9673bc00cac5aa711337c005d644aede01847414a4d37400bae2c,
0x8cc7364ef3df2b168df44d31368f13f683a6c97990f8301bc30000191bc27c2131cc7000d90a8f7,
0x31c275d6bb780dd91cac170c7000411221f374005721a1607a37429bf84b331c8104c70003048810,
0x190003642a31cc70005927efe0b49f000c70b42cbf97512eca56841721ca130c7001bc086b704023,
0x8846e190811b072799e71fc7937244190001f48224ec5370c41ea421b80030b16080c027cc71906e,
0xc3ea13158167da89ba81218c200027330c0001e077c1427c002046c1c9e708dab378ed085bc1b800,
0x9de5e52c9597cc4000f33c4c2ccd0dcd303508a7298fc5fa779794b2565f30800cac5aa6d8e644db,
0x7809f050eb308c4cac5aa7112638dba6cecc16942197e681aca04c50033343734c0d424b92f3f17e,
0xb3cc23132b16a9c4498e36e9b3b305a50865f9a06b2811440072dcd13052376fa91dd6300ac1c05c,
0x6ec58040141e9e127c701724b144006f021adc1008cc512c4987efa10647949d6294c0b14e41445c,
0x8b5bc3b46e00316080511f46d24dde08dab062b66f0413b6eb144008bafe3dc591b88e144ed4895c,
0x811b07279c510006a3242f190280b832144801b88e1b0721fde60bc001f46d24ec5779ab1fc18,
0xa54f83c15c55b0d43516771c94ad2a16a63564fca728029ca6a449da94a96b681a6cb6640d51f064,
0x7eb7c68101aabb09d5c1605f17c0014cddcf06a000801b9d1df022050156f051c662fb189a3dced,
0x94ab6374103b5b51a800c66c62687d1c22ebfacc164140545f3b42c57156bf64b1852017c006f021,
0x53a819e4ae190001931617c811b072145e6371ab1e6fd1a8d7085bc3b5b5bac10106b617c002685b,
0x6f0661e459bf4ed155b5040b72d90216b414491175d55926d2132d3171f45eb0d292634ad3360cfc,
0x19810156cd7081519000571569606e000273b6fd6d45b042b61a800c64d71b051085e632813371ab
]

private def ch_0_2 : List Nat := [
0xc709b1f6c61b80016f18ada1f1fc1055ecb0846a003161906e09c6abf5bc3745316c2107f18ada1f,
0x2006ac646c1fde617c002686a571ab55ad71a80009c6e16eb6041b53b5bc1a86a00302c6c5905413,
0x500f054c5ad1112a02633f06e0002107ed91a8005731407dbc0ae2f5edda190000c85f1957b18c64,
0xe10fc606639b51265d9967092a7568a9ea86cc8e0005a44991642639b69b3f184619ad6be8a23800,
0xc2d12566639908d3c280d1333cd064000fc5154698e6e4495ba74f05a485de67e2b89b0008eccf34,
0x1c3138e04c20075191b8770275585f0006409d0341a2f1a9bca54f8c352b4a86e9465023a5626f84,
0xb0b67e05c8a8705ed7c899e71c46a0006c1c87f79864000280b85f4d1b9478140549314719b189a,
0x8308e000a0305a76eed81941f4248300083040c16d86e001346e51e5ac14055753056293ee224c27,
0x3e0f7c34f04a91843664a70fd3686a0006e23810281a720c655ed5c79d3b1b800ad84f10457484b3,
0x5f17bb48ac1a1d83a471c3c8b434aac0c6e002e23445915d6186e1f1486e0002d1a8306ac931ba95,
0x760e91c70f22d0d2ab0320c006ac931b9b923c221b8000a8f75706e0842273f60c72ca794dd12ccc,
0xc08e96b8f4cd142600fe9be606419859aa81b80024eb46e2e3795ef3742a3dc4b5ed7c2b15cb4868,
0x40a01b8295d488b882120c13230c31957b5f1629087d1d6e3c504b132d2c4dd81c42a3df0fccd0d,
0xaac418644c741c812c64000270c1754d16b41813060a0223135884c9087db8c4b6fdca104830004f,
0x7948220c002046c911e61e46e002e22c881376fd1a80020064c646a6f08313c6e041b405088b8821,
0x4d06a001bc07c211a810ad9ba1045709c625d462000a02ecb03186a1b883b15ef1f46a0007a19a44,
0x24c1fbf9e51957b79d3b5415c5484f002b6104571a84f6ad2124efe5942c5d55ab284f000270c15a,
0xb4006ad567342f0001c0bc5f8849a193161882d13c721446e3701c0031913c10280c16e4306adbb,
0xa84f0024e1876e1cc6896e5714c2f0002d306b8166ff9382b1845e615b50bc270c2428547514e5b,
0x50b033f5805fd319b30728cd658e619ad4917c006d6cb0a851000275d5c607c216fc53854306d6cb,
0x4c5a36930758d5fa445f0005a37d13450da3f4fe99c620005f168df63cda5c97fc185f0033343734,
0x5e462ccd89cd142c0cfd4c5a36930758d5fa44640002a3dec21d5e319c5f95462ccd0dcd142c0cfd,
0x5ce7d1b8001ab3550b36ce3371a8003f57f1ab104c572c33063406a0011858f03c18e61a8007a655,
0x5d61571ab807c21dae3f1445f6d31219c6420c621ab33cd05f000852f1011bb06591639c48300172,
0x8849a138561281ec607f0b5bc87c2f1658213d568645f0a51e830be144f73e96737d314fa750b400,
0x7b186d47fb18750bd1ebfe4e96c2b180536f37c054227344f000510caff8f0593b6b86f0220bc00,
0x1302785462001b50adbc17ec5b187f17c001d46096f7c1305305422856e409c618ec5f0009a1584a,
0x1e062001c47041f1880047aff9385f08c1e6e4141886117add7e0531d65b17c00b17181d45b96e3b,
0x1bc6a0004111dce190005585b14c27ae014189bc738ed1220c1880008acd18467188dd120ed9322f,
0xcd303b3d424bd444da5e1bc003b42c3c23cc6d0d1d4671bdde1f0006f064830543df1b3c0674347c,
0x78001fc6273dc90806a0876b1be0c11e4c9705e188003dc7c608d8be4758f1e909c6fc6f3343467,
0xb17181d45b8f0273b5bc904687a01307eb407c0008c1e18ac5c60751045b8f20c73ced082417a068,
0x7040c5efc040800b4280b84f17c32bfc591401e6d41f1fec6144758f02f3b4416f021089c604000,
0x100501807020090280b0300dc7727ca32fcc339ce80e03f29cc72acc83e0fc43111c00942613602,
0xcdb37078002e97fc43065c81f00303508e84bcba5ff07c19630780071ab8cf428cec1c0000100803,
0x1e0872b1698f3381fa734f07800ccf3408400214bd4006ec196458e660800007b383491607f35,
0xc195d5354f9ba78524220014c528ba9874f57663a8886d38220011658f033a12f68f105314a9dc1f,
0x6f1d911f3eaac280d208d30537d5cf1782007a332601f0895f34b034bda3a441f00022c1d6d5ca91,
0x1584a0c81f939febc061178687d41908c1306df873c7514e5b07c0074cc614e1308c001641c05419,
0x3209459d835605419cf9cf6f02814e0c814340940093b1abc05e05c687d425001b5069db6d04e,
0x68e910b4000942693ae11845e05ec37d4751a25b95c530940016760d58155d73e73c270a45386c26,
0x4765e0b40058d8f168c843f032e8e8c1c2e0002d64963c0ce868f10d63045282d0002257cd2c0da4,
0x581b2d2e17c9d3414591d4735b22d9004719df8b1c5e1502d2602e088ce57cd29a57f602619b149,
0x14f7c6f03d0e6130940005ae1b2df2164320b9bc764380e4478302e0001988da9ae03d0b80006825,
0xe01f0024eb865b184602a053df1bc0f439c082d0004e1584a0b6c61d42e09414d824eb865b180a8,
0x1301f000162d2e588c276f2b40d0250007f07c2576c1406ac61d42dd80160bacb7c8410ca23829bc,
0x828dc0e0342af4cb55f61c025003170903307ec5c60751045616df1cf9db04c14069b50976073e5b,
0x1fc25092b36e8340940009431b187ddf028cef3ecf425000251073d7673b124dc84e220e0250033e,
0x7fb18751f6f7df0350a302ba0610b8000902aaceb7868a80d1bc0b40013053741cf04c1830dbc,
0x1f77c0e43abde220d02e0020a81c34134000c432b182e1f45bdf1d90a048cf82e002c51f4707bc2f,
0x1409ad5356f4422664a02495145f000390e2b30cec6b307d13c006f02e13441ad9d90cc48b1875,
0x4c93f9d86200084214ff5226d9e26e285325669d18800224214df846066d24a9d979304c885a1c60,
0x94430b3062874499588908537e11819b492a765e4c8853fe7818800182e918a6b45d194566da490b,
0x6a210853fe6d9e11749d324fe901a8009ad17465159b69242d324fe761a80073ee41946117e07,
0x3844f18ac60cc3086025000751f46216eb60cc60b32561aa275ec999b45a45ccd5665e98e6423462,
0x60b5d1acc73f0d0f453388e16f6561802e001db050250b42f1fc2e060172d746c69d4c34323a8e2,
0x2d9d918a2f0f4692ad75740250017c5ee261c462000320b9bc0e44f8bc155d5610d4538402e00019,
0x31a2a1bc0d15c6e9cf04c69000240cdb50b8000944e1584ac62b61fc240cec61d47d0bb1abc017,
0x840531bc00cef3ecf46e000250bab3ad8411585b76c140bc690a8386d7126f03019ca86eae404c25,
0x3d6759fc851bc00084cbe13092e9803d67d9bc8521990da29e20c00841ab14dcf1f0006a41809dcf,
0xf6131f0000c9b41bdbc764391f035da8466f5758bcb7740675ec5595dd8c3da26793020c5a33a9c,
0x6f4288bc675f17b762c7c3c716b9a24c021633846026f64198a76a7455af9ca833fc25002101f053,
0x14eb6840240d06e09a0c0a02500025069db1385612b18ad87f090331b86fbc06d1f02784c5374c13,
0x7c1db0a0568bf1cc61d319c1514f1b190000bacb058260002516450d80140541976dcf6f0641584a,
0x84dd314c6400064aceb60d041159bc76c19068a871acb2d35b1fcc3190000906e09c46440260681b,
0x7e0d22e98021c71c1e6e9be836316d25d5d6bea6078000c0641671a0581d76c5612ab67f82e09c1b,
0x7662f19d7c5edd8c3da24c13d078852f67034ce0a768fa40ce47cf699e6da048a1bc0007b03a0275,
0x78008b62f1f47c000675f17b18f1b955d8c3da24c13d0781e0031a08ef084c16054191b43d6d1bc,
0x7c01e002b86ac197647c19d7b18e557630f4c01e6d0162d2c2c0c75348c87d0221698f078000801e,
0x9bd9008800090331b81e0981e0006b1fc768c8200001a06ddb1385612b1874c7f14c6f1641e0f428,
0x1bc00c3da2088e54c4e61ad0f600b99be774914ac1c220032b16a9c3355fa446b00303a00c86005a,
0x1f633c703ac6c6f0898143f2b16990a6da14ea80394e61ac1e001916705a3210f97d8021e6c9791d,
0xc4859196e4088001934c0801eaceb6559ba1045604c1b76c140771ab2c590c5c6860b488dbc7d875,
0xe0411585b6f1db064a8068226e8c30c07f144b42d7469af0d3411538b81d1e804b8510001388dc6,
0xa4c3c530d14ce23871b1806589c600002711b7c0e5bc2d7461aa6bc352e340e2e068019000aceb6,
0x1942784053b905911e0c19000065a9df03d190000501a0b8b419020b184f1d47d6f37c88cb5d1818,
0x1fc6406d057c1d30f4c614c7c064656f1d9b9038164478301e002c61f4646f1d90e03913c7c05575,
0xc608c46166e008c000c8387c1bc3181907c0007c25078320a86e14433181db6d056128162d318,
0x61a9b7c2714e1007c000986c1e6357e8dc08c0006dd307c2314c15b7c1f00065204618b64b1c025,
0xe049e16680a71d43996d14e91b7d150945808c0076c4e1584ac62b6090331b82507c2e08c320e1bc,
0x2a0e06e6f0230cc30ad9566e84108823001b52d2232d746060ee31a6bc3446320d0388e1b805a,
0x1342808c0007c140681d08f1a16450b808211826b2c729605badab80f41f000330c04555813b7c26,
0x55869144001b82309846c09ee20470b18510003a372df1948120a2f0980016c53766101544812ab8,
0x1304e76c141442d180386d5ed6f0180b4001c072b18640008120ac67b87018000c68a86f03414424,
0x7c2d0cc310c2b66e95615813861cf1301e0002d069db13856b5ab61c07218c248b42d00064b5850,
0x38ebb0b4000cc30ad9ba558411581376ca5b7c14194820bde4b801d88c59addbc0e01f0001ec5ade,
0x4c6e7e81488dbc0d0230b40096065204821845db1a59c605910456b41db058147cc1388dbc0e034,
0x6ddb13856c62b674c661e82414de2096df2d1050940019321c824b0b45b14f18ad9d31e8610902e,
0x942d76c140682f18064296d67b4411301374c1e0004e15ad6ad8701c8630922d0b400c7b1f0b41a,
0x3ba5816c5374c250002d76c14069b918360193137b5ee13013119d40e8a86f01f0001e20316b781f,
0xf64b3b81388ebb6f0381800016c53155d3766231440009413b7c5bad8241b9b588dbc0d0230b400,
0x128000501d0b46520482b1accb81e5164511804139e46175f304e236f0380d0e3aec2d00318ad861,
0x5646900153d10600004e281e419425b7c131580088c183babb85038138001902d0b4001385612a0e,
0x1644976456144a0790655ee317630f6899e4f0690856ae1137250b851945a7a859f8ae1440016a9c,
0x39de591ae0b14e41647004e236f03838ebb0b400b7e5d04cee0945818c5e91825002b6d5c3c11ae0,
0xc366b388e164860e06801440039ca5b7c2504ca8115bcc0838094000742d0d8511045b0946520482,
0x144e70945b14d5674c3c04d0607c00106b6abb570903c5006e118287bae01c063280498add92d746,
0xc34e23845f0b4000db5781c48501d92d746c366b388e154c5fd262809400c5ade0b53407db9d8036,
0x87844dd465166e56e9d979692167d9f8ae1440016869335595a663e0664a008d14400121d92d746,
0x1d42dba84d945bc2d746c34e23845195889087844df81605979b59967092a7568a9ea86cc2500051,
0xd469e9c8b96026f662a72c7063425f50c90aaf104902d001b9d82ae0f428119b841903185e5096c6,
0x15448ae04d0a025002236d4a00f046794655ed7cb1e311c5d80856a6330f4dc9435095689ae4f30b,
0x1bf4943d44605809b66f47456000503bb1a04c38ad02d0005b14f18ad9d31fc2404c6e0942d6f1d9,
0xb305800318ad9d91fc56b1acb1f439b30560003c0b60f854490d838c6b4c11df6718701d4b4bd233,
0x7d9c61f4701d4b4c72330ea0fbd3491bcc843f03605805170f9bcaa4931018000192c4b1acb1f439,
0x1c075c4ef7130560001d15841160601402dc683c0e2b315800182b38543c180000d8380831ad3059,
0x180000da18092071054017f5797a28d2553180006f0564d1b9d807f0e43ac0861ba02888834d31f6,
0x67092a7568a9ea86cc210031373ca0060690004c3b813b906520861794b5d1b0d388e1182b36e03c,
0xec69130ee18013b1ae41f47519461794b5d1b0d388e117e51940519588908537e1181e066d65d99,
0x52891d1e89579af6cea5a6e962a525672a317c00140ee04e23b90652048279451001346e7601ff1a,
0x3703dada45105c618000195e588cb5d18b4b64c3c365e388e1320d016a63e049ea029c990e65b4aa,
0x3996d2a94a24747a255e6bdb3a969ba58a94959ca8c600006017c5f002b38543d1a400b92f404c18,
0xd18b4c365e3896f34281e045800065796232d7462d0c3b6b0d978e2384c83405a98f8127a80a7264,
0x1043cad8600022306045c6c5f00064162c4b1acb1f475df06917c59182f40f42980182cf9c63e4b5,
0x180a0166f4b904504c5f00065209e588cb5d18b46e8459782483cc8d262889c751900017ca071af4,
0x1d875ad20f322c5b1b4919e2809400094562a0211445817c65204827962306045ad036190210005f,
0xbec3917b4c93051000256d5c60f04111e15c62b885036184399334c0940088c182d7462d1f231a5e,
0x4e2355e140e6cd18467931e51e0250002514623060c6c6c25001b57183c1044785718ae01c85036,
0x4f02176c11844d0005b14c237643412055ad44d0a023000a8b8459143600945b14f18ae1d31fc29,
0xd0380834cb2df7b6df619c471d71289cb4d24c843d805126c9791d14c006e760ab5cf0a43993834,
0x1341db845915a1583c530d0388d451c6c202d0b7b2dfdd241d0003c0f427ad4200e2cb158008560f,
0xfc43111c0041b7044120784a76c140681f20021c5c241b8256f023074501325b1d8751cdf607400,
0x1ff025ac1e00001008030100501807020090280b0300dc7727ca32fcc339ce80e03f29cc72acc83e,
0x7c210d420c643cace1a0e01e0002dc08160e0390adb6084001948120ae27941607c006e42f0e43a,
0x13e4fc086107c0007c2107c00c58340e211570241b82311ae01244276441094000983c08c002001e,
0x83190f2b3ad8381074c7d87dc70591081f00050130252001e07c350804fc655c0f01e0001f0bc7f,
0xc61d91fc492ae0e13c25002e3c71100e4230003a0d42c6ac6e0848007c1f00023b7eb64844108400,
0x953181042600316b80381655584c1f0001e07c4609716b8038164ab109d91041e0008008c5910841,
0x554421fd621064f765d31854113257854680cdf41f17b5f1d81c66d5502600213443025564f19461,
0x1f6f85544284041078001181f200261676015f1cad8241b9f00a01f000260e0390aeb3ad31cb2813,
0x7e0171d5b4bdc3207c006f01e069db07c3a0d42c6edab1b81b087600bdcf2002058a4f130617e075,
0x9859d82b82f84115c2276c220024f07f19b883c2fab373c38570260001a06c2f73db958861132e4,
0x318571bab60902b003190f045ad88815e2376c2b0031830c4115dc676e23098000e8350b1bb6ac20,
0x5c4a106b60903d1b81f09c1f001c61084a000c61146e092b36e91b0b400167600987f0ac1a06ddb,
0xac1f1347f1b0720823009c371ba040a81f00319b883c05eb612841134000b41306c2f1fe4f186e4,
0xb804109c4b840270003c116b604c41b7c4220ae00ac0020472b7e5804c181304a74c410880020022,
0x9c59b8082b7c133707e0606e0d5c60918207c000882bc641a0b41b76c130bdcfb7c6113082d42e7,
0xc0b1b6a413060320edd3af44c18ef409c0016760b831c0987fb8c1a76c57ad8241b9a90a0260001f,
0xb4002002b09c1a2a2e20ac002047fc6cc304c2b0024f09c411084a950181971b09c00c62b618424,
0xa2138bc320db5707800c64330db5712c4976ca8b88661e9e59741813861aedcf6e64d1303b1d2f6,
0x1b8801e82878a1b0584c73c1f0001e07c460982bc5ae00884210718ad8241b82d069db09da912c66,
0x1f57b5f3015544295d41760719b554088005d446c6eb4194810d038aee1312e5410718ad8610924f,
0x88411092115208d760db9038131bad31cf06c167d8c12807d0c6f507c00c62b6764615883c7e07c,
0x6dc110481d1001e05015065db6f01f15f18ad9d909047d8551c6c1e0001f0e8350b06e084800824f,
0x1008030100501807020090280b0300dc7727ca32fcc339ce80e03f29cc72acc83e0fc4311010,
0x318ad9d91fc24148481564f1bb720a2f88320d0d8210005914057ad9d9090471bb6185d750a01f,
0x8008441108ac1c07508ab30d0380815cc010e0c428bd421000241b8288320d0d033be2f513022,
0x7d1eec5588220017511821c58340e022084001044876427000422b0709644c570241ba080a022,
0x108210e8350b05483521820381144c1482b20020d32dc06ed51c2c57e162050007e82294e5918c2b,
0x371dc9f28cbf30ce73a0380fca731cab320f83f10c44041b70441207440078140541976dbc07c27,
0x13419001bc09c3a0d42c1084a83208d7438132b774016054000040200c040140601c080240a02c0c,
0x641940821899232bbe51135582fcba18d7c06e63a271351cb19d6a55a0190007d20822b15f81fc1a,
0x8041f00080c6819c70390ec3d0a46e800fa0a8f914970c27809fdd44a45a4fcad3aa93a6d1c288a3,
0x2086d08ac57e01a07c661de280902cade3e0a83b6e6ba88c4506400c684d0e0727b623750c611452,
0x6d71907c8107c001f4821b4227e228068a8199b507c21000421281805f462d70d388e106716b807d,
0x2be87a413205400c58210881f1987aaf62f7ea231c9ed07c005881f7e81f000652062f08800068a8,
0xad8240f03d1b8dc3181f2007f1347cc001a06d7b6e4326d3462d70d9b49945d2616a6bc249c2153d,
0x640076da90a2cac707f1084b93c415d86141b578384c74c1bc66e20d8166d819000150644150f18,
0x7c0006424ad8411084a2b31c05c701d71a2583b064001b819068a8b887248c7f0803030c2f6d623,
0x6ac320c2f0c006c070002001904c1830c4a1fc41ad9d30904c07ddb6a41c12d76838190001a2a2e2,
0x2d4b46230d97a6e388e13209e1681c00013061d37904c18ed60701ad2c2e48c13001db6a44b0a20e,
0x7c0076da97e84b0a0220d833d5c1c0016204c1c7e8811864f04c000681f2047248ded0cc2e70f46,
0xccb470e5e620c89b85a27813003190d81f082c7184749341f00070171ee92e233b820002298a828,
0x189f404c0006716b805510841c62b60906e04c661e9e406017d18b5c34e23841c0681f2047248ded,
0x110106dc110481d1001e05015118136f0271084ac72e00e4804431a08e54058b6068650be3558868,
0xb341500001008030100501807020090280b0300dc7727ca32fcc339ce80e03f29cc72acc83e0fc43,
0x3341725d93a6d359d0e63969105c00c366d979a56a99d33e9305c0011b1cb8039201100965441465,
0x320d033f2ba6d359d0e639691068009b65e2918b28508cae9c06019001b14ea86060005e938cac5a,
0x30397ce558128c130760c1a0001947d1d06b0397ce63950c52e77c10b96550fc1f2b4ea9b06400,
0xd45483608c72b86ec381f46d15c1bb162876d7b19a3305df60648741018068c8cae9c66d249bc0b,
0xce73a0380fca731cab320f83f10c44041b704412074400781404c59143606f027718b4058150b03a,
0x15eb6058000f045ad84115dc676e23054000040200c040140601c080240a02c0c0371dc9f28cbf30,
0x9af0d320e23845a058c61b8240b0faad9ba800575c1dbc26752791ca7347298160001b88eba76c3d,
0xce80e03f29ca83e0fc43110106dc110481d0781404c59d800b0541671841adab80f415000b4d18b5,
0x10c44041b704412074400501302c1511826004000040200c040140601c080240a0300dc7727ca339,
0x1008030100501807020090280c0371dc9f28ce73a0380fca72a0f83f
]

private def chunks_0 : List Nat := List.flatten [ch_0_0, ch_0_1, ch_0_2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_0_ok :
    checkRef 4 10 1023 31 1450 83 0xcb22400000000000000000000000000000000000000000000000000000000000000000000000000000032a524800032c920000000000000000000000000000036c4900000000000000000000000003fe6800000000001fdffd7114cef3eba401d7114c6d3660001f8ea06b00900001ffe2001807400000000d028bffffe0840d001ff1ffe08400001ff1fbf04ad2b59bfe001f7ffbffec50001f7ffbffffb6001f7ffbffe000001f7ffbffe000000c95441a00000002966be90cf10000072622d08f7c000012620c00f7c0013801edbd10000010200cdbc33cc0010819c194b1cc000c3c0ce9ed30800146c1df5ef3cc00045c0d294f3cc000c3c0ce9ed308000c3c0ce5ed3cc00045c0c294d3cc00140fa7700040000200335fb3e00000046430a7e0001fff3f9fdebfc0189f4b78e1c03dec13ee70e1d2868401a67061d286ffff
      ((Nat.shiftLeft 1 1, 0) :: fullF) chunks_0 = true := by
  decide +kernel

private def ch_1_0 : List Nat := [
0x240a02f53d5355d5b1bd5f4000004014060240a02f47d2349d2b23d2f3f0000302c0cd033ecff3e,
0x280bddf78de77ac7b7bd24000240a02f6bdb36ddbb1ddbf48000090280bd7f60d8762c7363d1c00,
0xcd2775ddb470000cd2369dab460000cd1f5dd7b450000cd0351d4b400000ccff45d1b3f00009,
0x269c5c540eac57282ed28008f83a0ec3f72a2f8ec2d1906075b489b08922a3cd2400198528cb48,
0xcc9c7189118ab4b4691b9cf5100380e0782aa51e47f259fa7749d2c48914aca934ab4b00383aa6a9,
0xd49ca8c82d1a45275b4a000400eb510c6c5194548c666444777f06e90b4b4691b9cf52002c00ac36,
0xaa9735b2aba568f3a5293471cd50004694a9cf5300093d2ae1d28000e83f72a2f0b464b17520034a,
0x22e4210ae60d82ccd1cb1e607d675bd7262d52314474b46d1a9fb54000644d318d4f80e0782aa590,
0x1a6c5d2800103510c6c5b9465150368c666cd11122a42d2d1a46e73d58001945499a601f355002e1,
0xd5c000a82bb16e74d45499a606a191a2692a00b962183a7b560011a46e73d5000d2b54d59ca8c82d,
0x8c511d5380e0782aa51ec9527d5ee10a82bd5ac5b8135152666a1a7a4b4a0008bd5642b174b0b5ca,
0x194698c63244440d5351d2c31909c21b81d8075d00053199cc74c1ad5800cf73ccef4a14c664d9d3,
0x111d2f54d7c00194698c6324474bd535e0002d0c5cad4751002e1d5b5db142d0c5cad4440d7400,
0x54de2d8800d8380e0782aa590aa9735b2aba568f3a5293471cd8400e211ae26735667f60a7de2b60,
0xdb5f8bf6127940d891ac927f9d12a640ab9f51460e90c9dae6b800e0381e0aa9642aa9fd73aace1,
0x34ad749322e42109ae14c66d59cc8c6e606f5f729ae0035eb1718c682dd44621e5ca81e0c9881e,
0xb175d0009322e6590b5ed5c0014c6674e3144754a408bd5e4298b5f189ca7382cd2800b86e00ae90,
0xdb57b8690d7440d8c64182c58a831d7dc76b8008c5d3d7c52909eedc06ed3601d8c0072a320b469,
0xd5c0019060b162a0a831d7ec071c36d2800c3f17219ae6b800ce810040006b89820660d434fd2b34,
0xa4d2ad5dc2d8f69ccb100d81e21b3480473da8002608122261da40054165acb630002d0a9d37b852,
0x55ab4aa9aadac00d441a709e207b6b002e1d2a3144754d7f80e07828aaa91891e47f259fa7749d14,
0x44754d7f80e07828aaa91891e47f18ccb10c967e9dc690d82c22d27451eea4d2ad8f6bb54ffa88b2,
0xd887cd851a91940c90869fd2a4a600640d09f68b4535d0008922e46db00098e07d8b615036200231,
0xdac0010b5fb99ca0b36a0035d1036a25897dac641834ab171ac622ab98791cf5f0dac008b6c98e07,
0x55800daa2a18b6b7284047f109dc8b452d5a4cff4aaa22c956ad2aa6a9560002c0b60c70879096e7,
0xe0aa947a7ec952755a901e4737f1560009625d56d5c1ad582bb16e7150791cdcf7f41e0b1c272b5f,
0x8bdc719031b176a000791cdfcd74007282c0b6e51e8917f24a1cf560035d14c6674e3144754e0381,
0x2424a1036d8ab5f8bdc719031b176e00060145d3db400da9ca9282d244708176b00040c64628ab5f,
0xdbd1ad818bc9140c9e7f2e95d643289f4cdda800e0381e0aa938590aaeaa5cf6f0035da42e00db6b,
0x25f6a7282c0b605b947310ae78a82bdb76a00040c64628ab5f8bf6c1905696ac598d7d0a831da9d9,
0xd4400db840b9751d440072a320b6c5b96051905d108701ce2a922e7188860aefa9847cdb800db896,
0x44754d7f80e07828aaa947d1e9de7ec951449e934ab635580025897d442c72840c674a18a318ab5f,
0x5215d56681520000c42bb176d1922a8c75f6b8006b956cd76ad475db82900db6b2436992840d2a31,
0xe0782aa51fd2b1b5209e502895e2ab574b5a0b4a0012a4a6b23a999a9aab5e34a002885b96ca26aa,
0x4698c62f24c9d292eb519cd5956e829d14434b1fc7199d2800279409d27f3a95da172861b5100380,
0xaa60947d1e5f725a01032c289c86ab4a8b7562b2d2800d7e2f190601586676e58b217d1e97e98f4a,
0x47ea23a0eaad2a62e16ea5ce800090928406bb4a8a86018851db63173825447544d9c2e0381e082d,
0x24470814e8000406bb3218a2ad7e2f9185619a5876d7d5f0e84698a9cce800380e0782522a94a929,
0xcbb113a09625d481031018a2ad7e2fdb06498ce8001ca9202c0b47081548002e00db4a3a1ca9282d,
0x6b9ae00319c4094d28007a9dc074316f9ae0003cd48e83a0000f8398be2a1815600156264822530f,
0xdb07c98f75002cf218757f25b1c36e000971f2f6dac00cb9dc7649407335da8000d81e6f7510002d,
0x30f25086d2749000641805619a29d285c6bac57ac3dd476a075bd096d8dd70fc5c946b800db897,
0xd5c6981e635f57ea1f80e0782aa51e64680d5c006318b46e87a1c00b9732b982d0ab577ba2917375,
0x45517a4ef5a70fa2e8e030ea6a64f561e86a1800dd42cd45eadd8531a75775b5700229d285cdd800,
0x45e93c729c5a4ea31aa8a18000ac25b4a075f57ea1f80e0782aa51e48325a02ab9e10349d2c6459a,
0xb02db16051cee7a19d314e29cd4540725a7617d5fa87e0381e0aa9479209fb25aae78551274b115,
0x21a3d25c8ba1864158666ba63cd4401f1ca0b41cb15eb7643d075bdb382ba18008c43d44757101ca,
0xd7609dc371dcf749b65b23854a422974c53a40007282c0b6a8244979235daa000522051cea800094,
0xaa310103770022aa1b2eaa0406ba310f690088316fa86002c5a42e50b3517ab761a6900007a24497,
0x6f778b9c791cee894c541f24ede0000882a772074d57d5fa87e0381e0aa947a7ec94e640b20de000,
0x4dae70ac25b56075f57ea1f80e0782aa51e483259e12c40d17c871c5628600319ccb181a4360b351,
0x8c82c81473c145c176fede000a186018851db6310f511ddc9421a3d25c8bde0407282c0b60573873,
0x19060b15eb98c3dd447c816e6b60730af34de8000b2e5816e60f4730722fcd0640af6bb6379001ca,
0x46f899fb2529d27a0183e2b23e6000e0381e0aa94791f643259deaa49d142fe94e0c00dd869dec00,
0xd47341e607dedee06a10e6380e0782e0ea92811e47d91643259de80aa927451886a9aca779900388,
0xaa377264791cf5d100627f497de7517adeadef790009421a3d25c8bde040de77a8c43d446c5b9436,
0x71dee0f464c6a86000791cdfde6c006f6c008b9a00064dedee0a9be08b2eb00940db75e6400e6711,
0xe0400e0381e0aa9aa400644dfa037900286de42d72840e6836ccb9bc449421ae68f7050c42a25c5c,
0x1839b75a3cd209722f7898c569697d5fb81e02a964590c9e82aa9ab67d8261daca76860011c62e83,
0x8c43da40002608825a3ca18003a349a1898220968f0e8002860e83fd49caaa22f4482c0b49421864,
0x158667ac408a751aa2fe814861b85c98f6a1f01d6f6ce095eb0035d8f086c46a8ddc400e8626ba90,
0x4b69ca2cc2e08000942b70a0c5fa87e02a94811e9e2ab28ca4455284b69ca2cc2e08008bc64181ae,
0xf511b16e719036816e5102a82506ee0b6d74e2a14e294ce5a5fa87e02a94811e9e2ab28ca445528,
0xe0780aa59164327a0aaa6ad9f609876b29dd4800e0b34c44362508622f78102e5de83d8c782001eb,
0xab1143ee77ad8b66c2b57ac008bdebdb37a7ac000e83fd4aa88bc942188b19060de263158669697e,
0x33c407ac3d446c51937b7b9ea18b77c648b81c1a7fc7ce0e5346c53c9680a06c049d9c6459a29f23,
0xaa51ea02812c1ae000220c5bea4000e679ac6836e6dee0029025f52e08991e473e6c360b3516f5ca,
0xa432e250868f49722daee69ee0d83db99c70a8e8001ae8c43d44757dd76d0db510a9bd81ccf5fa87,
0x6b86c1af4a6b800e6836e6f32c145f6b800cc2c11404cb1010558e826c9c44349a19eb0b5ca1003a,
0x17dca8bdc80974906dce78348d480078dcc1834877f490006c185db7b80012450735eb0002d72840,
0x72acfcb04025c5fc67181a0657b6cf001ebd482d7283aa41aecb8866b800af8220c6906f6bb0e83f,
0xdd85273460cb6631f35707ae6b602a6b800b39be0ab5700010058177203d0fe906ff2eaf82e25086,
0x984828f497db07cc032db6025b3c00b3deb6b83e0ec398be90cbabe250860b63d729dc25c8b1037b,
0x9c370dc774dcecf002cf0d82c7981adb47a24497826cf00300d776ccb6630787cb3b6d0039bcc85f,
0xcc85f986291f065b63000af75000861d6469607cdb400190608b06cb3c861d6469607cd75fc1c209,
0xb56cf00099208949937a0006c1af4add400b3f2f73497db7767742cccb751aecf0037614b760039b,
0x375ccb7a17ee68a41c195d9731e6dd82bb636bcbf6e1801d7636b00040b3dbedd77ab9ae107b6c,
0x4767ce7400e02a948191aaf275d39c0026490c7ce6400cbe3db84602181c8b1d8cb9cc07452dbb82,
0xaaf27a09284c9ab60987a7b9f0006579b33996fe44b9de02a9e712051546aae7b4c8f7c879e0011c,
0xc9cc54c99f59fa1c8eac45554a46ad2856da63a200120e2b1f457a100112e07a000380aa52064590,
0x56aa33d400a49695b689c753b56a769d800c9e8559d3ba27a40018a62e80e8c00e7f884758be2721,
0xe7a29c245fbfaf25f57ee8af78402b076ce5f3a3e02a9482ab4cb213d4eae91529d89cc6e7359569,
0xb3dca0b39bdacf51b0618b0f50037ae089781470e648622cf5833355f465cce65e839f3d400071d9,
0x291159d693551522e969ac6cf00276c85609d8003116ea5cc400327a017556f219d80044c3e0e62f,
0xc9680a05285b552456949cc9cb3c005f3a3e02a9482ab4a12d31276348dac728d3a906a2ea62ba7b,
0xb3e2f44687e02a94811eaae80a05284b552455179ce9c290c2a2f6b002cfb3911a1f80aa52047aab,
0xcb3053f79be0800101caaa02c250868f497de06c1ae29cd6fe779cebc81c1457d5fa2c7601d6f42b,
0x9deb62d9b0ad4b60039bccb1117c86c179900380aa51e47f25a027749cb0452aba04a49fa9354996,
0x38846f98e27259faee49ce5a04cde2b2333c00e091bc968049ca72ad9a9cccf9e0b0c8eac450fb,
0xb0ac06f734728791cee8dd9da180628bf77444b626ccfe02a94791fc967e9dd2739514aae933f4f5,
0x22f788146c1ac611c2ffcc9debcafe0717d5f9d8075bdcb02b176cfc18f5000f5daf75e64360b351,
0xad5ee074256f76b0001c0ade36f41dad4000ec398b1b0000f50e83b0fdcaaa22f0b09421b9b8f097,
0x4b152455179ce9c290c2a2ecf000616c36b7203f8a62cb181c78c1d6f428bc8751e97ebfacfb3c00,
0x4072acf8bc3e4443f8a6c6071cc1462cad5e3075bd0a2f2be97ee8f80aa51e48325a0281aad27,
0xb0ab5001bf8301fdac001b06bdaf75b1840b3dca5f41c97eee20acf0003a0ec3f72a2f72061daf6b,
0xdb83d97c9719733dac0072a32ddc1cad5cc723480fe5f8a45fde000832f306c5273377002b50ac60,
0x39eccc5f19227e900024497827a20025f9746521b338f497e7800dc371dac1fdceb5aef747205f,
0xa065be060735ddddb76003781003ae676be8ba40f5c8e960b6ff6c07607dac000ac1ab09e6193a5,
0xad425de03a8cb491741bbfab50003d44687ccf8217632e6400b19bf1941fbfb78001ca1003ae674a,
0xe6ef2c445f21b05dac001d4795f47a5fb05e67490036b1d4795f47a5fa3ccd311c148b17f76e65c8,
0x60f98e02a9e0d1e640a0c96aa49daa6b29ddd800e091be6325a009c4ed274b0a76468cab169dd800,
0x9f927552adde0005a579a29790001f06dbdaedccbb82817dc17625d97c8614a3d8c897ccf7626d88,
0x5a567a6b820011fe2a77453990009b51979de11e47f259fa7749d5255114ac69359f78002a946f25,
0x26ccfe02a94791fc967e9dd2739514aae933f4b60005f97f78e0b8846f89c968049ca79cc9ce66ac,
0x5699f59d82a0e93270cf002b58bc3d4443fd276bdd9cae8840ccf7b77782aec1d7686297486c14b6,
0x9f3272a19f59eac2a00033ea94758bc8680c9cc5568e73b967a92832f09ca56b50019164280c9e82,
0x685f7985d1976e97c751e57d83ab5274a864590c9e83a099f59d5456982aba945b4a8002a94758b,
0x97d7dad6ae002127fc733d4008b630100b6001eb3d6beb3f7a2d9130f83b0e62f721c1074256fabb,
0x141d0b0c1ad2400de9e606ae16fc9707afeb3c009d96e5d6979d800174b619464cbec325c1a3d482,
0x72230060406f5ca07f6e0025d97c94dac0044c3e0ec39721c1060c8abacf1b3498be2c1874900049,
0xb3c9722c60be2cf0003d0ff331ea5de7894dec00db87a25e5dcbc94218508f62f0ff7600333bf83d,
0x720186f6cf0e9ca07dd7bfb481eb6bb3c00b3c791eb34bfb7507c4072acf0025ddac942186c8f6c2,
0xb9cf544b8133ea933c000e83f729c8060c86f6e707d12e0605aa47033e488489406affdd800ddb7b,
0xc85752f8c6a7cbe000651936bcbc795f47addb4ab0c4072a32070cf7203d446e79d8cadd800060c8,
0x47e809dd522c273a04a4dec001e57d1e97ea1ee7e02a93291ea01522c273aae8128ca49dd1f8c960,
0x9fb760005fd26cf177762d83d444bedac6c8cb78deea946e80c955249eac9cd6959c9ca6b490011e,
0x9776b250861b0698f72cc163225cc71ce05ddb80aa51e47f259fa7749ce5452aba4cfde080046cdb,
0x8a6bb0746931de38cb7610380aa51e47f259dd27452933f6e52449796e3d21b82000e13f6ab3f400,
0x56b810003fe08751e7051b2298a050e08008bc501a2272d86be78000f5110ff821af7a89c5018abe,
0x7239e060c8194646f72f89e2825c6b0eb6b728795f41fb9e0544b811c2a992094bfc1a84991a0e80,
0x721c1063a48bc508a06cdeb82e0400194648a3a40022f124501a1d28b41e07440796e606b8200382,
0x2beaba057451544a6544000db3727336c0012450cbc97bb473c006c1ae28b3c3be9800e043e0ec39,
0x4b197c8a78301762ceb72a00072018323a6afa2faec1d31dc10e6cf1ae27798dbe02a937f255b2aa,
0x4443fccecf1e8971af2fde85018ae18f6beaee292181d31f76961c1792a9644e247a80c967e51945,
0x790008a628141ae0003e0fd441b2298a05051000dea278f85021b0f510006b8a804349e05440f43e,
0xcb23bc10507af2f0588dadc3a0edca89c1f1aefeadc006ba3e1b37aadc0021875c3e45960501f32f,
0x42c272018db8001e4778f2651f3490006cdac791de3c1f08998c618bdeb041c8db817b3c00511e4,
0x12450a4040b0dd07281cadc0021875977490003a0ec3f729e48eecfd276ecc4100b2f2b3c00141eb,
0xa0152e0400dd5ae8f84017482251cac370f1c449ba6ec06ecf002b717ecfd263e2537ac3f2ec406c,
0xe782007deb04276814ca7221206aff25071922cf0005d2da76186627ac1032ad07202031e1237e7e,
0x2a000511e48fb040ef6e510001b06bdaf491e57db3c3a0ec3f72a3c8ec775f3a32247caa781cb304,
0xda54425a868f43b510008f83a0ec3f8f2328ec8d17665510002a2b7b3f7a5105f177498f83a0ee32,
0x417dcbec3b408c074c783c1a071c872911ddb7baa6cf00096a1b2f0f83b0e4508be2c186b70037a,
0x98861e9800125eb042d0720c70801f321d736c5daa4b6e04615f657e04006ba3e2530fcba58141eb,
0x2308de98497af810432c720c70801f060c875e12b9cdbe7912aa4df383259dcf85b4cca50a80022f,
0xe04009826920acf000981e76badc0024c8d91544000a826081221441b06badecf0e83b0fdca8f23b,
0x5f41adae122079e002cf124507ac10cbdd2721440581832333b9c6844c3b2da76b0d7d06b6b84881,
0xd434fe7a2fc3c612526c22c6e8074cd3781000507ac10cbdc851017060c8ccee71a1130ecb69dac3,
0x72bf83c1dea000d4152d3e80d357ddac812208c9620d2501c909cad7fa70030fc5c94e780079381,
0x141ebce810cbec3e9dd2ea375482aba052b45693dd4002048cea1c19081d2532eea000d7c427281f,
0xd9cee9c00b1abe7042b075e7e9c00482aba052b45693e0400e05110ff54e02a947b259f927e7849,
0xea0000f9110ff54e02a947b259f927e074a24096cbe4ab805047f4b8b27714461452934ab63e9c10,
0xeac000602b095dbea8002409692ba90022c10b4a25b2fb8064ea2c67202bea00004036779e0b1c31,
0xeaae0b9c310881777de07a46406f1883bab62d1ac9f1b59fac00380aa52064191aae824a12b60a93,
0x1b9d8cbf060745dbd3abe218b4698ce2727c6d9f5d52be872345915a12913c0f741aa652000af9c8,
0x44cb69d9480022f185b0ea03a72ba9daf495f47a5fbac041480b02d779e0ccafeb9e050704219070,
0xe733cd5c106aae795cf076ae0006c1aeb7dd7a7520507ac10cbdc825897060173236bccee75f468,
0xafaf444c3bd2b350c41a0acf5ead1a47674ab800c6b34190180addfbd000125ebdb81805cc844c3b,
0xa1555348003a8aaa167e4f7a7001130ef4ac1b80aa520aad2b4ca89dd4004691d9d306001c8aba2f,
0x17661eaf8862d1a63389c9f1b67dab4afa1c8d1534b0945a84a44f73c4c5ad8f1003a79d09e34a80,
0xea31a0e891928f10009625f6bd257d5faae041eb8bf75c471acd08b1903677f3277840108318c9c2,
0x455169d6913c0f743d06a98f00032f18864ea9c80402dd773392891a1000adcf1cbc508bc64181b0,
0x3c00004036aa02de6ee521b339846477cf0e02a9ead2060eab4a12ba4cf00038846b89c6d2be867d,
0x28400a02982a56d5aaa3a1000e02a9ead2060eab4a12ba4d0f0003a72a8425cf0722f40ac181e6f3,
0xc687a969fd1b8a1000971f31ab60428b10fe211ae271b4afa19f5834571f57d57a109e286749d4f7,
0x3c000dba2f286c2cd2c019079b243108af3041e9284003c3350adc804036e6f1121a612872f18864,
0x741e796e50704072957000310a82e059d9da9ca1011f71cfd386ab3e570a4f1e4515700050189b0,
0xda4a144c3b0e706cd780aa4f0cbc9755c2b720100db9ba110f1f2d8284009926121a84001e855dc2,
0x188f1765c707040728f000031ccdc21e891e881d7f01c73c5296e591b8f10010f1f2d83c0003c45f,
0xec39c1b80aa4f0b865b482ab4ad32a24f0002e6db028b565b0002b720100d9ebe6e2fa10653c32f,
0xabb5d82f1a1eab600097c68791cf9bba25bd236c102ae00010061c8aa0000d828722070625b00113,
0xc9d747c0003c36e8bc65aa2b60adc80db9bc6b111e897247a2dc1fdcbe4adc46e18b73967743c000,
0x7c0107202a069e67c000d7734a11130e7063c780aa5d96441a071ca7c21e100521c1c7ba0e15f6ab,
0xb8317732eb005222c3973708189f0001c80a81accde5788650762f7076e0e6b60032f140628bc65,
0xec39c1b6a1010f72a840b420e6de106fa10036cb9b08b5460079e8da8007c097ad8107ae2f19733,
0xcd2c0188791cf9b08ae878b481481b1003a76b6ddb36a98f62d847c469408027f32d909f76a00113,
0xd7417720f000097da810ccdc805f6a000651a62f8b4501003a7a1f1b981fdb4007ae2f19733e86c2,
0x8c879ddf6a0032fb84500e83b8bf48cd0981e473935f00005fda4f07c36ddaae10e83b72b34b242d,
0xda8007c09625f6a7c000194692db6d00333c60407282d72017da913c190f99479e6eee06f6a00334,
0x3c4000a81a79ba10035dcd214d3039d374fd40f17781f72a1e10091c60f10009625f18ccc400b9ca,
0x70425ab80082f5db847ac683b7c0007c36acbc508bc60e85c80435d3c481242f78781c3c400d24f1,
0xda82bcbdc818036779ce0c452ccec71e891101fcc36591b8a1001f025897abb33c6039101ca0b5c8,
0xc6b111e891e89fcdc24adc42e0706ed2f73bb9c2dd0810a259cc8623c000284f0db4f1aa1eb8beae,
0x47dc29dc280751480e01a4da765d9668eb1ab80092a84d2d9170a800754579e815b15daa8f10035d,
0xd2ec7708283c0003c74acc8287075f72a3207052740f10005f188f11ceae7281c785e3074f10034b,
0xcbb4b22f08188f17adfdaf8363c00004016af9d2124f10032f140f0042be0c733244f126369ea45f,
0x7291f9deae040f1af8503c4007addcaf9430db83e6e84ab8003c09625f6accf1a17c2e0c4791cdca,
0x4ab63ab800258973c45f17552d2a32a03783c4003c6e50d8287075f72a320701f1a1e13c4000b831,
0x1ba59ea000af9e77041de9c000d828707080005fdef4ade2ee00098da7a9d2d1fdee77de1148b293,
0x1a45dd2862d5abe79de3074f000010d5b560034bbbb08cc8628b069e9c10d7711a1191a017d7f070,
0xd2eeee9dc20681d784f1001ca8c81c1a45d7874a0746278cf10002b3c0f1cbc50192aeea1ca8c81c,
0xcd2c2b009814031b24643c410e6c2c72b4b47eee70a7707514788e1aae784010b298d1a70f0000f1,
0xac4a6000100b0f1c408bb541d788e1aae784010b298d1a70f1000627681d78b6f9625722cf1000f0,
0xbbb089df34b0ac045079142934a8f1e9dc13feb22c8e9ad2ab9e0b82e4a63469c318c3a9aaa6715e,
0xc631a17c792cb080db5f72a3206c1f19de128400b0ac01882278b6f9625722cb2000651a632d2d1f,
0xccdd0b90930732e7281dd2dc1298002843e4443fd5380aa51e9cf2549f813c335b849625ee629b33,
0x31800298100d9ebc3c8b24f330b5ca1003ab9a420c42ad7dc729800cc449141eb74aa8059110ff54,
0x7f4d1000a631849141eb1a01074aa80f9110ff548cb4b706420748bcb8a60030f21a609a47c19666,
0x2bcf000111d534baa642479911ba807f57d3a400190698bc3e4443fd5232aa74b4799190a801b97d,
0x3c400e02a947d91638f0279413c722a28f74a9299d2b2488f0001765beaf3c400a03255156ca06aa,
0xace971e2fb6031ccc777f46e908f0e211ae271b4a8f145180c7a73a391f2a59d69ead3a400e2a7d,
0xd50da000da9f89d27941c1a749d6322acf7a0f77634da0015c2aa759d11636ae1368001003accae1,
0xde4a6001cc761d9d201d0ec39806421b9160003e0fe32b8452071cc3c000e211ae24f160cda8bd11,
0x40860da609a4d13a5ca0b73336aa9644f08bc604581cb860c0ed215f477d232773976e7322b6141,
0x30fcc4c624c2dcccda0032f1430fcc4102182d0b2609a4d1b25e60ec1cb84d1000a6cbc50c3f31,
0xb903e512b63a400c5f4a140677c4da000d1368507ac10b09130f83b0e706512e4e02a9adb7555cd1,
0xb0ac0180790c422bbe0c78b61d889e5038846a7fe24f19d15d60ccd2af28c9d743a400141eb042c2,
0x708f600334b00790c5fcb246e196428bf5f3c0003a70fcc4c60408622c93c626090b331f03999b34,
0xaa4651806e647a1805fc5f7275d8f6a015963aaa80d6c07a95760fd29800275415f283c8a033d81e,
0x9083936800d334d34400da4a6345ca1003a368e9cbee11430fcc41021a603c1130f839c1a2f90b80,
0x8bcda000da0d9de73831148e99083a0ee32368000e4428cac7d7f6d3a400850981e6f20b1ca0e8f0,
0xc6b54d2c5d8c8f00003a0ec3f72a325102e177333a400cbc50c3f3104086856011b8dac5e6c0fc60,
0x5136d8582dccce9002b73d83a0ec3f8c9441771a3d800e78f00e7759088c3d800c476e22c9344642,
0x50db8f0b0b5f26308cc8f0001ca8c85d14916b902e071d0458000402c739160003a0fce9729e4,
0xde8a129b5017f4f344da3d8e93c03e0e64222c89914a100116100f0c3c8b24e42d7f6dc6b18260f0,
0x49e77c8d143a400e02a947990c96aa5b0da002478bc7c1946098ca8001cd77452298002a03c44148,
0x3a780aa7833691f47990388d9746779fb25aab22508e62fd76a06b157cda0038846f899fb25e6595,
0xc96806179949d2c29d5fab278688a3a2ca30035f8fa90e69d977036149de17c62988801f2e60aa1b,
0x1f065d726328c000b5ca100a62a1113689b271108fa90e697b0d9de18a62bbc7ce0c25e211b86f89,
0xc6a4f23c7f80a17094a800110a439a77036149deba05f5ef0436800c5ca3b8e18d603dd66478bf5b,
0x91e2f1f08fbd262cd0600d9df71c3128c00a439a8a43617dde36800298a80f4dad7e90e69dc1a452,
0x7af0f22c939003928c3a0fdcadc2470b47c86262d675cd6ca3000a31ca040b5ca100a83683c4435f,
0x45800042a87233405c73810f6000a838a040b7523c0001cc70996441f0e200064176272a000b8810,
0xfdca8cb6e8bcf63c03cb8c2d0802e721161486538b1aba07b3c0007a6f417c5d1ef189744222e41,
0xf110b8f1a088731eee87f7481036cc624117de106ca618257bbf6fd8788468cbe24f1458000e83b,
0x85c7f520001cce2cd311994400d8721f2e6b602b51400af9c845b52813a51cdbfc441d22e1845800,
0x1836c98c7c8082a52334b039a1ec220f1107f6efc6241d845f2c9e2e211a32f893c51600036096e6,
0xc607b17dfd0dac0b08b20c4221838846b3578a63e24f123f60808cb32c0019516516040b5ca29840,
0x8a60417c73517342a0368cb32100a80003c442e30b5ca1036c32c6477ec20c42a0d9c732c005171a,
0x5b69452000378dd9f0dd00110d7d16002beb183132c00db8f68bd162a2be722c60c7a52a00032cda,
0x72b78ded57000cb124507aec2b0cc905c163282e0c5d27285f103181a1ed376a947d1e9df2545127,
0x80a4f1f15900049141d2b085f328dde02a947b2549d576f9109fb8154b18a0069de23255c000bb6a,
0x17c731ee027f4252c959000c905c1655ebea4110d51598c916e0e4122e589907b55c0014869c6873,
0x521577af5244354e02a947b2549f815651672a32148697331a06c731edfd52000905c122c89c4311,
0x44116d524122c89c431117c621cc7b76a027f4252c8b20031ac60731ec5f7f436e68b24435455c00,
0x9948f2c8002a03d446e3520100b5eb7284055cb2369169062c22f2ec403118ac32a0002986977290,
0x6f8dfaa81e5b2e6c76a564d415cb223680032db00b460729df774400ab6cb5e411f03c8a45f17719,
0xc1b6ce02a9482ab4ad32a2541001ca298401836c98e41b4c7c4483ce76d7a4380aa42a765dc47d90,
0x520006b85f1767022c728ff19100da002902c81005dc82c8007ae2f2cabe194da0b4b20003c44241,
0x7ae2f55cda194a30030038a65c20401f2d8db025b4d5700010aa1c172300368651a76d9c05f1cb82,
0x7201a1cc708487c91040c43191c8b20022f6c0612a00028c97258f02a1130f839504b2810731c148,
0x7c7c1ca12bfc1a3c00036840912481f07284b35068f000310c6472368000eca8141eb042c3aa2e2,
0x4a12d520ac56aaa9e9ac45517a712d003259e16d4569452000042a8b89c86f4731c0f00e9ca91248,
0x227a6520001c2441f08998e188fe571917c5f9df072120a3324b58a47325c816d47000e02a9482ab,
0x4af81a20ec39d02a8cf0002e3811120f0b23c1eb8bc6152073470400e8da2c8007291c4700091c7c,
0x34000c6e7f68598c711c000f0e211ae24f1c6e734552b684ec39e98a8d023c000e02a9482ab4a100,
0x9d29b2a8ab40aaf0a000e02a94818faad284152bc7a93604f0000f0500d04711a49194e02abc7100,
0x7b9dfd49c87a42806c640f110c60429048b2265d9107b3420e3c38846b60e24f1c6c9d2791559d2b,
0xaa8bd6a9a6a56a04a987a8a7f488aa00325a06775b4cd50e942ac004698a9ccaa001ca0b8200b5e0,
0xd45dc85c5d1fe630a0000f110c606477ddd0a831b5dd91f2575f97c2ab80aa4e147eab3e50b2acac,
0x7acab000b22a9eb0a1480a00004017720aa001eb8bca8184281003adb310cca2cc64cb0b4aa6ba90,
0x1242e1f0caba5ed37780aa4e147aabc950d5b6922ac00765dc06cab000ab25c960a028002e252010,
0x9725b10ccb183688b2ae41458bd0002e0b6c3b18502c8006ba90174ab040c905c16af9bf809bd,
0x25c93b8810c3deb0a0002c9ca100bdb88107af0fc5c8b24c7290516a41ded44ab85c7f93e62144ab,
0x892e2041eb28c000e1b30a0280004e13c48754a1000e81284d286df28c6c1ac280f43e4443f2aee3,
0xd257f5f7689db6732b656ee13074c77077610aa98f9910ea80a0dca5681b75cab00330b8c4a13497,
0x97f4984d7d31e76dda6fe02a964191aaa82c9d9e6a98261d75a78ab000932372e8e0822025fc426f,
0x8eae7dac7c3297d5fa879db80aa66f64191aaa82679aa6b18261e9d2f4002ae3ab9c822007c060ca,
0x111c132c932372e8e01d203499be13da365d9cab0023ab9c822001832b0897dd45f67632c0025c96,
0xa00cd0039ec3c3a250868ca69174cb0009724f0f2f400896241b44912c507af3a041d51b2b72f4ab
]

private def ch_1_1 : List Nat := [
0x16cd0001df32c963345b162327743a0b229b944333400adf6bcd23a5f57ea1c360ac7caa6fa6454c,
0x2f4cde4b9328c00334651a4a68c82c0e8d0c3c8b252423340025ae5e6c43cd3118e8252187cc16fa,
0x89055e51d6e4f8de3b92e40ab0003d0f9116d0a32ac4c13794b05d5b14441278e70a2ab1010e4051,
0x2248bf31c3c4c1345722c94219d5c5e699b38d16c3badccbcd2c50d83cbfa35204cd0004a12e31,
0x144539b11c000cd894491404d754cd0003b0e64242c008e2451f100002358ec7c3e400204888d4e8,
0x4008b250863e43c6d10b3351c4a06c199d58bc5033400491eb1b6a8adee74a0008be6c1852400049,
0xe8236b4780aa47c64191de4c7aaa82c9e80a0dd06798256a93c09674ac001b06614dd58bc504a000,
0x10d4006b356fc940772e4ac000f3a0e02a9500dfa01602c321aad32520006d5b907540002e74483c,
0xb9dddadc5852000124507ac6d041d5aa2b7d276b7204d5f4c84ad139da30119c1521b4ccc3b1a22d,
0x162b7d276b8d97de82a953191a0157001dd0b205e6c70964755f7a08daa96454ca0157002e50d82c,
0xb2051c2591d57de8236e02a9642aa67931a515c00349dae365f7a0e02a9642aa67931a515900157,
0x55c004a12b8922f1304d185d5b06c40422ae34450e76c521120f1574dd5c2647b9692b00159161dd,
0x55d570039badc360b0587c55900311cd0860d82b8db051f2d81162a16f6b5657de8137aa54c64680,
0x6455daaa824dd9e6b1aa61e9d348006311a62cd23480053191a015d00305b385b075de570004483c,
0xb04498bec40405777d59c4734218360ad57b963a1147c8a9c25711010e321636b5f57e34b80aa590,
0x7151900190646aaa099e6b13046694a4f1f5b4b92b6a5a757161dddc342c1c2052b4008944c135d5,
0x414c77cad1614e776ab0702cb36e564130aa8ad0036bd297d5f843466cd5749d4dcad2b4000681c,
0x124507ac6804335756a87c5c8070c8b36ba075e817f6bd297dad4438b4ad0004c135d5b04498bec4,
0x6d333c18390ef80aa5c22b4651a62f8b449141eb10dd5aa230b944d7c45f06c1f73cad000ad8937a,
0xccc390edc25001a6fc1d31f2e36c8b21b80aa63737c7c643259fb02aa8ff2fd5438ea355c000f110,
0x92e571cf00a117955150a8d460007c6430aaa88667b0217e30119c1500dfde72560cbfa515c001b4,
0x1a0b100284938733fc00119c13fd46a00b02c6ab4ca92c84c067300a116954aa12c40026d7d51a7e,
0x124507ac10756a87204d3237a55d12e7780aa55ccaf01068df22c86c94ff17e302c735adc47c022d,
0x5186555e1fae05f068ff3fc000e43b707355001a55c00bb7001cd46002ffadc1bc01f11a0ff0022f,
0xa54bc0015de293757000e02a964191576aaa0937679ac6a987a755700224de849141eb041d5aa1c8,
0x1dd0b205778709c157e23a06318b4778970b27c841d67cc5b395cc8d37a00e73ba85a913b2f165,
0x565df8a45bd276b5f57e39c5d7742c07205778709c08b2f210b281d2b4001f0bc2f000c02fe0d8e7,
0x8b6aa11cafb9a81460bc00097510b1000cd2592b349132b4b13fc4c1345775449e36c46c0100e43b,
0x8b1ca3fcd447330003d94644f9d1a380aa5f19c08b1ca185001a06ce037f259dcf8332945b4bf,
0x37c00cd5bfb0c721172e7041d348008c0cd22c7286140068cccd6ff1144706dca33000c066f1f0cd,
0x501b5704c71162837c9f383255b56ea48d20015b56a7c3800037d5aa0f2054969c6cdf0027ea0152,
0x124507ac10aa1c8b88c8258731c0bc4a06d330d211e44b6c7ccaf010681b1caff28c00368d2069d0,
0x27cca37ed15ecbc000e0c956d5ba922b400c063a22c7b95cab000a32acb12b730b8e04135120f224,
0x1f2021cc7086c2e2f1103331810c429224122cab000ad37c9f330006d5bf06eff1ca5d9203a880ad,
0xa09106796760a932f000cc04a13624124507ac102a8c905c16b883d0f9117489725a2517c6c184ab,
0x754aa05c16adc3d0f911748bcc063a24cbc000801f349dae135f97da1e76e02a932990646d1aab27,
0x198612f04c135d5b0449e36c48a8100b444115df7742a161c50eb9ed28962f00089049141eb1b410,
0xe8d8c62d1d8decec9e80c859f554a9316ada167c3f93b3668a2a4005314da02772c118a04f600056,
0xe48c5001df776b70a831cb9de22c9421836cd1130f8390edb042dc525b6bd297e5f4438a4f6aa7a0,
0x10ece8a41e36637b2fa0e02a93f54d386ab4c92ea271e4f0a900157e218be27275719fc8cd900393,
0xe378e2f790315df7742a0c458cb9deadca922c9421836279114df34714390ed0b25b6bd297e5f57c,
0x2f0a93644c135d5b10492a4008922512c3e7acaa364000402d2a62412deb2a4001304de505775449,
0x1304de5330756c11278de3a2fb1010e403e1102d3162a774a61445877eb70a831cd1ef0d8ab000ab,
0x2f000d24cd84c931f23a3840025c968eb6b3357e5f687e02a964191aaa82679ac6a98261e9d2f000,
0xaa99e3d969ca694551829fcf600288c90bf2ed5448aa33d800a5e9a2fce1002b72f0e1207018e893,
0xf43e445d4748bcb8897258cd22e413da3a1cc7b934a30007c94c7086c1b6d510d5042e02a9c6190,
0x500c800301cac72072fd2f000444c8720a9000a32a4ab890d91244b1406d755eb0406c2a8c905c16,
0x971d71a0c8000aa72230aa045704c8cbb0a0747d852fd9787606ae36d43c1d8001b8728fefd10c1a,
0xaa0760006d1b0bc1d83d0f844704c87501bc21bb0bafd1c87d9226ddcf741d80005c25b8dbb1e81b,
0x7046d1b2b77501ec22142234932000cc2df1284d89049141ebce810baee21cc70877711da25bf03e,
0x11e158b41e1a5d73d800adefd9781a1d6ba8501d3e000110458c0f60009420b01334007203e11225,
0x5c18334f61ac5f896fc1cc6f42db487c3c320003d9c13e06c896fc0f8731bc989090bd26b86d01a,
0xea011b870908760004b7acfd000f6890c812cc80004c135d5b10493d80089049141eb7572fbacc8,
0x8bc4c137942ac3d0fb2f755b4b1444e39c28ab90144c5bc4791d6fc99f110d85b1749477a329c81d,
0x174819ca051c0c80003d0f8448a851bf2670d9de0c6c5708cb1741d9ca011c0ab00076320103f624,
0x4f2949fa934bf63460003fccbb143c3a23b39c773fc001e8c80f236204e78145d1c2723fc00b163a,
0x4dd3d3ed1d4bd63a51280031ea953c58a93474003ed6559a8cad13166aaaa0d253ec00c967758938,
0xa4e7e3eb633e8005f1374f6434aea55896aa529c4c5afaaaab2bd2e0012f58e944ac001ba1046518,
0x4dd3d4b92b3ed1d3e8001c2721754dbf8813eaceb297c465183e800075284bb259dd18589384f1c5,
0x6c03b0e79e1e97e3eac57085d07672804700c4004483ce8380aa54c3ea0181481241ff9c91953518,
0xd28360b03a851c9464226ec220023a8da391e895492691bb50804d1d3cfa002fc99c360adde0c4ff,
0x4c6aa0c4002ac312a0518a845089120f3a08db80aa55d64537c9e8367d25a52aa4c422000fa20732,
0x4483c0f7a0e02a953aab0c6fc99c2b16db08aa3611481576d85f031000a85e2365759127a83a4925,
0x5f422161dd0b42c07031b1436145b08a9bb110450acfa206d8520770700099c5b6c0cb1e8c80d800,
0x720aaaa1b4bf06d1b0f8bf5c1068396ec220004c137943d8570432f754fde378ee40c5bc5df1e475,
0x1e65e1946c8822542c22000220f844895c11b46c978755f6689d8ca8501e31c1675cdfb9d7f08800,
0x68755f5d06d66837cc7070001cc6f26079978651b3a18961942e1f17f4975ed00781e000221cc6f,
0x294a4d6d2ea9707800072243344912c503f410756ebcbca9089120f03d720aaaa01ebf06cbf65e,
0x31c1f36dd7e02a92b4cc27e6887c7264f2e9201d0e9c13484564ac8aada007984c8904a56972e81e,
0x2140781f44dd72b41d0017b089400681bbf5d71c8cccb9d20741a001c1860451b884c402200214,
0x8501e0001bb8c681ea5c074004483c0f5c82aaa8bf06d1b0bc0741b1a25c1e81a06800741d706c1b,
0x2a8c90582e1b03e111d2bf47292373dd25c1ea4107a200e9bf10ec8c630821214074002b4cc3297b,
0xa10a0a31d81ccc2df1284d89049140fdce810baca9b88731c21ddc41a0746d19e7206800074d9,
0xa000d9366088007236404c11765e5aa01e00224894490f81c7236404c11ae81d00010057417301c,
0xd7338d6f3970ad3812020f077cb1fd21031002e20783e0a2be04f41d31e10c40012450c4c731ee4c,
0x7020480840dcc77ccb74bc1fb1f8360005f1ac1d0e031040320cc1507341d3358d9336e35d8d6b37,
0xa2be04c26ceb41d69c17635bd701d000100c8330541cd0758d9370cdb72e35d8d6b37d7338d6f39,
0xf46e72218090a30024c9707028400ceb417309f00049146be04c26d05e31d800074380dae20783e,
0x1262407400b887627c130472eafaba764500e0a32a8170ff141ca02ba47d28c00740682847ab8e04,
0x12049e375c1477a89337d6c38ce1c2703390f0418f475221fd0c400cc04a1344f0c41d1b0a307036,
0x28c0012049af8360001309b3ad075a705d8d6f5c09800040320cc15d0758dc336cef5acf33d071d8,
0xf43e0fc1832828c4e3dc50981e510d524caa46e47a42c951610a321a467743183241684da869e92,
0xf110b9ccc5fca30003f8f714443541b0668cdd3d2c24704ab000aa05c3fc506c199d32a000079e5,
0x2c289aad2a2deb22ac00cbabe25086140a31b4a8740682aea82db6dade5ec52685f4418ce7644e3c,
0x1a05e8cdcf104c7c51ae26482252dc844a15faa8060ca5f687d2dd3e02a97051e47f259fa805b8e3,
0x6d2add02a817058a80f43e0fdd32648225061ba6dc8ac7192840459bfa182ec621a238a80006a,
0x21b148f6e49306a443541bdd0e02a9908170582e4791674e13727259f96f6a0ca4b122c86b33dc17,
0x730382a4a31384f886c42a017720aa091d07046a1a0398cf1310499c50170003e0fc28c4edc26479,
0xc4c41267142a0000f83fc4f14264a3000571a9d3758290c4000c4171284bb1017000260d89f045b9,
0x251c10e428b02e40ac2800364089c874f67da02200013045b92ac000e0a372029091d6704680e633,
0x250862a1c874c3f19b142a0000a424759c11a233107148f76d458a8000a815c590c5d38cf2e09041,
0x6817a33285ae5f51045b5470708e02a97391e47ccac96805b8b0c8689aacea4a8b7a88ad0032e,
0xfc61c509920894b72112b62b2f248ea4921c6562b400101168f2861d7182849223b7486b73dc4bc,
0x295a5e982e8c7000bca571d4a9293b6b29d1222f00040da4c86895612aa88bc001c874c3d0f911,
0x62e85c9d996b72832000e02a9aa8ac2be782b000e8f80aa51f2f0d84fcc7405a4aab1c2b1229f8bc,
0x918c8a571d31d293b4d861a74c71222f0004050332321a24ed5612a4a67ea8923320003613f2b18c,
0x3acb5c7eb061901c72964a428001ad41e992d400a0a7fc98a72d507e02ab29c00489589d0c7000bc,
0x759c11a05e8cc40107146b8992089444116b7211aa0a1ea9ce5f47a5fa102f09e5f0d3918c729cf2,
0xce3372a0000c6057f6031dc3100081221fe0c400b104912eb908813044ab0e0281b4a80c4ad0a424,
0xdc336cef5ad0b3cd0f3d0c7392a1ce759d3160657ab5c16f5b7083ccb07521a5e28638208170038d,
0x75c12af58074000c833057587083d2c5f47e48c07400074171304dd1028040320cc15d074cd6364,
0xd101c04000074280403205758dc33bd6b3cd6f3dd701c739da1601d000abd04226e44a134260a000,
0x17c96afeec100738cb1a1a0220004245abf8c867088000884a1349f0700004015d073bd0b3cd0f3d,
0x2feaa641980a05a95e631d497b40280032edeb4924e3ec68730a00013f2eafb7a218931402289e3e,
0x250ad0023419c68740c9059bf0b9c9328dde02a947b254b02825888b4028002eccc920a0517c728c,
0x22c938fae5324b517ac0328ddaa51e47f259dd275b514a50280031a98c731f2032d40025888b723e,
0x2320f0a000089d3b10500a04245a3419c68cc9d0204962201683422002270a0402b732b745b25086,
0x8d31819cc8002c4af84f31c00140688d0bc00331b70502508624e3e109168d0671a3182d40020496,
0x5a29332c00ccf1a264791ce56ba05f19c5b059d38d1bf1002e7a82708add15c8b9682200042458bc,
0x49d61434c1c8ea7450ef9e4220005f16dd31965a5f57ea1f80aa51e47f25a027749cb045281aaca4,
0x73c163040032227088bc1a05e1032eb009422ccbccb19195d37b44dbbb78732a93291b37b25a0321,
0xb949422ccb89d10d5380aa51e47f259dd27452933044d539d3a06ab195472dd77c269c4f8b7001cc,
0xb70b52508b9082200097089c109cb7ccf1a1cf9b95a03058671f2347f84021add088002f040ccadd,
0x98260001d0e0107203d0f9110fc1c04c1131c4b1402226096230adb709424e42c69162f02200022,
0xfc6d2b6427384245816aff3313c688ccad00048124bd098320cc15d61f97d08c2dc0031ec41284d,
0xc310b19ae797c7932c000fe3e10916c66331b0c7000802588cb8adc83c882509309027835c80883d,
0x2188b24ccb706420903f720cb000cb0f43f31e3e1a042c60cb001c80a42483e191f02b8ec3c109b4,
0x4245b18c64681b233334007042409dc875332bb03e0fc66184401cc709209422f0933000b7094,
0xdac165f57eb468732b80aa6764792075280aad6043721348008cc4d13c6c732bddaf356b82e2f8be,
0x47920c9680a06ab49d2c6699145d1598e9c534c230eb4474b82e699a50d5325ce2e0001344f1b1cc,
0x94c73b9c2b061bf7701f2e0002f868cce56c60291cc709208622cd274c661865f6b97d5fa87e02a9,
0x458b800256c6070102482f8001786a6b8b9000cd2e040ccb18c64271a06c1986a74f2e0a48b8407c,
0xdb44de92b797dcc5f4cf30800db2102087cc670c198be0003d0f9110fcb826494cb84f2f8682e633,
0x5fa7644ccfb9dcf44ba007d2dcc8b6000be11840108c22e494cb8c2001d67404d30c001a0b98ce2d,
0x194c20004d13c1e2e0001b4cb25ccc2e1c80a42430c68308418cc4d13c6c730b6af6b7daca9aa17d,
0x7a9bf07ccb000c20f83f2f04045b322e6c00ac186fddc07cc2000b12e23310041db2102087cc670c,
0x53aaaaad07330002e627b005b0adeab99bf07c1f0003d0f83f2d4bc25c4045ae52e627b005f16c2b,
0x468dc9cc2b002c00782b0625b7717d333884698be271bc9cf14a8ba4e514ca31e3bc1e00380aa590,
0x46b89c6cf160d39608a73cb1f41cbaa641e000a90af80aa4cc641cfaa907406aba3ce53567f0ac00,
0xb8c1f000b608829090c370468308cb2c4b8ae6330e4401076c8408207c3c442e50785e0adcc33388,
0xfc1832ae390416324dd321bf0b822c6a561cc16000682f1ed10383196e9368220006b17cb83043d,
0x586c061c82a824860110003d0fee30a4181c07236b351002eb6c18002e98087c060002e1e50f43e,
0xdff87cfb3fd0345d1b47068172dc1d0401c0e02604c1112c502b41ecc2e21344f25dcccb8a922c1f,
0xc64160004a12c568c41300001008030100501807020090280b0300d03b7cdf784e1437e2f8cdfb86,
0x186338a86806000842411f039c2e47b9c611eeef05c00afb2e22e101f30b198619ac688ce6a1007f,
0x9583c06840db210be07c1870b058008cc596b85a9ac8b226dc90c70068002e43c05c89db30b10042,
0xee330606817631aec610f2bc05c42db016002560608b1bede06000842f81f061c2c180001606333,
0x8c418001ce73034132218cc3b1a334c547b1ce4d05c0004dce7303408c4c13621734100a42405841,
0x4dd2fa5017002331646817715aecf50f07c910701fe4dc647b10ae744d41068001041705c0012c55,
0xa42405c1a1036c8407cc2e4791865c64729347bcd1130e6d444b9de02a947d90532aa4059ec76a5,
0x8d460a42a6f81c001ce73034131cd04029093005186f83e471f01a00018739cc0d0231322173410,
0x10644c38e2224591323f88439cd2480d4341caff05c000733275c400a42ac38e21644cb0c1c00034,
0x27dcc03c1a0004a1349f7300f05c00d901403c1605c4a135cc0580005e56c583c0684bc54731c01c,
0x34415f43d0814718e70b5c410041db22936a6b1681d0001a13344d0f420500f719ce7343207000,
0xa401d0001605c1c12c1306231c5656c58730f01d740e210041db3329ac3408dcf6f05a041e5a401c,
0x7f47b9947c1fe4407800074350d019ccafecec4005036cb8330b48baf66b14860b0c19001e67942f,
0x410ece2d201ecf33d7643005021d9370781bc0d03272c1e00011ce80f03c00cec14794350d2ff,
0xd6370760600742f79af60d080bf819001df2981d00315c58960f01e074190d33cbfb3d766900bc19,
0xbc1f61e01e0007e215fe08800bc9f71dc1f002f67d2fe1f8849c9f67c88f078002c419129d90c014,
0x1c090246ff7f07f1ee65064007643005021d6364dc336760a818339cbc2f79834780520781f08a72,
0xc4a49138408901e000481278d8922f0e0190784acf712c573c55b3b05036794150d434afc4092748,
0x38aea2316a2a9ac45db02b0001fcc8347944ec4afc0e0152ac260001e0e045aea238a85a07c00,
0xc81023fa9509800529499cc6c00380aa59064eaa6785f61275c88e65bf20a54fe1ac00a52933f85f,
0x987c388470ac1c6e6ba88eb80542d169338aa6b0e46ecd21a0d5be1b380aa590aa99e17d829fce6,
0xa0e7a2889f000262c47a2449f0e1b90542de8826003120784ecc9e50d09f00316959120f0731c265,
0xb499328a94a7131618ac07c00613229ed6f618a2a569f2e8a20005f27f1b9f8fe3b32927c00390e6,
0xbae1e824350d07a5fb164483c07e2371c5a4ce2a9ac6c0e46e21380aa6486483aaaec8681a56bc9f,
0x5dd07304bcf631c573c4d33b05026268902581fc481e139e5afc34064000e1b9aeb2bae0150b44e,
0x996f71503576414085f207c001244b730260004a05dd91243005021d6370c3df57cc221c81f00019,
0x3692049816b2b8a838c4e210e4a200080230969881f13c5ac576907c0007cbdc3f15de886da498,
0x56fc0d4a61506906267bf43d110841ca3f907731eb71820a2001d00b6091eb160f03d88c19170a6,
0xcbabe0d415b8472256e99547d1565229c001384f121cccf73ccec1428b1595312268900e2726e774,
0x8758d93707cdf61b8847f9f21f4aa001d9afc5418a2a45b058a48414a6a2a4007333dcf33b051e5,
0x104a7e3556cd3110d4342a9d9afabfcf462cf33b056e1254a9c5a6b0f0848f01e000a9060a900014,
0x1e128177643005021d6364dc336dc8a8ce422924aa7cdf6dcc8add27007800c57122689007a49,
0xda48126088deb50bdc35089d9afb3d1533c9973b056e18560b3443f1e877d3e3b07800050217c822,
0x775fe3b44353d3ea9d428464683a00ec22800e35568f3480f34f7c350b3c1f0001f28a240e01e,
0x8a81f7402db69c4af4a222870ca9567c23c0f01f0008ac103c88b1a5588a003501734fafe3c118a2,
0x32a80e500953422b050e43bb548a0003c4435343f1ab983b22800cbee1854d10fc418c4184d060,
0x228702a71ac143c228000fa314d0a21043bb5a2244ba0aa591a0e803b0a9002e610046b5ad5094a2,
0x4cca9e818b52622c6b27c6c3b44c3ec18fcd5c8a00380aa59164327aaa826ad9f6b18261e9d2a400,
0x14840af48a0003c0f7a08eca95f8ad001d00b48a2ab1a0f03d8ec8a0003e42e3b8883c2a8005f88a,
0x219fa830151e57d07c9322c8a1501831a844457e2a68707c009947c22b8d2b71accd560ec2db0ee6,
0xb3f9b98734c147c0d510d5250cd60c1c03f5f57eae0a90ea48228008937a765e5cbabe0e04a0d434,
0xcae650d0b124add0fa48100b700054060551a9cf0f91108cb6b3c8ae6c829848a0007521a0a2d800,
0xf43e4443fc689325edd8f910d510f30400cae619945a24cb125e2ab743f10a3e2e0002649420a11,
0x62d4aa00c90031acd1120f035c160c4cc6c5f4adaa61c64683a00ec30c009163b22c3c2ab1a30800,
0x33400aa4a9645906268232c0082add5f4408ce431c2ec32780aa5914818fa02ab5556b5c2b232800,
0x17ca0280000e221306312c534308c344c390ee2a169cf080ca3342a832e65f4c9e7cc1001c771040,
0x308c344c398a85a73e2344306e02a964590aa99e6b0a08297dc9e823f182a4cc2000cb6a98860e9d,
0x30c000d02373c5a8a839b081509de330800ae2210e0c1000b81f0c1ae0c20f43e898b8002312c534,
0x6e9cf0e45a8a8aa000b62e079e6e0a8308b0d4aa6e8aa000c22d8b81e79b82a0ccc48b0d4152aac2,
0x328000e62a16a679479b2646f42cc30003408cc273c38169ba8a839308002287c740c30e0aa0d023,
0xcc4ca001b9cadba054820d72fbf60c1a8795f5d089a674483de805a8c6a98a93464445a028371cec,
0x7c4e13c487333dcf33b304c22d8ca228b7740aa2e2e9e6c6f982621681f000c332838cbf130579b,
0x70dbc0fc8a0003e0edbc6f8322280007c3005021d633bcf33d069d81237a089fad243416de207c00,
0x7333dcf33b051e5138c13088a00048e3624794380c014d6364cef4ed6b3cd3f3d7635cd6c8a6f432,
0x1a83fb0ec6040b70005a17a6b9571a1b8891c03db7644100b7000731edfd2a8000d02378b5022817,
0x1a911d5252b0f80aa4700e990922aa22d9e90442b945f60a7f39b202fcfea54b8000b789c3cc5818,
0x4483c0f46e0663138a1c4d06c0eb80aa5be642aa6789f17d5360a7f27c0073e270f110c581815535,
0x11252904701badd920430ac001685e8ab1a1103c0ac2b000b76e72b0547c2e05a1793374255c6a6b,
0xcd0350af12950381c1b99c8152985d1a623bf472b764810c2b0009727c38cac7c0ae230f31606055,
0xec188a9d0169cf0809f25e55c58e20f223334400aaddb98720ac00c4a540e0706e672054a627c00,
0x3e0601c742659ae551882d1f070388723043a2889f0004e13c48307157333dcf33b2a82b0f839,
0x27ca2060550fcb71cae6cd4401a63227c00ba6521f0b700227b0d10d78a6003169543d3894511ca2,
0x288001f19080eaa409035ce92a6ca5294007b6bd09440cc8629aaf51fcb8002e6cd44014a3228800,
0x298a21ca050b4b81a5ae44042d5332e02a91891ec96734b122c70a5bd42580da969aa42b0ae50a77,
0x8146b26ce142692c84bf3b71d0640028b169ac3c0f6310646016e270640015018155350f5110fe41,
0x9722c9fe341944c3e0e5560ee3106241506c36f934995121487ce7633e02a910190b9ad8aa872,
0x4b1228ca491fe6165677ac9425c171a6c6200231060601ac6b0007a2560c27c00c5a6b0f0838f06b,
0x4443fc5ae129c54155351ca050b4628f22920c522e05200110d5380aa51ec967349f81cc8628a916,
0xae247972eaf9d90e03512b3dc573c2ab3b05419c489f1483e55a310638dca8609ac6e064001ac3d,
0xd9370cdb3bd69fa7df3c23c7d23b3d995f9069d80bc482a35c07664ce75b191fe8bc830f64106400,
0x8c8700ea05b1833078000f4449063a8a88399c5d16e727787f0881e000260781f228190c01408758,
0x88002a870cd3119c8351c859162ff07c001278de3b15e40aa31734c443527c1e8c465781df16272,
0x951ce088677ea711c452000350c2c00ac0007a5407f1512cfd1a2711c422dc1fa7703007800054ab,
0xe3f9107c000782b14b152a81fc465427f8de3b16817900f4c58c45777c2f0a4337181e0004912cfd,
0xdc1f807c00078489501f0d4306e81e00052c54aa1c27216458cc9e0bfc45314728aa48168438a43a,
0xb47ab671610c478a460000350c1b907f1591cfd08833d91f971c7711a0a9006e07c002a870bf022,
0xcf32ecec14188001225407c52c56312a87015e7216332782ff11b3d060728ab3c75c5acec146e60a,
0xbf2050cc1e00052c56312a85718a547f78de387a0ef90816c63143377c52000709c858782ffcf472,
0x7e477187c0a824840520003d45b162e41f003120e3940783e180520d43007db9951fd127152a87a,
0xec58506332e440db1c79002a51860003346e82b2a83812315886c20404bb71ce24c8b162408d03a,
0xc54aa18000054337e464000fd7363106057c5b000f02a0b9c77104611e2a8a45a188000e22107039,
0x16c3c8a462000184d316c026b4483c0a82ee75c47c780aa4475354c8a51818800120606e4643f462,
0x12dce0e02a09221840390ec7c903075070b5185be9052000fdc56312a857189cd77b8d0e43b6c241,
0x493f4646e5c60e02909221814390ec72b5460000350c05244c3e2c460cb88b18864af8366e5c6,
0x8c6be15c6477c18c58620e394314659578de3b90180001c870bff3516047c3865002c30ef8d88462,
0xc5a551883c1c0650e2ddb30461f22a9105a11e291ac0005370cedf9cf02fcf41d19c00cb88b18315,
0x8163310440b9add1c8410003e2c467180481ac646e5c60e024884390edc3180003f5cdc563106057,
0xc586bcbabe22c4b1a0bc905dc10116b95bf080410006a2e6c6320bc9044022edd1ac007181c0a458,
0xb442076271506b000380fec31a869cbabe8cc8b10241b94a60b45407464000640d9b90e0410f43f,
0x1106b20dcd884540ea278c842163321ac00e378e0eb908c8c5165df20c00b0c571a66e1c07f816e6,
0xf716193946e63a1f06b1206a179cd154c5948709b858ccaff1ca4810e290eb8fe44640032e22e41,
0xcbadd168458a8410038de3b902880011c6b9544820c6b00394e5438e5a27e5c8a00070196481ac00,
0x19014d91f707800b721cd90151900019c413f7152a8648c45777c18c583c228c51aec38a4a295465,
0x1d08f956472f03f07c600009325edc148000502fd0b436d9bb0f0410001e148601049325c8dc54fd,
0x6e9b60534fd38410003209c416eac00d838c4852180731ee55ba05e1a84b7a44100315b708b90219,
0xe2210e43b70c6400014d6364dc33bd0b3cd0f3d074320bdbc6dc3c0e5b218000cd0417a2c2d4038,
0x77c384cd341b3946e780aa4c50b14c289f1c9673545629dd38a4d66d8db0e3f91104000c8270d9b9,
0xbc47b19c008fdc41c02a7ff001fc7b97c65001cd519340a91871060000410f860190fd7a23115c62,
0x180a23146722c65461374f52b476a559562a30bf302aaa35902bcd73d6ab430baa729962460002fc,
0x640f57ed0c5fa9c07000e51b90b1f11605d183a21e860003164483ce75b1e02a90e5b05314d16b2e,
0xe34a24483ccb8390edb0e779722f80aa7965314de54c519440460da4dd3d4ad1da956558a8c2feaa,
0xdb241841123339d058003f5e8c563115c600e3122c41c0dabe8845a6c01c0002c7c4581741cc5848,
0xc58b9058001cc7b955fbba07c156520700044c3e0703209c366e5c60e02ac4a212c4160e4588cc40,
0xfe3307c1e0001e0d0231043005b346eac00e048c4ac20405209c1cc56dc22e4083c7c91c3d0fcc8,
0x104006e5c60e02a093122008c84041003346eac02683812315c481012c802324083c27091ce71858,
0x6e27111c85244928f8600001e0f8410c8330574cd6364dc3727d0cd71dc4dcc8c21043dd271b287e,
0xbf04100041181bab00381231204052104000f8b1c48386e422d6364dc0320cf7271dc4dcc4610f74,
0x1e845c585e0626711084904450003c11e29b205a1162a11400922440f860000350c0413f7152589a,
0x194003f7152409626a72c4afcdd059160380d1dfbf794cf4c5cf0a2cee541cacccb87d18373dc609,
0xc544912c682f2210e8674581007edc6fee477072081ff040006e6cd0cc6700038111b908b586e033,
0xdcc4323084dd271b29f21fc1000038d0f12d0880230960560f7182419c000f716197122008c25a41,
0xdc033dc9c7711f4dcc4323084dd271b29f21fc100001e0d01019db908b4cd6364dc033dc9c7711f4,
0x8b4cd6364dc032cef7271dc4cf37310f3ddd1dc76a7116885cb01e000100f86419db908b4cd6364,
0x7c87d040002147eb2845001da76c5907800114100783d197122005224c15b3342d0c10000672c5b9,
0xbcdf77e48e05800058410401408758d9370cef5ad0b3cd0f3d0742f07b5cd6db80f0457cdf6212ca,
0xc01408758d9370cdb3bd6b42cf343cf41d0782fd735b6e1b70f0320c7392a1ce16dd1cb0571d488,
0x9c82f000226e74cd6364dc336cef5a0c833cf031cf7392a1ce161dad705bd6db80f32c220b608400
]

private def ch_1_2 : List Nat := [
0x161e075c180cc000e840b9add25031003030bdce162330e8408f6dd2502f0004b1533175c912a858,
0x8c276fdc345833001c60a4240cc3408c64b03341e49981c6f9304b8c4577b1e916833000318cc59,
0xcd079266071bee8105c606029bb4450003fcd5bf70c5945a33104000cc3e28c3fc4c591e4998ce0c,
0xf8c3718b106029c004500033148450c63316458bb1e0bfc4b264941c6c69203b0cc000d02309c64,
0xf06e8f63e840aa5187ccd039cb45be930219c000fb341e79b7f63e1b916908640004bcc6be2ab34,
0x1ec2bb246a0bc0044c39c1b80aa54e53eab5906ba4d6899e51e6c6e9087b001394ea7b1ac00b9605,
0x15c591a8738bac9b703a0f0878f445000b6115ce162330e840b7494191c60a42419c52c502f0f110,
0xcce2eb703c0e8868f8450004b063318c6c91cd340f1fbaed331b2a95315dc94d6404ac1900097ae8,
0x59168a4c7b000992508284467003148f4591d486286dc190000af341e4991925eba04515c591a873,
0x2846f42c7e00272838916450b1bae81dd7d94f2753908aac6e00333b506adb72e538861baab1ae51,
0xdb57ddac6e0004544c390ef1415c598c44b1903c44306e02a953c7b1fa72246dc2186e114001e6e8,
0x44c390ec6e1e6e81bc739086e00212c007c1bb2e918b94430643c6e0008bb52424483ce74b9330cb,
0xaf341e6e81bc7383edc1f0868ec3c443331aa5f3338846b893c53960d829fcf2c7d07422991b800,
0xcce560a8ccbab9815d104ce291b8002e45544253d50cc1b80071829114521b84b06331518450006e,
0x8f473219fb82398246a9959915391ea06803582b000521bae81bc73908b51ec0012f311cdfb1f06e,
0x330d42f08c2719c450f43e4443f0af341e47bc50571646a8cec90a82e7445a76a2b12d3345b31,
0x260880bc2825824b71c62503e0ff34b903508400c4e670f8390ef507182470c3519e0e3463dd3c2f,
0x23096cd0350bc380ac33002398e8930bc000fec390a3e165168cc2b000210e343d08150da210ac81,
0x54156661f800b0ee61663310e3e1e97ec6a872e4cbcb87b0003fb0ee6164408cc450008126088,
0x1fb1a2f45a9a66615c84002c20d434830b61e57d117940bc7b20e210ea3316458bfc7b0004820c83,
0xcb8bd3173522c1d15c5990ad50b63234033001cd2107a5fb1aa1c54154cbc1650b74431c24815400,
0x6f85546d1eaa433002809cce4154000cc7b0e044e51b96ea2a0d434830b61e57d0bc7c1544828883,
0x3d0f9110cc992508219f2e8182f0d4485f4750e03f736c315c591aa33c689723666169338ad16,
0x992508219f2e81acc0d4485f4750e1df18a21b0c184d0c90eb1aaa6480f14c1c6277f9331547b,
0x11c00400f921884002278cd331b058aa6ff5314d230963a3259ce779b121589504e16aa52a430083,
0xd43483047001bab083820c00cd0350d1dfcd4184d31a4483c11c830e08425a0c2d97d32636aa55d,
0xc96739dd625a9504e293ac9661b000e378f7379131485001dfcd4c50eca2e3f912100011c981e483,
0x7a1f11f05b174e7c642ab39c410c8a000184d0c5289460a82e7c5c41631910e294cc6ce02a95314d,
0xc5c961b1cd1232e56486229de1605b772290b43c4430684ae5e02a96414eaaaab4c084000230b20e,
0x1b046001cd1238d0db2e565b02188a7785816e337722910cb20f2e5228000e3946e4840d4850edb0,
0xef8d88418003172588a0604651b332883c31629e5f94e5796060000a82e711f11631910046e522a,
0xcba3277a360e8542063ec689f0cc00bf435bf1bad743bc5c33000338c4b115c7b11d13210620d418,
0x632f0e3942143325082b30100003315c598c43d0f84420e2a0d43482c791d667854d1d405a16f4f,
0x640025c93234bd058812208cb302b0e018000b6b9a3e9984216a2a058000644c1374404016084fd,
0x84001f1912a680c9e1c3b509c8419000192dae68f8429088b2272e0581600081260882323a0ac38,
0x1688bcb8330009625ee608dd26f85445b188a8630ac000d018058962aa0c5f57ea1ea90663a0e045,
0x59162ff06000cd45315c59736314d83d444216e8388cc400ac3308c1805816001d26f9168aa42,
0xff946e8850d03a084812602f08400830b61e42f1f0188cc448a85118463736661f85a75ebd0b421,
0xd03a2aa0c0602f5f57e8ce87112a90662a4d8517341600315cc416084210023104c5777c460003d,
0xbc7c94a6e1c0160003fe51ba214340e8aa0602f8cf0e1f0441c22a1446194818000160ff946e885,
0x10332161dd7b456060001183d444212589705b160633514c571646a7341ccb85422dd29042311045,
0xe02a947b2549f810863345a2a14463735d2c60541140016458c6421000aab7ae722c2a0ba417241f,
0x4ea91188004cc5b46d499cc5b00380aa51e5394fc96ab1ad275a29316c0080ef91c047001bd44354,
0xaa51e47d4e53f259de811ad27292939ccfc3f8e439ab118800e211b52f89c9721e65275e17ac8d39,
0x10021cc9dd18d368a91618a294cc6b46d499cc6c00380aa51e47d4ec9677aad2745168a4c6b00062,
0x114001ef3208dbd115d2458bd16a2a1140018c5b8a9d245823c10b61ec0025897114232aae70b9c9,
0x85dd0b02d3d6e58147c1c26a2197d2b46c0003d4443f1b315c5c53165cd8cc40114882323e90916,
0xe3445000160d5ba0e0458c4132c457185cd1238d0db2e22d1c968961b1c98cc2c161de058000e840,
0x1e57d1d6153446cd405ad3ebd8f83a0580099b041dfa34423aaa4556386c0003e8c41315c61735b0,
0x1ec001344505b2f0e3946e5ba214350d04682efd0f5111105315c598aaeb18dd4095b80b6fb1c315,
0x8cc5c75083c968040cf3c846c0011b3b6a9c85914272720c00cbe151106c8a85a1b0000ea3eb9843,
0x17c002060c5f57ea1ea906591cbe80110838a9d418c7b003152060c2d8795f47b1b07c9985a8a844,
0xc584f0020c1eb16151351a9cf88efdbfd10d5063e02a98a99010aaab959e17d829fce6c80bf3fa95,
0x8a4691b000cd4531a5cd8cc400ac5f001baaeb2b0d43413c48305cd159361b07b17c8082efd1e86a,
0x150830031617c351b0aa070230d8516f42c8a9c94587b002e7b782a0b88b726414581f76456151ed,
0x11c7c2240008dbd44354e02a947b2549f8120e2a459c98cc2c0b9e10d9d0174840005118dcd74b18,
0xe652739aac3f0fea688e00380aa4cb4799026f25aa9276b0a02340011ded1f0b998c8a0005417263,
0xb88b7244045b326f48e23800069d91201a000564d8898a48a1a66323788e611b52f8926c9cc967c,
0x6f88e0022a23b3517ee683053740421017e5f6d2a1c20aa5c90664f98c7022e48064000d6e7b782a,
0x2a8b60645118dd4cc88e0d42ab9c190005f831d05f97da1f80aa51e48325a052740915a509c15781,
0x8a884168bd0ac00258971ec190d023211bdcd45f4435414f80aa5d247b2549f810af188cc5c06400,
0x2b2da3ed5510d51d0e02a90b51ec9527e06e6cc83518dc98a9160ac000d0230b1bd749c945833,
0x4d83d0f91113c380ff2f06715cc71714c2b2048c260889826290a3ed406316842d3cd1afe0e0d016,
0xcac350d0481d438886e99832f1c45a922620c48c074000c014dc01dcef3dcf019000160684a04c56,
0xd467c586c0ac00b0c538842bc58b71a872cb82b0009420831ba6481c42b003152649420867cba06,
0x1eb161a454b0e23110438aac818c1d000380ff2f258970ac3408c6721316b0c5414dcf0ac002a82b,
0xb20430ac000684acf456cf33b0742b6eabacac350d0481f47f20ab894a6e1cc72dd060dcc3adc608,
0x9c45a0e8431662913c0025082b30330009626890cbc448a85118eeb1cb2e922cc1683a20a7116629,
0x1803a17c008aa411446118c8b7366ecc860150590e8438a4430032f1122a14463baf321c871cba48,
0x1bae50350d0850cf150acaa13c970bf161f47f10c4417ca214cc577c2b001cd15a6e948591cac3,
0xe04838a9168cdc91742c7483606000062c314c6a1a5cdcba334d8541c9d2816ec188180003506018,
0xa012662d9b3ceabc85035e1d40600046d1eaa42f0031525897c58180d0236f510d5380aa51ec9527,
0x7741d0003d0f9110744d0ac380ff2f0609420867cba060d4341217db0dcd88466165368cc310bf25,
0xcc000aea946a7ec927d5692a4528e5896dab42b0014c47f259dd625b51450e940ac0077a051602d,
0x9ac1d08c2c6f5c9775100ac9d2793738033aa51f10ea558d71a5016001625b69410c00e211ae24f1,
0x1a05db9e290f018000fd06416060137341a120361444d11446cba2f0d4941c8956eb150e32f22c96,
0x1e07c8481900018066127fc74060001f47f910190003a1036c8407d1fe47c2c1c15c61cb6f89a839,
0x18719cb6f81b439afae72e43c060008cc591625f0664491f0b07070186561a05d6c2bbb9c3c07400,
0x4eb2210c00aa6aa6402b00331af81c07ede9048b0740004dc60a4180743a1036c8407c91f0b07057,
0x3a5545402ba8cbf1100026d854ee809de8b3d0ef41506a9c44001014102be20e9e249be6680c8cf4,
0x1ab2e7708b0ba10906e71f1164b01c9ba3e10dd1112ef5ee733a5540acbf41ea3aacb30ac0011273,
0x7c008cdc91645d1a1e9cc42e072e710c001042b8cdc91a02ecc6e70702b000400841d12c6dc6466,
0x49c2b10c1d12c681101f6fdc345818000740708fb725222c6183e6a1fc44002deb9c8b0ba417701f,
0xa42e83ad11f11684e00cb470186f907c00c4852060962308083c18000180f43e4443f0bf16c9526,
0x1e43cb9c1f0003d0f9111041f1e42bba06f1ceefb724218c8631c1f0004b1babe0ac00b7ae722c86,
0x90c5d1c2ed06400b9f330e468af231184210003a1002107c1371b6c0a4be1b463afb2dbe2ef2e439,
0x7e33164580643d0f9110fc417242eb9c7997c2b0640004dc697c295f4751e419838210f0adcb2d0,
0x4435445aa9af19153c5aa01d135d04c881f0023daec5b4ce539cda869d9665e89ac5a307c0014828,
0x450d6a4cac9e12a2ecb3ac81f000981e41fcc6dc12c6d21ee831c6f9081f00073285fb12d36af81f,
0x2b2a935991a00210003e4443f0bc41c971449927198598cc1fb78878f60e443549cea948d919de80,
0x286dcb908783828084d460033aa59153f2242904abc2b000ee63aa90cd1a4ea750a000c96734051a,
0xc33275750a353220ac0062d8da0c43002330e840c5064199108c42b1b70c0ac00204888383900077,
0x6454fc890a412af07c000e42b16458c525e0ec3a5f4751e8775fe4a726d083a1644043aa4f064521,
0xccc210001f04dc60ac981e6e8978731bc6616731b720f81e331b487102d0c31100a021351800cea9,
0x23d1908612f2eb72bb1a87316e560a00004dc6ba25e0a47319859cc6dc8cc6d218408c2d01a83c,
0x1785a45a2b0a00026079085110ff14166330a1160ac4bba0a11be4208400cc6beaf0731a8639582b,
0x6000198598c6331b43a102301906a0f3330ac000f43e0fc41b9edec50290b88619859745ed726d1,
0x1b463162318cc570ebaac5067064000d02309c1819c1907c210a013718290af149783b1d6e7b443c,
0x8197e5f475a1e808f2a92c0f344381aaeddea51647dc39dc24452934aaa6311787501f00013719ce,
0xc506616633100281b421cc5168f6862d82b002bf7506a0a7330a0001b4638a82100067250820d6dc,
0x4d8620e40019c9925035b70960c633920581c6ec0cc000643d0f9110fc2fc952649c2b2641f0ac00,
0xa06d0873145896b98b6b9435b44290b847698390edfdbc0700a0005f7a3156a92b0a447e770ec00,
0x160214592c8a6d10e5339cc6b52439001da9697da00553d0e4270cea30fe43aa10e400198598cc40,
0x2a83b00052258282a8280004b1b5ce0e4000a3350d6e7b78290b88622dc90e5ce750560a0001b463,
0x3d0f9110fc2fc94280af142447a198591aa4a284410845b45b03a18b60a000751d70a44100098,
0xfc2f0a3250cd2649c1f0640004dc606631738290905215c61161b0eaa33b9ede0e83c22cb9be019,
0x8c5ce0a45718458815b0ea870b7a6a22c180003d0f83fc586ab1835b9c1d0b9c9074000ec190f911,
0x739b90c8190035c18f5b739b70c81900038d0f42050150da2106039cc6be06712148960701d04dc6,
0x7633ccf4190004dd101808b58dc33bd6b3ccf4191278d14c516c1db0d4306e818000197681e16030,
0x458408f686b748609000750410a46ab1835b9c6714b1407800c48520701d074001207614415d633b,
0x7245c081cf080000d6e68317d5fa80a1cf3aa72148178aac240001f09233ea64a170b61c25107c00,
0xc49420a48ba47007800b7ae722c20458b9b466323788e614be249c33a7ce668c39aac3f82000233,
0x542219731af83f0bf25499270741e08c2773de3168160003b07863085e34b01f148962d8200d424,
0x6f5cb4cf5445a738a9239dd14a4d2ad8c18000160602606417730c1cf41315936cf03d0f911cec14,
0xbd22c1e7241d0b41b0ef17d541b000350950381f215f4f3a001e001c9b9c2d074000d0230b1cf,
0x78bd3181d0ec1e0023db8110108980ec55b947e9818369e9407800afdef1001b8f510d5381aa41b,
0xa64e106c0007835b848b07c20ea424078008fa6210881b9820000981e60c07c007242d74135151cf,
0x458408f63e2f48b25824b9ae56f42d0a8897b5ae1a66323788e614be249b2727ce64e6c8eac608fc,
0x9a2a81e000bd22c96c581c076e790454458400b5aeafee61a4630a88a070002508606c630841e,
0xcbabe0541806f150781c1cae99487d0540007035cd6e12f4b725b161c2e61a440c381c0001cb801c,
0x2b8b4acea33001700277a89425c171a6c17000177333d04c564db3c0f43e4443f0bf3bc941449927,
0x4b017cd435b80bdc581d151166b817000951cb164d4546b910d504245a73aa6bfea5228142daf417,
0x458400b42a8a6bf22417000300535876f3bcf73c0500006b2eaf84a04e2ac543d4443f0bc1ec9526,
0x6c01406b2eaf84a04c568a83d0fc170d0230b1bd725160040005c94e7b3507835b80bd22c96076e7,
0x340edf37de13850df8be337ee1b7fe1f3ecff40d17470440f040161404c13a240e015e345314419,
0x4401d0412004000040200c040140601c080240a02c0c
]

private def chunks_1 : List Nat := List.flatten [ch_1_0, ch_1_1, ch_1_2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_1_ok :
    checkRef 4 10 1023 31 1272 64 0x534b748000000000000000000000000000000000000000000000000000000000000000000000000000000014a490000659240001b6a5c0006da970001b6a5c0006da970001b6a5400001a95000000a53fce800000000003fbffffd6db7880000038c0a28067df6c03ffdebafae000003ffc404208008800010180716ff5f01081a003fe37fc50a00001fa3f5faf7f7fffffc003ffffd800000003ffbb88018600032f7f7feb7fdff2af6f7fffffc003fffff801860000564c3d25ba0000006080195fef0000004c01015ef80039e83bd3da6000000f803fbde7180009a81a721e79800081818129a21000001000009e798000008081006598003be82bd3f22000034ca2bf7ce7980038a802728a798003a0fdf20000000000804bfa7c000000880644fc0003fff7f7fffff80393fdef1c3a57fc020c861c3a5053ffffff1c7807f3fff
      ((Nat.shiftLeft 1 18, 0) :: (0, Nat.shiftLeft 1 1) :: fullF) chunks_1 = true := by
  decide +kernel

private def ch_2_0 : List Nat := [
0x9c6729ce748ea758e8000240a02e6699e689a6399aa5c00004014060240a02e5b9725d97a4197e5b,
0x6ed961f03b62198070585ba5b0000c8ea6f9c23a0000c972649965a0000c96e5996a59000090280b,
0x9fa5c389394e9d07c5d2914dc5013c4c93f79e5d0027f7c25c0021e5fc6a6281855c3a6646417461,
0xfa141dda41c12d97a640006112d5d97c00070aa5503f8c24f1f0ad6392c974ba2f5c5978009f27d,
0x454c17a5f844ccf000bb4d5d0998005516b0dc5a806650003a6646497d960ed9816169071540fd9b,
0x6645a0e5510f66733e268947c33c00611ac1a2670012c99a7c9f67e970e44e9f2915d02a4a533cd4,
0x990005b201070375525b0024d7f88621e5b1c66467957060ab9941c5a4586603b65d5815a5f5b623,
0x6e2690006e4b06b991b89a0002e8bd716650027c9f67e9725c001d08ed353be7c7c1f00013a389d0,
0x234dc781df298a37ba6f002691b86b9a1b8234dc4e5f14f1df780a628dee9a8008987a211a422075,
0x3c1ee33c00781df28cf87ba72001c68ecdd384ef3e1e09c4004e5f14f26f71a3b374e1299e09c000,
0x96c0033c42574606583b0e19818c5857caa96cad061579967c970e338a6a84c8785271234dc9c8ef,
0x260ec730aa57c429356e21c5d93a73001975606112c1a2fd64971cd1609857dcc2aa73000f033158,
0x21887551850dc6a66e300f46985d9b000e32fd582fc003be43234ab3725b7ba730ece36625c73458,
0x4dc879f18b9a8aa9d4009c6749a6689a00084e1421e74001975606112c1a06d641605f57e4d7f81c,
0x782753e0fa7ba68002749a52c1ac6e4adb81d53a74e7593a161746106a1f5d8aa77e659a8a19d400,
0x9a0007223c2b4f07d0fa28e747ce691acba1ba209f4009ce41370dd71a75000e29ce682348e2acdc,
0x714ad9f8003be5b76a7d001cda1c8ca21cca26750026897284a16752649a9f4dd736872328873289,
0x7d27f9d2694b13574c8c9fa7e000f83e9da9fc009d2691ac6e4d12e6e24e1d45d1861687c1a2e976,
0xed981626838e5ca12859fa73904dc8ee699d0ec3e1f49a0009a52c7c26900099268bb9d4dc3767d,
0x27c0057c4212d6f9cc00161980ed97560560696410a4d2188788e69000aa2e9c42e8000e9991919b,
0x2fa5c288008ecba710cb9f25c300e4719c77c8af415df334a27e09f7e4a478106590429348621e23,
0x69540724a20ccd21a17614693340084e15210cd0015f9cc4265a4d679fd5bc871743e938a4000bb,
0x6601c17dfe27c000e039562010686327d9827c001904b186248706a414006583b0e19818e015d837,
0x954110440092e0051043118487f254040cf9a157060192ae69288a42a8cd27d991920166c370ed54,
0x33c00289990e9579d81333446121fe10860574cd002021086058ccd00043112022900014a5f28800,
0x7e07a1b9be66c0084e141bdf80026a9d19b00202109636486217598582761942204d547ec37061ff,
0x5a66004ccd00159572542a8139296c2b418995579f25c388e366e71234dc9c8ef3c1ee66c0066e27,
0x9ba519b65251d5594c3b0f998152491ac6c610cf000a4335970ec3c664cf11848191981619b109fe,
0x44cd056549826b9da77942569b257960cf10e8f66d5d5804e27c00a328da399b00159921651068c,
0x1be51002644e8dc915d34f519781f1499f90010d4d5d37e0001b888691be000841dc896eccd0009f,
0x4f126782650022f6f47a97c008658a1aa2f6dc7a94c0021c838be520006e4b06b7e27c971f9629b7,
0x1dc716903b5602a6165f1aa654366893c37675a116c7c70e53000fe439cb9a0009f25c7e5394c5f1,
0x4f499740dc906869a40010e8f2924c66d633f44e1359f582760e81504144530290665181e5294c76,
0x89a28692549487a1f03b041a165a020fc3d2884b184111921c5606a06a2a590589a8004b135915d3,
0x5a64f0641a1a98d616529d0009cc6a6047c8943d0dd519cc006307c8943d0de0b9cc000ea69921a3,
0x8c2683687001de76ca39f800922269507a04157809fe2ac182ec132e9449cda46603c0e45818d58,
0x7c4e622905f3244a5a1c3b37a46771dd460a329e237b8c731158a2000661188f5f724a7e48224,
0x982765de8e0001504dfea340051158a25851a1b00e4378499506ca2a24000a81a075575ad8c08e89,
0x88dee3127e0003b0f8ec376877227e5c928476248a8bd0ddfa8a800a4c3c0f9a7a500065a89a4c00,
0x74a8ea3544a5139a22417cc912962a5627e37998a1d7218e300dd547e81024400919dc7751828ca7,
0x74c371783d2664f740234ae0d8a8009a99e170599d06e4b06b4d46f915d39393d264987408e4ad03,
0x468d9526b5962a001448aa2a0003c0f9a89a800659589dc2a0418588e48198554b13588a2b6fe29,
0x4d53774d37000761dc919362f1e8109206e4b1359a5d38a9372440095010040006785c1664e9aa2a,
0x1a38a07c184a212db60696416e870019e9d0599f800949379222604084935a32083c68a2a0012c,
0x264987412b2ad5737286732412a8ef7a11d6e16987c5e06e212a800a1c3a0e5579f818220868467e,
0x5b988072960003b0f1986f85818dbb6e07aa540065958a206b2a8aa002269fa880006e4b135915d3,
0x8798a6ec5c158291296e5941c2a8005303a6785c879bc0685e18d68a5c0006e1e6297f170560a466,
0x810ab00295658aa922269528d511589f8aa0006e4b06b4d5d3265d04ae8ea3544560aaa5c1ba5959,
0xed28265967408e4ae3fa3a8d560aba5c1b5661e6284a170560a5655b81c2a8002acbd55d8a0e81b,
0x1a185704005661e5fc4a17068595c107056874ab002027f8aa2108933626190634b06b4d598915d3,
0x3bd967a03b2951e661e641d1e0003a0f039679b0170591f1baa60006ecab06d4c0f0396ba7e00081,
0x21e62965170290717587456a64000a9c19fa985301b8797f171191999e749883701ca1a1d90456,
0x7b8aa00084a56990669a1724e6e83e1f1a7a6c00679605d4dc12c55a199c9043e3bcf080dee45a9a,
0x264987412ba3a8d5111e5603b0f1985305ba6dbb2ac630669a1724e5c83e3b01c828dca1a413bcf0,
0x244000ec3c6614d16c1b6e57f19a9a001580ec3c6614ca6c5b478002a810921fb1b92c1ad35915d3,
0x2a8002462a2aa4d8bc101ea487edb71b92c4d5d3265d04ae8ea351e0aa9a658551595b8784b06d68,
0x70563000aa06e1e6297f170560a46687d880711e0014ca5c3aa62026782a171c16f1636dc4c15568,
0x5320216c1b0a99d5961e62a9a17136678e23aa75758dd2ca3f720d036cc67b4b20022f6ecab9f81a,
0x65a881b92ca5a6655c3a81064185bc75800921fb1b92c1ad35740992693458c84479960ec3ca5598,
0x277a35442c810936027f9d68986e4b1356ee457426619128269578fc3a2b6046281b2c80021295,
0x8f21639d417163d4284c0024e5c83e3841c82a7d38a7f7d22a002540428d809580ee95660cd18dd6,
0x7163d4284c0022f6ec632ae02674190de2a17108679605d5d23884c155064619c9f43e7d21848c34,
0x13084a5602676990dc198a85c4219e58175748e21544b419186e19c9f43e7d21848c348f21639d41,
0x38a7f7d17500218858342c8002c9d6921fb1b92c1ad35915d02649a4d28ea35445603b0f1985305b,
0x8f4b0595690727e000b20d0376755516063072202c8006785c4524e74a6a4c2948a800a1a7575800,
0x4f4994d1d63762a5d64e8585c421d24627e04266809fe1612787e3d070b05acb0001fb2ca0216127,
0x565556541c12a1f88029280007fa0406cc65a5ed070f7552660003b0f1986f9a416d2c1ad35915d0,
0x42106158616783a8a19c4b06b4d645741d29913d26534281f448e3c768a7998100a9fb5321606c3d,
0x6785c1651488dd215530a262f6fc6628a2206c1c63666002647d0f875ca528de376892554009385c,
0x261ce9f8007593199155788ef3e1f4554004f555554000402a921fb6152c1ad35915d04f49975955,
0x761dd31556649fc6e1ad2e7c134a3a8d510b065958280a0001a38a1a49483b939961867f00099,
0x451341d9d2a3930a36948aa4d659589984c000841de2f8984c1bcb00003a2804c4ba52899a3210a0,
0x758a06785c164b01324889a540407aa364d55e742ec18220862e98c130001b92c1ad354b9d01324e,
0x7c8b00003b0f29569076280009488268da20f0910016b5b41c18e736609000284a14912308d2427e,
0x560b00e99e55c5c164182410506d730727388598160900022868e87184a221939069a47c62339125,
0x1d93a74245451384f53f7c5d2a3a8da51404c13279c910024889a540407aa364d809fe5109128196,
0x5a52808d1d82de17a4e9231d3204000454456039069ae704a0000916ea1e0447c51293a608120400,
0x3a0f19e17059938812815d87a8c4e839742458c1ae45138455c17c68e47e8d5602a0760255d6b,
0x2e8004ea647419e164b02f81b55c10530b0000a2654378c1ae7042a0760255d6b18c236620b0f4b0,
0x49507790b000196560b06ecba06e1e2897f15868875ae07037551950404a5644a0014c0420281064,
0x67a642c29562a020d0bb0005c93a1e0f93a69d397c5d247d2541de32ec00389d09c49d859f271d41,
0x41de306400a55bb8099d2e837064b06785c939ba5c83e071a78287b06400388b09c434860b0000bb,
0x2c000928190468d09254982779426c33c19001441283b38d9816cbb0653a991d0679147c5d247d25,
0x2464e244008797f15a1d6de600728d621441984a128007edfe0410500011560ba06cbb001bc6e056,
0x69de0938e93d8f87d5280019e16503a4dd24e51500226240842400012877990908d4196792d17059,
0x1862324400288918d48d4ad2da3a8d511584a0b0478102ea96244001d93a915d34f51538a5d371f9,
0x4c8002fc1a06dee85e23391227c92800084244112ed582c01a06c764ea1753010914e480a047c927,
0x7824e3e128289340a81d809691611d661f5391137c9ee35115001c188dae16c37655340014c81010,
0x2352ba3a8d51158454b058c102ee0228a1e18c566621d6701c0f554064001d93a915154f4e2371f9,
0x70c4a0004c9f25c2412c2462f06477334bb8797f1285c158684ad9e875ae2ac100703f5501900019,
0x7488b2ec0047cf98fcbd9f1f1454008edee41124900ab000b0878bb24400170616783f655a916c7b,
0x2eca26545916dc30fc002fcbb0681b892234d14c04055060ad9796e4563b7b8ab234dc40ccc46e72,
0x3d89d77dd222cbb0019888c3d09951128008be264b4686bdae2184a245391c667a38e20fe8d51158,
0x1285518e498902987cbb90cef47cf83de444c1e0231ce3a4e67b0cc0008d371039113c4951f781f7,
0x6621f18c295a83f000911d5391c4cc2881a06d4c85d520403d935a91a091002354c86899da938837,
0xddae93c660a58e87c1c244000fc691998e07024511588409117056186496fd321a01b6a61d0f471,
0x1a0cf00011a3424952609de509b0cf33000512104c8751c5bd1a091661c30f4666a4910005b18d95,
0x7b128001951645b491240004c0667c9706b2401900184840cf8bc68219a970c7b490001a4668d5a9,
0x489257b9f1459398792200284a14f30025c4ce42730f33d8dc4a27e3a9ec3a80073a433a4e63e0f7,
0x7d5df760e6340db7b49e319f67b92748df28789c4f1f12780091de03a4ef489f27989c41dcf48800,
0x3e0dc8ece600128234dc735cc260db0019e278b0244910012a3a8e24a08d238dca18f39f1223e0f6,
0x748970fc0036c8b230ea37103904ef4f1e491127461f736c0090dd03e0f7469d971c953a8008f9cd,
0x1a4660a6358a18e218262445c878718349e0fe5c3ccdb3ad149d4dc4c2444f12547df478cf6425f3,
0x71520fc004c81b490370fd980f59c15a1e1d6230a81d9344a1a18e6b86607400154636723093c3d,
0x3e5398fe5c2f491000e23ad14971153ccbd9d5cb370af2327d75df43d84a000378c06919a176383d,
0x8ec8d37103410952ed390640097241734bd4f25b2623f911ee715e83411845cf6765ca2549500115,
0x852100746112ca2191bc0681b890751c56453010154182b64d830680fda955066071ae5795212891,
0x64001aa4d8bc101a54c8d41b288910004c0767c12800612101a8716b43f0006e2401d0001993184,
0x1324c612141606a19c3e935b9042290fe484a92f4cdcc714dc269c42440065958064916104c12a5c,
0x2444a38e4c61214840581a8670fa4d6e4108a43f4e6484a8e29c48d372869c8f34f27c7c43f0025c,
0x614c060009c271230dc780f83e9ee244006edb86f066171b66792a38a71234dc9c8ef3c1ee12800,
0xf83e9ee24400931848521016063128714e41838a71372863ce7c7c4914f04a0019e8305c89029,
0x494a57909e001e0499f1271197c9c941de450527858b28089e002712448d371e0244003bcf07b895,
0x718fa2348e40dde794a97c89c275d22c800388952464e278dc375c6278002788c2350877dd0275f2,
0x3e9ee47df1271f20a5c741c96791df294bb0012b40de449e0267572040370714c5460a0a4290023c,
0x3c1250a5ee741c74e907259bc79120428a576029001f14951f7c89d7490740de32f4002c8dd385e0,
0x9c4f83bcec7d04a0019e0605c1c5bc0600038c4a1327c2412c1ac9e6785c9383e2f514270b22edf2,
0xfc299704c3ce4c8521018c18128dc906753c0ef264ec7b8180004a265d6375753c0ef7684a0023b,
0xfe98478107064d1ec008bca00fc004e93d9142900210064711edba0640099dad064000643b6605b,
0x88c2a9352d204810008d239034ac7b4ea45749d34509c4e5f2698a52a4e9779e87a8a71ec008781a,
0x5605c1664e0644c9f25c074903952c1ac7b2061e06c1a0fe982a8107064d060004e8771d9d0450bd,
0x19a566a80c1900196560550a96412d688d41b0e99e165b9594660717e064000603a0f03967996,
0x161f297c9c2f45b0005c7e59e0fc006dc1917056679960e83ba554c6605b6e4666041c5c16506c19,
0x1641c5c9fa0f5982f527271f206000070236060d1983d8ac1c0014c8d41b2881b0003b9a99880d27,
0x62528404c9f25c074904b06b4b86f1b64d8bc10210194e8769143f16d965602a06c3a0e59e69a11,
0x22f7ec438cc846fa6a632521f2186ac37070000b8149dd4c5283c0640027c491144794d0533144,
0xec3c52c320841d8bdfb070431ea330700011c481064b57e3314c57674375443e9388383e061b81d,
0x1e8840743a6784e5915d114516801d0014c06da80cda00f445675ab574591f0fd1359f81e5107400,
0x52c1d11c48105a07f2330fc4e67c3a5301b0cc84224776241b00164574510fc008bdfb10e8f8cd9b,
0x1c0759ba3dfb5942e9ba6d51d480f01c001595704d07400104575701c001430641c52a770a812,
0x9b5475203c070009341006c11056609ae7795a6c95e580715d1059ba3dfb5942e9ba6d51d480f01b,
0x13c713f19d67c548dca27092c9750b439c5130001059ba3d050b814952559ae7795a6c95e585966e,
0x92dfc7fa4a9488693a1c1a46a1a04c529a00a83f130000ec3c0f94b690320852d546246295f0dcfe,
0x6bc7b001a092ca2948861f19c6143d1a46a33da16292c4b65d7e05b0015d114469619395e56a3414,
0x52d4c0cc5b1156c1ee522187c705851a98a1c4819950d9a05b001c26a4a20f59c2040081c6f945c1,
0x1300010cfd1384d67c3a1edfe16c3b52c210c01d57c4516c000501f9d95e1ec007fa4a526770aa8d,
0x16e061c12c629f8971399913a748b316c002107c691884b52c975f816c001305b415590525895a57,
0x4a93373dc4308810027c970e34e4e24edf1346437b8b435a402040016e32210891dd8916c0021887,
0x8c48621c811f1886a8710ddb28606a0880081870624716c868645c214637204f34366875a2037130,
0x90dee2d0d690081000f34366875a20371304a93373dc43085b0003b0f94b0c8215795f088158105b,
0x9f25c4e4e2440e47c5f2344fb90dee23923778900014b8dc211a55e8185b9f25c4e4e24ed107c4d1,
0x4b5f8974900020683c903cd0d16dd68f9003713037923751da390ed3a0ef299f372cce23de416c00,
0x9f25c4e4e2441f14f09c299e0400dc7189c002437b8dc48de02700057961084960007c1a4cf6852c,
0x8f9003713048e3c769103bca629c9e056040cc810f45b2405b0014c57cc6302407cc94339e427800,
0x258810cc5b8ca312247721189088002188716d7f6286a16c005320405481000716cc6a270f3435d6,
0x3b4e872c8f74cc9259e4788a625800368ce7a896002328c4891dc846245b0025895e560894968051,
0x88003cd0da1a75278009f25c4e4e27c63b4f0a67809c000dc4c0de2590d970e2391c7258008f9d4,
0x52c330ec3d525a016c8621d851a98a2420f2589e9f25c271393908e7c5f24f0f53ede077d232c5db,
0x3b8f2472408f0b71ec009f25c4e50f441f14f0d1781ee48c7b000fd1399f1ec3a670225726008481,
0xff400df2412335a47900ee258008f1da318d390090000f2472408f0c6238001ecf3a1a7590516,
0x2787b2308d41896970f39f9d637c90239237d0220010f441c6258002587b1ec008c5b01ac688689e,
0x6b8661ec0015c62089599215a666581bc700e83c0e65767da0958510501556d49558320858a8616f,
0x3b0fa376706914e0f674372400021c6f2085b6883c238008706a1a22413c5a569990943c0e622,
0xa1a3b3ccd19f1f127c00970f39fa75278002590e97110389c6258008fdc83e4c6311da358d47bc96,
0x3a499904f9731f54f08b3d9e4798d928000259002710e9a23f264f98ec960008c234964009e4e4e2,
0x258004e510911d28f0d7274c9359ef274002825c4e51038a44344d77b9dd358a0000f343a68a1a3f,
0x3bcf1265ee7dcc4264000dd9d14d5e57dfd27c962d0dc2cca02d4b92765c9050e4f1c8790c636a40,
0x400990025c3cd0e8fc994c100370de720c6311c772a463ac943c4d42a5f4769e429894002419d51c,
0x6648116cfe218905242a25a0f1a63725139440e42667c7c9f135d5f544530f59d0fc003cd0ea19c8,
0x88890002311dda369c6b2380021c6f8c5a38188416c002883f144320848e93a1c1ec6a67d8a8903a,
0x5765895e560503f6803b0f14b0c82116e4e8703e1a98a2389014d5f7f415088006743783d511f025,
0x82c530ddfa0880006c2206c0010c465643f0025504812000420701c0025403c0f0004c11c4864c22,
0x914d93693d904de37ddd088004e53a391d2914b836646130006803c664621424e8703e1a1c21ae49,
0x56c3b145a0130000c8210958a1c42217c60289991ec3a0e62d8ba0f1dc6b4b07c888538844c97135,
0x1f24e871881a4719a87a4aa2d16ce3388952447b0025c3cd33129cc3705b0008621c70088220014b,
0x1ad2c61c8e1dc760fa4e1bc6d4b98b855379f25c4493a914d9369f2901112d22e9907b0002283883,
0x36a407bcb4391d08b938168001b52e4de7c7c8e431e2e7490f2cdd0238000ec3c664621407b8c46e,
0x37c8e4b9372400093a1c19a2214e2136a403b8c374dd02348e0013a396453648e870668885316a21,
0x1c5ad1b86b4b24f16a5c4d6452393d37e41060008c46e1ad2c83e4f6c1872107316a5c4d6454f641,
0x9215964dfc9625795814055fb13032084251eda017c60289990e8395589008a0e20c7c871881a475,
0x7f15f1105315d9d8cdc06d0371c06683c22001a0524520b1992044406c000600f070120fc1b11049,
0x571895e6644e16c001ad2a0883109d560e81b16a3415c62579991385a0005b388e32549116800,
0x4b0768d87b9710b439c5204000a5119913a234dc915e0a19df364a13cdf21ec0093e200dc5367462,
0x9a6452308d2d8d94f67e279f4404d591a3c3108e000449347061c623f84f578533f19d0de0b0fa34,
0x2059914052578535982c54c3e8d06e4b1871da36239119913a37245a18d93ce7c7c8810025c3cd35,
0x18800205fc57c22110fc14c571b92c1899d61cfe0dc765443e8d87b9710b439c5204000c4270945b,
0x129d08d90c1457412800168220e81b0ec8108800239fc088621b8220003109d56238001106267c4f,
0x6d23370069218548dc540005014974168001b92c61c76128e238c291ec918d84a0025c3cd359a48d,
0x89fb92844a35fe57e4b0a84d3f07c5283b0f14c0a05a1506e1ac8461c4a1d99e8dc4f1457608800,
0xe48e67e0113c54000881d98712800a35fe57e4b0a84d1f14a0ec3c5302816854211a48d4860a800,
0x6c000c82108a48818440a85406c3b16a318cc86690696d05716d5f09c220007a2104a6905a0003a,
0x7f82314d6b088001165864e57958140894b1303b111a05241b1482b0b01e0e854559fe5bc2314d73,
0x5ad4c54c250f54b0a8000cc3252c3b5242b079fe570530899d0e83d54c220002d06419001490ad56,
0x24d5ac255324b546010a03e3f9568d0331b86b4b12d61e0f9750b439c5094008185a0cc000ac2c,
0x52c250c24b546010f84f3fa3467c331b86b4b1871327c970e238c29991399bdf10940042d0e7144c,
0x254915d2341547a8d84a06c0011d931502509400078215254b0ec210001d570fc14d9d0dc2a5243b,
0x740003c120fc1b56444064220841d570fc0964a7f96c0ac3113cfe5259f1303b0f25c530e238c28,
0x8014c074490b202524340ed4b074000c42729202581591245066422002005304511c285656c5804f,
0xec3c52d4c0d0285805913d9d7fc37074007f1fb11c220003f0743a0f08e562000ac498081d00022,
0x3604c000f39a44a000896f82a002027f8480a000124477f8250001d0454308843110a48002b11d49,
0x4e4c868dd34b04c001313726415000865ba6f06713c000a9bc1d8774e9a44b029991d3370c8781f1,
0x79244750974f4c77cd9060ca51e86678d8b894f81a8378e04c0027c9704c4e8e47c8f1151e0361f1,
0x2b44a0004816e4c80160044501795c14c4f1d877130f32f04a75a3e89da44c530370de150d81c5d3,
0x15c0089da14e43d7c5533602c5604f000f32f04a75a27691311c47c74d8b601a126c6a0dc3d72e0b,
0x89da41f1390edf113d3c78029001d30a5e015e0092d5f160711f19862c3b9744f4b429000d8321f1,
0x65c6017c2c6bc731a1b50b000218711f1b51a18f6a42c0f5530b0001e8841d84a9f25c4e8540a52c,
0x1981942c931600a850175bc128001185857d5c0442c00029932131182c6605857d5c044290003b,
0x93213191bc2286a6d4290007a2104f190b01b9b11986a685a80f44f002005801117986864b01a84f,
0x84e153344c000861a9b51280007410058172b0a45583a09592664281324a0a44a0ed971805f1484f,
0x971392f452000100ad4c5603c13c008024b57c43118480b1fc0419805c3b55d970e856664646f04a,
0x4c0ae73dd545057000cd1ad2c634523cd359153d152414c0ae749d04505400139a19d24c0540027c,
0x56c5518d6f6f054840716b0688692a15cbe394bf2accb484d2900df411e0718b615000971364cdcc,
0x15400a18f39f052271f122d3c9bc520003a0f157560177f2481244511e0293559679961c12d0685c,
0xa18f39f1f27c4f13d5e077ca6354e07b9d431455000dc379d115c001615c578bf14930372448ed1f,
0x15d963a061711f3129b58e08b3b5e472d1d2b55e880594aa2c898660f4004e4e2155980ece456057,
0x579c9450929127d299f3768a31280039a3b29cef29a440f5187249374de446d277bc3d001980ec3d,
0x4c0dc0f49a72c8f74c9746c4a660de16a44791144a55e7a91d0f4004f0a67cde33d45a000584695c,
0x7389a1280074de446d29475ea128001244511e02934ba4c83d842123343d000861565c3ccbc75a3e,
0x39057a18f39f1f27c4f13d5e0354a67b9f544c2c0025c3ccbc75a3e4c0dc379d43a05a1288f22dcb,
0x2e9320f5bc1845d6595e0ec586601b000701a9b10f4000f60092d5f0b199121980ed586584a4e4e2,
0x5b85d6f0702286a0a9a4608800a40006c290b42f0804f290545494c05cac55c2c130491144780a4d,
0x29dee7acc10f400390e50b0de37dca0b000a18f39f1f23c4f577c2c00198160635bc4b6583c53017,
0x9216816470069ba5cc23545874a82c9713373239378df3d53e919dd310f20f5f47727e2341a000d5,
0xa48c409e68f0d40a40073e39450f5739dc23429000290ed586584b8116f0e8391605655d9e05dfc,
0x79a3c35429000de4c0298f4f13d4d47cd132623c724b60a4003a0c40a4d534a3c7b902451cf0a400,
0x5a0591c17308d51844293902c230e0409d4918c53523c08c00970f30a6419d4f1260c57308c38102,
0xf32f1d691cdd3563c0b00038a867b8f3299f10a4000ed586584b8116f0e83916157678177f248,
0x74dc623c9a72c3d0023c37429971cd2f029001390a4290002c3565c8f1392bc290b0008421233439,
0x3893912a86148f35d89c412404eda485c7009a385503709800374dc7184a0025c905f32f0dd37097,
0x23c8b715ce2681a001d37911b469277bc29000268f8bc970e22544a78026000ca0b02996ca83d03d,
0x5bdfd12d960f03e530172b1575b85d0e486098bf39e5c3ccbc75a47374dc4c27d7ccf4768a648429,
0x43122527ec421242d5681b0001b10442a319b0728f4142d0bc2013e0293446068236605818d69,
0x400f05c29934a4898491220008c000942689c2c0006f1b46c62c290008720e0e098000b42f53023,
0x13ca47f2481246f934190001003c1755c3e000100ad490ac0021c8308c260402b5243d0002d08023,
0x5c000ac26128272383a0780f058a40a42c078005241e0a60668c85078000942692c4a0002d0bc19,
0xbc1903c1e21c8308c190024b1244511cba0e41e0001e0b4200641005c3e0a43a0f64b6884920a4d,
0xa81d630210780021c83098109283150d4b06c47104220d200110218cd5f0a85383d9d0dc1b0002d,
0xc0052c1c0a01d1081c0001c084320fc298c4330700012a4b0404981d4b0886f1b03410e8f8cd9b,
0x9e279a0281a2a8b9ea829ee839663a0d4360601a05c3b0f01906c1e0443109c250700f058a40a42c,
0x66c04000070200e00c4911447668050004a54011010000040200c040140601c080240a02c0c0340e,
0x1d0735f40b001725804e028001b46c5dc090007e5ed771d46c8140600004041460441208843a3d62,
0xc4150c024982769dd429b1459b66e018099220510e8f66c0a0b80b5e5a20e1a31fd7b5dc7905400,
0x5164898a6d1128f98e6e5ad9b5bd5e1401600010055437f043a3d9b5882e052775314a0e01500011,
0x92dfc21c4493418002559826b9b0095166d9226e10c445c4170000f0482e07c149ae760a54e9b261,
0xa4a9105c001184865015000040541605e5404e4b21e4d10844588461219401000060139d81705c00,
0x340ea2a8b00c059501003c1806443a3d6266c0f0001505d62064000441354018000411099b66a90,
0x6400060198246b701b41f06769418000751c57b06400816081d4180014c52838040000040201c08,
0x1014d0e018024068161b02d7919c666b8060001886c1902d7919c666b818002058246b7007819da5,
0x5e47d1e5ae5e0850100058812519420b81f0526b9da7757e6c9854598c4d9b43798a6e5394f0d010,
0x10000100b5e97c1e4040016b539739885098d5e04000a39781c80b0000405809100308214d02c38,
0x1128f66c0604546508130b424982769de6c985459b4379b80a0b8100c004814095e97c5fc7d199a5,
0x9de6c5166d9b9662885159d5b0b8305c9711800100001008070200c0340ea2a8b96a3a00c0503c43,
0x40201c080340ea2a8b8e8030140f0101505d5a04546564130b424
]

private def chunks_2 : List Nat := List.flatten [ch_2_0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_2_ok :
    checkRef 4 10 1023 31 539 60 0x195348000000000000000000000000000000000000000000000000000000000000000000000000000000654a49000065924000000004000000010001b6a540006da950001b6a5400000001000000a51bc5000000000003fbfffb428c601680002800008ca2025803ff4280482e40000774000200680000000000506fd1fc00008003ee3d4c00840003fe3f0c2d2f7807604003cb7906a000000150a883e8808000a91f58037e1a760fe73c37ffc00151b89ffc80c000024800009800000000000005af80000004000019f80000f83b41404000000b83140167980008381a401278800080011839e60000180010839e6000000001000866000020b83af0506800000983a42107980000283a601279800082306a00080000000081e07c0000000006ccfc0003fdfa93ffddb80393f5ef1c3a57fc00050a1c0250c3fffffd1c3807f3fff
      ((0, Nat.shiftLeft 1 18) :: (0, Nat.shiftLeft 1 1) :: fullF) chunks_2 = true := by
  decide +kernel

private theorem refute_all (a : Nat → Bool) (hAll : ∀ cl ∈ fullF, validCl a cl) : False :=
  (split_var 1 (fun hT_1_0 => checkRef_sound leaf_0_ok a hT_1_0) (fun hF_1_1 => (split_var 18 (fun hT_18_1 => checkRef_sound leaf_1_ok a hT_18_1) (fun hF_18_2 => checkRef_sound leaf_2_ok a hF_18_2) hF_1_1)) hAll)

end R45Leaf

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1.H3 :=
  fun _ hF hC => R45Leaf.refute_pair (by decide +kernel) (by decide +kernel) (R45Leaf.refute_all _) hF hC
