import OMAStatements.S_wp_what_is_the_maximum_number_of_givens_for_a_minimal_puzzle_c2

namespace OMA.R_wp_what_is_the_maximum_number_of_givens_for_a_minimal_puzzle_c2_R1

open OMA.S_wp_what_is_the_maximum_number_of_givens_for_a_minimal_puzzle_c2

-- ============================================================================
-- Part 1: Verified Certificate Engine & Unconditional 40-Given Lower Bound
-- ============================================================================

private inductive CertTree where
  | done : CertTree
  | contra : Nat → List (Nat × Nat) → CertTree
  | places : List (Nat × Nat × List (Nat × Nat)) → CertTree → CertTree
  | branch : Nat → Nat → Nat → List (Nat × Nat) → CertTree → CertTree → CertTree

private def isPeer (pos q : Nat) : Bool :=
  q < 81 && q != pos &&
    (pos / 9 == q / 9 || pos % 9 == q % 9 ||
      (pos / 27 == q / 27 && (pos % 9) / 3 == (q % 9) / 3))

private def checkPeer (st : List Nat) (pos d q : Nat) : Bool :=
  isPeer pos q && st.getD q 9 == d

private def checkElim (st : List Nat) (pos : Nat) (allowed : List Nat)
    (wits : List (Nat × Nat)) : Bool :=
  (List.range 9).all fun d =>
    allowed.contains d || wits.any fun w => w.1 == d && checkPeer st pos d w.2

private def checkSteps (st : List Nat) :
    List (Nat × Nat × List (Nat × Nat)) → Option (List Nat)
  | [] => some st
  | (pos, d, wits) :: rest =>
      if pos < 81 && d < 9 && checkElim st pos [d] wits then
        checkSteps (st.set pos d) rest
      else
        none

private def checkTree (sol : List Nat) : List Nat → CertTree → Bool
  | st, .done => st == sol
  | st, .contra pos wits => pos < 81 && checkElim st pos [] wits
  | st, .places steps next =>
      match checkSteps st steps with
      | some st' => checkTree sol st' next
      | none => false
  | st, .branch pos d1 d2 wits t1 t2 =>
      pos < 81 && d1 < 9 && d2 < 9 && checkElim st pos [d1, d2] wits &&
        checkTree sol (st.set pos d1) t1 && checkTree sol (st.set pos d2) t2

private def listToBoard (g : List Nat) : Board :=
  fun r c => ⟨(g.getD (9 * r.val + c.val) 0) % 9, Nat.mod_lt _ (by decide)⟩

private def listToPuzzle (p : List Nat) : Puzzle :=
  fun r c =>
    let v := p.getD (9 * r.val + c.val) 9
    if h : v < 9 then some ⟨v, h⟩ else none

private def checkGrid (g : List Nat) : Bool :=
  g.length == 81 &&
    (List.range 81).all (fun i => g.getD i 9 < 9) &&
    (List.range 9).all (fun r =>
      (List.range 9).all fun c1 =>
        (List.range c1).all fun c2 =>
          g.getD (9 * r + c1) 9 != g.getD (9 * r + c2) 9) &&
    (List.range 9).all (fun c =>
      (List.range 9).all fun r1 =>
        (List.range r1).all fun r2 =>
          g.getD (9 * r1 + c) 9 != g.getD (9 * r2 + c) 9) &&
    (List.range 9).all (fun box =>
      let br := box / 3
      let bc := box % 3
      (List.range 9).all fun k1 =>
        (List.range k1).all fun k2 =>
          g.getD (9 * (3 * br + k1 / 3) + (3 * bc + k1 % 3)) 9 !=
            g.getD (9 * (3 * br + k2 / 3) + (3 * bc + k2 % 3)) 9)

private def checkSolves (p g : List Nat) : Bool :=
  checkGrid g &&
    (List.range 81).all fun i => p.getD i 9 >= 9 || g.getD i 9 == p.getD i 9

private def checkRival (p sol : List Nat) (pos : Nat) (g : List Nat) : Bool :=
  pos < 81 && checkGrid g && g.getD pos 9 != sol.getD pos 9 &&
    (List.range 81).all fun i => i == pos || p.getD i 9 >= 9 || g.getD i 9 == p.getD i 9

private def checkAllRivals (p sol : List Nat) (rivals : List (Nat × List Nat)) : Bool :=
  (List.range 81).all fun pos =>
    p.getD pos 9 >= 9 || rivals.any fun rv => rv.1 == pos && checkRival p sol pos rv.2

private def Agrees (st : List Nat) (b : Board) : Prop :=
  ∀ i (hi : i < 81), st.getD i 9 < 9 →
    (b ⟨i / 9, by omega⟩ ⟨i % 9, by omega⟩).val = st.getD i 9

private lemma agrees_of_solves {p : List Nat} {b : Board} (hb : Solves (listToPuzzle p) b) :
    Agrees p b := by
  intro i hi hlt
  have hrow : i / 9 < 9 := by omega
  have hcol : i % 9 < 9 := by omega
  have hidx : 9 * (i / 9) + i % 9 = i := by omega
  have hp : listToPuzzle p ⟨i / 9, hrow⟩ ⟨i % 9, hcol⟩ = some ⟨p.getD i 9, hlt⟩ := by
    simp only [listToPuzzle, hidx, dif_pos hlt]
  have heq := hb.2 ⟨i / 9, hrow⟩ ⟨i % 9, hcol⟩ ⟨p.getD i 9, hlt⟩ hp
  exact congrArg Fin.val heq

private lemma agrees_set {st : List Nat} {b : Board} {pos d : Nat}
    (hst : st.length = 81) (hpos : pos < 81) (hag : Agrees st b)
    (hval : (b ⟨pos / 9, by omega⟩ ⟨pos % 9, by omega⟩).val = d) :
    Agrees (st.set pos d) b := by
  intro i hi hlt
  by_cases hip : i = pos
  · subst hip
    have hget : (st.set i d).getD i 9 = d := by
      simp [List.getD_eq_getElem?_getD, hst, hi]
    rw [hget]
    exact hval
  · have hget : (st.set pos d).getD i 9 = st.getD i 9 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hip)]
    rw [hget] at hlt ⊢
    exact hag i hi hlt

private lemma ne_of_checkPeer {st : List Nat} {b : Board} {pos d q : Nat}
    (hgrid : IsSudokuGrid b) (hag : Agrees st b) (hpos : pos < 81)
    (hcp : checkPeer st pos d q = true) :
    (b ⟨pos / 9, by omega⟩ ⟨pos % 9, by omega⟩).val ≠ d := by
  simp only [checkPeer, isPeer, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    bne_iff_ne, beq_iff_eq] at hcp
  rcases hcp with ⟨⟨⟨hq81, hqne⟩, hrel⟩, hqval⟩
  intro hbad
  have hd9 : d < 9 := by rw [← hbad]; exact (b _ _).isLt
  have hqlt : st.getD q 9 < 9 := by rw [hqval]; exact hd9
  have hbq : (b ⟨q / 9, by omega⟩ ⟨q % 9, by omega⟩).val = d := by
    rw [hag q hq81 hqlt, hqval]
  have hbeq : b ⟨pos / 9, by omega⟩ ⟨pos % 9, by omega⟩ =
      b ⟨q / 9, by omega⟩ ⟨q % 9, by omega⟩ := Fin.ext (hbad.trans hbq.symm)
  rcases hrel with (hrow | hcol) | ⟨hbr, hbc⟩
  · have hr : (⟨pos / 9, by omega⟩ : Fin 9) = ⟨q / 9, by omega⟩ := Fin.ext hrow
    rw [hr] at hbeq
    have hc := congrArg Fin.val (hgrid.1 _ _ _ hbeq)
    simp only at hc
    omega
  · have hc : (⟨pos % 9, by omega⟩ : Fin 9) = ⟨q % 9, by omega⟩ := Fin.ext hcol
    rw [hc] at hbeq
    have hr := congrArg Fin.val (hgrid.2.1 _ _ _ hbeq)
    simp only at hr
    omega
  · have hrc := hgrid.2.2 ⟨pos / 9, by omega⟩ ⟨pos % 9, by omega⟩
      ⟨q / 9, by omega⟩ ⟨q % 9, by omega⟩
      (by change (pos / 9) / 3 = (q / 9) / 3; omega)
      (by change (pos % 9) / 3 = (q % 9) / 3; omega)
      hbeq
    have hr := congrArg Fin.val hrc.1
    have hc := congrArg Fin.val hrc.2
    simp only at hr hc
    omega

private lemma mem_allowed_of_checkElim {st : List Nat} {b : Board} {pos : Nat}
    {allowed : List Nat} {wits : List (Nat × Nat)}
    (hgrid : IsSudokuGrid b) (hag : Agrees st b) (hpos : pos < 81)
    (helim : checkElim st pos allowed wits = true) :
    (b ⟨pos / 9, by omega⟩ ⟨pos % 9, by omega⟩).val ∈ allowed := by
  let d := (b ⟨pos / 9, by omega⟩ ⟨pos % 9, by omega⟩).val
  have hd : d < 9 := (b _ _).isLt
  simp only [checkElim, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    List.contains_eq_mem, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true,
    beq_iff_eq] at helim
  rcases helim d hd with hmem | ⟨w, _, _, hcp⟩
  · exact hmem
  · exact False.elim (ne_of_checkPeer hgrid hag hpos hcp rfl)

private lemma checkSteps_sound {st st' : List Nat} {b : Board}
    {steps : List (Nat × Nat × List (Nat × Nat))}
    (hgrid : IsSudokuGrid b) (hlen : st.length = 81) (hag : Agrees st b)
    (hcs : checkSteps st steps = some st') :
    st'.length = 81 ∧ Agrees st' b := by
  induction steps generalizing st with
  | nil =>
    simp only [checkSteps, Option.some.injEq] at hcs
    subst hcs
    exact ⟨hlen, hag⟩
  | cons hd tl ih =>
    rcases hd with ⟨pos, d, wits⟩
    simp only [checkSteps] at hcs
    split_ifs at hcs with hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨hpos, _⟩, helim⟩
    have hmem := mem_allowed_of_checkElim hgrid hag hpos helim
    simp only [List.mem_singleton] at hmem
    have hag' := agrees_set hlen hpos hag hmem
    have hlen' : (st.set pos d).length = 81 := by simp [hlen]
    exact ih hlen' hag' hcs

private lemma checkTree_sound {sol st : List Nat} {b : Board} {t : CertTree}
    (hgrid : IsSudokuGrid b) (hlen : st.length = 81) (hag : Agrees st b)
    (hct : checkTree sol st t = true) :
    Agrees sol b := by
  induction t generalizing st with
  | done =>
    simp only [checkTree, beq_iff_eq] at hct
    subst hct
    exact hag
  | contra pos wits =>
    simp only [checkTree, Bool.and_eq_true, decide_eq_true_eq] at hct
    have hmem := mem_allowed_of_checkElim hgrid hag hct.1 hct.2
    simp at hmem
  | places steps next ih =>
    simp only [checkTree] at hct
    cases hcs : checkSteps st steps with
    | none => simp [hcs] at hct
    | some st' =>
      rw [hcs] at hct
      obtain ⟨hlen', hag'⟩ := checkSteps_sound hgrid hlen hag hcs
      exact ih hlen' hag' hct
  | branch pos d1 d2 wits t1 t2 ih1 ih2 =>
    simp only [checkTree, Bool.and_eq_true, decide_eq_true_eq] at hct
    rcases hct with ⟨⟨⟨⟨⟨hpos, _⟩, _⟩, helim⟩, ht1⟩, ht2⟩
    have hmem := mem_allowed_of_checkElim hgrid hag hpos helim
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h1 | h2
    · exact ih1 (by simp [hlen]) (agrees_set hlen hpos hag h1) ht1
    · exact ih2 (by simp [hlen]) (agrees_set hlen hpos hag h2) ht2

private lemma checkGrid_length {g : List Nat} (hcg : checkGrid g = true) :
    g.length = 81 := by
  simp only [checkGrid, Bool.and_eq_true, beq_iff_eq] at hcg
  exact hcg.1.1.1.1

private lemma checkGrid_sound {g : List Nat} (hcg : checkGrid g = true) :
    IsSudokuGrid (listToBoard g) ∧ (∀ i < 81, g.getD i 9 < 9) := by
  simp only [checkGrid, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    bne_iff_ne, decide_eq_true_eq] at hcg
  rcases hcg with ⟨⟨⟨⟨hlen, hlt⟩, hrows⟩, hcols⟩, hboxes⟩
  have hval : ∀ (r c : Fin 9),
      (listToBoard g r c).val = g.getD (9 * r.val + c.val) 9 := by
    intro r c
    have hi : 9 * r.val + c.val < 81 := by omega
    have hlti := hlt _ hi
    have hget : g.getD (9 * r.val + c.val) 0 = g.getD (9 * r.val + c.val) 9 := by
      simp [List.getD_eq_getElem?_getD, hlen, hi]
    simp only [listToBoard, hget, Nat.mod_eq_of_lt hlti]
  refine ⟨⟨?_, ?_, ?_⟩, hlt⟩
  · intro r c c' heq
    by_contra hne
    have hge : g.getD (9 * r.val + c.val) 9 = g.getD (9 * r.val + c'.val) 9 := by
      rw [← hval r c, ← hval r c', heq]
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hltc | hltc
    · exact hrows r.val r.isLt c'.val c'.isLt c.val hltc hge.symm
    · exact hrows r.val r.isLt c.val c.isLt c'.val hltc hge
  · intro r r' c heq
    by_contra hne
    have hge : g.getD (9 * r.val + c.val) 9 = g.getD (9 * r'.val + c.val) 9 := by
      rw [← hval r c, ← hval r' c, heq]
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hltr | hltr
    · exact hcols c.val c.isLt r'.val r'.isLt r.val hltr hge.symm
    · exact hcols c.val c.isLt r.val r.isLt r'.val hltr hge
  · intro r c r' c' hbr hbc heq
    by_contra hne
    have hge : g.getD (9 * r.val + c.val) 9 = g.getD (9 * r'.val + c'.val) 9 := by
      rw [← hval r c, ← hval r' c', heq]
    let box := 3 * (r.val / 3) + c.val / 3
    let k := 3 * (r.val % 3) + c.val % 3
    let k' := 3 * (r'.val % 3) + c'.val % 3
    have hbox_lt : box < 9 := by omega
    have hk_lt : k < 9 := by omega
    have hk'_lt : k' < 9 := by omega
    have hidx : 9 * (3 * (box / 3) + k / 3) + (3 * (box % 3) + k % 3) = 9 * r.val + c.val := by
      omega
    have hidx' : 9 * (3 * (box / 3) + k' / 3) + (3 * (box % 3) + k' % 3) =
        9 * r'.val + c'.val := by omega
    have hkne : k ≠ k' := by
      intro h
      apply hne
      exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
    rcases lt_or_gt_of_ne hkne with hlt_k | hlt_k
    · have hneq := hboxes box hbox_lt k' hk'_lt k hlt_k
      rw [hidx', hidx] at hneq
      exact hneq hge.symm
    · have hneq := hboxes box hbox_lt k hk_lt k' hlt_k
      rw [hidx, hidx'] at hneq
      exact hneq hge

private lemma checkSolves_sound {p g : List Nat} (hcs : checkSolves p g = true) :
    Solves (listToPuzzle p) (listToBoard g) := by
  simp only [checkSolves, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hcs
  obtain ⟨hcg, hmatch⟩ := hcs
  obtain ⟨hgrid, _⟩ := checkGrid_sound hcg
  have hlen : g.length = 81 := checkGrid_length hcg
  refine ⟨hgrid, fun r c d hp => ?_⟩
  simp only [listToPuzzle] at hp
  split_ifs at hp with hv
  simp only [Option.some.injEq] at hp
  subst hp
  have hi : 9 * r.val + c.val < 81 := by omega
  rcases hmatch (9 * r.val + c.val) hi with hge | heq
  · omega
  · apply Fin.ext
    have hget : g.getD (9 * r.val + c.val) 0 = g.getD (9 * r.val + c.val) 9 := by
      simp [List.getD_eq_getElem?_getD, hlen, hi]
    simp only [listToBoard, hget, heq, Nat.mod_eq_of_lt hv]

private lemma checkRival_sound {p sol g : List Nat} {pos : Nat}
    (hsol_grid : checkGrid sol = true) (hcr : checkRival p sol pos g = true) :
    listToBoard g ≠ listToBoard sol ∧
      Solves (remove (listToPuzzle p) ⟨pos / 9, by
        simp only [checkRival, Bool.and_eq_true, decide_eq_true_eq] at hcr; omega⟩
        ⟨pos % 9, by omega⟩) (listToBoard g) := by
  simp only [checkRival, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne,
    List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq] at hcr
  rcases hcr with ⟨⟨⟨hpos, hcg⟩, hne⟩, hmatch⟩
  obtain ⟨hgrid, hlt⟩ := checkGrid_sound hcg
  obtain ⟨_, hsol_lt⟩ := checkGrid_sound hsol_grid
  have hlen : g.length = 81 := checkGrid_length hcg
  have hsol_len : sol.length = 81 := checkGrid_length hsol_grid
  constructor
  · intro heq
    have hcell := congrArg (fun B : Board => (B ⟨pos / 9, by omega⟩ ⟨pos % 9, by omega⟩).val) heq
    have hidx : 9 * (pos / 9) + pos % 9 = pos := by omega
    have hg0 : g.getD pos 0 = g.getD pos 9 := by
      simp [List.getD_eq_getElem?_getD, hlen, hpos]
    have hs0 : sol.getD pos 0 = sol.getD pos 9 := by
      simp [List.getD_eq_getElem?_getD, hsol_len, hpos]
    simp only [listToBoard, hidx, hg0, hs0, Nat.mod_eq_of_lt (hlt pos hpos),
      Nat.mod_eq_of_lt (hsol_lt pos hpos)] at hcell
    exact hne hcell
  · refine ⟨hgrid, fun r c d hp => ?_⟩
    by_cases hrc : r = ⟨pos / 9, by omega⟩ ∧ c = ⟨pos % 9, by omega⟩
    · simp [remove, hrc] at hp
    · simp only [remove, if_neg hrc, listToPuzzle] at hp
      split_ifs at hp with hv
      simp only [Option.some.injEq] at hp
      subst hp
      have hi : 9 * r.val + c.val < 81 := by omega
      have hne_pos : 9 * r.val + c.val ≠ pos := by
        intro heq
        apply hrc
        exact ⟨Fin.ext (by change r.val = pos / 9; omega),
          Fin.ext (by change c.val = pos % 9; omega)⟩
      rcases hmatch (9 * r.val + c.val) hi with (h1 | h2) | h3
      · exact False.elim (hne_pos h1)
      · omega
      · apply Fin.ext
        have hget : g.getD (9 * r.val + c.val) 0 = g.getD (9 * r.val + c.val) 9 := by
          simp [List.getD_eq_getElem?_getD, hlen, hi]
        simp only [listToBoard, hget, h3, Nat.mod_eq_of_lt hv]

private def p40List : List Nat :=
  [9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 1, 9, 2, 3, 4, 5, 6, 9, 2, 3, 4, 9, 5, 0, 7, 1, 9, 9, 0, 9, 4, 7, 1, 9, 5, 9, 9, 7, 5, 9, 9, 9, 9, 0, 9, 1, 9, 9, 9, 6, 9, 4, 9, 9, 9, 2, 6, 9, 4, 9, 1, 7, 9, 7, 9, 9, 5, 9, 6, 9, 9, 1, 9, 6, 9, 7, 2, 5, 0, 4]

private def sol0List : List Nat :=
  [4, 6, 5, 7, 1, 0, 2, 3, 8, 7, 0, 1, 8, 2, 3, 4, 5, 6, 8, 2, 3, 4, 6, 5, 0, 7, 1, 6, 3, 0, 2, 4, 7, 1, 8, 5, 2, 4, 7, 5, 8, 1, 3, 6, 0, 5, 1, 8, 0, 3, 6, 7, 4, 2, 3, 5, 2, 6, 0, 4, 8, 1, 7, 0, 7, 4, 1, 5, 8, 6, 2, 3, 1, 8, 6, 3, 7, 2, 5, 0, 4]

private def p40Cert : CertTree :=
  (CertTree.branch 9 7 8 [(0, 10), (1, 11), (2, 13), (3, 14), (4, 15), (5, 16), (6, 17)]
    (CertTree.places [
      (12, 8, [(0, 10), (1, 11), (2, 13), (3, 14), (4, 15), (5, 16), (6, 17), (7, 9)]),
      (22, 6, [(0, 24), (1, 26), (2, 13), (3, 14), (4, 21), (5, 23), (7, 25), (8, 12)]),
      (18, 8, [(0, 10), (1, 11), (2, 19), (3, 20), (4, 21), (5, 23), (6, 22), (7, 9)]),
      (75, 3, [(0, 79), (1, 72), (2, 77), (4, 21), (5, 39), (6, 57), (7, 76), (8, 12)]),
      (30, 2, [(0, 29), (1, 33), (3, 75), (4, 21), (5, 35), (6, 50), (7, 32), (8, 12)]),
      (48, 0, [(1, 46), (2, 30), (3, 75), (4, 21), (5, 39), (6, 50), (7, 32), (8, 12)]),
      (66, 1, [(0, 48), (2, 30), (3, 75), (4, 21), (5, 39), (6, 57), (7, 64), (8, 12)]),
      (3, 7, [(0, 48), (1, 66), (2, 13), (3, 14), (4, 21), (5, 23), (6, 22), (8, 12)]),
      (73, 8, [(0, 10), (1, 46), (2, 19), (3, 75), (4, 80), (5, 78), (6, 74), (7, 64)]),
      (65, 4, [(0, 29), (1, 11), (2, 56), (3, 20), (5, 67), (6, 69), (7, 38), (8, 73)]),
      (2, 5, [(0, 10), (1, 11), (2, 19), (3, 20), (4, 65), (6, 74), (7, 3), (8, 18)]),
      (47, 8, [(0, 29), (1, 11), (2, 56), (3, 20), (4, 52), (5, 2), (6, 50), (7, 38)]),
      (49, 3, [(0, 48), (1, 46), (2, 13), (4, 31), (5, 39), (6, 22), (7, 32), (8, 47)]),
      (53, 2, [(0, 44), (1, 26), (3, 49), (4, 52), (5, 35), (6, 17), (7, 62), (8, 47)]),
      (45, 5, [(0, 29), (1, 46), (2, 53), (3, 49), (4, 52), (6, 50), (7, 9), (8, 18)]),
      (51, 7, [(0, 24), (1, 33), (2, 53), (3, 49), (4, 15), (5, 35), (6, 50), (8, 47)])
    ]
      (CertTree.branch 0 4 6 [(0, 10), (1, 11), (2, 19), (3, 20), (5, 2), (7, 3), (8, 18)]
        (CertTree.places [
          (1, 6, [(0, 10), (1, 11), (2, 19), (3, 20), (4, 0), (5, 2), (7, 3), (8, 18)]),
          (28, 3, [(0, 10), (1, 33), (2, 19), (4, 31), (5, 35), (6, 1), (7, 32), (8, 47)]),
          (27, 6, [(0, 29), (1, 33), (2, 30), (3, 28), (4, 0), (5, 35), (7, 9), (8, 18)]),
          (34, 8, [(0, 29), (1, 33), (2, 30), (3, 28), (4, 31), (5, 16), (6, 27), (7, 25)]),
          (36, 2, [(0, 29), (1, 46), (3, 28), (4, 0), (5, 39), (6, 27), (7, 9), (8, 18)]),
          (37, 4, [(0, 10), (1, 46), (2, 19), (3, 28), (5, 39), (6, 1), (7, 38), (8, 47)]),
          (42, 3, [(0, 24), (1, 33), (2, 36), (4, 15), (5, 35), (6, 69), (7, 38), (8, 34)]),
          (43, 6, [(0, 44), (1, 33), (2, 36), (3, 42), (4, 37), (5, 16), (7, 25), (8, 34)]),
          (55, 5, [(0, 10), (1, 46), (2, 19), (3, 28), (4, 37), (6, 1), (7, 62), (8, 73)]),
          (60, 8, [(0, 24), (1, 33), (2, 56), (3, 42), (4, 15), (5, 55), (6, 57), (7, 51)]),
          (6, 2, [(0, 24), (1, 26), (3, 42), (4, 0), (5, 2), (6, 1), (7, 3), (8, 60)]),
          (7, 3, [(0, 24), (1, 26), (2, 6), (4, 0), (5, 2), (6, 1), (7, 3), (8, 34)]),
          (8, 8, [(0, 24), (1, 26), (2, 6), (3, 7), (4, 0), (5, 2), (6, 1), (7, 3)]),
          (58, 0, [(1, 61), (2, 13), (3, 49), (4, 31), (5, 55), (6, 22), (7, 62), (8, 60)]),
          (4, 1, [(0, 58), (2, 6), (3, 7), (4, 0), (5, 2), (6, 1), (7, 3), (8, 8)]),
          (5, 0, [(1, 4), (2, 6), (3, 7), (4, 0), (5, 2), (6, 1), (7, 3), (8, 8)]),
          (40, 8, [(0, 44), (1, 4), (2, 13), (3, 42), (4, 31), (5, 39), (6, 22), (7, 32)]),
          (41, 1, [(0, 5), (2, 30), (3, 14), (4, 31), (5, 23), (6, 43), (7, 32), (8, 40)]),
          (54, 3, [(0, 58), (1, 61), (2, 36), (4, 0), (5, 45), (6, 27), (7, 9), (8, 18)]),
          (63, 0, [(1, 66), (2, 36), (3, 54), (4, 0), (5, 45), (6, 27), (7, 9), (8, 18)]),
          (68, 8, [(0, 5), (1, 41), (2, 77), (3, 14), (4, 59), (5, 23), (6, 50), (7, 32)]),
          (70, 2, [(0, 63), (1, 61), (3, 7), (4, 52), (5, 16), (6, 43), (7, 25), (8, 34)]),
          (71, 3, [(0, 44), (1, 26), (2, 53), (4, 65), (5, 35), (6, 17), (7, 62), (8, 8)])
        ]
          CertTree.done)
        (CertTree.places [
          (1, 4, [(0, 10), (1, 11), (2, 19), (3, 20), (5, 2), (6, 0), (7, 3), (8, 18)]),
          (27, 3, [(0, 29), (1, 33), (2, 30), (4, 31), (5, 35), (6, 0), (7, 9), (8, 18)]),
          (28, 6, [(0, 10), (1, 33), (2, 19), (3, 27), (4, 1), (5, 35), (7, 32), (8, 47)])
        ]
          (CertTree.contra 37 [(0, 10), (1, 46), (2, 19), (3, 27), (4, 1), (5, 39), (6, 28), (7, 38), (8, 47)]))))
    (CertTree.places [
      (12, 7, [(0, 10), (1, 11), (2, 13), (3, 14), (4, 15), (5, 16), (6, 17), (8, 9)]),
      (18, 6, [(0, 10), (1, 11), (2, 19), (3, 20), (4, 21), (5, 23), (7, 25), (8, 9)]),
      (22, 8, [(0, 24), (1, 26), (2, 13), (3, 14), (4, 21), (5, 23), (6, 18), (7, 12)])
    ]
      (CertTree.branch 1 4 5 [(0, 10), (1, 11), (2, 19), (3, 20), (6, 18), (7, 64), (8, 9)]
        (CertTree.places [
          (2, 5, [(0, 10), (1, 11), (2, 19), (3, 20), (4, 1), (6, 18), (7, 38), (8, 9)]),
          (0, 7, [(0, 10), (1, 11), (2, 19), (3, 20), (4, 1), (5, 2), (6, 18), (8, 9)]),
          (47, 8, [(0, 29), (1, 11), (2, 56), (3, 20), (4, 52), (5, 2), (6, 50), (7, 38)]),
          (65, 4, [(0, 29), (1, 11), (2, 56), (3, 20), (5, 2), (6, 69), (7, 38), (8, 47)])
        ]
          (CertTree.branch 3 0 1 [(2, 13), (3, 14), (4, 1), (5, 2), (6, 57), (7, 0), (8, 22)]
            (CertTree.places [
              (5, 1, [(0, 3), (2, 13), (3, 14), (4, 1), (5, 2), (6, 50), (7, 0), (8, 22)]),
              (4, 6, [(0, 3), (1, 5), (2, 13), (3, 14), (4, 1), (5, 2), (7, 0), (8, 22)]),
              (41, 8, [(0, 44), (1, 5), (2, 77), (3, 14), (4, 31), (5, 23), (6, 50), (7, 32)]),
              (68, 0, [(1, 5), (2, 77), (3, 14), (4, 59), (5, 23), (6, 50), (7, 32), (8, 41)]),
              (58, 3, [(0, 68), (1, 61), (2, 13), (4, 31), (5, 67), (6, 4), (7, 62), (8, 22)]),
              (40, 1, [(0, 44), (2, 13), (3, 58), (4, 31), (5, 39), (6, 4), (7, 32), (8, 22)]),
              (49, 0, [(1, 40), (2, 13), (3, 58), (4, 31), (5, 39), (6, 4), (7, 32), (8, 22)]),
              (60, 8, [(0, 24), (1, 33), (2, 56), (3, 58), (4, 15), (5, 78), (6, 57), (7, 62)]),
              (55, 5, [(0, 10), (1, 46), (2, 19), (3, 58), (4, 1), (6, 57), (7, 62), (8, 60)]),
              (54, 0, [(1, 61), (2, 56), (3, 58), (4, 59), (5, 55), (6, 18), (7, 0), (8, 9)]),
              (63, 3, [(0, 54), (1, 72), (2, 56), (4, 65), (5, 55), (6, 18), (7, 0), (8, 9)]),
              (27, 2, [(0, 29), (1, 33), (3, 63), (4, 31), (5, 35), (6, 18), (7, 0), (8, 9)]),
              (30, 3, [(0, 3), (1, 33), (2, 27), (4, 21), (5, 35), (6, 50), (7, 12), (8, 41)]),
              (28, 6, [(0, 10), (1, 33), (2, 19), (3, 30), (4, 1), (5, 35), (7, 32), (8, 47)]),
              (34, 8, [(0, 29), (1, 33), (2, 27), (3, 30), (4, 31), (5, 16), (6, 28), (7, 25)]),
              (36, 4, [(0, 29), (1, 40), (2, 27), (3, 63), (5, 39), (6, 18), (7, 0), (8, 9)]),
              (37, 3, [(0, 10), (1, 40), (2, 19), (4, 1), (5, 39), (6, 28), (7, 38), (8, 41)]),
              (42, 2, [(0, 24), (1, 33), (3, 37), (4, 15), (5, 35), (6, 69), (7, 38), (8, 34)]),
              (6, 3, [(0, 3), (1, 5), (2, 42), (4, 1), (5, 2), (6, 4), (7, 0), (8, 60)]),
              (7, 2, [(0, 3), (1, 5), (3, 6), (4, 1), (5, 2), (6, 4), (7, 0), (8, 34)])
            ]
              (CertTree.contra 70 [(0, 68), (1, 61), (2, 7), (3, 63), (4, 52), (5, 16), (6, 69), (7, 25), (8, 34)]))
            (CertTree.places [
              (5, 0, [(1, 3), (2, 13), (3, 14), (4, 1), (5, 2), (6, 50), (7, 0), (8, 22)]),
              (4, 6, [(0, 5), (1, 3), (2, 13), (3, 14), (4, 1), (5, 2), (7, 0), (8, 22)])
            ]
              (CertTree.branch 27 2 3 [(0, 29), (1, 33), (4, 31), (5, 35), (6, 18), (7, 0), (8, 9)]
                (CertTree.branch 28 3 6 [(0, 10), (1, 33), (2, 19), (4, 1), (5, 35), (7, 32), (8, 47)]
                  (CertTree.places [
                    (30, 8, [(0, 29), (1, 3), (2, 27), (3, 28), (4, 21), (5, 35), (6, 50), (7, 12)]),
                    (34, 6, [(0, 29), (1, 33), (2, 27), (3, 28), (4, 31), (5, 16), (7, 25), (8, 30)]),
                    (36, 4, [(0, 29), (1, 46), (2, 27), (3, 28), (5, 39), (6, 18), (7, 0), (8, 9)]),
                    (37, 6, [(0, 10), (1, 46), (2, 19), (3, 28), (4, 1), (5, 39), (7, 38), (8, 47)]),
                    (41, 1, [(0, 5), (2, 77), (3, 14), (4, 31), (5, 23), (6, 37), (7, 32), (8, 30)]),
                    (40, 3, [(0, 44), (1, 41), (2, 13), (4, 31), (5, 39), (6, 4), (7, 32), (8, 22)]),
                    (45, 5, [(0, 29), (1, 46), (2, 27), (3, 28), (4, 36), (6, 18), (7, 0), (8, 9)]),
                    (49, 0, [(1, 41), (2, 13), (3, 40), (4, 31), (5, 39), (6, 4), (7, 32), (8, 22)])
                  ]
                    (CertTree.contra 58 [(0, 49), (1, 61), (2, 13), (3, 40), (4, 31), (5, 67), (6, 4), (7, 62), (8, 22)]))
                  (CertTree.places [
                    (37, 3, [(0, 10), (1, 46), (2, 19), (4, 1), (5, 39), (6, 28), (7, 38), (8, 47)]),
                    (36, 4, [(0, 29), (1, 46), (2, 27), (3, 37), (5, 39), (6, 18), (7, 0), (8, 9)]),
                    (40, 1, [(0, 44), (2, 13), (3, 37), (4, 31), (5, 39), (6, 4), (7, 32), (8, 22)]),
                    (41, 8, [(0, 5), (1, 40), (2, 77), (3, 14), (4, 31), (5, 23), (6, 50), (7, 32)]),
                    (30, 3, [(0, 29), (1, 3), (2, 27), (4, 21), (5, 35), (6, 28), (7, 12), (8, 41)]),
                    (34, 8, [(0, 29), (1, 33), (2, 27), (3, 30), (4, 31), (5, 16), (6, 28), (7, 25)]),
                    (42, 2, [(0, 24), (1, 33), (3, 37), (4, 15), (5, 35), (6, 69), (7, 38), (8, 34)]),
                    (43, 6, [(0, 44), (1, 33), (2, 42), (3, 37), (4, 36), (5, 16), (7, 25), (8, 34)]),
                    (45, 5, [(0, 29), (1, 46), (2, 27), (3, 37), (4, 36), (6, 18), (7, 0), (8, 9)]),
                    (49, 0, [(1, 40), (2, 13), (3, 30), (4, 31), (5, 39), (6, 4), (7, 32), (8, 22)]),
                    (48, 2, [(0, 49), (1, 3), (3, 30), (4, 21), (5, 39), (6, 50), (7, 12), (8, 41)]),
                    (53, 3, [(0, 44), (1, 26), (2, 42), (4, 52), (5, 35), (6, 17), (7, 62), (8, 34)]),
                    (51, 7, [(0, 24), (1, 33), (2, 42), (3, 53), (4, 15), (5, 35), (6, 43), (8, 34)]),
                    (58, 3, [(0, 49), (1, 40), (2, 13), (4, 31), (5, 67), (6, 4), (7, 62), (8, 22)]),
                    (54, 0, [(1, 61), (2, 27), (3, 58), (4, 36), (5, 45), (6, 18), (7, 0), (8, 9)]),
                    (60, 8, [(0, 24), (1, 33), (2, 42), (3, 58), (4, 15), (5, 78), (6, 57), (7, 51)]),
                    (6, 3, [(0, 5), (1, 3), (2, 42), (4, 1), (5, 2), (6, 4), (7, 0), (8, 60)]),
                    (7, 2, [(0, 5), (1, 3), (3, 6), (4, 1), (5, 2), (6, 4), (7, 0), (8, 34)]),
                    (8, 8, [(0, 5), (1, 3), (2, 7), (3, 6), (4, 1), (5, 2), (6, 4), (7, 0)]),
                    (55, 5, [(0, 10), (1, 46), (2, 19), (3, 37), (4, 1), (6, 28), (7, 62), (8, 60)]),
                    (63, 3, [(0, 54), (1, 72), (2, 27), (4, 36), (5, 45), (6, 18), (7, 0), (8, 9)])
                  ]
                    (CertTree.contra 70 [(0, 79), (1, 61), (2, 7), (3, 63), (4, 52), (5, 16), (6, 43), (7, 25), (8, 34)])))
                (CertTree.places [
                  (28, 6, [(0, 10), (1, 33), (2, 19), (3, 27), (4, 1), (5, 35), (7, 32), (8, 47)])
                ]
                  (CertTree.contra 37 [(0, 10), (1, 46), (2, 19), (3, 27), (4, 1), (5, 39), (6, 28), (7, 38), (8, 47)]))))))
        (CertTree.places [
          (2, 4, [(0, 10), (1, 11), (2, 19), (3, 20), (5, 1), (6, 18), (7, 38), (8, 9)]),
          (0, 7, [(0, 10), (1, 11), (2, 19), (3, 20), (4, 2), (5, 1), (6, 18), (8, 9)]),
          (65, 8, [(0, 29), (1, 11), (2, 56), (3, 20), (4, 2), (5, 67), (6, 69), (7, 38)]),
          (47, 5, [(0, 29), (1, 11), (2, 56), (3, 20), (4, 2), (6, 50), (7, 38), (8, 65)]),
          (55, 3, [(0, 10), (1, 46), (2, 19), (4, 59), (5, 1), (6, 57), (7, 62), (8, 65)])
        ]
          (CertTree.contra 73 [(0, 10), (1, 46), (2, 19), (3, 55), (4, 80), (5, 1), (6, 74), (7, 64), (8, 65)])))))

private def p40Rivals : List (Nat × List Nat) := [
  (10, [4, 0, 5, 7, 6, 1, 2, 3, 8, 7, 8, 1, 0, 2, 3, 4, 5, 6, 6, 2, 3, 4, 8, 5, 0, 7, 1, 3, 6, 0, 2, 4, 7, 1, 8, 5, 2, 4, 7, 5, 1, 8, 3, 6, 0, 5, 1, 8, 3, 0, 6, 7, 4, 2, 0, 5, 2, 6, 3, 4, 8, 1, 7, 8, 7, 4, 1, 5, 0, 6, 2, 3, 1, 3, 6, 8, 7, 2, 5, 0, 4]),
  (11, [4, 5, 1, 7, 6, 0, 2, 3, 8, 7, 0, 8, 1, 2, 3, 4, 5, 6, 6, 2, 3, 4, 8, 5, 0, 7, 1, 3, 6, 0, 2, 4, 7, 1, 8, 5, 2, 4, 7, 5, 1, 8, 3, 6, 0, 8, 1, 5, 0, 3, 6, 7, 4, 2, 5, 3, 2, 6, 0, 4, 8, 1, 7, 0, 7, 4, 8, 5, 1, 6, 2, 3, 1, 8, 6, 3, 7, 2, 5, 0, 4]),
  (13, [5, 6, 4, 7, 0, 1, 2, 8, 3, 7, 0, 1, 2, 8, 3, 4, 5, 6, 8, 2, 3, 4, 6, 5, 0, 7, 1, 2, 8, 0, 3, 4, 7, 1, 6, 5, 6, 4, 7, 5, 1, 8, 3, 2, 0, 3, 1, 5, 0, 2, 6, 7, 4, 8, 0, 5, 2, 6, 3, 4, 8, 1, 7, 4, 7, 8, 1, 5, 0, 6, 3, 2, 1, 3, 6, 8, 7, 2, 5, 0, 4]),
  (14, [5, 6, 4, 7, 0, 1, 3, 2, 8, 7, 0, 1, 3, 2, 8, 4, 5, 6, 8, 2, 3, 4, 6, 5, 0, 7, 1, 3, 8, 0, 2, 4, 7, 1, 6, 5, 6, 4, 7, 5, 1, 3, 2, 8, 0, 2, 1, 5, 0, 8, 6, 7, 4, 3, 0, 5, 2, 6, 3, 4, 8, 1, 7, 4, 7, 8, 1, 5, 0, 6, 3, 2, 1, 3, 6, 8, 7, 2, 5, 0, 4]),
  (15, [7, 6, 5, 0, 1, 8, 4, 3, 2, 4, 0, 1, 7, 2, 3, 8, 5, 6, 8, 2, 3, 4, 6, 5, 0, 7, 1, 2, 3, 0, 8, 4, 7, 1, 6, 5, 6, 4, 7, 5, 3, 1, 2, 8, 0, 5, 1, 8, 2, 0, 6, 7, 4, 3, 0, 5, 2, 6, 8, 4, 3, 1, 7, 3, 7, 4, 1, 5, 0, 6, 2, 8, 1, 8, 6, 3, 7, 2, 5, 0, 4]),
  (16, [7, 6, 4, 0, 1, 8, 2, 5, 3, 5, 0, 1, 7, 2, 3, 4, 8, 6, 8, 2, 3, 4, 6, 5, 0, 7, 1, 3, 8, 0, 2, 4, 7, 1, 6, 5, 6, 4, 7, 5, 8, 1, 3, 2, 0, 2, 1, 5, 3, 0, 6, 7, 4, 8, 0, 5, 2, 6, 3, 4, 8, 1, 7, 4, 7, 8, 1, 5, 0, 6, 3, 2, 1, 3, 6, 8, 7, 2, 5, 0, 4]),
  (17, [7, 4, 5, 0, 1, 8, 2, 3, 6, 6, 0, 1, 7, 2, 3, 4, 5, 8, 8, 2, 3, 4, 6, 5, 0, 7, 1, 2, 3, 0, 8, 4, 7, 1, 6, 5, 4, 6, 7, 5, 3, 1, 8, 2, 0, 5, 1, 8, 2, 0, 6, 7, 4, 3, 0, 5, 2, 6, 8, 4, 3, 1, 7, 3, 7, 4, 1, 5, 0, 6, 8, 2, 1, 8, 6, 3, 7, 2, 5, 0, 4]),
  (19, [7, 4, 5, 1, 6, 0, 2, 3, 8, 8, 0, 1, 7, 2, 3, 4, 5, 6, 2, 6, 3, 4, 8, 5, 0, 7, 1, 6, 3, 0, 2, 4, 7, 1, 8, 5, 4, 2, 7, 5, 1, 8, 3, 6, 0, 5, 1, 8, 0, 3, 6, 7, 4, 2, 3, 5, 2, 6, 0, 4, 8, 1, 7, 0, 7, 4, 8, 5, 1, 6, 2, 3, 1, 8, 6, 3, 7, 2, 5, 0, 4]),
  (20, [5, 6, 4, 7, 0, 1, 8, 2, 3, 7, 0, 1, 8, 2, 3, 4, 5, 6, 3, 2, 8, 4, 6, 5, 0, 7, 1, 8, 3, 0, 2, 4, 7, 1, 6, 5, 6, 4, 7, 5, 1, 8, 2, 3, 0, 2, 1, 5, 0, 3, 6, 7, 4, 8, 0, 5, 2, 6, 8, 4, 3, 1, 7, 4, 7, 3, 1, 5, 0, 6, 8, 2, 1, 8, 6, 3, 7, 2, 5, 0, 4]),
  (21, [7, 6, 5, 4, 1, 0, 2, 3, 8, 8, 0, 1, 7, 2, 3, 4, 5, 6, 4, 2, 3, 8, 6, 5, 0, 7, 1, 6, 3, 0, 2, 4, 7, 1, 8, 5, 2, 4, 7, 5, 8, 1, 3, 6, 0, 5, 1, 8, 0, 3, 6, 7, 4, 2, 3, 5, 2, 6, 0, 4, 8, 1, 7, 0, 7, 4, 1, 5, 8, 6, 2, 3, 1, 8, 6, 3, 7, 2, 5, 0, 4]),
  (23, [7, 6, 4, 0, 1, 5, 2, 8, 3, 8, 0, 1, 7, 2, 3, 4, 5, 6, 5, 2, 3, 4, 6, 8, 0, 7, 1, 3, 8, 0, 2, 4, 7, 1, 6, 5, 6, 4, 7, 5, 8, 1, 3, 2, 0, 2, 1, 5, 3, 0, 6, 7, 4, 8, 0, 5, 2, 6, 3, 4, 8, 1, 7, 4, 7, 8, 1, 5, 0, 6, 3, 2, 1, 3, 6, 8, 7, 2, 5, 0, 4]),
  (24, [5, 4, 8, 7, 6, 1, 0, 2, 3, 7, 0, 1, 8, 2, 3, 4, 5, 6, 6, 2, 3, 4, 0, 5, 8, 7, 1, 8, 3, 0, 2, 4, 7, 1, 6, 5, 4, 6, 7, 5, 1, 8, 2, 3, 0, 2, 1, 5, 0, 3, 6, 7, 4, 8, 0, 5, 2, 6, 8, 4, 3, 1, 7, 3, 7, 4, 1, 5, 0, 6, 8, 2, 1, 8, 6, 3, 7, 2, 5, 0, 4]),
  (25, [5, 6, 4, 0, 1, 8, 3, 7, 2, 8, 0, 1, 7, 2, 3, 4, 5, 6, 7, 2, 3, 4, 6, 5, 0, 8, 1, 3, 8, 0, 2, 4, 7, 1, 6, 5, 6, 4, 7, 5, 8, 1, 2, 3, 0, 2, 1, 5, 3, 0, 6, 7, 4, 8, 0, 5, 2, 6, 3, 4, 8, 1, 7, 4, 7, 8, 1, 5, 0, 6, 2, 3, 1, 3, 6, 8, 7, 2, 5, 0, 4]),
  (26, [4, 5, 8, 7, 6, 0, 2, 3, 1, 7, 0, 1, 8, 2, 3, 4, 5, 6, 6, 2, 3, 4, 1, 5, 0, 7, 8, 3, 6, 0, 2, 4, 7, 1, 8, 5, 2, 4, 7, 5, 8, 1, 3, 6, 0, 8, 1, 5, 0, 3, 6, 7, 4, 2, 5, 3, 2, 6, 0, 4, 8, 1, 7, 0, 7, 4, 1, 5, 8, 6, 2, 3, 1, 8, 6, 3, 7, 2, 5, 0, 4]),
  (29, [5, 6, 4, 7, 1, 0, 2, 8, 3, 7, 0, 1, 8, 2, 3, 4, 5, 6, 8, 2, 3, 4, 6, 5, 0, 7, 1, 2, 3, 8, 0, 4, 7, 1, 6, 5, 6, 4, 7, 5, 8, 1, 3, 2, 0, 0, 1, 5, 2, 3, 6, 7, 4, 8, 3, 5, 2, 6, 0, 4, 8, 1, 7, 4, 7, 0, 1, 5, 8, 6, 3, 2, 1, 8, 6, 3, 7, 2, 5, 0, 4]),
  (31, [6, 4, 5, 7, 1, 0, 2, 3, 8, 7, 0, 1, 8, 2, 3, 4, 5, 6, 8, 2, 3, 4, 6, 5, 0, 7, 1, 4, 3, 0, 2, 8, 7, 1, 6, 5, 2, 6, 7, 5, 4, 1, 3, 8, 0, 5, 1, 8, 0, 3, 6, 7, 4, 2, 3, 5, 2, 6, 0, 4, 8, 1, 7, 0, 7, 4, 1, 5, 8, 6, 2, 3, 1, 8, 6, 3, 7, 2, 5, 0, 4]),
  (32, [4, 6, 5, 0, 1, 7, 2, 3, 8, 7, 0, 1, 8, 2, 3, 4, 5, 6, 8, 2, 3, 4, 6, 5, 0, 7, 1, 2, 3, 0, 7, 4, 8, 1, 6, 5, 6, 4, 7, 5, 3, 1, 8, 2, 0, 5, 1, 8, 2, 0, 6, 7, 4, 3, 0, 5, 2, 6, 8, 4, 3, 1, 7, 3, 7, 4, 1, 5, 0, 6, 8, 2, 1, 8, 6, 3, 7, 2, 5, 0, 4]),
  (33, [4, 6, 5, 7, 1, 0, 2, 3, 8, 7, 0, 1, 8, 2, 3, 4, 5, 6, 8, 2, 3, 4, 6, 5, 0, 7, 1, 2, 3, 0, 1, 4, 7, 8, 6, 5, 6, 4, 7, 5, 3, 8, 1, 2, 0, 5, 1, 8, 2, 0, 6, 7, 4, 3, 0, 5, 2, 6, 8, 4, 3, 1, 7, 3, 7, 4, 0, 5, 1, 6, 8, 2, 1, 8, 6, 3, 7, 2, 5, 0, 4]),
  (35, [4, 6, 5, 7, 0, 1, 8, 2, 3, 7, 0, 1, 8, 2, 3, 4, 5, 6, 8, 2, 3, 4, 6, 5, 0, 7, 1, 5, 3, 0, 2, 4, 7, 1, 6, 8, 6, 4, 7, 5, 1, 8, 2, 3, 0, 2, 1, 8, 0, 3, 6, 7, 4, 5, 0, 5, 2, 6, 8, 4, 3, 1, 7, 3, 7, 4, 1, 5, 0, 6, 8, 2, 1, 8, 6, 3, 7, 2, 5, 0, 4]),
  (38, [4, 6, 5, 7, 1, 0, 2, 3, 8, 7, 0, 1, 8, 2, 3, 4, 5, 6, 8, 2, 3, 4, 6, 5, 0, 7, 1, 6, 3, 0, 2, 4, 7, 1, 8, 5, 2, 4, 8, 5, 3, 1, 7, 6, 0, 5, 1, 7, 0, 8, 6, 3, 4, 2, 3, 5, 2, 6, 0, 4, 8, 1, 7, 0, 7, 4, 1, 5, 8, 6, 2, 3, 1, 8, 6, 3, 7, 2, 5, 0, 4]),
  (39, [4, 6, 5, 7, 1, 0, 8, 3, 2, 7, 0, 1, 8, 2, 3, 4, 5, 6, 8, 2, 3, 4, 6, 5, 0, 7, 1, 6, 3, 0, 2, 4, 7, 1, 8, 5, 5, 4, 7, 1, 3, 8, 2, 6, 0, 2, 1, 8, 5, 0, 6, 7, 4, 3, 0, 5, 2, 6, 8, 4, 3, 1, 7, 3, 7, 4, 0, 5, 1, 6, 2, 8, 1, 8, 6, 3, 7, 2, 5, 0, 4]),
  (44, [7, 4, 5, 0, 6, 1, 2, 3, 8, 8, 0, 1, 7, 2, 3, 4, 5, 6, 6, 2, 3, 4, 8, 5, 0, 7, 1, 2, 3, 0, 8, 4, 7, 1, 6, 5, 4, 6, 7, 5, 1, 0, 3, 8, 2, 5, 1, 8, 2, 3, 6, 7, 4, 0, 3, 5, 2, 6, 0, 4, 8, 1, 7, 0, 7, 4, 1, 5, 8, 6, 2, 3, 1, 8, 6, 3, 7, 2, 5, 0, 4]),
  (46, [7, 4, 5, 1, 6, 0, 3, 2, 8, 8, 0, 1, 7, 2, 3, 4, 5, 6, 6, 2, 3, 4, 8, 5, 0, 7, 1, 3, 6, 0, 2, 4, 7, 1, 8, 5, 4, 1, 7, 5, 3, 8, 2, 6, 0, 2, 5, 8, 0, 1, 6, 7, 4, 3, 5, 3, 2, 6, 0, 4, 8, 1, 7, 0, 7, 4, 8, 5, 1, 6, 3, 2, 1, 8, 6, 3, 7, 2, 5, 0, 4]),
  (50, [7, 4, 5, 0, 1, 6, 3, 2, 8, 8, 0, 1, 7, 2, 3, 4, 5, 6, 6, 2, 3, 4, 8, 5, 0, 7, 1, 2, 3, 0, 8, 4, 7, 1, 6, 5, 4, 6, 7, 5, 3, 1, 2, 8, 0, 5, 1, 8, 2, 6, 0, 7, 4, 3, 3, 5, 2, 6, 0, 4, 8, 1, 7, 0, 7, 4, 1, 5, 8, 6, 3, 2, 1, 8, 6, 3, 7, 2, 5, 0, 4]),
  (52, [7, 4, 5, 0, 6, 1, 2, 3, 8, 8, 0, 1, 7, 2, 3, 4, 5, 6, 6, 2, 3, 4, 8, 5, 0, 7, 1, 3, 8, 0, 2, 4, 7, 1, 6, 5, 2, 6, 7, 5, 1, 8, 3, 4, 0, 5, 1, 4, 3, 0, 6, 7, 8, 2, 0, 5, 2, 6, 3, 4, 8, 1, 7, 4, 7, 8, 1, 5, 0, 6, 2, 3, 1, 3, 6, 8, 7, 2, 5, 0, 4]),
  (56, [6, 5, 4, 7, 0, 1, 8, 2, 3, 7, 0, 1, 8, 2, 3, 4, 5, 6, 8, 2, 3, 4, 6, 5, 0, 7, 1, 3, 6, 0, 2, 4, 7, 1, 8, 5, 2, 4, 7, 5, 1, 8, 3, 6, 0, 5, 1, 8, 0, 3, 6, 7, 4, 2, 0, 3, 5, 6, 8, 4, 2, 1, 7, 4, 7, 2, 1, 5, 0, 6, 3, 8, 1, 8, 6, 3, 7, 2, 5, 0, 4]),
  (57, [7, 4, 5, 6, 1, 0, 3, 2, 8, 8, 0, 1, 7, 2, 3, 4, 5, 6, 6, 2, 3, 4, 8, 5, 0, 7, 1, 2, 3, 0, 8, 4, 7, 1, 6, 5, 4, 6, 7, 5, 3, 1, 2, 8, 0, 5, 1, 8, 2, 0, 6, 7, 4, 3, 3, 5, 2, 0, 6, 4, 8, 1, 7, 0, 7, 4, 1, 5, 8, 6, 3, 2, 1, 8, 6, 3, 7, 2, 5, 0, 4]),
  (59, [7, 5, 4, 0, 6, 1, 2, 8, 3, 8, 0, 1, 7, 2, 3, 4, 5, 6, 6, 2, 3, 4, 8, 5, 0, 7, 1, 2, 8, 0, 3, 4, 7, 1, 6, 5, 4, 6, 7, 5, 1, 8, 3, 2, 0, 3, 1, 5, 2, 0, 6, 7, 4, 8, 5, 4, 2, 6, 3, 0, 8, 1, 7, 0, 7, 8, 1, 5, 4, 6, 3, 2, 1, 3, 6, 8, 7, 2, 5, 0, 4]),
  (61, [7, 4, 5, 1, 6, 0, 2, 3, 8, 8, 0, 1, 7, 2, 3, 4, 5, 6, 6, 2, 3, 4, 8, 5, 0, 7, 1, 2, 3, 0, 8, 4, 7, 1, 6, 5, 4, 6, 7, 5, 3, 1, 8, 2, 0, 5, 1, 8, 2, 0, 6, 7, 4, 3, 0, 5, 2, 6, 1, 4, 3, 8, 7, 3, 7, 4, 0, 5, 8, 6, 1, 2, 1, 8, 6, 3, 7, 2, 5, 0, 4]),
  (62, [4, 6, 5, 7, 0, 1, 8, 3, 2, 7, 0, 1, 8, 2, 3, 4, 5, 6, 8, 2, 3, 4, 6, 5, 0, 7, 1, 6, 3, 0, 2, 4, 7, 1, 8, 5, 2, 4, 7, 5, 1, 8, 3, 6, 0, 5, 1, 8, 0, 3, 6, 2, 4, 7, 0, 5, 2, 6, 8, 4, 7, 1, 3, 3, 7, 4, 1, 5, 0, 6, 2, 8, 1, 8, 6, 3, 7, 2, 5, 0, 4]),
  (64, [5, 7, 4, 0, 6, 1, 2, 8, 3, 8, 0, 1, 7, 2, 3, 4, 5, 6, 6, 2, 3, 4, 8, 5, 0, 7, 1, 2, 8, 0, 3, 4, 7, 1, 6, 5, 4, 6, 7, 5, 1, 8, 3, 2, 0, 3, 1, 5, 2, 0, 6, 7, 4, 8, 0, 5, 2, 6, 3, 4, 8, 1, 7, 7, 4, 8, 1, 5, 0, 6, 3, 2, 1, 3, 6, 8, 7, 2, 5, 0, 4]),
  (67, [6, 5, 4, 7, 0, 1, 2, 3, 8, 7, 0, 1, 8, 2, 3, 4, 5, 6, 8, 2, 3, 4, 6, 5, 0, 7, 1, 3, 6, 0, 2, 4, 7, 1, 8, 5, 2, 4, 7, 5, 1, 8, 3, 6, 0, 5, 1, 8, 0, 3, 6, 7, 4, 2, 0, 3, 2, 6, 5, 4, 8, 1, 7, 4, 7, 5, 1, 8, 0, 6, 2, 3, 1, 8, 6, 3, 7, 2, 5, 0, 4]),
  (69, [4, 6, 5, 7, 0, 1, 8, 2, 3, 7, 0, 1, 8, 2, 3, 4, 5, 6, 8, 2, 3, 4, 6, 5, 0, 7, 1, 6, 3, 0, 2, 4, 7, 1, 8, 5, 2, 4, 7, 5, 1, 8, 6, 3, 0, 5, 1, 8, 0, 3, 6, 7, 4, 2, 0, 5, 2, 6, 8, 4, 3, 1, 7, 3, 7, 4, 1, 5, 0, 2, 6, 8, 1, 8, 6, 3, 7, 2, 5, 0, 4]),
  (72, [4, 6, 5, 7, 1, 0, 2, 3, 8, 7, 0, 1, 8, 2, 3, 4, 5, 6, 8, 2, 3, 4, 6, 5, 0, 7, 1, 6, 3, 0, 2, 4, 7, 1, 8, 5, 2, 4, 7, 5, 8, 1, 3, 6, 0, 5, 1, 8, 3, 0, 6, 7, 4, 2, 0, 5, 2, 6, 3, 4, 8, 1, 7, 1, 7, 4, 0, 5, 8, 6, 2, 3, 3, 8, 6, 1, 7, 2, 5, 0, 4]),
  (74, [5, 4, 6, 7, 0, 1, 8, 2, 3, 7, 0, 1, 8, 2, 3, 4, 5, 6, 8, 2, 3, 4, 6, 5, 0, 7, 1, 6, 8, 0, 2, 4, 7, 1, 3, 5, 4, 3, 7, 5, 1, 8, 2, 6, 0, 2, 1, 5, 0, 3, 6, 7, 4, 8, 0, 5, 2, 6, 8, 4, 3, 1, 7, 3, 7, 4, 1, 5, 0, 6, 8, 2, 1, 6, 8, 3, 7, 2, 5, 0, 4]),
  (76, [5, 6, 4, 0, 7, 1, 2, 8, 3, 7, 0, 1, 8, 2, 3, 4, 5, 6, 8, 2, 3, 4, 6, 5, 0, 7, 1, 3, 8, 0, 2, 4, 7, 1, 6, 5, 6, 4, 7, 5, 1, 8, 3, 2, 0, 2, 1, 5, 3, 0, 6, 7, 4, 8, 0, 5, 2, 6, 3, 4, 8, 1, 7, 4, 7, 8, 1, 5, 0, 6, 3, 2, 1, 3, 6, 7, 8, 2, 5, 0, 4]),
  (77, [5, 6, 4, 7, 0, 1, 2, 3, 8, 7, 0, 1, 8, 2, 3, 4, 5, 6, 8, 2, 3, 4, 6, 5, 0, 7, 1, 2, 8, 0, 3, 4, 7, 1, 6, 5, 6, 4, 7, 5, 1, 2, 3, 8, 0, 3, 1, 5, 0, 8, 6, 7, 4, 2, 0, 5, 2, 6, 3, 4, 8, 1, 7, 4, 7, 8, 1, 5, 0, 6, 2, 3, 1, 3, 6, 2, 7, 8, 5, 0, 4]),
  (78, [5, 6, 4, 7, 0, 1, 2, 8, 3, 7, 0, 1, 8, 2, 3, 4, 5, 6, 8, 2, 3, 4, 6, 5, 0, 7, 1, 3, 8, 0, 2, 4, 7, 1, 6, 5, 6, 4, 7, 5, 1, 8, 3, 2, 0, 2, 1, 5, 0, 3, 6, 7, 4, 8, 0, 3, 2, 6, 8, 4, 5, 1, 7, 4, 7, 8, 1, 5, 0, 6, 3, 2, 1, 5, 6, 3, 7, 2, 8, 0, 4]),
  (79, [6, 4, 5, 7, 1, 0, 3, 2, 8, 7, 0, 1, 8, 2, 3, 4, 5, 6, 8, 2, 3, 4, 6, 5, 0, 7, 1, 2, 6, 0, 3, 4, 7, 1, 8, 5, 4, 3, 7, 5, 8, 1, 2, 6, 0, 5, 1, 8, 2, 0, 6, 7, 4, 3, 0, 5, 2, 6, 3, 4, 8, 1, 7, 3, 7, 4, 1, 5, 8, 6, 0, 2, 1, 8, 6, 0, 7, 2, 5, 3, 4]),
  (80, [7, 5, 4, 1, 6, 0, 3, 8, 2, 8, 0, 1, 7, 2, 3, 4, 5, 6, 6, 2, 3, 4, 8, 5, 0, 7, 1, 3, 8, 0, 2, 4, 7, 1, 6, 5, 4, 6, 7, 5, 1, 8, 2, 3, 0, 2, 1, 5, 0, 3, 6, 7, 4, 8, 5, 3, 2, 6, 0, 4, 8, 1, 7, 0, 7, 8, 3, 5, 1, 6, 2, 4, 1, 4, 6, 8, 7, 2, 5, 0, 3])
]


private def checkRivalRange (lo hi : Nat) : Bool :=
  (List.range (hi - lo)).all fun k =>
    let pos := lo + k
    p40List.getD pos 9 >= 9 ||
      p40Rivals.any fun rv => rv.1 == pos && checkRival p40List sol0List pos rv.2

private lemma p40_solves : checkSolves p40List sol0List = true := by decide
private lemma p40_sol0_grid : checkGrid sol0List = true := by decide
private lemma p40_unique_cert : checkTree sol0List p40List p40Cert = true := by decide
private lemma p40_rivals_0 : checkRivalRange 0 21 = true := by decide
private lemma p40_rivals_1 : checkRivalRange 21 41 = true := by decide
private lemma p40_rivals_2 : checkRivalRange 41 61 = true := by decide
private lemma p40_rivals_3 : checkRivalRange 61 81 = true := by decide
private lemma p40_rivals_ok : checkAllRivals p40List sol0List p40Rivals = true := by
  simp only [checkAllRivals, List.all_eq_true, List.mem_range]
  intro pos hpos
  have hcheck : ∀ lo hi, checkRivalRange lo hi = true → lo ≤ pos → pos < hi →
      (p40List.getD pos 9 >= 9 ||
        p40Rivals.any fun rv => rv.1 == pos && checkRival p40List sol0List pos rv.2) = true := by
    intro lo hi hr hlo hhi
    simp only [checkRivalRange, List.all_eq_true, List.mem_range] at hr
    have h := hr (pos - lo) (by omega)
    have heq : lo + (pos - lo) = pos := by omega
    simpa only [heq] using h
  by_cases h1 : pos < 21
  · exact hcheck 0 21 p40_rivals_0 (by omega) h1
  · by_cases h2 : pos < 41
    · exact hcheck 21 41 p40_rivals_1 (by omega) h2
    · by_cases h3 : pos < 61
      · exact hcheck 41 61 p40_rivals_2 (by omega) h3
      · exact hcheck 61 81 p40_rivals_3 (by omega) hpos
private lemma p40_len : p40List.length = 81 := by decide
private lemma p40_givens : givens (listToPuzzle p40List) = 40 := by decide

private theorem exists_minimal_40 : ∃ P : Puzzle, IsMinimal P ∧ givens P = 40 := by
  refine ⟨listToPuzzle p40List, ⟨?_, ?_⟩, p40_givens⟩
  · refine ⟨listToBoard sol0List, checkSolves_sound p40_solves, fun b hb => ?_⟩
    have hag := checkTree_sound hb.1 p40_len (agrees_of_solves hb) p40_unique_cert
    obtain ⟨_, hsol_lt⟩ := checkGrid_sound p40_sol0_grid
    have hsol_len : sol0List.length = 81 := checkGrid_length p40_sol0_grid
    funext r c
    apply Fin.ext
    have hi : 9 * r.val + c.val < 81 := by omega
    have hr : (9 * r.val + c.val) / 9 = r.val := by omega
    have hc : (9 * r.val + c.val) % 9 = c.val := by omega
    have h1 := hag (9 * r.val + c.val) hi (hsol_lt _ hi)
    have hrc_eq : b ⟨(9 * r.val + c.val) / 9, by omega⟩ ⟨(9 * r.val + c.val) % 9, by omega⟩ =
        b r c := by congr 1 <;> exact Fin.ext (by omega)
    rw [hrc_eq] at h1
    have hs0 : sol0List.getD (9 * r.val + c.val) 0 = sol0List.getD (9 * r.val + c.val) 9 := by
      simp [List.getD_eq_getElem?_getD, hsol_len, hi]
    simp only [listToBoard, hs0, Nat.mod_eq_of_lt (hsol_lt _ hi)]
    exact h1
  · intro r c hne
    have hlt : p40List.getD (9 * r.val + c.val) 9 < 9 := by
      by_contra hge
      apply hne
      simp only [listToPuzzle, dif_neg hge]
    have hi : 9 * r.val + c.val < 81 := by omega
    have hall := p40_rivals_ok
    simp only [checkAllRivals, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hall
    rcases hall (9 * r.val + c.val) hi with hge | ⟨rv, _, _, hcr⟩
    · omega
    · obtain ⟨hne_b, hsol_rm⟩ := checkRival_sound p40_sol0_grid hcr
      have hsol0 : Solves (remove (listToPuzzle p40List) r c) (listToBoard sol0List) := by
        have h0 := checkSolves_sound p40_solves
        refine ⟨h0.1, fun r' c' d hp => ?_⟩
        by_cases hrc : r' = r ∧ c' = c
        · simp [remove, hrc] at hp
        · simp only [remove, if_neg hrc] at hp
          exact h0.2 r' c' d hp
      have hrm_eq : remove (listToPuzzle p40List)
          ⟨(9 * r.val + c.val) / 9, by omega⟩ ⟨(9 * r.val + c.val) % 9, by omega⟩ =
          remove (listToPuzzle p40List) r c := by
        congr 1
        · exact Fin.ext (by change (9 * r.val + c.val) / 9 = r.val; omega)
        · exact Fin.ext (by change (9 * r.val + c.val) % 9 = c.val; omega)
      rw [hrm_eq] at hsol_rm
      exact ⟨listToBoard sol0List, listToBoard rv.2, hne_b.symm, hsol0, hsol_rm⟩

-- ============================================================================
-- Part 2: Sudoku Structure Lemmas, Digit Cap (<= 6), Missing-Digit Bound
-- ============================================================================

private def digitGivens (P : Puzzle) (d : Fin 9) : ℕ :=
  (Finset.univ.filter fun x : Fin 9 × Fin 9 => P x.1 x.2 = some d).card

private lemma sum_digitGivens (P : Puzzle) : ∑ d : Fin 9, digitGivens P d = givens P := by
  unfold digitGivens givens
  rw [← Finset.card_biUnion]
  · congr 1
    ext ⟨r, c⟩
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    cases h : P r c with
    | none => simp
    | some d => exact ⟨fun _ => rfl, fun _ => ⟨d, rfl⟩⟩
  · intro d₁ _ d₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne (Option.some.inj (h1.symm.trans h2))

private lemma row_exists_digit {b : Board} (hb : IsSudokuGrid b) (r d : Fin 9) :
    ∃! c : Fin 9, b r c = d := by
  have hinj : Function.Injective (fun c : Fin 9 => b r c) := fun _ _ h => hb.1 r _ _ h
  have hbij := (Finite.injective_iff_bijective.mp hinj)
  obtain ⟨c, hc⟩ := hbij.2 d
  exact ⟨c, hc, fun c' hc' => hinj (hc'.trans hc.symm)⟩

private lemma col_exists_digit {b : Board} (hb : IsSudokuGrid b) (c d : Fin 9) :
    ∃! r : Fin 9, b r c = d := by
  have hinj : Function.Injective (fun r : Fin 9 => b r c) := fun _ _ h => hb.2.1 _ _ c h
  have hbij := (Finite.injective_iff_bijective.mp hinj)
  obtain ⟨r, hr⟩ := hbij.2 d
  exact ⟨r, hr, fun r' hr' => hinj (hr'.trans hr.symm)⟩

private lemma box_exists_digit {b : Board} (hb : IsSudokuGrid b) (br bc : Fin 3) (d : Fin 9) :
    ∃! rc : Fin 3 × Fin 3,
      b ⟨3 * br.val + rc.1.val, by omega⟩ ⟨3 * bc.val + rc.2.val, by omega⟩ = d := by
  let f : Fin 3 × Fin 3 → Fin 9 :=
    fun rc => b ⟨3 * br.val + rc.1.val, by omega⟩ ⟨3 * bc.val + rc.2.val, by omega⟩
  have hinj : Function.Injective f := by
    intro a a' h
    have hrc := hb.2.2 ⟨3 * br.val + a.1.val, by omega⟩ ⟨3 * bc.val + a.2.val, by omega⟩
      ⟨3 * br.val + a'.1.val, by omega⟩ ⟨3 * bc.val + a'.2.val, by omega⟩
      (by simp only; omega) (by simp only; omega) h
    have h1 := congrArg Fin.val hrc.1
    have h2 := congrArg Fin.val hrc.2
    simp only at h1 h2
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have hcard : Fintype.card (Fin 3 × Fin 3) = Fintype.card (Fin 9) := by decide
  have hbij := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩
  obtain ⟨rc, hrc⟩ := hbij.2 d
  exact ⟨rc, hrc, fun rc' hrc' => hinj (hrc'.trans hrc.symm)⟩

private lemma rival_diff_at_removed {P : Puzzle} {b : Board} (hmin : IsMinimal P)
    (hb : Solves P b) (r c : Fin 9) (hg : P r c ≠ none) :
    ∃ b' : Board, Solves (remove P r c) b' ∧ b' r c ≠ b r c := by
  obtain ⟨b₁, b₂, hne, hs1, hs2⟩ := hmin.2 r c hg
  have huniq : ∀ x : Board, Solves P x → x = b := by
    intro x hx
    obtain ⟨b0, _, hb0⟩ := hmin.1
    exact (hb0 x hx).trans (hb0 b hb).symm
  have hstep : ∀ x : Board, Solves (remove P r c) x → x ≠ b → x r c ≠ b r c := by
    intro x hx hxne hsame
    apply hxne
    apply huniq x
    refine ⟨hx.1, fun r' c' d hp => ?_⟩
    by_cases hrc : r' = r ∧ c' = c
    · rcases hrc with ⟨rfl, rfl⟩
      rw [hsame]
      exact hb.2 r' c' d hp
    · exact hx.2 r' c' d (by simp [remove, hrc, hp])
  by_cases h1 : b₁ = b
  · subst h1
    exact ⟨b₂, hs2, hstep b₂ hs2 hne.symm⟩
  · exact ⟨b₁, hs1, hstep b₁ hs1 h1⟩

private lemma digitGivens_le_six {P : Puzzle} (hmin : IsMinimal P) (d : Fin 9) :
    digitGivens P d ≤ 6 := by
  obtain ⟨b, hb, _⟩ := hmin.1
  by_contra hgt
  push Not at hgt
  -- Boxes containing a given of digit d
  let givenBoxes : Finset (Fin 3 × Fin 3) :=
    Finset.univ.filter fun box =>
      ∃ r c : Fin 9, r.val / 3 = box.1.val ∧ c.val / 3 = box.2.val ∧ P r c = some d
  have hcard_ge : 7 ≤ givenBoxes.card := by
    have hle : digitGivens P d ≤ givenBoxes.card := by
      unfold digitGivens
      refine Finset.card_le_card_of_injOn
        (fun x : Fin 9 × Fin 9 => (⟨x.1.val / 3, by omega⟩, ⟨x.2.val / 3, by omega⟩)) ?_ ?_
      · intro x hx
        simp only [givenBoxes, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact ⟨x.1, x.2, rfl, rfl, hx⟩
      · intro x hx y hy heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
        have h1 : x.1.val / 3 = y.1.val / 3 := congrArg (fun p : Fin 3 × Fin 3 => p.1.val) heq
        have h2 : x.2.val / 3 = y.2.val / 3 := congrArg (fun p : Fin 3 × Fin 3 => p.2.val) heq
        have hbx : b x.1 x.2 = d := hb.2 x.1 x.2 d hx
        have hby : b y.1 y.2 = d := hb.2 y.1 y.2 d hy
        have hrc := hb.1.2.2 x.1 x.2 y.1 y.2 h1 h2 (hbx.trans hby.symm)
        exact Prod.ext hrc.1 hrc.2
    omega
  let missBoxes : Finset (Fin 3 × Fin 3) := Finset.univ \ givenBoxes
  have hmiss_card : missBoxes.card ≤ 2 := by
    have htot : givenBoxes.card + missBoxes.card = 9 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _)]
      have : (Finset.univ : Finset (Fin 3 × Fin 3)).card = 9 := by decide
      have : givenBoxes.card ≤ 9 := by
        calc givenBoxes.card ≤ (Finset.univ : Finset (Fin 3 × Fin 3)).card :=
              Finset.card_le_univ _
          _ = 9 := by decide
      omega
    omega
  have hband : ∃ br₀ : Fin 3, ∀ bc : Fin 3, (br₀, bc) ∈ givenBoxes := by
    by_contra hno
    push Not at hno
    have hge3 : 3 ≤ missBoxes.card := by
      have : (Finset.univ : Finset (Fin 3)).card ≤ (missBoxes.image Prod.fst).card := by
        refine Finset.card_le_card (fun br _ => ?_)
        obtain ⟨bc, hbc⟩ := hno br
        exact Finset.mem_image.mpr ⟨(br, bc), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hbc⟩, rfl⟩
      have h3 : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
      exact le_trans (h3 ▸ this) Finset.card_image_le
    omega
  have hstack : ∃ bc₀ : Fin 3, ∀ br : Fin 3, (br, bc₀) ∈ givenBoxes := by
    by_contra hno
    push Not at hno
    have hge3 : 3 ≤ missBoxes.card := by
      have : (Finset.univ : Finset (Fin 3)).card ≤ (missBoxes.image Prod.snd).card := by
        refine Finset.card_le_card (fun bc _ => ?_)
        obtain ⟨br, hbr⟩ := hno bc
        exact Finset.mem_image.mpr ⟨(br, bc), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hbr⟩, rfl⟩
      have h3 : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
      exact le_trans (h3 ▸ this) Finset.card_image_le
    omega
  obtain ⟨br₀, hbr₀⟩ := hband
  obtain ⟨bc₀, hbc₀⟩ := hstack
  have hbox0 : (br₀, bc₀) ∈ givenBoxes := hbr₀ bc₀
  simp only [givenBoxes, Finset.mem_filter, Finset.mem_univ, true_and] at hbox0
  obtain ⟨r₀, c₀, hr₀, hc₀, hp₀⟩ := hbox0
  have hb₀ : b r₀ c₀ = d := hb.2 r₀ c₀ d hp₀
  obtain ⟨b', hb', hdiff⟩ := rival_diff_at_removed hmin hb r₀ c₀ (by simp [hp₀])
  obtain ⟨rc₁, hrc₁, _⟩ := box_exists_digit hb'.1 br₀ bc₀ d
  let r₁ : Fin 9 := ⟨3 * br₀.val + rc₁.1.val, by omega⟩
  let c₁ : Fin 9 := ⟨3 * bc₀.val + rc₁.2.val, by omega⟩
  have hbr₁ : r₁.val / 3 = br₀.val := by simp only [r₁]; omega
  have hbc₁ : c₁.val / 3 = bc₀.val := by simp only [c₁]; omega
  have hb'₁ : b' r₁ c₁ = d := hrc₁
  have hr_eq : r₁ = r₀ := by
    by_contra hrne
    obtain ⟨c₂, hc₂, _⟩ := row_exists_digit hb.1 r₁ d
    have hbc₂_ne : c₂.val / 3 ≠ bc₀.val := by
      intro hsame
      have hrc := hb.1.2.2 r₁ c₂ r₀ c₀ (hbr₁.trans hr₀.symm) (hsame.trans hc₀.symm)
        (hc₂.trans hb₀.symm)
      exact hrne hrc.1
    have hbox2 := hbr₀ ⟨c₂.val / 3, by omega⟩
    simp only [givenBoxes, Finset.mem_filter, Finset.mem_univ, true_and] at hbox2
    obtain ⟨r₂, c₂', hr₂, hc₂', hp₂⟩ := hbox2
    have hrc2 := hb.1.2.2 r₁ c₂ r₂ c₂' (hbr₁.trans hr₂.symm) (by omega)
      (hc₂.trans (hb.2 r₂ c₂' d hp₂).symm)
    have hp_r1c2 : P r₁ c₂ = some d := by rw [hrc2.1, hrc2.2]; exact hp₂
    have hb'2 : b' r₁ c₂ = d := hb'.2 r₁ c₂ d (by simp [remove, hrne, hp_r1c2])
    have hc_eq := hb'.1.1 r₁ c₁ c₂ (hb'₁.trans hb'2.symm)
    exact hbc₂_ne (hc_eq ▸ hbc₁)
  have hc_eq : c₁ = c₀ := by
    by_contra hcne
    obtain ⟨r₂, hr₂, _⟩ := col_exists_digit hb.1 c₁ d
    have hbr₂_ne : r₂.val / 3 ≠ br₀.val := by
      intro hsame
      have hrc := hb.1.2.2 r₂ c₁ r₀ c₀ (hsame.trans hr₀.symm) (hbc₁.trans hc₀.symm)
        (hr₂.trans hb₀.symm)
      exact hcne hrc.2
    have hbox2 := hbc₀ ⟨r₂.val / 3, by omega⟩
    simp only [givenBoxes, Finset.mem_filter, Finset.mem_univ, true_and] at hbox2
    obtain ⟨r₂', c₂, hr₂', hc₂, hp₂⟩ := hbox2
    have hrc2 := hb.1.2.2 r₂ c₁ r₂' c₂ (by omega) (hbc₁.trans hc₂.symm)
      (hr₂.trans (hb.2 r₂' c₂ d hp₂).symm)
    have hp_r2c1 : P r₂ c₁ = some d := by rw [hrc2.1, hrc2.2]; exact hp₂
    have hb'2 : b' r₂ c₁ = d := hb'.2 r₂ c₁ d (by simp [remove, hcne, hp_r2c1])
    have hr_eq' := hb'.1.2.1 r₁ r₂ c₁ (hb'₁.trans hb'2.symm)
    exact hbr₂_ne (hr_eq' ▸ hbr₁)
  rw [hr_eq, hc_eq] at hb'₁
  exact hdiff (hb'₁.trans hb₀.symm)

private lemma at_most_one_missing_digit {P : Puzzle} (hmin : IsMinimal P)
    {d₁ d₂ : Fin 9} (hne : d₁ ≠ d₂) (h1 : digitGivens P d₁ = 0) (h2 : digitGivens P d₂ = 0) :
    False := by
  obtain ⟨b, hb, huniq⟩ := hmin.1
  let σ : Equiv.Perm (Fin 9) := Equiv.swap d₁ d₂
  let b' : Board := fun r c => σ (b r c)
  have hb'_grid : IsSudokuGrid b' :=
    ⟨fun r c c' h => hb.1.1 r c c' (σ.injective h),
     fun r r' c h => hb.1.2.1 r r' c (σ.injective h),
     fun r c r' c' h1' h2' h => hb.1.2.2 r c r' c' h1' h2' (σ.injective h)⟩
  have hno1 : ∀ r c, P r c ≠ some d₁ := by
    intro r c hp
    have hpos : 0 < digitGivens P d₁ :=
      Finset.card_pos.mpr ⟨(r, c), by simp [hp]⟩
    omega
  have hno2 : ∀ r c, P r c ≠ some d₂ := by
    intro r c hp
    have hpos : 0 < digitGivens P d₂ :=
      Finset.card_pos.mpr ⟨(r, c), by simp [hp]⟩
    omega
  have hb'_solves : Solves P b' := by
    refine ⟨hb'_grid, fun r c d hp => ?_⟩
    have hd1 : d ≠ d₁ := fun h => hno1 r c (h ▸ hp)
    have hd2 : d ≠ d₂ := fun h => hno2 r c (h ▸ hp)
    show σ (b r c) = d
    rw [hb.2 r c d hp]
    exact Equiv.swap_apply_of_ne_of_ne hd1 hd2
  have heq : b' = b := huniq b' hb'_solves
  obtain ⟨c, hc, _⟩ := row_exists_digit hb.1 0 d₁
  have hcell : b' 0 c = b 0 c := congrArg (fun B : Board => B 0 c) heq
  change σ (b 0 c) = b 0 c at hcell
  rw [hc] at hcell
  have hswap : σ d₁ = d₂ := Equiv.swap_apply_left d₁ d₂
  exact hne (hcell.symm.trans hswap)

-- ============================================================================
-- Part 3: Sharp Unconditional Upper Bound (givens P <= 50)
-- ============================================================================

private theorem givens_le_fifty {P : Puzzle} (hmin : IsMinimal P) : givens P ≤ 50 := by
  classical
  obtain ⟨b, hb, _⟩ := hmin.1
  let givenSet : Finset (Fin 9 × Fin 9) :=
    Finset.univ.filter fun x : Fin 9 × Fin 9 => (P x.1 x.2).isSome = true
  have hgivens_eq : givens P = givenSet.card := rfl
  -- Choose a rival board for each given cell
  have hriv : ∀ x : Fin 9 × Fin 9, x ∈ givenSet →
      ∃ b' : Board, Solves (remove P x.1 x.2) b' ∧ b' x.1 x.2 ≠ b x.1 x.2 := by
    intro x hx
    simp only [givenSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Option.isSome_iff_ne_none] at hx
    exact rival_diff_at_removed hmin hb x.1 x.2 hx
  let targetDigit : Fin 9 × Fin 9 → Fin 9 := fun x =>
    if hx : x ∈ givenSet then (Classical.choose (hriv x hx)) x.1 x.2 else 0
  let T : Fin 9 → Finset (Fin 9 × Fin 9) := fun d =>
    givenSet.filter fun x => targetDigit x = d
  have hsum_T : ∑ d : Fin 9, (T d).card = givens P := by
    rw [hgivens_eq, ← Finset.card_biUnion]
    · congr 1
      ext x
      simp only [T, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun ⟨_, hx, _⟩ => hx, fun hx => ⟨targetDigit x, hx, rfl⟩⟩
    · intro d₁ _ d₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x h1 h2
      simp only [T, Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  -- Per-digit residual grid bound: |T d| <= t^2 - 2*t where t = 9 - digitGivens P d >= 3
  have hT_bound : ∀ d : Fin 9,
      let t := 9 - digitGivens P d
      (T d).card + 2 * t ≤ t * t := by
    intro d
    let k := digitGivens P d
    let t := 9 - k
    have hk6 : k ≤ 6 := digitGivens_le_six hmin d
    have ht3 : 3 ≤ t := by omega
    let Gd : Finset (Fin 9 × Fin 9) :=
      Finset.univ.filter fun x : Fin 9 × Fin 9 => P x.1 x.2 = some d
    have hGd_card : Gd.card = k := rfl
    let Rd : Finset (Fin 9) := Finset.univ.filter fun r : Fin 9 => ∀ c : Fin 9, P r c ≠ some d
    let Cd : Finset (Fin 9) := Finset.univ.filter fun c : Fin 9 => ∀ r : Fin 9, P r c ≠ some d
    have hRd_card : Rd.card = t := by
      have hcomp : (Finset.univ \ Rd).card = k := by
        rw [← hGd_card]
        refine Finset.card_bij (fun r _ => (r, Classical.choose (row_exists_digit hb.1 r d)))
          ?_ ?_ ?_
        · intro r hr
          simp only [Rd, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and,
            not_forall, not_not] at hr
          obtain ⟨c, hc⟩ := hr
          have hbc : b r c = d := hb.2 r c d hc
          have hch := Classical.choose_spec (row_exists_digit hb.1 r d)
          have hceq : Classical.choose (row_exists_digit hb.1 r d) = c :=
            (hch.2 c hbc).symm
          simp only [Gd, Finset.mem_filter, Finset.mem_univ, true_and, hceq, hc]
        · intro r₁ _ r₂ _ heq
          exact congrArg Prod.fst heq
        · intro x hx
          simp only [Gd, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          have hbx : b x.1 x.2 = d := hb.2 x.1 x.2 d hx
          have hch := Classical.choose_spec (row_exists_digit hb.1 x.1 d)
          refine ⟨x.1, ?_, Prod.ext rfl (hch.2 x.2 hbx).symm⟩
          simp only [Rd, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and,
            not_forall, not_not]
          exact ⟨x.2, hx⟩
      have htot : Rd.card + (Finset.univ \ Rd).card = 9 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _)]
        have h9 : (Finset.univ : Finset (Fin 9)).card = 9 := by decide
        have hle : Rd.card ≤ 9 := le_trans (Finset.card_le_univ Rd) (le_of_eq h9)
        omega
      omega
    have hCd_card : Cd.card = t := by
      have hcomp : (Finset.univ \ Cd).card = k := by
        rw [← hGd_card]
        refine Finset.card_bij (fun c _ => (Classical.choose (col_exists_digit hb.1 c d), c))
          ?_ ?_ ?_
        · intro c hc
          simp only [Cd, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and,
            not_forall, not_not] at hc
          obtain ⟨r, hr⟩ := hc
          have hbr : b r c = d := hb.2 r c d hr
          have hch := Classical.choose_spec (col_exists_digit hb.1 c d)
          have hreq : Classical.choose (col_exists_digit hb.1 c d) = r :=
            (hch.2 r hbr).symm
          simp only [Gd, Finset.mem_filter, Finset.mem_univ, true_and, hreq, hr]
        · intro c₁ _ c₂ _ heq
          exact congrArg Prod.snd heq
        · intro x hx
          simp only [Gd, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          have hbx : b x.1 x.2 = d := hb.2 x.1 x.2 d hx
          have hch := Classical.choose_spec (col_exists_digit hb.1 x.2 d)
          refine ⟨x.2, ?_, Prod.ext (hch.2 x.1 hbx).symm rfl⟩
          simp only [Cd, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and,
            not_forall, not_not]
          exact ⟨x.1, hx⟩
      have htot : Cd.card + (Finset.univ \ Cd).card = 9 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _)]
        have h9 : (Finset.univ : Finset (Fin 9)).card = 9 := by decide
        have hle : Cd.card ≤ 9 := le_trans (Finset.card_le_univ Cd) (le_of_eq h9)
        omega
      omega
    let Od : Finset (Fin 9 × Fin 9) := (Rd ×ˢ Cd).filter fun x => b x.1 x.2 = d
    have hOd_card : Od.card = t := by
      rw [← hRd_card]
      refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
      · intro x hx
        simp only [Od, Finset.mem_filter, Finset.mem_product] at hx
        exact hx.1.1
      · intro x hx y hy hfst
        simp only [Od, Finset.mem_filter, Finset.mem_product] at hx hy
        have h1 : x.1 = y.1 := hfst
        rw [h1] at hx
        exact Prod.ext h1 (hb.1.1 y.1 x.2 y.2 (hx.2.trans hy.2.symm))
      · intro r hr
        obtain ⟨c, hbc, _⟩ := row_exists_digit hb.1 r d
        have hc_mem : c ∈ Cd := by
          simp only [Cd, Finset.mem_filter, Finset.mem_univ, true_and]
          intro r' hp
          have hbr' : b r' c = d := hb.2 r' c d hp
          have hreq : r' = r := hb.1.2.1 r' r c (hbr'.trans hbc.symm)
          simp only [Rd, Finset.mem_filter, Finset.mem_univ, true_and] at hr
          exact hr c (hreq ▸ hp)
        exact ⟨(r, c), by simp [Od, hr, hc_mem, hbc], rfl⟩
    have hT_sub : T d ⊆ Rd ×ˢ Cd := by
      intro x hx
      simp only [T, Finset.mem_filter] at hx
      obtain ⟨hxg, htd⟩ := hx
      have hspec := Classical.choose_spec (hriv x hxg)
      have hb'x : Classical.choose (hriv x hxg) x.1 x.2 = d := by
        simp only [targetDigit, dif_pos hxg] at htd
        exact htd
      have hbx_ne : b x.1 x.2 ≠ d := fun h => hspec.2 (hb'x.trans h.symm)
      simp only [Finset.mem_product, Rd, Cd, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun c hp => ?_, fun r hp => ?_⟩
      · have hne_c : c ≠ x.2 := fun h => hbx_ne (hb.2 x.1 x.2 d (h ▸ hp))
        have hb'c := hspec.1.2 x.1 c d (by simp [remove, hne_c, hp])
        exact hne_c (hspec.1.1.1 x.1 c x.2 (hb'c.trans hb'x.symm))
      · have hne_r : r ≠ x.1 := fun h => hbx_ne (hb.2 x.1 x.2 d (h ▸ hp))
        have hb'r := hspec.1.2 r x.2 d (by simp [remove, hne_r, hp])
        exact hne_r (hspec.1.1.2.1 r x.1 x.2 (hb'r.trans hb'x.symm))
    have hdisj_OT : Disjoint Od (T d) := by
      rw [Finset.disjoint_left]
      intro x hxo hxt
      simp only [Od, Finset.mem_filter] at hxo
      simp only [T, Finset.mem_filter] at hxt
      have hspec := Classical.choose_spec (hriv x hxt.1)
      have hb'x : Classical.choose (hriv x hxt.1) x.1 x.2 = d := by
        have := hxt.2
        simp only [targetDigit, dif_pos hxt.1] at this
        exact this
      exact hspec.2 (hb'x.trans hxo.2.symm)
    let Ed : Finset (Fin 9 × Fin 9) := (Rd ×ˢ Cd) \ (Od ∪ T d)
    have hEd_ge : t ≤ Ed.card := by
      by_contra hlt
      push Not at hlt
      have hi0 : ∃ i₀ ∈ Rd, ∀ c ∈ Cd, (i₀, c) ∉ Ed := by
        by_contra hall
        push Not at hall
        have hle : Rd.card ≤ (Ed.image Prod.fst).card := by
          refine Finset.card_le_card (fun r hr => ?_)
          obtain ⟨c, _, hmem⟩ := hall r hr
          exact Finset.mem_image.mpr ⟨(r, c), hmem, rfl⟩
        have hle2 := le_trans hle Finset.card_image_le
        omega
      have hj0 : ∃ j₀ ∈ Cd, ∀ r ∈ Rd, (r, j₀) ∉ Ed := by
        by_contra hall
        push Not at hall
        have hle : Cd.card ≤ (Ed.image Prod.snd).card := by
          refine Finset.card_le_card (fun c hc => ?_)
          obtain ⟨r, _, hmem⟩ := hall c hc
          exact Finset.mem_image.mpr ⟨(r, c), hmem, rfl⟩
        have hle2 := le_trans hle Finset.card_image_le
        omega
      obtain ⟨i₀, hi₀_mem, hi₀_noE⟩ := hi0
      obtain ⟨j₀, hj₀_mem, hj₀_noE⟩ := hj0
      obtain ⟨c₀, hbc₀, _⟩ := row_exists_digit hb.1 i₀ d
      have hc₀_mem : c₀ ∈ Cd := by
        simp only [Cd, Finset.mem_filter, Finset.mem_univ, true_and]
        intro r' hp
        have hreq := hb.1.2.1 r' i₀ c₀ ((hb.2 r' c₀ d hp).trans hbc₀.symm)
        simp only [Rd, Finset.mem_filter, Finset.mem_univ, true_and] at hi₀_mem
        exact hi₀_mem c₀ (hreq ▸ hp)
      obtain ⟨r₀, hbr₀, _⟩ := col_exists_digit hb.1 j₀ d
      have hr₀_mem : r₀ ∈ Rd := by
        simp only [Rd, Finset.mem_filter, Finset.mem_univ, true_and]
        intro c' hp
        have hceq := hb.1.1 r₀ c' j₀ ((hb.2 r₀ c' d hp).trans hbr₀.symm)
        simp only [Cd, Finset.mem_filter, Finset.mem_univ, true_and] at hj₀_mem
        exact hj₀_mem r₀ (hceq ▸ hp)
      -- No target in column c0
      have hnoT_c0 : ∀ r ∈ Rd, (r, c₀) ∉ T d := by
        intro r hr hmem
        simp only [T, Finset.mem_filter] at hmem
        obtain ⟨hxg, htd⟩ := hmem
        have hspec := Classical.choose_spec (hriv (r, c₀) hxg)
        let b' := Classical.choose (hriv (r, c₀) hxg)
        have hb'rc0 : b' r c₀ = d := by
          simp only [targetDigit, dif_pos hxg] at htd; exact htd
        have hri0 : r ≠ i₀ := by
          intro heq
          subst heq
          exact hspec.2 (hb'rc0.trans hbc₀.symm)
        obtain ⟨c', hb'c', _⟩ := row_exists_digit hspec.1.1 i₀ d
        have hc'ne : c' ≠ c₀ := fun heq =>
          hri0 (hspec.1.1.2.1 r i₀ c₀ (hb'rc0.trans (heq ▸ hb'c').symm))
        have hc'_Cd : c' ∈ Cd := by
          simp only [Cd, Finset.mem_filter, Finset.mem_univ, true_and]
          intro r' hp
          have hne_rc0 : ¬ (r' = r ∧ c' = c₀) := fun h => hc'ne h.2
          have hb'r' := hspec.1.2 r' c' d (by simp [remove, hne_rc0, hp])
          have hreq := hspec.1.1.2.1 r' i₀ c' (hb'r'.trans hb'c'.symm)
          simp only [Rd, Finset.mem_filter, Finset.mem_univ, true_and] at hi₀_mem
          exact hi₀_mem c' (hreq ▸ hp)
        have hnot_O : (i₀, c') ∉ Od := by
          simp only [Od, Finset.mem_filter]
          intro h
          exact hc'ne (hb.1.1 i₀ c' c₀ (h.2.trans hbc₀.symm))
        have hnot_T : (i₀, c') ∉ T d := by
          simp only [T, givenSet, Finset.mem_filter, Finset.mem_univ, true_and,
            Option.isSome_iff_ne_none]
          rintro ⟨hPne, _⟩
          cases hP : P i₀ c' with
          | none => exact hPne hP
          | some e =>
            have hne_rc0 : ¬ (i₀ = r ∧ c' = c₀) := fun h => hri0 h.1.symm
            have hb'e := hspec.1.2 i₀ c' e (by simp [remove, hne_rc0, hP])
            have hed : e = d := hb'e.symm.trans hb'c'
            have hbe := hb.2 i₀ c' e hP
            exact hc'ne (hb.1.1 i₀ c' c₀ ((hbe.trans hed).trans hbc₀.symm))
        have hmemE : (i₀, c') ∈ Ed := by
          simp only [Ed, Finset.mem_sdiff, Finset.mem_product, Finset.mem_union]
          exact ⟨⟨hi₀_mem, hc'_Cd⟩, fun h => h.elim hnot_O hnot_T⟩
        exact hi₀_noE c' hc'_Cd hmemE
      -- No target in row r0
      have hnoT_r0 : ∀ c ∈ Cd, (r₀, c) ∉ T d := by
        intro c hc hmem
        simp only [T, Finset.mem_filter] at hmem
        obtain ⟨hxg, htd⟩ := hmem
        have hspec := Classical.choose_spec (hriv (r₀, c) hxg)
        let b' := Classical.choose (hriv (r₀, c) hxg)
        have hb'r0c : b' r₀ c = d := by
          simp only [targetDigit, dif_pos hxg] at htd; exact htd
        have hcj0 : c ≠ j₀ := by
          intro heq
          subst heq
          exact hspec.2 (hb'r0c.trans hbr₀.symm)
        obtain ⟨r', hb'r', _⟩ := col_exists_digit hspec.1.1 j₀ d
        have hr'ne : r' ≠ r₀ := fun heq =>
          hcj0 (hspec.1.1.1 r₀ c j₀ (hb'r0c.trans (heq ▸ hb'r').symm))
        have hr'_Rd : r' ∈ Rd := by
          simp only [Rd, Finset.mem_filter, Finset.mem_univ, true_and]
          intro c' hp
          have hne_r0c : ¬ (r' = r₀ ∧ c' = c) := fun h => hr'ne h.1
          have hb'c' := hspec.1.2 r' c' d (by simp [remove, hne_r0c, hp])
          have hceq := hspec.1.1.1 r' c' j₀ (hb'c'.trans hb'r'.symm)
          simp only [Cd, Finset.mem_filter, Finset.mem_univ, true_and] at hj₀_mem
          exact hj₀_mem r' (hceq ▸ hp)
        have hnot_O : (r', j₀) ∉ Od := by
          simp only [Od, Finset.mem_filter]
          intro h
          exact hr'ne (hb.1.2.1 r' r₀ j₀ (h.2.trans hbr₀.symm))
        have hnot_T : (r', j₀) ∉ T d := by
          simp only [T, givenSet, Finset.mem_filter, Finset.mem_univ, true_and,
            Option.isSome_iff_ne_none]
          rintro ⟨hPne, _⟩
          cases hP : P r' j₀ with
          | none => exact hPne hP
          | some e =>
            have hne_r0c : ¬ (r' = r₀ ∧ j₀ = c) := fun h => hr'ne h.1
            have hb'e := hspec.1.2 r' j₀ e (by simp [remove, hne_r0c, hP])
            have hed : e = d := hb'e.symm.trans hb'r'
            have hbe := hb.2 r' j₀ e hP
            exact hr'ne (hb.1.2.1 r' r₀ j₀ ((hbe.trans hed).trans hbr₀.symm))
        have hmemE : (r', j₀) ∈ Ed := by
          simp only [Ed, Finset.mem_sdiff, Finset.mem_product, Finset.mem_union]
          exact ⟨⟨hr'_Rd, hj₀_mem⟩, fun h => h.elim hnot_O hnot_T⟩
        exact hj₀_noE r' hr'_Rd hmemE
      -- Column c0 contributes t - 1 extras, and row r0 contributes at least 1 extra outside c0
      let colE : Finset (Fin 9 × Fin 9) := (Rd.erase i₀).image fun r => (r, c₀)
      have hcolE_sub : colE ⊆ Ed := by
        intro x hx
        simp only [colE, Finset.mem_image, Finset.mem_erase] at hx
        obtain ⟨r, ⟨hrne, hrmem⟩, rfl⟩ := hx
        simp only [Ed, Finset.mem_sdiff, Finset.mem_product, Finset.mem_union]
        refine ⟨⟨hrmem, hc₀_mem⟩, fun h => h.elim ?_ (hnoT_c0 r hrmem)⟩
        simp only [Od, Finset.mem_filter]
        intro hO
        exact hrne (hb.1.2.1 r i₀ c₀ (hO.2.trans hbc₀.symm))
      have hcolE_card : colE.card = t - 1 := by
        rw [Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h),
          Finset.card_erase_of_mem hi₀_mem, hRd_card]
      have hextra : ∃ c₁ ∈ Cd, c₁ ≠ j₀ ∧ c₁ ≠ c₀ := by
        have hcard2 : ({j₀, c₀} : Finset (Fin 9)).card ≤ 2 := Finset.card_le_two
        have hpos : 0 < (Cd \ {j₀, c₀}).card := by
          have : Cd.card ≤ (Cd \ {j₀, c₀}).card + ({j₀, c₀} : Finset (Fin 9)).card := by
            have hsub : Cd ⊆ (Cd \ {j₀, c₀}) ∪ {j₀, c₀} := by
              intro c hc
              by_cases h : c ∈ ({j₀, c₀} : Finset (Fin 9))
              · exact Finset.mem_union_right _ h
              · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hc, h⟩)
            exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
          omega
        obtain ⟨c₁, hc₁⟩ := Finset.card_pos.mp hpos
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hc₁
        exact ⟨c₁, hc₁.1, hc₁.2.1, hc₁.2.2⟩
      obtain ⟨c₁, hc₁_mem, hc₁_j0, hc₁_c0⟩ := hextra
      have hmemE1 : (r₀, c₁) ∈ Ed := by
        simp only [Ed, Finset.mem_sdiff, Finset.mem_product, Finset.mem_union]
        refine ⟨⟨hr₀_mem, hc₁_mem⟩, fun h => h.elim ?_ (hnoT_r0 c₁ hc₁_mem)⟩
        simp only [Od, Finset.mem_filter]
        intro hO
        exact hc₁_j0 (hb.1.1 r₀ c₁ j₀ (hO.2.trans hbr₀.symm))
      have hnot_colE : (r₀, c₁) ∉ colE := by
        simp only [colE, Finset.mem_image, Prod.mk.injEq]
        rintro ⟨_, _, _, hc⟩
        exact hc₁_c0 hc.symm
      have hsub_ins : insert (r₀, c₁) colE ⊆ Ed := Finset.insert_subset hmemE1 hcolE_sub
      have hcard_ins := Finset.card_le_card hsub_ins
      rw [Finset.card_insert_of_notMem hnot_colE, hcolE_card] at hcard_ins
      omega
    have hOT_sub : Od ∪ T d ⊆ Rd ×ˢ Cd :=
      Finset.union_subset (Finset.filter_subset _ _) hT_sub
    have hcard_prod : (Rd ×ˢ Cd).card = t * t := by
      rw [Finset.card_product, hRd_card, hCd_card]
    have hcard_union : (Od ∪ T d).card = t + (T d).card := by
      rw [Finset.card_union_of_disjoint hdisj_OT, hOd_card]
    have hcard_Ed : Ed.card + (Od ∪ T d).card = (Rd ×ˢ Cd).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hOT_sub]
      have := Finset.card_le_card hOT_sub
      omega
    change (T d).card + 2 * t ≤ t * t
    omega
  -- Sum over all 9 digits: if givens P >= 51 then 8 * givens P <= 405, contradiction
  by_contra hgt
  push Not at hgt
  have hge3 : ∀ d : Fin 9, 3 ≤ digitGivens P d := by
    intro d₀
    have hsum := sum_digitGivens P
    have hsplit : ∑ d : Fin 9, digitGivens P d =
        digitGivens P d₀ + ∑ d ∈ Finset.univ.erase d₀, digitGivens P d :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ d₀)).symm
    have hrest : ∑ d ∈ Finset.univ.erase d₀, digitGivens P d ≤ 48 := by
      calc ∑ d ∈ Finset.univ.erase d₀, digitGivens P d
          ≤ ∑ _d ∈ Finset.univ.erase d₀, 6 :=
            Finset.sum_le_sum (fun d _ => digitGivens_le_six hmin d)
        _ = (Finset.univ.erase d₀).card * 6 := by simp
        _ = 48 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ d₀)]
            have : (Finset.univ : Finset (Fin 9)).card = 9 := by decide
            omega
    omega
  have hper_d : ∀ d : Fin 9, (T d).card + 7 * digitGivens P d ≤ 45 := by
    intro d
    have hk3 := hge3 d
    have hk6 := digitGivens_le_six hmin d
    have htb := hT_bound d
    dsimp only at htb
    have hquad : (9 - digitGivens P d) * (9 - digitGivens P d) -
        2 * (9 - digitGivens P d) + 7 * digitGivens P d ≤ 45 := by
      rcases (by omega : digitGivens P d = 3 ∨ digitGivens P d = 4 ∨
          digitGivens P d = 5 ∨ digitGivens P d = 6) with h | h | h | h <;> rw [h] <;> decide
    omega
  have hsum_all : 8 * givens P ≤ 405 := by
    have h1 : ∑ d : Fin 9, ((T d).card + 7 * digitGivens P d) ≤ ∑ _d : Fin 9, 45 :=
      Finset.sum_le_sum (fun d _ => hper_d d)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_T, sum_digitGivens] at h1
    have h405 : (∑ _d : Fin 9, 45) = 405 := by decide
    omega
  omega

-- ============================================================================
-- Part 4: Digit-Permutation Symmetry Canonicalization
-- ============================================================================

private def permBoard (σ : Equiv.Perm (Fin 9)) (b : Board) : Board :=
  fun r c => σ (b r c)

private def permPuzzle (σ : Equiv.Perm (Fin 9)) (P : Puzzle) : Puzzle :=
  fun r c => (P r c).map σ

private lemma isSudokuGrid_permBoard (σ : Equiv.Perm (Fin 9)) (b : Board) :
    IsSudokuGrid (permBoard σ b) ↔ IsSudokuGrid b := by
  constructor
  · intro h
    exact ⟨fun r c c' heq => h.1 r c c' (congrArg σ heq),
      fun r r' c heq => h.2.1 r r' c (congrArg σ heq),
      fun r c r' c' h1 h2 heq => h.2.2 r c r' c' h1 h2 (congrArg σ heq)⟩
  · intro h
    exact ⟨fun r c c' heq => h.1 r c c' (σ.injective heq),
      fun r r' c heq => h.2.1 r r' c (σ.injective heq),
      fun r c r' c' h1 h2 heq => h.2.2 r c r' c' h1 h2 (σ.injective heq)⟩

private lemma solves_permPuzzle (σ : Equiv.Perm (Fin 9)) (P : Puzzle) (b : Board) :
    Solves (permPuzzle σ P) (permBoard σ b) ↔ Solves P b := by
  constructor
  · intro ⟨hg, hp⟩
    refine ⟨(isSudokuGrid_permBoard σ b).mp hg, fun r c d hP => ?_⟩
    have h' : permPuzzle σ P r c = some (σ d) := by simp [permPuzzle, hP]
    exact σ.injective (hp r c (σ d) h')
  · intro ⟨hg, hp⟩
    refine ⟨(isSudokuGrid_permBoard σ b).mpr hg, fun r c d hP => ?_⟩
    simp only [permPuzzle, Option.map_eq_some_iff] at hP
    obtain ⟨d₀, hPd, rfl⟩ := hP
    exact congrArg σ (hp r c d₀ hPd)

private lemma permBoard_symm_cancel (σ : Equiv.Perm (Fin 9)) (b : Board) :
    permBoard σ (permBoard σ.symm b) = b := by
  funext r c; simp [permBoard]

private lemma remove_permPuzzle (σ : Equiv.Perm (Fin 9)) (P : Puzzle) (r c : Fin 9) :
    remove (permPuzzle σ P) r c = permPuzzle σ (remove P r c) := by
  funext r' c'
  simp only [remove, permPuzzle]
  split_ifs <;> rfl

private lemma isMinimal_permPuzzle (σ : Equiv.Perm (Fin 9)) {P : Puzzle} (hmin : IsMinimal P) :
    IsMinimal (permPuzzle σ P) := by
  obtain ⟨⟨b, hb, huniq⟩, hdel⟩ := hmin
  refine ⟨⟨permBoard σ b, (solves_permPuzzle σ P b).mpr hb, fun b' hb' => ?_⟩, ?_⟩
  · have h' : Solves P (permBoard σ.symm b') := by
      rw [← solves_permPuzzle σ P, permBoard_symm_cancel]
      exact hb'
    have heq := huniq (permBoard σ.symm b') h'
    rw [← permBoard_symm_cancel σ b', heq]
  · intro r c hne
    have hne0 : P r c ≠ none := by
      intro h; apply hne; simp [permPuzzle, h]
    obtain ⟨b₁, b₂, hne12, hs1, hs2⟩ := hdel r c hne0
    refine ⟨permBoard σ b₁, permBoard σ b₂, fun heq => hne12 ?_, ?_, ?_⟩
    · funext r' c'
      exact σ.injective (congrArg (fun B : Board => B r' c') heq)
    · rw [remove_permPuzzle]
      exact (solves_permPuzzle σ (remove P r c) b₁).mpr hs1
    · rw [remove_permPuzzle]
      exact (solves_permPuzzle σ (remove P r c) b₂).mpr hs2

private lemma givens_permPuzzle (σ : Equiv.Perm (Fin 9)) (P : Puzzle) :
    givens (permPuzzle σ P) = givens P := by
  unfold givens permPuzzle
  congr 1
  ext ⟨r, c⟩
  simp

private lemma digitGivens_permPuzzle (σ : Equiv.Perm (Fin 9)) (P : Puzzle) (d : Fin 9) :
    digitGivens (permPuzzle σ P) d = digitGivens P (σ.symm d) := by
  unfold digitGivens permPuzzle
  congr 1
  ext ⟨r, c⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Option.map_eq_some_iff]
  constructor
  · rintro ⟨d₀, hP, rfl⟩
    simpa using hP
  · intro hP
    exact ⟨σ.symm d, hP, σ.apply_symm_apply d⟩

private lemma exists_sorted_minimal {P : Puzzle} (hmin : IsMinimal P) :
    ∃ P' : Puzzle, IsMinimal P' ∧ givens P' = givens P ∧ Monotone (digitGivens P') := by
  let τ : Equiv.Perm (Fin 9) := Tuple.sort (digitGivens P)
  refine ⟨permPuzzle τ.symm P, isMinimal_permPuzzle τ.symm hmin, givens_permPuzzle τ.symm P, ?_⟩
  intro d₁ d₂ hle
  rw [digitGivens_permPuzzle, digitGivens_permPuzzle, Equiv.symm_symm]
  exact Tuple.monotone_sort (digitGivens P) hle

-- ============================================================================
-- Part 5: Exact-Equivalence 3-Step Reduction (main <-> H1 and H2 and H3)
-- ============================================================================

/-- Missing-digit regime (41 <= givens <= 50, digit 0 absent, digits 1..8 present with
    sorted counts <= 6): where Dobrichev's 5 irreducible multi-solution 41-clue puzzles lie. -/
def H1 : Prop :=
  ∀ P : Puzzle, IsMinimal P →
    41 ≤ givens P → givens P ≤ 50 →
    Monotone (fun d : Fin 9 => (Finset.univ.filter fun x : Fin 9 × Fin 9 => P x.1 x.2 = some d).card) →
    (∀ r c : Fin 9, P r c ≠ some 0) →
    (∀ d : Fin 9, d ≠ 0 → ∃ r c : Fin 9, P r c = some d) →
    (∀ d : Fin 9, (Finset.univ.filter fun x : Fin 9 × Fin 9 => P x.1 x.2 = some d).card ≤ 6) →
    False

/-- High-clue all-digits regime (46 <= givens <= 50, all 9 digits present with sorted counts <= 6):
    tractable deletion-obstruction regime. -/
def H2 : Prop :=
  ∀ P : Puzzle, IsMinimal P →
    46 ≤ givens P → givens P ≤ 50 →
    Monotone (fun d : Fin 9 => (Finset.univ.filter fun x : Fin 9 × Fin 9 => P x.1 x.2 = some d).card) →
    (∀ d : Fin 9, ∃ r c : Fin 9, P r c = some d) →
    (∀ d : Fin 9, (Finset.univ.filter fun x : Fin 9 × Fin 9 => P x.1 x.2 = some d).card ≤ 6) →
    False

/-- Core all-digits frontier (41 <= givens <= 45, all 9 digits present with sorted counts <= 6):
    where deletion-compatible multi-solution grids exist and global uniqueness is essential. -/
def H3 : Prop :=
  ∀ P : Puzzle, IsMinimal P →
    41 ≤ givens P → givens P ≤ 45 →
    Monotone (fun d : Fin 9 => (Finset.univ.filter fun x : Fin 9 × Fin 9 => P x.1 x.2 = some d).card) →
    (∀ d : Fin 9, ∃ r c : Fin 9, P r c = some d) →
    (∀ d : Fin 9, (Finset.univ.filter fun x : Fin 9 × Fin 9 => P x.1 x.2 = some d).card ≤ 6) →
    False

theorem main : H1 → H2 → H3 →
    type_of% @OMA.S_wp_what_is_the_maximum_number_of_givens_for_a_minimal_puzzle_c2.main := by
  intro h1 h2 h3
  refine ⟨exists_minimal_40, ?_⟩
  intro m hm
  rcases hm with ⟨P, hmin, rfl⟩
  by_contra hgt
  push Not at hgt
  obtain ⟨P', hmin', hgiv', hmono'⟩ := exists_sorted_minimal hmin
  have hle50 : givens P' ≤ 50 := givens_le_fifty hmin'
  have hcap : ∀ d : Fin 9, digitGivens P' d ≤ 6 := fun d => digitGivens_le_six hmin' d
  have hge41 : 41 ≤ givens P' := by omega
  by_cases h0 : digitGivens P' 0 = 0
  · have hno0 : ∀ r c : Fin 9, P' r c ≠ some 0 := by
      intro r c hp
      have hpos : 0 < digitGivens P' 0 := Finset.card_pos.mpr ⟨(r, c), by simp [hp]⟩
      omega
    have hpos_rest : ∀ d : Fin 9, d ≠ 0 → ∃ r c : Fin 9, P' r c = some d := by
      intro d hd
      have hne0 : digitGivens P' d ≠ 0 := fun hd0 =>
        at_most_one_missing_digit hmin' hd.symm h0 hd0
      obtain ⟨⟨r, c⟩, hmem⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne0)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact ⟨r, c, hmem⟩
    exact h1 P' hmin' hge41 hle50 hmono' hno0 hpos_rest hcap
  · have hall : ∀ d : Fin 9, ∃ r c : Fin 9, P' r c = some d := by
      intro d
      have hpos0 : 0 < digitGivens P' 0 := Nat.pos_of_ne_zero h0
      have hposd : 0 < digitGivens P' d := lt_of_lt_of_le hpos0 (hmono' (Fin.zero_le d))
      obtain ⟨⟨r, c⟩, hmem⟩ := Finset.card_pos.mp hposd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact ⟨r, c, hmem⟩
    by_cases h46 : 46 ≤ givens P'
    · exact h2 P' hmin' h46 hle50 hmono' hall hcap
    · exact h3 P' hmin' hge41 (by omega) hmono' hall hcap

private theorem main_implies :
    type_of% @OMA.S_wp_what_is_the_maximum_number_of_givens_for_a_minimal_puzzle_c2.main →
    H1 ∧ H2 ∧ H3 := by
  intro hm
  refine ⟨?_, ?_, ?_⟩
  · intro P hmin h41 _ _ _ _ _
    have hle : givens P ≤ 40 := hm.2 ⟨P, hmin, rfl⟩
    omega
  · intro P hmin h46 _ _ _ _
    have hle : givens P ≤ 40 := hm.2 ⟨P, hmin, rfl⟩
    omega
  · intro P hmin h41 _ _ _ _
    have hle : givens P ≤ 40 := hm.2 ⟨P, hmin, rfl⟩
    omega

end OMA.R_wp_what_is_the_maximum_number_of_givens_for_a_minimal_puzzle_c2_R1
