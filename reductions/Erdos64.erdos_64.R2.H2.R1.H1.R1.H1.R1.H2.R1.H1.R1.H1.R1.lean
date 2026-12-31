import OMAReductions.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1

/-!
Forced short cycles and floor raising for 4-regular triangle-free C4-free C8-free
non-bipartite graphs on 51 <= n <= 100 vertices.

1. No-C6 closure (|V| >= 109 > 100):
   In a 4-regular triangle-free C4-free C6-free C8-free graph, the 4 * 3^3 = 108
   non-backtracking 4-step walks from any fixed vertex x have pairwise distinct
   endpoints all distinct from x: two walks ending at the same vertex either
   disagree at both first and third steps (forcing C4 or C8 via eightWithoutTriangles)
   or agree at the first or third step (forcing C4 or C6). Hence |V| >= 109 > 100.

2. Short odd cycle closure (|V| >= 102 > 100):
   For any edge (x, y), the sets E_x and E_y of vertices at walk-distance 0 or 4
   from x and y each have cardinality >= 51 (via reachFour). Any vertex in E_x ∩ E_y
   yields a closed walk of odd length 1, 5, or 9, hence a simple odd cycle of length
   3, 5, 7, or 9. Thus ¬C5 ∧ ¬C7 ∧ ¬C9 forces Disjoint E_x E_y and |V| >= 102 > 100.

3. Floor raising on the surviving girth-6 branches:
   - Under ¬C5 (and C7): E_x is disjoint from N_1(x) (size 4), giving |V| >= 55.
   - Under ¬C5 ∧ ¬C7 (and C9): E_x, N_1(x) (size 4), and N_3(x) (size >= 17 by
     tripleUnique on the 36 edges leaving N_2(x)) are pairwise disjoint, giving |V| >= 72.
-/

-- Reduction Erdos64.erdos_64.R2.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1 of step Erdos64.erdos_64.R2.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1

namespace OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

open SimpleGraph Finset
open scoped Classical

private theorem squareOfCommonNeighbors {V : Type*} {G : SimpleGraph V} {x y p q : V}
    (xy : x ≠ y) (pq : p ≠ q) (xp : G.Adj x p) (yp : G.Adj y p)
    (xq : G.Adj x q) (yq : G.Adj y q) :
    ∃ c : G.Walk x x, c.IsCycle ∧ c.length = 4 := by
  let c : G.Walk x x := .cons xp (.cons yp.symm (.cons yq (.cons xq.symm .nil)))
  refine ⟨c, ?_, rfl⟩
  apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
  constructor
  · rw [show c = _ from rfl, Walk.tail_cons]
    apply (Walk.isPath_copy _ _ _).mpr
    simp [Walk.cons_isPath_iff, yp.ne.symm, pq, xp.ne.symm, yq.ne, xy.symm, xq.ne.symm]
  · exact (by decide : 3 ≤ 4)

private lemma shortSquare {V : Type} {G : SimpleGraph V} {a b c d : V}
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (da : G.Adj d a)
    (ac : a ≠ c) (bd : b ≠ d) : cycleGraph 4 ⊑ G := by
  obtain ⟨p, hp, hl⟩ := squareOfCommonNeighbors ac bd ab bc.symm da.symm cd
  exact (cycleGraph_isContained_iff (by decide : 2 < 4)).mpr ⟨a, p, hp, hl⟩

private theorem eightOfTrace {V : Type} {G : SimpleGraph V}
    (v : Fin 8 → V) (edge : ∀ i, G.Adj (v i) (v (i + 1)))
    (turn : ∀ i, v i ≠ v (i + 2))
    (parity : ∀ i j, v i = v j → i.val % 2 = j.val % 2) :
    cycleGraph 4 ⊑ G ∨ cycleGraph 8 ⊑ G := by
  classical
  by_cases inj : Function.Injective v
  · have numerical : ∀ i j : Fin 8, (cycleGraph 8).Adj i j → j = i + 1 ∨ i = j + 1 := by decide
    let hom : cycleGraph 8 →g G := ⟨v, fun {i j} h => by
      rcases numerical i j h with hj | hi
      · exact hj ▸ edge i
      · exact hi ▸ (edge j).symm⟩
    exact .inr ⟨hom.toCopy inj⟩
  · obtain ⟨i, j, hit, ij⟩ := Function.not_injective_iff.mp inj
    have near : ∀ k m : Fin 8, k.val % 2 = m.val % 2 → k ≠ m →
        m = k + 2 ∨ k = m + 2 ∨ m = k + 4 := by decide
    rcases near i j (parity i j hit) ij with e | e | e
    · exact (turn i (e ▸ hit)).elim
    · exact (turn j (e ▸ hit.symm)).elim
    have opp : v (i + 4) = v i := e ▸ hit.symm
    have hops : ∀ k : Fin 8,
        (k + 1) + 1 = k + 2 ∧ (k + 2) + 1 = k + 3 ∧ (k + 3) + 1 = k + 4 ∧ (k + 1) + 2 = k + 3 := by
      decide
    obtain ⟨h1, h2, h3, h4⟩ := hops i
    exact .inl (shortSquare (edge i) (h1 ▸ edge (i + 1)) (h2 ▸ edge (i + 2))
      (opp ▸ h3 ▸ edge (i + 3)) (turn i) (h4 ▸ turn (i + 1)))

private theorem eightWithoutTriangles {V : Type} {G : SimpleGraph V}
    (v : Fin 8 → V) (edge : ∀ i, G.Adj (v i) (v (i + 1)))
    (turn : ∀ i, v i ≠ v (i + 2))
    (tri : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) :
    cycleGraph 4 ⊑ G ∨ cycleGraph 8 ⊑ G := by
  apply eightOfTrace v edge turn
  have three (i : Fin 8) : v i ≠ v (i + 3) := by
    have step : ∀ j : Fin 8, (j + 1) + 1 = j + 2 ∧ (j + 2) + 1 = j + 3 := by decide
    obtain ⟨s, t⟩ := step i
    have e := edge (i + 1)
    have e' := edge (i + 2)
    rw [s] at e
    rw [t] at e'
    intro h
    rw [← h] at e'
    exact tri _ _ _ (edge i) e e'
  have odd : ∀ i j : Fin 8, i.val % 2 ≠ j.val % 2 →
      j = i + 1 ∨ i = j + 1 ∨ j = i + 3 ∨ i = j + 3 := by decide
  intro i j eq
  by_contra h
  rcases odd i j h with e | e | e | e
  · exact (edge i).ne (e ▸ eq)
  · exact (edge j).ne (e ▸ eq.symm)
  · exact three i (e ▸ eq)
  · exact three j (e ▸ eq.symm)

private lemma sixOfTrace {V : Type} {G : SimpleGraph V}
    (tri : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    {a b c d e f : V}
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d)
    (de : G.Adj d e) (ef : G.Adj e f) (fa : G.Adj f a)
    (ac : a ≠ c) (bd : b ≠ d) (ce : c ≠ e) (df : d ≠ f) (ea : e ≠ a) (fb : f ≠ b) :
    cycleGraph 6 ⊑ G := by
  let v : Fin 6 → V := ![a, b, c, d, e, f]
  have step : ∀ i : Fin 6, G.Adj (v i) (v (i + 1)) := by
    intro i; fin_cases i
    · exact ab
    · exact bc
    · exact cd
    · exact de
    · exact ef
    · exact fa
  have turn : ∀ i : Fin 6, v i ≠ v (i + 2) := by
    intro i; fin_cases i
    · exact ac
    · exact bd
    · exact ce
    · exact df
    · exact ea
    · exact fb
  have three : ∀ i : Fin 6, v i ≠ v (i + 3) := by
    intro i h
    have hops : ∀ j : Fin 6,
        (j + 1) + 1 = j + 2 ∧ (j + 2) + 1 = j + 3 := by decide
    obtain ⟨s, t⟩ := hops i
    have e1 := step (i + 1); rw [s] at e1
    have e2 := step (i + 2); rw [t] at e2
    rw [← h] at e2
    exact tri _ _ _ (step i) e1 e2
  have inj : Function.Injective v := by
    intro i j hij
    by_contra hne
    have cases6 : ∀ k m : Fin 6, k ≠ m →
        m = k + 1 ∨ k = m + 1 ∨ m = k + 2 ∨ k = m + 2 ∨ m = k + 3 := by decide
    rcases cases6 i j hne with h | h | h | h | h
    · exact (step i).ne (h ▸ hij)
    · exact (step j).ne (h ▸ hij.symm)
    · exact turn i (h ▸ hij)
    · exact turn j (h ▸ hij.symm)
    · exact three i (h ▸ hij)
  have numerical : ∀ i j : Fin 6, (cycleGraph 6).Adj i j → j = i + 1 ∨ i = j + 1 := by decide
  let hom : cycleGraph 6 →g G := ⟨v, fun {i j} h => by
    rcases numerical i j h with hj | hi
    · exact hj ▸ step i
    · exact hi ▸ (step j).symm⟩
  exact ⟨hom.toCopy inj⟩

section Counting

variable {V : Type} {M : SimpleGraph V}

private lemma noTrace
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a) (no4 : ¬ cycleGraph 4 ⊑ M)
    (no8 : ¬ cycleGraph 8 ⊑ M) {a b c d e f g h : V}
    (ab : M.Adj a b) (bc : M.Adj b c) (cd : M.Adj c d) (de : M.Adj d e)
    (ef : M.Adj e f) (fg : M.Adj f g) (gh : M.Adj g h) (ha : M.Adj h a)
    (ac : a ≠ c) (bd : b ≠ d) (ce : c ≠ e) (df : d ≠ f)
    (eg : e ≠ g) (fh : f ≠ h) (ga : g ≠ a) (hb : h ≠ b) : False := by
  let v : Fin 8 → V := ![a, b, c, d, e, f, g, h]
  have step : ∀ i, M.Adj (v i) (v (i + 1)) := by
    intro i; fin_cases i
    · exact ab
    · exact bc
    · exact cd
    · exact de
    · exact ef
    · exact fg
    · exact gh
    · exact ha
  have turn : ∀ i, v i ≠ v (i + 2) := by
    intro i; fin_cases i
    · exact ac
    · exact bd
    · exact ce
    · exact df
    · exact eg
    · exact fh
    · exact ga
    · exact hb
  exact (eightWithoutTriangles v step turn tri).elim no4 no8

private lemma apart (no4 : ¬ cycleGraph 4 ⊑ M) {x p q a b : V}
    (xp : M.Adj x p) (xq : M.Adj x q) (pa : M.Adj p a) (qb : M.Adj q b)
    (pq : p ≠ q) (ax : a ≠ x) : a ≠ b := by
  rintro rfl
  exact no4 (shortSquare xp pa qb.symm xq.symm ax.symm pq)

variable [Fintype V] [DecidableRel M.Adj]

private lemma tripleUnique (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    {x y w : V} {S T : Finset V} (hs : 3 ≤ S.card) (ht : 3 ≤ T.card)
    (s : ∀ p ∈ S, M.Adj x p ∧ p ≠ y ∧ ∃ z, z ≠ x ∧ M.Adj p z ∧ M.Adj z y)
    (t : ∀ p ∈ T, M.Adj x p ∧ p ≠ w ∧ ∃ z, z ≠ x ∧ M.Adj p z ∧ M.Adj z w) : y = w := by
  by_contra yw
  have union : (S ∪ T).card ≤ 4 := by
    rw [← reg x, ← card_neighborFinset_eq_degree]
    apply card_le_card
    intro p hp
    apply (M.mem_neighborFinset _ _).mpr
    exact (mem_union.mp hp).elim (fun a => (s _ a).1) (fun a => (t _ a).1)
  have inter : 1 < (S ∩ T).card := by
    have := card_union_add_card_inter S T
    omega
  obtain ⟨p, hp, q, hq, pq⟩ := one_lt_card.mp inter
  obtain ⟨sp, tp⟩ := mem_inter.mp hp
  obtain ⟨sq, tq⟩ := mem_inter.mp hq
  have diff {i j a : V} (si : i ∈ S) (tj : j ∈ T) (ij : i ≠ j)
      (ax : a ≠ x) (ia : M.Adj i a) (ay : M.Adj a y) (aw : M.Adj a w) : False := by
    have enough : 1 < (S.erase i).card := by rw [card_erase_of_mem si]; omega
    obtain ⟨k, hk, kj⟩ := exists_mem_ne enough j
    obtain ⟨ki, sk⟩ := mem_erase.mp hk
    obtain ⟨xk, ky, b, bx, kb, by'⟩ := s k sk
    obtain ⟨xj, jw, c, cx, jc, cw⟩ := t j tj
    exact noTrace tri no4 no8 xk kb by' ay.symm aw cw.symm jc.symm xj.symm
      bx.symm ky (apart no4 xk (s _ si).1 kb ia ki bx) yw
      (apart no4 (s _ si).1 xj ia jc ij ax) jw.symm cx kj.symm
  obtain ⟨xp, py, a, ax, pa, ay⟩ := s p sp
  obtain ⟨_, pw, b, bx, pb, bw⟩ := t p tp
  obtain ⟨xq, qy, c, cx, qc, cy⟩ := s q sq
  obtain ⟨_, qw, d, dx, qd, dw⟩ := t q tq
  have ab : a ≠ b := fun e => diff sp tq pq ax pa ay (e.symm ▸ bw)
  have cd : c ≠ d := fun e => diff sq tp pq.symm cx qc cy (e.symm ▸ dw)
  exact noTrace tri no4 no8 ay.symm pa.symm pb bw dw.symm qd.symm qc cy
    py.symm ab pw (apart no4 xp xq pb qd pq bx) qw.symm cd.symm qy
    (apart no4 xq xp qc pa pq.symm cx)

private lemma crowded (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    (E : V → Finset V)
    (put : ∀ {x y : V} (S : Finset V), 3 ≤ S.card →
      (∀ p ∈ S, M.Adj x p ∧ p ≠ y ∧ ∃ z, z ≠ x ∧ M.Adj p z ∧ M.Adj z y) → y ∈ E x)
    (x y : V) (S : Finset V) (hs : 3 ≤ S.card)
    (routes : ∀ z ∈ S, ∃ p q, M.Adj x p ∧ M.Adj p z ∧ M.Adj z q ∧ M.Adj q y ∧
      x ≠ z ∧ p ≠ q ∧ z ≠ y) :
    S.card ≤ 3 ∧
      y ∈ (M.neighborFinset x).biUnion E ∪ (E x).biUnion (fun v => M.neighborFinset v) := by
  let _ : Nonempty V := ⟨x⟩
  choose! p q h using routes
  have agree (a : V) (ha : a ∈ S) (b : V) (hb : b ∈ S) :
      p a = p b ∨ q a = q b := by
    by_contra! bad
    obtain ⟨xp, pa, aq, qy, xa, pq, ay⟩ := h a ha
    obtain ⟨xr, rb, bs, sy, xb, rs, by'⟩ := h b hb
    exact noTrace tri no4 no8 xp pa aq qy sy.symm bs.symm rb.symm xr.symm
      xa pq ay bad.2 by'.symm rs.symm xb.symm bad.1.symm
  have cap {a b : V} (ab : M.Adj a b)
      (sub : ∀ z ∈ S, z ≠ b ∧ M.Adj a z) : S.card ≤ 3 := by
    have incl : S ⊆ (M.neighborFinset a).erase b := fun z hz =>
      mem_erase.mpr ⟨(sub z hz).1, (M.mem_neighborFinset _ _).mpr (sub z hz).2⟩
    have m := card_le_card incl
    rwa [card_erase_of_mem ((M.mem_neighborFinset _ _).mpr ab),
      card_neighborFinset_eq_degree, reg a] at m
  by_cases hp : ∀ z ∈ S, ∀ w ∈ S, p z = p w
  · obtain ⟨a, ha⟩ := card_pos.mp (show 0 < S.card by omega)
    have xp := (h a ha).1
    have left (z : V) (hz : z ∈ S) : z ≠ x ∧ M.Adj (p a) z := by
      obtain ⟨_, pz, _, _, xz, _, _⟩ := h z hz
      exact ⟨xz.symm, hp z hz a ha ▸ pz⟩
    refine ⟨cap xp.symm left, mem_union.mpr (.inl (mem_biUnion.mpr
      ⟨p a, (M.mem_neighborFinset _ _).mpr xp, put S hs ?_⟩))⟩
    intro z hz
    obtain ⟨_, _, zq, qy, _, pq, zy⟩ := h z hz
    exact ⟨(left z hz).2, zy, q z, ((hp z hz a ha) ▸ pq : p a ≠ q z).symm, zq, qy⟩
  · push Not at hp
    obtain ⟨a, ha, b, hb, hp⟩ := hp
    have qab := (agree a ha b hb).resolve_left hp
    have const (z : V) (hz : z ∈ S) : q z = q a := by
      rcases agree z hz a ha with hza | hza
      · exact ((agree z hz b hb).resolve_left (fun hzb => hp (hza.symm.trans hzb))).trans qab.symm
      · exact hza
    have right (z : V) (hz : z ∈ S) : z ≠ y ∧ M.Adj (q a) z := by
      obtain ⟨_, _, zq, _, _, _, zy⟩ := h z hz
      exact ⟨zy, const z hz ▸ zq.symm⟩
    have qy := (h a ha).2.2.2.1
    have inj : Set.InjOn p S := by
      intro z hz w hw eq
      obtain ⟨_, pz, _, _, _, pq, _⟩ := h z hz
      have pw := (h w hw).2.1
      rw [← eq] at pw
      rw [const z hz] at pq
      by_contra zw
      exact no4 (shortSquare pz (right z hz).2.symm (right w hw).2 pw.symm pq zw)
    refine ⟨cap qy right, mem_union.mpr (.inr (mem_biUnion.mpr
      ⟨q a, put (S.image p) (by rwa [card_image_of_injOn inj]) ?_,
        (M.mem_neighborFinset _ _).mpr qy⟩))⟩
    intro r hr
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hr
    obtain ⟨xp, pz, _, _, xz, pq, _⟩ := h z hz
    rw [const z hz] at pq
    exact ⟨xp, pq, z, xz.symm, pz, (right z hz).2.symm⟩

private lemma branches (reg : M.IsRegularOfDegree 4) (no4 : ¬ cycleGraph 4 ⊑ M)
    (v : V) (I : Finset V) (sub : I ⊆ M.neighborFinset v) :
    ∃ T : Finset V, T.card = I.card * 3 ∧
      ∀ z ∈ T, z ≠ v ∧ ∃ y ∈ I, M.Adj y z := by
  let next (y : V) := (M.neighborFinset y).erase v
  have d : (I : Set V).PairwiseDisjoint next := by
    intro x hx y hy hxy
    refine disjoint_left.mpr fun z hxz hyz => ?_
    obtain ⟨hzv, hxz⟩ := mem_erase.mp hxz
    have hyz := (mem_erase.mp hyz).2
    exact apart no4 ((M.mem_neighborFinset v x).mp (sub hx))
      ((M.mem_neighborFinset v y).mp (sub hy))
      ((M.mem_neighborFinset x z).mp hxz) ((M.mem_neighborFinset y z).mp hyz) hxy hzv rfl
  have size : ∀ y ∈ I, (next y).card = 3 := by
    intro y hy
    have hv := (M.mem_neighborFinset y v).mpr ((M.mem_neighborFinset v y).mp (sub hy)).symm
    rw [show next y = _ from rfl, card_erase_of_mem hv, card_neighborFinset_eq_degree, reg y]
  refine ⟨I.biUnion next, ?_, ?_⟩
  · rw [card_biUnion d, sum_const_nat size]
  · intro z hz
    obtain ⟨y, hy, hyz⟩ := mem_biUnion.mp hz
    obtain ⟨hne, hyz⟩ := mem_erase.mp hyz
    exact ⟨hne, y, hy, (M.mem_neighborFinset y z).mp hyz⟩

private lemma fewCrowded (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M) (x : V) :
    ∃ U : Finset V, U.card ≤ 8 ∧ ∀ (y : V) (S : Finset V),
      (∀ z ∈ S, ∃ p q, M.Adj x p ∧ M.Adj p z ∧ M.Adj z q ∧ M.Adj q y ∧
        x ≠ z ∧ p ≠ q ∧ z ≠ y) →
      S.card ≤ 2 + (if y ∈ U then 1 else 0) := by
  let E (a : V) := univ.filter fun b =>
    ∃ T : Finset V, 3 ≤ T.card ∧
      ∀ p ∈ T, M.Adj a p ∧ p ≠ b ∧ ∃ z, z ≠ a ∧ M.Adj p z ∧ M.Adj z b
  have one (a : V) : (E a).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro b hb c hc
    obtain ⟨S, hs, s⟩ := (mem_filter.mp hb).2
    obtain ⟨T, ht, t⟩ := (mem_filter.mp hc).2
    exact tripleUnique reg tri no4 no8 hs ht s t
  have bound : ((M.neighborFinset x).biUnion E).card ≤ 4 := by
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _ ∈ M.neighborFinset x, (1 : ℕ) := sum_le_sum (fun a _ => one a)
      _ = 4 := by simp [reg x]
  have bound' : ((E x).biUnion (fun v => M.neighborFinset v)).card ≤ 4 := by
    refine card_biUnion_le.trans ?_
    rw [sum_const_nat (m := 4) (fun a _ => (M.card_neighborFinset_eq_degree a).trans (reg a))]
    have := one x
    omega
  refine ⟨(M.neighborFinset x).biUnion E ∪ (E x).biUnion (fun v => M.neighborFinset v),
    (card_union_le _ _).trans (by omega), ?_⟩
  intro y S paths
  by_cases hs : 3 ≤ S.card
  · obtain ⟨small, member⟩ := crowded reg tri no4 no8 E
      (fun _ h s => mem_filter.mpr ⟨mem_univ _, _, h, s⟩) x y S hs paths
    rw [if_pos member]
    exact small
  · omega

private lemma reachFour (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M) (x : V)
    (B : Finset V) (hx : x ∈ B)
    (inside : ∀ p z q y, M.Adj x p → M.Adj p z → M.Adj z q → M.Adj q y → y ∈ B) :
    51 ≤ B.card := by
  let T := B.erase x
  let route (z y : V) := ∃ p q, M.Adj x p ∧ M.Adj p z ∧ M.Adj z q ∧ M.Adj q y ∧
    x ≠ z ∧ p ≠ q ∧ z ≠ y
  obtain ⟨S, hs, starts⟩ := branches reg no4 x (M.neighborFinset x) (by rfl)
  rw [card_neighborFinset_eq_degree, reg x] at hs
  have many (z : V) (hz : z ∈ S) : 9 ≤ (T.bipartiteAbove route z).card := by
    obtain ⟨zx, p, hp, pz⟩ := starts z hz
    have xp := (M.mem_neighborFinset _ _).mp hp
    have hpz := (M.mem_neighborFinset z p).mpr pz.symm
    obtain ⟨Y, hy, finish⟩ := branches reg no4 z ((M.neighborFinset z).erase p)
      (erase_subset _ _)
    rw [card_erase_of_mem hpz, card_neighborFinset_eq_degree, reg z] at hy
    refine le_trans hy.ge (card_le_card ?_)
    intro y h
    obtain ⟨yz, q, hq, qy⟩ := finish y h
    obtain ⟨qp, hq⟩ := mem_erase.mp hq
    have zq := (M.mem_neighborFinset _ _).mp hq
    have yx := apart no4 zq pz.symm qy xp.symm qp yz
    exact mem_filter.mpr
      ⟨mem_erase.mpr ⟨yx, inside p z q y xp pz zq qy⟩,
       p, q, xp, pz, zq, qy, zx.symm, qp.symm, yz.symm⟩
  obtain ⟨U, hu, cap⟩ := fewCrowded reg tri no4 no8 x
  have count : 108 ≤ T.card * 2 + 8 := by
    calc
      108 = ∑ _ ∈ S, (9 : ℕ) := by simp [hs]
      _ ≤ ∑ z ∈ S, (T.bipartiteAbove route z).card := sum_le_sum many
      _ = ∑ y ∈ T, (S.bipartiteBelow route y).card :=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow route
      _ ≤ ∑ y ∈ T, (2 + (if y ∈ U then 1 else 0) : ℕ) := by
        apply sum_le_sum
        intro y _
        exact cap y _ fun _ hz => (mem_filter.mp hz).2
      _ ≤ T.card * 2 + 8 := by
        rw [sum_add_distrib, sum_const_nat (m := 2) (fun _ _ => rfl), ← card_filter]
        exact Nat.add_le_add_left ((card_le_card (show T.filter (fun y => y ∈ U) ⊆ U
          from fun _ h => (mem_filter.mp h).2)).trans hu) _
  have ht : T.card = B.card - 1 := card_erase_of_mem hx
  omega

/-- Theorem A: Without C6, every four-step endpoint from x is reached by at most one
middle vertex z ∈ S, forcing 1 + 108 = 109 ≤ |V|. -/
private lemma noC6_card_ge_109 (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no6 : ¬ cycleGraph 6 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    (x : V) : 109 ≤ Fintype.card V := by
  let T := (univ : Finset V).erase x
  let route (z y : V) := ∃ p q, M.Adj x p ∧ M.Adj p z ∧ M.Adj z q ∧ M.Adj q y ∧
    x ≠ z ∧ p ≠ q ∧ z ≠ y
  obtain ⟨S, hs, starts⟩ := branches reg no4 x (M.neighborFinset x) (by rfl)
  rw [card_neighborFinset_eq_degree, reg x] at hs
  have many (z : V) (hz : z ∈ S) : 9 ≤ (T.bipartiteAbove route z).card := by
    obtain ⟨zx, p, hp, pz⟩ := starts z hz
    have xp := (M.mem_neighborFinset _ _).mp hp
    have hpz := (M.mem_neighborFinset z p).mpr pz.symm
    obtain ⟨Y, hy, finish⟩ := branches reg no4 z ((M.neighborFinset z).erase p)
      (erase_subset _ _)
    rw [card_erase_of_mem hpz, card_neighborFinset_eq_degree, reg z] at hy
    refine le_trans hy.ge (card_le_card ?_)
    intro y h
    obtain ⟨yz, q, hq, qy⟩ := finish y h
    obtain ⟨qp, hq⟩ := mem_erase.mp hq
    have zq := (M.mem_neighborFinset _ _).mp hq
    have yx := apart no4 zq pz.symm qy xp.symm qp yz
    exact mem_filter.mpr
      ⟨mem_erase.mpr ⟨yx, mem_univ _⟩,
       p, q, xp, pz, zq, qy, zx.symm, qp.symm, yz.symm⟩
  have unique (y : V) : (S.bipartiteBelow route y).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro z₁ hz₁ z₂ hz₂
    by_contra hne
    obtain ⟨p₁, q₁, xp₁, p₁z₁, z₁q₁, q₁y, xz₁, p₁q₁, z₁y⟩ := (mem_filter.mp hz₁).2
    obtain ⟨p₂, q₂, xp₂, p₂z₂, z₂q₂, q₂y, xz₂, p₂q₂, z₂y⟩ := (mem_filter.mp hz₂).2
    by_cases hp : p₁ = p₂
    · subst hp
      have hq : q₁ ≠ q₂ := by
        intro hq; subst hq
        exact no4 (shortSquare p₁z₁ z₁q₁ z₂q₂.symm p₂z₂.symm p₁q₁ hne)
      exact no6 (sixOfTrace tri p₁z₁ z₁q₁ q₁y q₂y.symm z₂q₂.symm p₂z₂.symm
        p₁q₁ z₁y hq z₂y.symm p₂q₂.symm (Ne.symm hne))
    · by_cases hq : q₁ = q₂
      · subst hq
        exact no6 (sixOfTrace tri xp₁ p₁z₁ z₁q₁ z₂q₂.symm p₂z₂.symm xp₂.symm
          xz₁ p₁q₁ hne p₂q₂.symm xz₂.symm (Ne.symm hp))
      · exact noTrace tri no4 no8 xp₁ p₁z₁ z₁q₁ q₁y q₂y.symm z₂q₂.symm p₂z₂.symm xp₂.symm
          xz₁ p₁q₁ z₁y hq z₂y.symm p₂q₂.symm xz₂.symm (Ne.symm hp)
  have count : 108 ≤ T.card := by
    calc
      108 = ∑ _ ∈ S, (9 : ℕ) := by simp [hs]
      _ ≤ ∑ z ∈ S, (T.bipartiteAbove route z).card := sum_le_sum many
      _ = ∑ y ∈ T, (S.bipartiteBelow route y).card :=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow route
      _ ≤ ∑ _ ∈ T, (1 : ℕ) := sum_le_sum fun y _ => unique y
      _ = T.card := by simp
  have ht : T.card = Fintype.card V - 1 := by
    rw [show T = univ.erase x from rfl, card_erase_of_mem (mem_univ x), card_univ]
  omega

omit [Fintype V] [DecidableRel M.Adj] in
/-- Every closed walk of odd length contains a simple cycle of odd length ≤ its length. -/
private lemma odd_walk_has_odd_cycle :
    ∀ (L : ℕ) {u : V} (p : M.Walk u u), p.length = L → Odd L →
      ∃ k, 3 ≤ k ∧ Odd k ∧ k ≤ L ∧ cycleGraph k ⊑ M := by
  intro L
  induction L using Nat.strong_induction_on with
  | h L ih =>
    intro u p hp hodd
    cases p with
    | nil =>
      simp at hp
      rw [← hp] at hodd
      exact (Nat.not_odd_zero hodd).elim
    | @cons _ v _ huv q =>
      have hlen : q.length + 1 = L := by simpa using hp
      by_cases hpath : q.IsPath
      · have h3 : 3 ≤ (Walk.cons huv q).length := by
          have h1 : (Walk.cons huv q).length ≠ 1 := by
            intro h1
            have hq0 : q.length = 0 := by simpa using h1
            cases q with
            | nil => exact huv.ne rfl
            | cons _ _ => simp at hq0
          rw [hp]
          obtain ⟨m, hm⟩ := hodd
          omega
        have hcyc : (Walk.cons huv q).IsCycle :=
          Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨by simpa [Walk.tail_cons] using hpath, h3⟩
        refine ⟨L, by omega, hodd, le_refl _, ?_⟩
        exact (cycleGraph_isContained_iff (by omega : 2 < L)).mpr ⟨u, Walk.cons huv q, hcyc, hp⟩
      · have hnd : ¬ q.support.Nodup := fun h => hpath (Walk.IsPath.mk' h)
        -- Split q at a repeated vertex w
        have hsplit : ∃ (w : V) (q₁ : M.Walk v w) (c : M.Walk w w) (q₂ : M.Walk w u),
            0 < c.length ∧ q₁.length + c.length + q₂.length = q.length := by
          clear ih hodd hp hlen hpath huv L
          induction q with
          | nil => exact (hnd (by simp)).elim
          | @cons a b c hab q' ihq =>
            rw [Walk.support_cons, List.nodup_cons] at hnd
            push Not at hnd
            by_cases ha : a ∈ q'.support
            · let p₁ := q'.takeUntil a ha
              let p₂ := q'.dropUntil a ha
              refine ⟨a, .nil, .cons hab p₁, p₂, by simp, ?_⟩
              have hcat := congrArg Walk.length (Walk.take_spec q' ha)
              simp only [Walk.length_append] at hcat
              simp [p₁, p₂]
              omega
            · obtain ⟨w, q₁, cyc, q₂, hpos, hsum⟩ := ihq (hnd ha)
              exact ⟨w, .cons hab q₁, cyc, q₂, hpos, by simp; omega⟩
        obtain ⟨w, q₁, c, q₂, hcpos, hsum⟩ := hsplit
        by_cases hcodd : Odd c.length
        · obtain ⟨k, hk3, hkodd, hkle, hk⟩ := ih c.length (by omega) c rfl hcodd
          exact ⟨k, hk3, hkodd, by omega, hk⟩
        · have hceven : Even c.length := Nat.not_odd_iff_even.mp hcodd
          let p' : M.Walk u u := (Walk.cons huv q₁).append q₂
          have hp'len : p'.length = 1 + q₁.length + q₂.length := by
            simp [p', Walk.length_append]; omega
          have hp'odd : Odd p'.length := by
            obtain ⟨m, hm⟩ := hodd
            obtain ⟨r, hr⟩ := hceven
            refine ⟨m - r, ?_⟩
            omega
          obtain ⟨k, hk3, hkodd, hkle, hk⟩ := ih p'.length (by omega) p' rfl hp'odd
          exact ⟨k, hk3, hkodd, by omega, hk⟩

omit [Fintype V] [DecidableRel M.Adj] in
/-- No odd cycle of length ≤ 9 forbids closed odd walks of length ≤ 9. -/
private lemma no_short_odd_walk
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    {u : V} (p : M.Walk u u) (hodd : Odd p.length) (hle : p.length ≤ 9)
    (no5 : ¬ cycleGraph 5 ⊑ M) (no7 : ¬ cycleGraph 7 ⊑ M) (no9 : ¬ cycleGraph 9 ⊑ M) :
    False := by
  obtain ⟨k, hk3, hkodd, hkle, hck⟩ := odd_walk_has_odd_cycle p.length p rfl hodd
  have hk_cases : k = 3 ∨ k = 5 ∨ k = 7 ∨ k = 9 := by
    obtain ⟨m, rfl⟩ := hkodd; omega
  rcases hk_cases with rfl | rfl | rfl | rfl
  · obtain ⟨a, c, hc, hcl⟩ := (cycleGraph_isContained_iff (by decide : 2 < 3)).mp hck
    cases c with
    | nil => simp at hcl
    | @cons _ b _ hab c1 =>
      cases c1 with
      | nil => simp at hcl
      | @cons _ d _ hbd c2 =>
        cases c2 with
        | nil => simp at hcl
        | @cons _ e _ hde c3 =>
          cases c3 with
          | nil => exact tri a b d hab hbd hde
          | cons _ _ => simp at hcl
  · exact no5 hck
  · exact no7 hck
  · exact no9 hck

/-- The set of vertices reachable from x by a walk of length 0 or 4. -/
private noncomputable def evenReach (M : SimpleGraph V) [DecidableRel M.Adj] (x : V) : Finset V :=
  univ.filter fun w => w = x ∨ ∃ p z q, M.Adj x p ∧ M.Adj p z ∧ M.Adj z q ∧ M.Adj q w

private lemma evenReach_card (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M) (x : V) :
    51 ≤ (evenReach M x).card :=
  reachFour reg tri no4 no8 x (evenReach M x)
    (mem_filter.mpr ⟨mem_univ _, .inl rfl⟩)
    (fun p z q _ xp pz zq qy => mem_filter.mpr ⟨mem_univ _, .inr ⟨p, z, q, xp, pz, zq, qy⟩⟩)

/-- Theorem B: Without C5, C7, C9, for any edge (x, y) the sets evenReach x and evenReach y
are disjoint, forcing 51 + 51 = 102 ≤ |V|. -/
private lemma noC5_C7_C9_card_ge_102 (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    (no5 : ¬ cycleGraph 5 ⊑ M) (no7 : ¬ cycleGraph 7 ⊑ M) (no9 : ¬ cycleGraph 9 ⊑ M)
    (x : V) : 102 ≤ Fintype.card V := by
  obtain ⟨y, xy⟩ := (M.degree_pos_iff_exists_adj x).mp (by rw [reg x]; decide)
  have hx := evenReach_card reg tri no4 no8 x
  have hy := evenReach_card reg tri no4 no8 y
  have disj : Disjoint (evenReach M x) (evenReach M y) := by
    refine disjoint_left.mpr fun w hwx hwy => ?_
    have wx : ∃ p : M.Walk x w, p.length = 0 ∨ p.length = 4 := by
      rcases (mem_filter.mp hwx).2 with rfl | ⟨p, z, q, xp, pz, zq, qw⟩
      · exact ⟨.nil, .inl rfl⟩
      · exact ⟨.cons xp (.cons pz (.cons zq (.cons qw .nil))), .inr rfl⟩
    have wy : ∃ q : M.Walk y w, q.length = 0 ∨ q.length = 4 := by
      rcases (mem_filter.mp hwy).2 with rfl | ⟨p, z, q, yp, pz, zq, qw⟩
      · exact ⟨.nil, .inl rfl⟩
      · exact ⟨.cons yp (.cons pz (.cons zq (.cons qw .nil))), .inr rfl⟩
    obtain ⟨px, hpx⟩ := wx
    obtain ⟨qy, hqy⟩ := wy
    let cyc : M.Walk x x := px.append (qy.reverse.append (.cons xy.symm .nil))
    have hlen : cyc.length = px.length + qy.length + 1 := by
      simp [cyc, Walk.length_append, Walk.length_reverse]; omega
    have hodd : Odd cyc.length := by
      rcases hpx with h1 | h1 <;> rcases hqy with h2 | h2 <;>
        (rw [hlen, h1, h2]; decide)
    have hle : cyc.length ≤ 9 := by omega
    exact no_short_odd_walk tri cyc hodd hle no5 no7 no9
  have h := card_le_univ (evenReach M x ∪ evenReach M y)
  rw [card_union_of_disjoint disj] at h
  omega

/-- Floor 55 when ¬C5: evenReach x is disjoint from N_1(x). -/
private lemma noC5_card_ge_55 (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    (no5 : ¬ cycleGraph 5 ⊑ M) (x : V) : 55 ≤ Fintype.card V := by
  have hx := evenReach_card reg tri no4 no8 x
  have hn1 : (M.neighborFinset x).card = 4 := by
    rw [card_neighborFinset_eq_degree, reg x]
  have disj : Disjoint (evenReach M x) (M.neighborFinset x) := by
    refine disjoint_left.mpr fun w hwx hwn => ?_
    have xw : M.Adj x w := (M.mem_neighborFinset _ _).mp hwn
    rcases (mem_filter.mp hwx).2 with rfl | ⟨p, z, q, xp, pz, zq, qw⟩
    · exact xw.ne rfl
    · let cyc : M.Walk x x := .cons xp (.cons pz (.cons zq (.cons qw (.cons xw.symm .nil))))
      obtain ⟨k, hk3, hkodd, hkle, hck⟩ := odd_walk_has_odd_cycle 5 cyc rfl (by decide)
      have hk_cases : k = 3 ∨ k = 5 := by obtain ⟨m, rfl⟩ := hkodd; omega
      rcases hk_cases with rfl | rfl
      · obtain ⟨a, c, hc, hcl⟩ := (cycleGraph_isContained_iff (by decide : 2 < 3)).mp hck
        cases c with
        | nil => simp at hcl
        | @cons _ b _ hab c1 =>
          cases c1 with
          | nil => simp at hcl
          | @cons _ d _ hbd c2 =>
            cases c2 with
            | nil => simp at hcl
            | @cons _ e _ hde c3 =>
              cases c3 with
              | nil => exact tri a b d hab hbd hde
              | cons _ _ => simp at hcl
      · exact no5 hck
  have h := card_le_univ (evenReach M x ∪ M.neighborFinset x)
  rw [card_union_of_disjoint disj] at h
  omega

/-- Floor 72 when ¬C5 ∧ ¬C7: evenReach x (≥ 51), N_1(x) (= 4), and N_3(x) (≥ 17) are
pairwise disjoint. -/
private lemma noC5_noC7_card_ge_72 (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    (no5 : ¬ cycleGraph 5 ⊑ M) (no7 : ¬ cycleGraph 7 ⊑ M)
    (x : V) : 72 ≤ Fintype.card V := by
  have hx := evenReach_card reg tri no4 no8 x
  have hn1 : (M.neighborFinset x).card = 4 := by
    rw [card_neighborFinset_eq_degree, reg x]
  obtain ⟨S, hs, starts⟩ := branches reg no4 x (M.neighborFinset x) (by rfl)
  rw [card_neighborFinset_eq_degree, reg x] at hs
  -- N3: vertices reachable from S by a non-backtracking step
  let step3 (z w : V) := ∃ p, M.Adj x p ∧ M.Adj p z ∧ M.Adj z w ∧ z ≠ x ∧ w ≠ p
  let N3 : Finset V := univ.filter fun w => ∃ z ∈ S, step3 z w
  have no_odd_le7 : ∀ (p : M.Walk x x), Odd p.length → p.length ≤ 7 → False := by
    intro p hodd hle
    obtain ⟨k, hk3, hkodd, hkle, hck⟩ := odd_walk_has_odd_cycle p.length p rfl hodd
    have hk_cases : k = 3 ∨ k = 5 ∨ k = 7 := by obtain ⟨m, rfl⟩ := hkodd; omega
    rcases hk_cases with rfl | rfl | rfl
    · obtain ⟨a, c, hc, hcl⟩ := (cycleGraph_isContained_iff (by decide : 2 < 3)).mp hck
      cases c with
      | nil => simp at hcl
      | @cons _ b _ hab c1 =>
        cases c1 with
        | nil => simp at hcl
        | @cons _ d _ hbd c2 =>
          cases c2 with
          | nil => simp at hcl
          | @cons _ e _ hde c3 =>
            cases c3 with
            | nil => exact tri a b d hab hbd hde
            | cons _ _ => simp at hcl
    · exact no5 hck
    · exact no7 hck
  -- Every z ∈ S has 3 continuations in N3
  have out3 (z : V) (hz : z ∈ S) : 3 ≤ (N3.bipartiteAbove step3 z).card := by
    obtain ⟨zx, p, hp, pz⟩ := starts z hz
    have xp := (M.mem_neighborFinset _ _).mp hp
    have hpz := (M.mem_neighborFinset z p).mpr pz.symm
    have hcard : ((M.neighborFinset z).erase p).card = 3 := by
      rw [card_erase_of_mem hpz, card_neighborFinset_eq_degree, reg z]
    rw [← hcard]
    refine card_le_card fun w hw => ?_
    obtain ⟨wp, hzw⟩ := mem_erase.mp hw
    have zw := (M.mem_neighborFinset _ _).mp hzw
    have hst : step3 z w := ⟨p, xp, pz, zw, zx, wp⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, z, hz, hst⟩, hst⟩
  -- At most one vertex w ∈ N3 has ≥ 3 predecessors in S (via tripleUnique), and at most 4
  let E3 : Finset V := N3.filter fun w => 3 ≤ (S.bipartiteBelow step3 w).card
  have hE3 : E3.card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro w₁ hw₁ w₂ hw₂
    have h1 := (mem_filter.mp hw₁).2
    have h2 := (mem_filter.mp hw₂).2
    let B₁ := S.bipartiteBelow step3 w₁
    let B₂ := S.bipartiteBelow step3 w₂
    have getP (w : V) (B : Finset V) (hB : B = S.bipartiteBelow step3 w) (h3 : 3 ≤ B.card) :
        ∃ P : Finset V, 3 ≤ P.card ∧
          ∀ p ∈ P, M.Adj x p ∧ p ≠ w ∧ ∃ z, z ≠ x ∧ M.Adj p z ∧ M.Adj z w := by
      let _ : Nonempty V := ⟨x⟩
      have ex : ∀ z ∈ B, ∃ p, M.Adj x p ∧ M.Adj p z ∧ M.Adj z w ∧ z ≠ x ∧ w ≠ p := by
        intro z hz
        rw [hB] at hz
        exact (mem_filter.mp hz).2
      choose! p hp using ex
      have pinj : Set.InjOn p B := by
        intro z₁ hz₁ z₂ hz₂ heq
        obtain ⟨xp₁, p₁z₁, z₁w, _, _⟩ := hp z₁ hz₁
        obtain ⟨_, p₂z₂, z₂w, _, wp₂⟩ := hp z₂ hz₂
        rw [← heq] at p₂z₂ wp₂
        by_contra hne
        exact no4 (shortSquare p₁z₁ z₁w z₂w.symm p₂z₂.symm wp₂.symm hne)
      refine ⟨B.image p, by rwa [card_image_of_injOn pinj], ?_⟩
      intro r hr
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hr
      obtain ⟨xp, pz, zw, zx, wp⟩ := hp z hz
      exact ⟨xp, wp.symm, z, zx, pz, zw⟩
    obtain ⟨P₁, hP₁, s₁⟩ := getP w₁ B₁ rfl h1
    obtain ⟨P₂, hP₂, s₂⟩ := getP w₂ B₂ rfl h2
    exact tripleUnique reg tri no4 no8 hP₁ hP₂ s₁ s₂
  have cap4 (w : V) : (S.bipartiteBelow step3 w).card ≤ 4 := by
    have incl : S.bipartiteBelow step3 w ⊆ M.neighborFinset w := by
      intro z hz
      obtain ⟨_, _, _, zw, _, _⟩ := (mem_filter.mp hz).2
      exact (M.mem_neighborFinset _ _).mpr zw.symm
    exact (card_le_card incl).trans (by rw [card_neighborFinset_eq_degree, reg w])
  have hN3 : 17 ≤ N3.card := by
    have count : 36 ≤ N3.card * 2 + 2 := by
      calc
        36 = ∑ _ ∈ S, (3 : ℕ) := by simp [hs]
        _ ≤ ∑ z ∈ S, (N3.bipartiteAbove step3 z).card := sum_le_sum out3
        _ = ∑ w ∈ N3, (S.bipartiteBelow step3 w).card :=
          sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow step3
        _ ≤ ∑ w ∈ N3, (2 + (if w ∈ E3 then 2 else 0) : ℕ) := by
          apply sum_le_sum
          intro w hw
          by_cases hmem : w ∈ E3
          · rw [if_pos hmem]; exact cap4 w
          · rw [if_neg hmem]
            have : ¬ 3 ≤ (S.bipartiteBelow step3 w).card := fun h3 =>
              hmem (mem_filter.mpr ⟨hw, h3⟩)
            omega
        _ ≤ N3.card * 2 + 2 := by
          rw [sum_add_distrib, sum_const_nat (m := 2) (fun _ _ => rfl)]
          have hsum : ∑ w ∈ N3, (if w ∈ E3 then 2 else 0) = (N3.filter (· ∈ E3)).card * 2 := by
            rw [← sum_filter, sum_const_nat (m := 2) (fun _ _ => rfl)]
          rw [hsum]
          have hsub : (N3.filter (· ∈ E3)).card ≤ E3.card :=
            card_le_card fun _ h => (mem_filter.mp h).2
          omega
    omega
  -- Pairwise disjointness of evenReach M x, N1(x), and N3
  have d_EN1 : Disjoint (evenReach M x) (M.neighborFinset x) := by
    refine disjoint_left.mpr fun w hwx hwn => ?_
    have xw : M.Adj x w := (M.mem_neighborFinset _ _).mp hwn
    rcases (mem_filter.mp hwx).2 with rfl | ⟨p, z, q, xp, pz, zq, qw⟩
    · exact xw.ne rfl
    · exact no_odd_le7 (.cons xp (.cons pz (.cons zq (.cons qw (.cons xw.symm .nil)))))
        (by simp; decide) (by simp)
  have d_EN3 : Disjoint (evenReach M x) N3 := by
    refine disjoint_left.mpr fun w hwx hwn => ?_
    obtain ⟨z, _, p, xp, pz, zw, _, _⟩ := (mem_filter.mp hwn).2
    rcases (mem_filter.mp hwx).2 with rfl | ⟨p', z', q', xp', p'z', z'q', q'w⟩
    · exact tri w p z xp pz zw
    · exact no_odd_le7
        (.cons xp' (.cons p'z' (.cons z'q' (.cons q'w (.cons zw.symm (.cons pz.symm (.cons xp.symm .nil)))))))
        (by simp; decide) (by simp)
  have d_N1N3 : Disjoint (M.neighborFinset x) N3 := by
    refine disjoint_left.mpr fun w hwn1 hwn3 => ?_
    have xw : M.Adj x w := (M.mem_neighborFinset _ _).mp hwn1
    obtain ⟨z, _, p, xp, pz, zw, zx, wp⟩ := (mem_filter.mp hwn3).2
    exact no4 (shortSquare xp pz zw xw.symm zx.symm wp.symm)
  have h1 := card_le_univ (evenReach M x ∪ M.neighborFinset x ∪ N3)
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨d_EN3, d_N1N3⟩),
      card_union_of_disjoint d_EN1] at h1
  omega

end Counting

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (M : SimpleGraph V) [DecidableRel M.Adj],
    51 ≤ Fintype.card V → Fintype.card V ≤ 100 → M.IsRegularOfDegree 4 →
    ¬ cycleGraph 4 ⊑ M → ¬ cycleGraph 8 ⊑ M → ¬ M.IsBipartite →
    (∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a) →
    cycleGraph 6 ⊑ M → cycleGraph 5 ⊑ M →
    cycleGraph 16 ⊑ M ∨ cycleGraph 32 ⊑ M ∨ cycleGraph 64 ⊑ M

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (M : SimpleGraph V) [DecidableRel M.Adj],
    55 ≤ Fintype.card V → Fintype.card V ≤ 100 → M.IsRegularOfDegree 4 →
    ¬ cycleGraph 4 ⊑ M → ¬ cycleGraph 8 ⊑ M → ¬ M.IsBipartite →
    (∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a) →
    cycleGraph 6 ⊑ M → ¬ cycleGraph 5 ⊑ M → cycleGraph 7 ⊑ M →
    cycleGraph 16 ⊑ M ∨ cycleGraph 32 ⊑ M ∨ cycleGraph 64 ⊑ M

def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (M : SimpleGraph V) [DecidableRel M.Adj],
    72 ≤ Fintype.card V → Fintype.card V ≤ 100 → M.IsRegularOfDegree 4 →
    ¬ cycleGraph 4 ⊑ M → ¬ cycleGraph 8 ⊑ M → ¬ M.IsBipartite →
    (∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a) →
    cycleGraph 6 ⊑ M → ¬ cycleGraph 5 ⊑ M → ¬ cycleGraph 7 ⊑ M → cycleGraph 9 ⊑ M →
    cycleGraph 16 ⊑ M ∨ cycleGraph 32 ⊑ M ∨ cycleGraph 64 ⊑ M

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 V _ M _ hlo hhi hreg hno4 hno8 hnbip htri
  have ⟨x⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hC6 : cycleGraph 6 ⊑ M := by
    by_contra hno6
    have := noC6_card_ge_109 hreg htri hno4 hno6 hno8 x
    omega
  by_cases hC5 : cycleGraph 5 ⊑ M
  · exact h1 V M hlo hhi hreg hno4 hno8 hnbip htri hC6 hC5
  · by_cases hC7 : cycleGraph 7 ⊑ M
    · have h55 := noC5_card_ge_55 hreg htri hno4 hno8 hC5 x
      exact h2 V M h55 hhi hreg hno4 hno8 hnbip htri hC6 hC5 hC7
    · have hC9 : cycleGraph 9 ⊑ M := by
        by_contra hno9
        have := noC5_C7_C9_card_ge_102 hreg htri hno4 hno8 hC5 hC7 hno9 x
        omega
      have h72 := noC5_noC7_card_ge_72 hreg htri hno4 hno8 hC5 hC7 x
      exact h3 V M h72 hhi hreg hno4 hno8 hnbip htri hC6 hC5 hC7 hC9

end OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
