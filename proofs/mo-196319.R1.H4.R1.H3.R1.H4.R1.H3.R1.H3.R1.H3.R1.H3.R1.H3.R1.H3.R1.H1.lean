import OMAReductions.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1

open Finset

-- =========================================================================
-- PURE NAT / BOOL COMPUTATIONAL ENGINE (NO FIN/CLASSICAL/OMEGA IN KERNEL)
-- =========================================================================

private def b2n (b : Bool) : Nat := if b then 1 else 0

private lemma b2n_le_one (b : Bool) : b2n b ≤ 1 := by
  cases b <;> decide

private lemma b2n_false : b2n false = 0 := rfl
private lemma b2n_true : b2n true = 1 := rfl

private lemma nat_ble_true {a b : Nat} (h : Nat.ble a b = true) : a ≤ b :=
  Nat.ble_eq.mp h

private lemma nat_ble_of_le {a b : Nat} (h : a ≤ b) : Nat.ble a b = true :=
  Nat.ble_eq.mpr h

private lemma nat_ble_of_gt {a b : Nat} (h : ¬ a ≤ b) : Nat.ble a b = false := by
  cases hb : Nat.ble a b
  · rfl
  · exact absurd (Nat.ble_eq.mp hb) h

private lemma nat_blt_true {a b : Nat} (h : Nat.blt a b = true) : a < b := by
  change Nat.ble (a + 1) b = true at h
  exact Nat.ble_eq.mp h

private lemma nat_beq_true {a b : Nat} (h : Nat.beq a b = true) : a = b :=
  Nat.eq_of_beq_eq_true h

private lemma nat_beq_of_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h

private lemma nat_beq_false {a b : Nat} (h : (!Nat.beq a b) = true) : a ≠ b := by
  intro heq; subst heq; simp at h

private lemma bool_eq_false_of_not {b : Bool} (h : (!b) = true) : b = false := by
  cases b <;> simp_all

private def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, p => allBelow n p && p n

private lemma allBelow_ok : ∀ (n : Nat) (p : Nat → Bool),
    allBelow n p = true → ∀ k, k < n → p k = true
  | 0, _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, p, h, k, hk => by
    simp only [allBelow, Bool.and_eq_true] at h
    by_cases hkn : k = n
    · subst hkn; exact h.2
    · exact allBelow_ok n p h.1 k (by omega)

private def deg8N (g : Nat → Nat → Bool) (i : Nat) : Nat :=
  b2n (g i 0) + b2n (g i 1) + b2n (g i 2) + b2n (g i 3) +
  b2n (g i 4) + b2n (g i 5) + b2n (g i 6) + b2n (g i 7)

private def cn8N (g : Nat → Nat → Bool) (a b : Nat) : Nat :=
  b2n (g a 0 && g b 0) + b2n (g a 1 && g b 1) + b2n (g a 2 && g b 2) + b2n (g a 3 && g b 3) +
  b2n (g a 4 && g b 4) + b2n (g a 5 && g b 5) + b2n (g a 6 && g b 6) + b2n (g a 7 && g b 7)

private def all8N (p : Nat → Bool) : Bool :=
  p 0 && p 1 && p 2 && p 3 && p 4 && p 5 && p 6 && p 7

private def any8N (p : Nat → Bool) : Bool :=
  p 0 || p 1 || p 2 || p 3 || p 4 || p 5 || p 6 || p 7

private lemma all8N_iff (p : Nat → Bool) : all8N p = true ↔ ∀ i : Fin 8, p i.1 = true := by
  constructor
  · intro h i
    simp only [all8N, Bool.and_eq_true] at h
    fin_cases i <;> tauto
  · intro h
    have h0 : p 0 = true := h 0
    have h1 : p 1 = true := h 1
    have h2 : p 2 = true := h 2
    have h3 : p 3 = true := h 3
    have h4 : p 4 = true := h 4
    have h5 : p 5 = true := h 5
    have h6 : p 6 = true := h 6
    have h7 : p 7 = true := h 7
    simp [all8N, h0, h1, h2, h3, h4, h5, h6, h7]

private lemma any8N_iff (p : Nat → Bool) : any8N p = true ↔ ∃ i : Fin 8, p i.1 = true := by
  constructor
  · intro h
    simp only [any8N, Bool.or_eq_true] at h
    rcases h with ((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩
    · exact ⟨3, h3⟩
    · exact ⟨4, h4⟩
    · exact ⟨5, h5⟩
    · exact ⟨6, h6⟩
    · exact ⟨7, h7⟩
  · rintro ⟨i, hi⟩
    simp only [any8N, Bool.or_eq_true]
    fin_cases i <;> tauto

private def deg8 (g : Fin 8 → Fin 8 → Bool) (i : Fin 8) : Nat :=
  b2n (g i 0) + b2n (g i 1) + b2n (g i 2) + b2n (g i 3) +
  b2n (g i 4) + b2n (g i 5) + b2n (g i 6) + b2n (g i 7)

private def cn8 (g : Fin 8 → Fin 8 → Bool) (a b : Fin 8) : Nat :=
  b2n (g a 0 && g b 0) + b2n (g a 1 && g b 1) + b2n (g a 2 && g b 2) + b2n (g a 3 && g b 3) +
  b2n (g a 4 && g b 4) + b2n (g a 5 && g b 5) + b2n (g a 6 && g b 6) + b2n (g a 7 && g b 7)

private lemma deg8N_eq {gn : Nat → Nat → Bool} {g : Fin 8 → Fin 8 → Bool}
    (hag : ∀ u v : Fin 8, gn u.1 v.1 = g u v) (i : Fin 8) : deg8N gn i.1 = deg8 g i := by
  have h0 : gn i.1 0 = g i 0 := hag i 0
  have h1 : gn i.1 1 = g i 1 := hag i 1
  have h2 : gn i.1 2 = g i 2 := hag i 2
  have h3 : gn i.1 3 = g i 3 := hag i 3
  have h4 : gn i.1 4 = g i 4 := hag i 4
  have h5 : gn i.1 5 = g i 5 := hag i 5
  have h6 : gn i.1 6 = g i 6 := hag i 6
  have h7 : gn i.1 7 = g i 7 := hag i 7
  simp only [deg8N, deg8, h0, h1, h2, h3, h4, h5, h6, h7]

private lemma cn8N_eq {gn : Nat → Nat → Bool} {g : Fin 8 → Fin 8 → Bool}
    (hag : ∀ u v : Fin 8, gn u.1 v.1 = g u v) (a b : Fin 8) : cn8N gn a.1 b.1 = cn8 g a b := by
  have ha0 : gn a.1 0 = g a 0 := hag a 0; have hb0 : gn b.1 0 = g b 0 := hag b 0
  have ha1 : gn a.1 1 = g a 1 := hag a 1; have hb1 : gn b.1 1 = g b 1 := hag b 1
  have ha2 : gn a.1 2 = g a 2 := hag a 2; have hb2 : gn b.1 2 = g b 2 := hag b 2
  have ha3 : gn a.1 3 = g a 3 := hag a 3; have hb3 : gn b.1 3 = g b 3 := hag b 3
  have ha4 : gn a.1 4 = g a 4 := hag a 4; have hb4 : gn b.1 4 = g b 4 := hag b 4
  have ha5 : gn a.1 5 = g a 5 := hag a 5; have hb5 : gn b.1 5 = g b 5 := hag b 5
  have ha6 : gn a.1 6 = g a 6 := hag a 6; have hb6 : gn b.1 6 = g b 6 := hag b 6
  have ha7 : gn a.1 7 = g a 7 := hag a 7; have hb7 : gn b.1 7 = g b 7 := hag b 7
  simp only [cn8N, cn8, ha0, hb0, ha1, hb1, ha2, hb2, ha3, hb3, ha4, hb4, ha5, hb5, ha6, hb6, ha7, hb7]

private lemma deg8_eq_card (g : Fin 8 → Fin 8 → Bool) (i : Fin 8) :
    deg8 g i = (Finset.univ.filter (fun j : Fin 8 => g i j = true)).card := by
  rw [Finset.card_filter, Fin.sum_univ_eight]
  simp [deg8, b2n]

private lemma cn8_eq_card (g : Fin 8 → Fin 8 → Bool) (a b : Fin 8) :
    cn8 g a b = (Finset.univ.filter (fun c : Fin 8 => g a c = true ∧ g b c = true)).card := by
  rw [Finset.card_filter, Fin.sum_univ_eight]
  simp [cn8, b2n, Bool.and_eq_true]

-- =========================================================================
-- BOOLEAN STATEMENT AND EQUIV INVARIANCE
-- =========================================================================

private structure GoodGraph (maxDeg : Nat) (g : Fin 8 → Fin 8 → Bool) : Prop where
  sym : ∀ i j, g i j = g j i
  irr : ∀ i, g i i = false
  deg3 : ∀ i, 3 ≤ deg8 g i
  degMax : ∀ i, deg8 g i ≤ maxDeg
  noK4 : ∀ a b c d : Fin 8,
    g a b = true → g a c = true → g a d = true →
    g b c = true → g b d = true → g c d = true → False
  noK23 : ∀ a b : Fin 8, a ≠ b → cn8 g a b ≤ 2
  not3 : ¬ ∃ c : Fin 8 → Fin 3, ∀ i j, g i j = true → c i ≠ c j
  crit : ∀ del : Fin 8, ∃ c : Fin 8 → Fin 3,
    ∀ i j, i ≠ del → j ≠ del → g i j = true → c i ≠ c j

private def q8Edges : List (Fin 8 × Fin 8) :=
  [(0,5),(0,6),(0,7),(1,2),(1,3),(1,6),(1,7),(2,3),(2,5),(3,4),(3,5),(3,7),(4,5),(4,6)]

private def TargetGoal (g : Fin 8 → Fin 8 → Bool) : Prop :=
  (∃ v0 v1 v2 v3 v4 v6 : Fin 8,
    v0 ≠ v2 ∧ v1 ≠ v3 ∧ v4 ≠ v6 ∧
    g v3 v4 = true ∧ g v2 v3 = true ∧ g v2 v4 = true ∧ g v0 v3 = true ∧ g v0 v4 = true ∧
    g v1 v2 = true ∧ g v1 v4 = true ∧ g v0 v6 = true ∧ g v3 v6 = true ∧ g v0 v2 = false) ∨
  (∃ p : Fin 8 ≃ Fin 8,
    (∀ q ∈ q8Edges, g (p q.1) (p q.2) = true) ∧
    g (p 1) (p 5) = false ∧ g (p 4) (p 7) = false ∧ g (p 0) (p 1) = false ∧ g (p 2) (p 6) = false)

private lemma deg8_pullback (g : Fin 8 → Fin 8 → Bool) (π : Fin 8 ≃ Fin 8) (i : Fin 8) :
    deg8 (fun a b => g (π a) (π b)) i = deg8 g (π i) := by
  rw [deg8_eq_card, deg8_eq_card]
  refine Finset.card_bij (fun j _ => π j) ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
  · intro j1 _ j2 _ h; exact π.injective h
  · intro k hk
    refine ⟨π.symm k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, π.apply_symm_apply k⟩
    simpa [π.apply_symm_apply] using (Finset.mem_filter.mp hk).2

private lemma cn8_pullback (g : Fin 8 → Fin 8 → Bool) (π : Fin 8 ≃ Fin 8) (a b : Fin 8) :
    cn8 (fun x y => g (π x) (π y)) a b = cn8 g (π a) (π b) := by
  rw [cn8_eq_card, cn8_eq_card]
  refine Finset.card_bij (fun j _ => π j) ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
  · intro j1 _ j2 _ h; exact π.injective h
  · intro k hk
    refine ⟨π.symm k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, π.apply_symm_apply k⟩
    simpa [π.apply_symm_apply] using (Finset.mem_filter.mp hk).2

private lemma goodGraph_pullback {maxDeg : Nat} {g : Fin 8 → Fin 8 → Bool}
    (hg : GoodGraph maxDeg g) (π : Fin 8 ≃ Fin 8) :
    GoodGraph maxDeg (fun a b => g (π a) (π b)) where
  sym i j := hg.sym (π i) (π j)
  irr i := hg.irr (π i)
  deg3 i := by rw [deg8_pullback]; exact hg.deg3 (π i)
  degMax i := by rw [deg8_pullback]; exact hg.degMax (π i)
  noK4 a b c d := hg.noK4 (π a) (π b) (π c) (π d)
  noK23 a b hab := by
    rw [cn8_pullback]
    exact hg.noK23 (π a) (π b) (fun h => hab (π.injective h))
  not3 := by
    rintro ⟨c, hc⟩
    apply hg.not3
    refine ⟨fun x => c (π.symm x), fun i j hij => ?_⟩
    exact hc (π.symm i) (π.symm j) (by simpa [π.apply_symm_apply] using hij)
  crit del := by
    obtain ⟨c, hc⟩ := hg.crit (π del)
    refine ⟨fun x => c (π x), fun i j hi hj hij => ?_⟩
    exact hc (π i) (π j) (fun h => hi (π.injective h)) (fun h => hj (π.injective h)) hij

private lemma targetGoal_of_pullback {g : Fin 8 → Fin 8 → Bool} (π : Fin 8 ≃ Fin 8)
    (h : TargetGoal (fun a b => g (π a) (π b))) : TargetGoal g := by
  rcases h with ⟨v0, v1, v2, v3, v4, v6, h02, h13, h46, e1, e2, e3, e4, e5, e6, e7, e8, e9, hn⟩ |
    ⟨p, he, n1, n2, n3, n4⟩
  · exact Or.inl ⟨π v0, π v1, π v2, π v3, π v4, π v6,
      fun h => h02 (π.injective h), fun h => h13 (π.injective h), fun h => h46 (π.injective h),
      e1, e2, e3, e4, e5, e6, e7, e8, e9, hn⟩
  · exact Or.inr ⟨p.trans π, he, n1, n2, n3, n4⟩

-- =========================================================================
-- CERTIFICATE TYPES AND SOUNDNESS (PURE NAT)
-- =========================================================================

private inductive Cert
  | none
  | k4 (a b c d : Nat)
  | col (c0 c1 c2 c3 c4 c5 c6 c7 : Nat)
  | g1 (v0 v1 v2 v3 v4 v6 : Nat)
  | q8 (p0 p1 p2 p3 p4 p5 p6 p7 : Nat)
  | moser (del a b1 b2 d1 c1 c2 d2 : Nat)

private def lookupCert (key : Nat) : List (Nat × Cert) → Cert
  | [] => Cert.none
  | (k, w) :: rest => if Nat.beq k key then w else lookupCert key rest

private def at8 (x0 x1 x2 x3 x4 x5 x6 x7 i : Nat) : Nat :=
  match i with
  | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3
  | 4 => x4 | 5 => x5 | 6 => x6 | _ => x7

private def checkCert (g : Nat → Nat → Bool) : Cert → Bool
  | Cert.none => false
  | Cert.k4 a b c d =>
    Nat.blt a 8 && Nat.blt b 8 && Nat.blt c 8 && Nat.blt d 8 &&
    g a b && g a c && g a d && g b c && g b d && g c d
  | Cert.col c0 c1 c2 c3 c4 c5 c6 c7 =>
    let f := at8 c0 c1 c2 c3 c4 c5 c6 c7
    all8N (fun i => Nat.blt (f i) 3) &&
    all8N (fun i => all8N (fun j => !g i j || !Nat.beq (f i) (f j)))
  | Cert.g1 v0 v1 v2 v3 v4 v6 =>
    Nat.blt v0 8 && Nat.blt v1 8 && Nat.blt v2 8 &&
    Nat.blt v3 8 && Nat.blt v4 8 && Nat.blt v6 8 &&
    !Nat.beq v0 v2 && !Nat.beq v1 v3 && !Nat.beq v4 v6 &&
    g v3 v4 && g v2 v3 && g v2 v4 && g v0 v3 && g v0 v4 &&
    g v1 v2 && g v1 v4 && g v0 v6 && g v3 v6 && !g v0 v2
  | Cert.q8 p0 p1 p2 p3 p4 p5 p6 p7 =>
    let p := at8 p0 p1 p2 p3 p4 p5 p6 p7
    all8N (fun i => Nat.blt (p i) 8) &&
    all8N (fun i => all8N (fun j => Nat.beq i j || !Nat.beq (p i) (p j))) &&
    g (p 0) (p 5) && g (p 0) (p 6) && g (p 0) (p 7) &&
    g (p 1) (p 2) && g (p 1) (p 3) && g (p 1) (p 6) && g (p 1) (p 7) &&
    g (p 2) (p 3) && g (p 2) (p 5) &&
    g (p 3) (p 4) && g (p 3) (p 5) && g (p 3) (p 7) &&
    g (p 4) (p 5) && g (p 4) (p 6) &&
    !g (p 1) (p 5) && !g (p 4) (p 7) && !g (p 0) (p 1) && !g (p 2) (p 6)
  | Cert.moser del a b1 b2 d1 c1 c2 d2 =>
    Nat.blt del 8 && Nat.blt a 8 && Nat.blt b1 8 && Nat.blt b2 8 &&
    Nat.blt d1 8 && Nat.blt c1 8 && Nat.blt c2 8 && Nat.blt d2 8 &&
    !Nat.beq a del && !Nat.beq b1 del && !Nat.beq b2 del && !Nat.beq d1 del &&
    !Nat.beq c1 del && !Nat.beq c2 del && !Nat.beq d2 del &&
    g a b1 && g a b2 && g b1 b2 && g d1 b1 && g d1 b2 &&
    g a c1 && g a c2 && g c1 c2 && g d2 c1 && g d2 c2 &&
    g d1 d2

private def checkDegBad (maxDeg : Nat) (g : Nat → Nat → Bool) : Bool :=
  any8N (fun v => Nat.blt (deg8N g v) 3 || Nat.blt maxDeg (deg8N g v))

private def checkK23 (g : Nat → Nat → Bool) : Bool :=
  any8N (fun a => any8N (fun b => !Nat.beq a b && Nat.ble 3 (cn8N g a b)))

private def checkCase (maxDeg : Nat) (g : Nat → Nat → Bool) (w : Cert) : Bool :=
  checkDegBad maxDeg g || checkK23 g || checkCert g w

private lemma fin3_eq_of_common_edge {c : Fin 8 → Fin 3} {x y u v : Fin 8}
    (h1 : c x ≠ c u) (h2 : c x ≠ c v) (h3 : c u ≠ c v)
    (h4 : c y ≠ c u) (h5 : c y ≠ c v) : c x = c y := by
  have hx := (c x).isLt
  have hy := (c y).isLt
  have hu := (c u).isLt
  have hv := (c v).isLt
  have h1' : (c x).1 ≠ (c u).1 := fun h => h1 (Fin.ext h)
  have h2' : (c x).1 ≠ (c v).1 := fun h => h2 (Fin.ext h)
  have h3' : (c u).1 ≠ (c v).1 := fun h => h3 (Fin.ext h)
  have h4' : (c y).1 ≠ (c u).1 := fun h => h4 (Fin.ext h)
  have h5' : (c y).1 ≠ (c v).1 := fun h => h5 (Fin.ext h)
  exact Fin.ext (by omega)

private lemma sound_checkCase {maxDeg : Nat} {g : Fin 8 → Fin 8 → Bool} {gn : Nat → Nat → Bool} {w : Cert}
    (hg : GoodGraph maxDeg g)
    (hag : ∀ u v : Fin 8, gn u.1 v.1 = g u v)
    (hc : checkCase maxDeg gn w = true) : TargetGoal g := by
  simp only [checkCase, Bool.or_eq_true] at hc
  rcases hc with (hdeg | hk23) | hw
  · exfalso
    rw [checkDegBad, any8N_iff] at hdeg
    rcases hdeg with ⟨v, hv⟩
    simp only [Bool.or_eq_true] at hv
    rw [deg8N_eq hag v] at hv
    have h3 := hg.deg3 v
    have hM := hg.degMax v
    rcases hv with hlt | hgt
    · have := nat_blt_true hlt; omega
    · have := nat_blt_true hgt; omega
  · exfalso
    rw [checkK23, any8N_iff] at hk23
    rcases hk23 with ⟨a, ha⟩
    rw [any8N_iff] at ha
    rcases ha with ⟨b, hb⟩
    simp only [Bool.and_eq_true] at hb
    rw [cn8N_eq hag a b] at hb
    have hne : a ≠ b := fun h => nat_beq_false hb.1 (congrArg Fin.val h)
    have h3 := nat_ble_true hb.2
    have hle := hg.noK23 a b hne
    omega
  · cases w with
    | none => simp [checkCert] at hw
    | k4 a b c d =>
      exfalso
      simp only [checkCert, Bool.and_eq_true] at hw
      let fa : Fin 8 := ⟨a, nat_blt_true hw.1.1.1.1.1.1.1.1.1⟩
      let fb : Fin 8 := ⟨b, nat_blt_true hw.1.1.1.1.1.1.1.1.2⟩
      let fc : Fin 8 := ⟨c, nat_blt_true hw.1.1.1.1.1.1.1.2⟩
      let fd : Fin 8 := ⟨d, nat_blt_true hw.1.1.1.1.1.1.2⟩
      exact hg.noK4 fa fb fc fd
        (by rw [← hag fa fb]; exact hw.1.1.1.1.1.2)
        (by rw [← hag fa fc]; exact hw.1.1.1.1.2)
        (by rw [← hag fa fd]; exact hw.1.1.1.2)
        (by rw [← hag fb fc]; exact hw.1.1.2)
        (by rw [← hag fb fd]; exact hw.1.2)
        (by rw [← hag fc fd]; exact hw.2)
    | col c0 c1 c2 c3 c4 c5 c6 c7 =>
      exfalso
      simp only [checkCert, Bool.and_eq_true] at hw
      have hlt : ∀ i : Fin 8, at8 c0 c1 c2 c3 c4 c5 c6 c7 i.1 < 3 :=
        fun i => nat_blt_true ((all8N_iff _).mp hw.1 i)
      have hedge := (all8N_iff _).mp hw.2
      apply hg.not3
      refine ⟨fun i => ⟨at8 c0 c1 c2 c3 c4 c5 c6 c7 i.1, hlt i⟩, fun i j hij => ?_⟩
      have h1 := (all8N_iff _).mp (hedge i) j
      rw [hag i j, hij] at h1
      simp only [Bool.not_true, Bool.false_or] at h1
      intro heq
      exact nat_beq_false h1 (congrArg Fin.val heq)
    | g1 v0 v1 v2 v3 v4 v6 =>
      simp only [checkCert, Bool.and_eq_true] at hw
      let f0 : Fin 8 := ⟨v0, nat_blt_true hw.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1⟩
      let f1 : Fin 8 := ⟨v1, nat_blt_true hw.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩
      let f2 : Fin 8 := ⟨v2, nat_blt_true hw.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩
      let f3 : Fin 8 := ⟨v3, nat_blt_true hw.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩
      let f4 : Fin 8 := ⟨v4, nat_blt_true hw.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩
      let f6 : Fin 8 := ⟨v6, nat_blt_true hw.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩
      exact Or.inl ⟨f0, f1, f2, f3, f4, f6,
        fun h => nat_beq_false hw.1.1.1.1.1.1.1.1.1.1.1.1.2 (congrArg Fin.val h),
        fun h => nat_beq_false hw.1.1.1.1.1.1.1.1.1.1.1.2 (congrArg Fin.val h),
        fun h => nat_beq_false hw.1.1.1.1.1.1.1.1.1.1.2 (congrArg Fin.val h),
        by rw [← hag f3 f4]; exact hw.1.1.1.1.1.1.1.1.1.2,
        by rw [← hag f2 f3]; exact hw.1.1.1.1.1.1.1.1.2,
        by rw [← hag f2 f4]; exact hw.1.1.1.1.1.1.1.2,
        by rw [← hag f0 f3]; exact hw.1.1.1.1.1.1.2,
        by rw [← hag f0 f4]; exact hw.1.1.1.1.1.2,
        by rw [← hag f1 f2]; exact hw.1.1.1.1.2,
        by rw [← hag f1 f4]; exact hw.1.1.1.2,
        by rw [← hag f0 f6]; exact hw.1.1.2,
        by rw [← hag f3 f6]; exact hw.1.2,
        by rw [← hag f0 f2]; exact bool_eq_false_of_not hw.2⟩
    | q8 p0 p1 p2 p3 p4 p5 p6 p7 =>
      simp only [checkCert, Bool.and_eq_true] at hw
      have hlt : ∀ i : Fin 8, at8 p0 p1 p2 p3 p4 p5 p6 p7 i.1 < 8 :=
        fun i => nat_blt_true ((all8N_iff _).mp hw.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1 i)
      let pf : Fin 8 → Fin 8 := fun i => ⟨at8 p0 p1 p2 p3 p4 p5 p6 p7 i.1, hlt i⟩
      have hinj : Function.Injective pf := by
        intro i j hij
        have h1 := (all8N_iff _).mp ((all8N_iff _).mp hw.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 i) j
        simp only [Bool.or_eq_true] at h1
        rcases h1 with heq | hne
        · exact Fin.ext (nat_beq_true heq)
        · exact False.elim (nat_beq_false hne (congrArg Fin.val hij))
      let p : Fin 8 ≃ Fin 8 := Equiv.ofBijective pf (Finite.injective_iff_bijective.mp hinj)
      have hp_eq : ∀ a b : Fin 8, gn (at8 p0 p1 p2 p3 p4 p5 p6 p7 a.1) (at8 p0 p1 p2 p3 p4 p5 p6 p7 b.1) = g (p a) (p b) :=
        fun a b => hag (p a) (p b)
      refine Or.inr ⟨p, ?_,
        by rw [← hp_eq 1 5]; exact bool_eq_false_of_not hw.1.1.1.2,
        by rw [← hp_eq 4 7]; exact bool_eq_false_of_not hw.1.1.2,
        by rw [← hp_eq 0 1]; exact bool_eq_false_of_not hw.1.2,
        by rw [← hp_eq 2 6]; exact bool_eq_false_of_not hw.2⟩
      intro q hq
      simp only [q8Edges, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [← hp_eq 0 5]; exact hw.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
      · rw [← hp_eq 0 6]; exact hw.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
      · rw [← hp_eq 0 7]; exact hw.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
      · rw [← hp_eq 1 2]; exact hw.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
      · rw [← hp_eq 1 3]; exact hw.1.1.1.1.1.1.1.1.1.1.1.1.1.2
      · rw [← hp_eq 1 6]; exact hw.1.1.1.1.1.1.1.1.1.1.1.1.2
      · rw [← hp_eq 1 7]; exact hw.1.1.1.1.1.1.1.1.1.1.1.2
      · rw [← hp_eq 2 3]; exact hw.1.1.1.1.1.1.1.1.1.1.2
      · rw [← hp_eq 2 5]; exact hw.1.1.1.1.1.1.1.1.1.2
      · rw [← hp_eq 3 4]; exact hw.1.1.1.1.1.1.1.1.2
      · rw [← hp_eq 3 5]; exact hw.1.1.1.1.1.1.1.2
      · rw [← hp_eq 3 7]; exact hw.1.1.1.1.1.1.2
      · rw [← hp_eq 4 5]; exact hw.1.1.1.1.1.2
      · rw [← hp_eq 4 6]; exact hw.1.1.1.1.2
    | moser del a b1 b2 d1 c1 c2 d2 =>
      exfalso
      simp only [checkCert, Bool.and_eq_true] at hw
      let fdel : Fin 8 := ⟨del, nat_blt_true hw.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1⟩
      let fa   : Fin 8 := ⟨a,   nat_blt_true hw.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩
      let fb1  : Fin 8 := ⟨b1,  nat_blt_true hw.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩
      let fb2  : Fin 8 := ⟨b2,  nat_blt_true hw.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩
      let fd1  : Fin 8 := ⟨d1,  nat_blt_true hw.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩
      let fc1  : Fin 8 := ⟨c1,  nat_blt_true hw.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩
      let fc2  : Fin 8 := ⟨c2,  nat_blt_true hw.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩
      let fd2  : Fin 8 := ⟨d2,  nat_blt_true hw.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩
      have ha  : fa ≠ fdel  := fun h => nat_beq_false hw.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 (congrArg Fin.val h)
      have hb1 : fb1 ≠ fdel := fun h => nat_beq_false hw.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 (congrArg Fin.val h)
      have hb2 : fb2 ≠ fdel := fun h => nat_beq_false hw.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 (congrArg Fin.val h)
      have hd1 : fd1 ≠ fdel := fun h => nat_beq_false hw.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 (congrArg Fin.val h)
      have hc1 : fc1 ≠ fdel := fun h => nat_beq_false hw.1.1.1.1.1.1.1.1.1.1.1.1.1.2 (congrArg Fin.val h)
      have hc2 : fc2 ≠ fdel := fun h => nat_beq_false hw.1.1.1.1.1.1.1.1.1.1.1.1.2 (congrArg Fin.val h)
      have hd2 : fd2 ≠ fdel := fun h => nat_beq_false hw.1.1.1.1.1.1.1.1.1.1.1.2 (congrArg Fin.val h)
      obtain ⟨c, hc'⟩ := hg.crit fdel
      have eq1 : c fa = c fd1 := fin3_eq_of_common_edge
        (hc' fa fb1 ha hb1 (by rw [← hag fa fb1]; exact hw.1.1.1.1.1.1.1.1.1.1.2))
        (hc' fa fb2 ha hb2 (by rw [← hag fa fb2]; exact hw.1.1.1.1.1.1.1.1.1.2))
        (hc' fb1 fb2 hb1 hb2 (by rw [← hag fb1 fb2]; exact hw.1.1.1.1.1.1.1.1.2))
        (hc' fd1 fb1 hd1 hb1 (by rw [← hag fd1 fb1]; exact hw.1.1.1.1.1.1.1.2))
        (hc' fd1 fb2 hd1 hb2 (by rw [← hag fd1 fb2]; exact hw.1.1.1.1.1.1.2))
      have eq2 : c fa = c fd2 := fin3_eq_of_common_edge
        (hc' fa fc1 ha hc1 (by rw [← hag fa fc1]; exact hw.1.1.1.1.1.2))
        (hc' fa fc2 ha hc2 (by rw [← hag fa fc2]; exact hw.1.1.1.1.2))
        (hc' fc1 fc2 hc1 hc2 (by rw [← hag fc1 fc2]; exact hw.1.1.1.2))
        (hc' fd2 fc1 hd2 hc1 (by rw [← hag fd2 fc1]; exact hw.1.1.2))
        (hc' fd2 fc2 hd2 hc2 (by rw [← hag fd2 fc2]; exact hw.1.2))
      exact hc' fd1 fd2 hd1 hd2 (by rw [← hag fd1 fd2]; exact hw.2) (eq1.symm.trans eq2)

-- =========================================================================
-- CANONICAL NEIGHBORHOOD GRAPHS (PURE NAT)
-- =========================================================================

private def n4Edge (ni a b : Nat) : Bool :=
  let (x, y) := if Nat.ble a b then (a, b) else (b, a)
  match ni with
  | 0 => false
  | 1 => (Nat.beq x 0 && Nat.beq y 1)
  | 2 => (Nat.beq x 0 && Nat.beq y 1) || (Nat.beq x 2 && Nat.beq y 3)
  | 3 => (Nat.beq x 0 && Nat.beq y 1) || (Nat.beq x 1 && Nat.beq y 2)
  | 4 => (Nat.beq x 0 && Nat.beq y 1) || (Nat.beq x 1 && Nat.beq y 2) || (Nat.beq x 2 && Nat.beq y 3)
  | _ => (Nat.beq x 0 && Nat.beq y 1) || (Nat.beq x 1 && Nat.beq y 2) || (Nat.beq x 2 && Nat.beq y 3) || (Nat.beq x 0 && Nat.beq y 3)

private def n5Edge (ni a b : Nat) : Bool :=
  let (x, y) := if Nat.ble a b then (a, b) else (b, a)
  match ni with
  | 0 => false
  | 1 => (Nat.beq x 0 && Nat.beq y 1)
  | 2 => (Nat.beq x 0 && Nat.beq y 1) || (Nat.beq x 2 && Nat.beq y 3)
  | 3 => (Nat.beq x 0 && Nat.beq y 1) || (Nat.beq x 1 && Nat.beq y 2)
  | 4 => (Nat.beq x 0 && Nat.beq y 1) || (Nat.beq x 1 && Nat.beq y 2) || (Nat.beq x 3 && Nat.beq y 4)
  | 5 => (Nat.beq x 0 && Nat.beq y 1) || (Nat.beq x 1 && Nat.beq y 2) || (Nat.beq x 2 && Nat.beq y 3)
  | 6 => (Nat.beq x 0 && Nat.beq y 1) || (Nat.beq x 1 && Nat.beq y 2) || (Nat.beq x 2 && Nat.beq y 3) || (Nat.beq x 3 && Nat.beq y 4)
  | 7 => (Nat.beq x 0 && Nat.beq y 1) || (Nat.beq x 1 && Nat.beq y 2) || (Nat.beq x 2 && Nat.beq y 3) || (Nat.beq x 0 && Nat.beq y 3)
  | _ => (Nat.beq x 0 && Nat.beq y 1) || (Nat.beq x 1 && Nat.beq y 2) || (Nat.beq x 2 && Nat.beq y 3) || (Nat.beq x 3 && Nat.beq y 4) || (Nat.beq x 0 && Nat.beq y 4)

-- =========================================================================
-- CANONICALIZATION OF N FOR d = 4 (PURE NAT, 64 MASKS)
-- =========================================================================

private def all4N (p : Nat → Bool) : Bool := p 0 && p 1 && p 2 && p 3
private def any4N (p : Nat → Bool) : Bool := p 0 || p 1 || p 2 || p 3

private lemma all4N_iff (p : Nat → Bool) : all4N p = true ↔ ∀ i : Fin 4, p i.1 = true := by
  constructor
  · intro h i; simp only [all4N, Bool.and_eq_true] at h; fin_cases i <;> tauto
  · intro h
    have h0 : p 0 = true := h 0; have h1 : p 1 = true := h 1
    have h2 : p 2 = true := h 2; have h3 : p 3 = true := h 3
    simp [all4N, h0, h1, h2, h3]

private def deg4N (e : Nat → Nat → Bool) (i : Nat) : Nat :=
  b2n (e i 0) + b2n (e i 1) + b2n (e i 2) + b2n (e i 3)

private def first4N (p : Nat → Bool) : Option Nat :=
  if p 0 then some 0 else if p 1 then some 1 else if p 2 then some 2 else if p 3 then some 3 else none

private def step4N (e : Nat → Nat → Bool) (vis : Nat → Bool) (last : Option Nat) : Nat :=
  let o1 := match last with
    | some u => first4N (fun v => !vis v && e u v)
    | none => none
  match o1 with
  | some v => v
  | none =>
    match first4N (fun v => !vis v && Nat.beq (deg4N e v) 1 && any4N (fun u => e v u && Nat.beq (deg4N e u) 2)) with
    | some v => v
    | none =>
      match first4N (fun v => !vis v && Nat.beq (deg4N e v) 1) with
      | some v => v
      | none =>
        match first4N (fun v => !vis v && Nat.beq (deg4N e v) 2) with
        | some v => v
        | none =>
          match first4N (fun v => !vis v) with
          | some v => v
          | none => 0

private def walkPerm4N (e : Nat → Nat → Bool) : Nat → Nat :=
  let p0 := step4N e (fun _ => false) none
  let p1 := step4N e (fun x => Nat.beq x p0) (some p0)
  let p2 := step4N e (fun x => Nat.beq x p0 || Nat.beq x p1) (some p1)
  let p3 := step4N e (fun x => Nat.beq x p0 || Nat.beq x p1 || Nat.beq x p2) (some p2)
  fun i => match i with | 0 => p0 | 1 => p1 | 2 => p2 | _ => p3

private def walkIdx4N (e : Nat → Nat → Bool) : Nat :=
  let e2 := deg4N e 0 + deg4N e 1 + deg4N e 2 + deg4N e 3
  let d2 := b2n (Nat.beq (deg4N e 0) 2) + b2n (Nat.beq (deg4N e 1) 2) +
            b2n (Nat.beq (deg4N e 2) 2) + b2n (Nat.beq (deg4N e 3) 2)
  match e2, d2 with
  | 0, _ => 0
  | 2, _ => 1
  | 4, 0 => 2
  | 4, _ => 3
  | 6, _ => 4
  | _, _ => 5

private def bit4N (a b : Nat) : Nat :=
  let (x, y) := if Nat.ble a b then (a, b) else (b, a)
  match x, y with
  | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 4 | 1, 2 => 8 | 1, 3 => 16 | 2, 3 => 32
  | _, _ => 0

private def mask4Graph (m a b : Nat) : Bool :=
  if Nat.beq a b then false else Nat.beq ((m / bit4N a b) % 2) 1

private def encode4 (e : Fin 4 → Fin 4 → Bool) : Nat :=
  b2n (e 0 1) * 1 + b2n (e 0 2) * 2 + b2n (e 0 3) * 4 +
  b2n (e 1 2) * 8 + b2n (e 1 3) * 16 + b2n (e 2 3) * 32

private def isValid4N (e : Nat → Nat → Bool) : Bool :=
  all4N (fun i => Nat.ble (deg4N e i) 2) &&
  all4N (fun a => all4N (fun b => all4N (fun c => !(e a b && e a c && e b c))))

private def checkCanon4 (m : Nat) : Bool :=
  let e := mask4Graph m
  if isValid4N e then
    let p := walkPerm4N e
    let ni := walkIdx4N e
    Nat.blt ni 6 &&
    all4N (fun i => Nat.blt (p i) 4) &&
    all4N (fun i => all4N (fun j => Nat.beq i j || !Nat.beq (p i) (p j))) &&
    all4N (fun i => all4N (fun j => e (p i) (p j) == n4Edge ni i j))
  else true

private lemma canon4_ok : allBelow 64 checkCanon4 = true := by decide +kernel

private lemma bit_div_mod_bool (hi lo p : Nat) (b : Bool) (hp : 0 < p) (hlo : lo < p) :
    Nat.beq (((p * (hi * 2 + b2n b) + lo) / p) % 2) 1 = b := by
  rw [Nat.mul_add_div hp, Nat.div_eq_of_lt hlo, add_zero]
  cases b
  · change Nat.beq ((hi * 2 + 0) % 2) 1 = false
    have : (hi * 2 + 0) % 2 = 0 := by omega
    rw [this]; rfl
  · change Nat.beq ((hi * 2 + 1) % 2) 1 = true
    have : (hi * 2 + 1) % 2 = 1 := by omega
    rw [this]; rfl

private lemma mask4Graph_encode4 (e : Fin 4 → Fin 4 → Bool)
    (hsym : ∀ a b, e a b = e b a) (hirr : ∀ a, e a a = false) :
    ∀ a b : Fin 4, mask4Graph (encode4 e) a.1 b.1 = e a b := by
  have hb := b2n_le_one
  have h01 := hb (e 0 1); have h02 := hb (e 0 2); have h03 := hb (e 0 3)
  have h12 := hb (e 1 2); have h13 := hb (e 1 3); have h23 := hb (e 2 3)
  have e01 : Nat.beq ((encode4 e / 1) % 2) 1 = e 0 1 := by
    have h : encode4 e = 1 * ((b2n (e 0 2) + b2n (e 0 3) * 2 + b2n (e 1 2) * 4 + b2n (e 1 3) * 8 + b2n (e 2 3) * 16) * 2 + b2n (e 0 1)) + 0 := by simp [encode4]; ring
    rw [h]; exact bit_div_mod_bool _ _ 1 (e 0 1) (by decide) (by decide)
  have e02 : Nat.beq ((encode4 e / 2) % 2) 1 = e 0 2 := by
    have h : encode4 e = 2 * ((b2n (e 0 3) + b2n (e 1 2) * 2 + b2n (e 1 3) * 4 + b2n (e 2 3) * 8) * 2 + b2n (e 0 2)) + b2n (e 0 1) := by simp [encode4]; ring
    rw [h]; exact bit_div_mod_bool _ _ 2 (e 0 2) (by decide) (by omega)
  have e03 : Nat.beq ((encode4 e / 4) % 2) 1 = e 0 3 := by
    have h : encode4 e = 4 * ((b2n (e 1 2) + b2n (e 1 3) * 2 + b2n (e 2 3) * 4) * 2 + b2n (e 0 3)) + (b2n (e 0 1) + b2n (e 0 2) * 2) := by simp [encode4]; ring
    rw [h]; exact bit_div_mod_bool _ _ 4 (e 0 3) (by decide) (by omega)
  have e12 : Nat.beq ((encode4 e / 8) % 2) 1 = e 1 2 := by
    have h : encode4 e = 8 * ((b2n (e 1 3) + b2n (e 2 3) * 2) * 2 + b2n (e 1 2)) + (b2n (e 0 1) + b2n (e 0 2) * 2 + b2n (e 0 3) * 4) := by simp [encode4]; ring
    rw [h]; exact bit_div_mod_bool _ _ 8 (e 1 2) (by decide) (by omega)
  have e13 : Nat.beq ((encode4 e / 16) % 2) 1 = e 1 3 := by
    have h : encode4 e = 16 * ((b2n (e 2 3)) * 2 + b2n (e 1 3)) + (b2n (e 0 1) + b2n (e 0 2) * 2 + b2n (e 0 3) * 4 + b2n (e 1 2) * 8) := by simp [encode4]; ring
    rw [h]; exact bit_div_mod_bool _ _ 16 (e 1 3) (by decide) (by omega)
  have e23 : Nat.beq ((encode4 e / 32) % 2) 1 = e 2 3 := by
    have h : encode4 e = 32 * ((0) * 2 + b2n (e 2 3)) + (b2n (e 0 1) + b2n (e 0 2) * 2 + b2n (e 0 3) * 4 + b2n (e 1 2) * 8 + b2n (e 1 3) * 16) := by simp [encode4]; ring
    rw [h]; exact bit_div_mod_bool _ _ 32 (e 2 3) (by decide) (by omega)
  intro a b
  fin_cases a <;> fin_cases b
  all_goals first
    | (simp [mask4Graph, hirr]; done)
    | (change Nat.beq ((encode4 e / 1) % 2) 1 = _; first | exact e01 | (rw [hsym]; exact e01))
    | (change Nat.beq ((encode4 e / 2) % 2) 1 = _; first | exact e02 | (rw [hsym]; exact e02))
    | (change Nat.beq ((encode4 e / 4) % 2) 1 = _; first | exact e03 | (rw [hsym]; exact e03))
    | (change Nat.beq ((encode4 e / 8) % 2) 1 = _; first | exact e12 | (rw [hsym]; exact e12))
    | (change Nat.beq ((encode4 e / 16) % 2) 1 = _; first | exact e13 | (rw [hsym]; exact e13))
    | (change Nat.beq ((encode4 e / 32) % 2) 1 = _; first | exact e23 | (rw [hsym]; exact e23))

private def deg4 (e : Fin 4 → Fin 4 → Bool) (i : Fin 4) : Nat :=
  b2n (e i 0) + b2n (e i 1) + b2n (e i 2) + b2n (e i 3)

private lemma canonize4 (e : Fin 4 → Fin 4 → Bool)
    (hsym : ∀ a b, e a b = e b a) (hirr : ∀ a, e a a = false)
    (hdeg : ∀ i : Fin 4, deg4 e i ≤ 2)
    (htf : ∀ a b c : Fin 4, e a b = true → e a c = true → e b c = true → False) :
    ∃ (ni : Fin 6) (σ : Fin 4 ≃ Fin 4), ∀ a b : Fin 4, e (σ a) (σ b) = n4Edge ni.1 a.1 b.1 := by
  have hm_lt : encode4 e < 64 := by
    have hb := b2n_le_one
    have h1 := hb (e 0 1); have h2 := hb (e 0 2); have h3 := hb (e 0 3)
    have h4 := hb (e 1 2); have h5 := hb (e 1 3); have h6 := hb (e 2 3)
    dsimp only [encode4]; omega
  have hag : ∀ a b : Fin 4, mask4Graph (encode4 e) a.1 b.1 = e a b := mask4Graph_encode4 e hsym hirr
  have hck := allBelow_ok 64 checkCanon4 canon4_ok (encode4 e) hm_lt
  simp only [checkCanon4] at hck
  have hval : isValid4N (mask4Graph (encode4 e)) = true := by
    simp only [isValid4N, Bool.and_eq_true, all4N_iff]
    refine ⟨fun i => ?_, fun a b c => ?_⟩
    · have hdeq : deg4N (mask4Graph (encode4 e)) i.1 = deg4 e i := by
        have h0 : mask4Graph (encode4 e) i.1 0 = e i 0 := hag i 0
        have h1 : mask4Graph (encode4 e) i.1 1 = e i 1 := hag i 1
        have h2 : mask4Graph (encode4 e) i.1 2 = e i 2 := hag i 2
        have h3 : mask4Graph (encode4 e) i.1 3 = e i 3 := hag i 3
        simp only [deg4N, deg4, h0, h1, h2, h3]
      rw [hdeq]; exact nat_ble_of_le (hdeg i)
    · rw [hag a b, hag a c, hag b c]
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff]
      by_cases h1 : e a b = true
      · by_cases h2 : e a c = true
        · by_cases h3 : e b c = true
          · exact False.elim (htf a b c h1 h2 h3)
          · right; cases h : e b c <;> simp_all
        · left; right; cases h : e a c <;> simp_all
      · left; left; cases h : e a b <;> simp_all
  rw [if_pos hval] at hck
  simp only [Bool.and_eq_true, all4N_iff] at hck
  let ni : Fin 6 := ⟨walkIdx4N (mask4Graph (encode4 e)), nat_blt_true hck.1.1.1⟩
  have hplt : ∀ i : Fin 4, walkPerm4N (mask4Graph (encode4 e)) i.1 < 4 :=
    fun i => nat_blt_true (hck.1.1.2 i)
  let pf : Fin 4 → Fin 4 := fun i => ⟨walkPerm4N (mask4Graph (encode4 e)) i.1, hplt i⟩
  have hinj : Function.Injective pf := by
    intro i j hij
    have h1 := hck.1.2 i j
    simp only [Bool.or_eq_true] at h1
    rcases h1 with heq | hne
    · exact Fin.ext (nat_beq_true heq)
    · exact False.elim (nat_beq_false hne (congrArg Fin.val hij))
  refine ⟨ni, Equiv.ofBijective pf (Finite.injective_iff_bijective.mp hinj), fun a b => ?_⟩
  change e (pf a) (pf b) = n4Edge ni.1 a.1 b.1
  have h2 := beq_iff_eq.mp (hck.2 a b)
  rw [← hag (pf a) (pf b)]
  exact h2

-- =========================================================================
-- CANONICALIZATION OF N FOR d = 5 (PURE NAT, 1024 MASKS IN 16 CHUNKS OF 64)
-- =========================================================================

private def all5N (p : Nat → Bool) : Bool := p 0 && p 1 && p 2 && p 3 && p 4
private def any5N (p : Nat → Bool) : Bool := p 0 || p 1 || p 2 || p 3 || p 4

private lemma all5N_iff (p : Nat → Bool) : all5N p = true ↔ ∀ i : Fin 5, p i.1 = true := by
  constructor
  · intro h i; simp only [all5N, Bool.and_eq_true] at h; fin_cases i <;> tauto
  · intro h
    have h0 : p 0 = true := h 0; have h1 : p 1 = true := h 1; have h2 : p 2 = true := h 2
    have h3 : p 3 = true := h 3; have h4 : p 4 = true := h 4
    simp [all5N, h0, h1, h2, h3, h4]

private def deg5N (e : Nat → Nat → Bool) (i : Nat) : Nat :=
  b2n (e i 0) + b2n (e i 1) + b2n (e i 2) + b2n (e i 3) + b2n (e i 4)

private def first5N (p : Nat → Bool) : Option Nat :=
  if p 0 then some 0 else if p 1 then some 1 else if p 2 then some 2 else if p 3 then some 3 else if p 4 then some 4 else none

private def step5N (e : Nat → Nat → Bool) (vis : Nat → Bool) (last : Option Nat) : Nat :=
  let o1 := match last with
    | some u => first5N (fun v => !vis v && e u v)
    | none => none
  match o1 with
  | some v => v
  | none =>
    match first5N (fun v => !vis v && Nat.beq (deg5N e v) 1 && any5N (fun u => e v u && Nat.beq (deg5N e u) 2)) with
    | some v => v
    | none =>
      match first5N (fun v => !vis v && Nat.beq (deg5N e v) 1) with
      | some v => v
      | none =>
        match first5N (fun v => !vis v && Nat.beq (deg5N e v) 2) with
        | some v => v
        | none =>
          match first5N (fun v => !vis v) with
          | some v => v
          | none => 0

private def walkPerm5N (e : Nat → Nat → Bool) : Nat → Nat :=
  let p0 := step5N e (fun _ => false) none
  let p1 := step5N e (fun x => Nat.beq x p0) (some p0)
  let p2 := step5N e (fun x => Nat.beq x p0 || Nat.beq x p1) (some p1)
  let p3 := step5N e (fun x => Nat.beq x p0 || Nat.beq x p1 || Nat.beq x p2) (some p2)
  let p4 := step5N e (fun x => Nat.beq x p0 || Nat.beq x p1 || Nat.beq x p2 || Nat.beq x p3) (some p3)
  fun i => match i with | 0 => p0 | 1 => p1 | 2 => p2 | 3 => p3 | _ => p4

private def walkIdx5N (e : Nat → Nat → Bool) : Nat :=
  let e2 := deg5N e 0 + deg5N e 1 + deg5N e 2 + deg5N e 3 + deg5N e 4
  let d2 := b2n (Nat.beq (deg5N e 0) 2) + b2n (Nat.beq (deg5N e 1) 2) + b2n (Nat.beq (deg5N e 2) 2) +
            b2n (Nat.beq (deg5N e 3) 2) + b2n (Nat.beq (deg5N e 4) 2)
  match e2, d2 with
  | 0, _ => 0
  | 2, _ => 1
  | 4, 0 => 2
  | 4, _ => 3
  | 6, 1 => 4
  | 6, _ => 5
  | 8, 3 => 6
  | 8, _ => 7
  | _, _ => 8

private def bit5N (a b : Nat) : Nat :=
  let (x, y) := if Nat.ble a b then (a, b) else (b, a)
  match x, y with
  | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 4 | 0, 4 => 8
  | 1, 2 => 16 | 1, 3 => 32 | 1, 4 => 64
  | 2, 3 => 128 | 2, 4 => 256 | 3, 4 => 512
  | _, _ => 0

private def mask5Graph (m a b : Nat) : Bool :=
  if Nat.beq a b then false else Nat.beq ((m / bit5N a b) % 2) 1

private def encode5 (e : Fin 5 → Fin 5 → Bool) : Nat :=
  b2n (e 0 1) * 1 + b2n (e 0 2) * 2 + b2n (e 0 3) * 4 + b2n (e 0 4) * 8 +
  b2n (e 1 2) * 16 + b2n (e 1 3) * 32 + b2n (e 1 4) * 64 +
  b2n (e 2 3) * 128 + b2n (e 2 4) * 256 + b2n (e 3 4) * 512

private def isValid5N (e : Nat → Nat → Bool) : Bool :=
  all5N (fun i => Nat.ble (deg5N e i) 2) &&
  all5N (fun a => all5N (fun b => all5N (fun c => !(e a b && e a c && e b c))))

private def checkCanon5 (m : Nat) : Bool :=
  let e := mask5Graph m
  if isValid5N e then
    let p := walkPerm5N e
    let ni := walkIdx5N e
    Nat.blt ni 9 &&
    all5N (fun i => Nat.blt (p i) 5) &&
    all5N (fun i => all5N (fun j => Nat.beq i j || !Nat.beq (p i) (p j))) &&
    all5N (fun i => all5N (fun j => e (p i) (p j) == n5Edge ni i j))
  else true

private lemma canon5_ok_0 : allBelow 64 (fun r => checkCanon5 (0 + r)) = true := by decide +kernel
private lemma canon5_ok_1 : allBelow 64 (fun r => checkCanon5 (64 + r)) = true := by decide +kernel
private lemma canon5_ok_2 : allBelow 64 (fun r => checkCanon5 (128 + r)) = true := by decide +kernel
private lemma canon5_ok_3 : allBelow 64 (fun r => checkCanon5 (192 + r)) = true := by decide +kernel
private lemma canon5_ok_4 : allBelow 64 (fun r => checkCanon5 (256 + r)) = true := by decide +kernel
private lemma canon5_ok_5 : allBelow 64 (fun r => checkCanon5 (320 + r)) = true := by decide +kernel
private lemma canon5_ok_6 : allBelow 64 (fun r => checkCanon5 (384 + r)) = true := by decide +kernel
private lemma canon5_ok_7 : allBelow 64 (fun r => checkCanon5 (448 + r)) = true := by decide +kernel
private lemma canon5_ok_8 : allBelow 64 (fun r => checkCanon5 (512 + r)) = true := by decide +kernel
private lemma canon5_ok_9 : allBelow 64 (fun r => checkCanon5 (576 + r)) = true := by decide +kernel
private lemma canon5_ok_10 : allBelow 64 (fun r => checkCanon5 (640 + r)) = true := by decide +kernel
private lemma canon5_ok_11 : allBelow 64 (fun r => checkCanon5 (704 + r)) = true := by decide +kernel
private lemma canon5_ok_12 : allBelow 64 (fun r => checkCanon5 (768 + r)) = true := by decide +kernel
private lemma canon5_ok_13 : allBelow 64 (fun r => checkCanon5 (832 + r)) = true := by decide +kernel
private lemma canon5_ok_14 : allBelow 64 (fun r => checkCanon5 (896 + r)) = true := by decide +kernel
private lemma canon5_ok_15 : allBelow 64 (fun r => checkCanon5 (960 + r)) = true := by decide +kernel

private lemma canon5_ok_all (m : Nat) (hm : m < 1024) : checkCanon5 m = true := by
  let q := m / 64
  let r := m % 64
  have hr : r < 64 := Nat.mod_lt m (by decide)
  have hmr : 64 * q + r = m := by dsimp only [q, r]; omega
  have hq : q < 16 := by dsimp only [q]; omega
  rw [← hmr]
  match hqm : q with
  | 0 => exact allBelow_ok 64 _ canon5_ok_0 r hr
  | 1 => exact allBelow_ok 64 _ canon5_ok_1 r hr
  | 2 => exact allBelow_ok 64 _ canon5_ok_2 r hr
  | 3 => exact allBelow_ok 64 _ canon5_ok_3 r hr
  | 4 => exact allBelow_ok 64 _ canon5_ok_4 r hr
  | 5 => exact allBelow_ok 64 _ canon5_ok_5 r hr
  | 6 => exact allBelow_ok 64 _ canon5_ok_6 r hr
  | 7 => exact allBelow_ok 64 _ canon5_ok_7 r hr
  | 8 => exact allBelow_ok 64 _ canon5_ok_8 r hr
  | 9 => exact allBelow_ok 64 _ canon5_ok_9 r hr
  | 10 => exact allBelow_ok 64 _ canon5_ok_10 r hr
  | 11 => exact allBelow_ok 64 _ canon5_ok_11 r hr
  | 12 => exact allBelow_ok 64 _ canon5_ok_12 r hr
  | 13 => exact allBelow_ok 64 _ canon5_ok_13 r hr
  | 14 => exact allBelow_ok 64 _ canon5_ok_14 r hr
  | 15 => exact allBelow_ok 64 _ canon5_ok_15 r hr
  | _ + 16 => omega

private lemma mask5Graph_encode5 (e : Fin 5 → Fin 5 → Bool)
    (hsym : ∀ a b, e a b = e b a) (hirr : ∀ a, e a a = false) :
    ∀ a b : Fin 5, mask5Graph (encode5 e) a.1 b.1 = e a b := by
  have hb := b2n_le_one
  have h01 := hb (e 0 1); have h02 := hb (e 0 2); have h03 := hb (e 0 3); have h04 := hb (e 0 4)
  have h12 := hb (e 1 2); have h13 := hb (e 1 3); have h14 := hb (e 1 4)
  have h23 := hb (e 2 3); have h24 := hb (e 2 4); have h34 := hb (e 3 4)
  have e01 : Nat.beq ((encode5 e / 1) % 2) 1 = e 0 1 := by
    have h : encode5 e = 1 * ((b2n (e 0 2) + b2n (e 0 3) * 2 + b2n (e 0 4) * 4 + b2n (e 1 2) * 8 + b2n (e 1 3) * 16 + b2n (e 1 4) * 32 + b2n (e 2 3) * 64 + b2n (e 2 4) * 128 + b2n (e 3 4) * 256) * 2 + b2n (e 0 1)) + 0 := by simp [encode5]; ring
    rw [h]; exact bit_div_mod_bool _ _ 1 (e 0 1) (by decide) (by decide)
  have e02 : Nat.beq ((encode5 e / 2) % 2) 1 = e 0 2 := by
    have h : encode5 e = 2 * ((b2n (e 0 3) + b2n (e 0 4) * 2 + b2n (e 1 2) * 4 + b2n (e 1 3) * 8 + b2n (e 1 4) * 16 + b2n (e 2 3) * 32 + b2n (e 2 4) * 64 + b2n (e 3 4) * 128) * 2 + b2n (e 0 2)) + b2n (e 0 1) := by simp [encode5]; ring
    rw [h]; exact bit_div_mod_bool _ _ 2 (e 0 2) (by decide) (by omega)
  have e03 : Nat.beq ((encode5 e / 4) % 2) 1 = e 0 3 := by
    have h : encode5 e = 4 * ((b2n (e 0 4) + b2n (e 1 2) * 2 + b2n (e 1 3) * 4 + b2n (e 1 4) * 8 + b2n (e 2 3) * 16 + b2n (e 2 4) * 32 + b2n (e 3 4) * 64) * 2 + b2n (e 0 3)) + (b2n (e 0 1) + b2n (e 0 2) * 2) := by simp [encode5]; ring
    rw [h]; exact bit_div_mod_bool _ _ 4 (e 0 3) (by decide) (by omega)
  have e04 : Nat.beq ((encode5 e / 8) % 2) 1 = e 0 4 := by
    have h : encode5 e = 8 * ((b2n (e 1 2) + b2n (e 1 3) * 2 + b2n (e 1 4) * 4 + b2n (e 2 3) * 8 + b2n (e 2 4) * 16 + b2n (e 3 4) * 32) * 2 + b2n (e 0 4)) + (b2n (e 0 1) + b2n (e 0 2) * 2 + b2n (e 0 3) * 4) := by simp [encode5]; ring
    rw [h]; exact bit_div_mod_bool _ _ 8 (e 0 4) (by decide) (by omega)
  have e12 : Nat.beq ((encode5 e / 16) % 2) 1 = e 1 2 := by
    have h : encode5 e = 16 * ((b2n (e 1 3) + b2n (e 1 4) * 2 + b2n (e 2 3) * 4 + b2n (e 2 4) * 8 + b2n (e 3 4) * 16) * 2 + b2n (e 1 2)) + (b2n (e 0 1) + b2n (e 0 2) * 2 + b2n (e 0 3) * 4 + b2n (e 0 4) * 8) := by simp [encode5]; ring
    rw [h]; exact bit_div_mod_bool _ _ 16 (e 1 2) (by decide) (by omega)
  have e13 : Nat.beq ((encode5 e / 32) % 2) 1 = e 1 3 := by
    have h : encode5 e = 32 * ((b2n (e 1 4) + b2n (e 2 3) * 2 + b2n (e 2 4) * 4 + b2n (e 3 4) * 8) * 2 + b2n (e 1 3)) + (b2n (e 0 1) + b2n (e 0 2) * 2 + b2n (e 0 3) * 4 + b2n (e 0 4) * 8 + b2n (e 1 2) * 16) := by simp [encode5]; ring
    rw [h]; exact bit_div_mod_bool _ _ 32 (e 1 3) (by decide) (by omega)
  have e14 : Nat.beq ((encode5 e / 64) % 2) 1 = e 1 4 := by
    have h : encode5 e = 64 * ((b2n (e 2 3) + b2n (e 2 4) * 2 + b2n (e 3 4) * 4) * 2 + b2n (e 1 4)) + (b2n (e 0 1) + b2n (e 0 2) * 2 + b2n (e 0 3) * 4 + b2n (e 0 4) * 8 + b2n (e 1 2) * 16 + b2n (e 1 3) * 32) := by simp [encode5]; ring
    rw [h]; exact bit_div_mod_bool _ _ 64 (e 1 4) (by decide) (by omega)
  have e23 : Nat.beq ((encode5 e / 128) % 2) 1 = e 2 3 := by
    have h : encode5 e = 128 * ((b2n (e 2 4) + b2n (e 3 4) * 2) * 2 + b2n (e 2 3)) + (b2n (e 0 1) + b2n (e 0 2) * 2 + b2n (e 0 3) * 4 + b2n (e 0 4) * 8 + b2n (e 1 2) * 16 + b2n (e 1 3) * 32 + b2n (e 1 4) * 64) := by simp [encode5]; ring
    rw [h]; exact bit_div_mod_bool _ _ 128 (e 2 3) (by decide) (by omega)
  have e24 : Nat.beq ((encode5 e / 256) % 2) 1 = e 2 4 := by
    have h : encode5 e = 256 * ((b2n (e 3 4)) * 2 + b2n (e 2 4)) + (b2n (e 0 1) + b2n (e 0 2) * 2 + b2n (e 0 3) * 4 + b2n (e 0 4) * 8 + b2n (e 1 2) * 16 + b2n (e 1 3) * 32 + b2n (e 1 4) * 64 + b2n (e 2 3) * 128) := by simp [encode5]; ring
    rw [h]; exact bit_div_mod_bool _ _ 256 (e 2 4) (by decide) (by omega)
  have e34 : Nat.beq ((encode5 e / 512) % 2) 1 = e 3 4 := by
    have h : encode5 e = 512 * ((0) * 2 + b2n (e 3 4)) + (b2n (e 0 1) + b2n (e 0 2) * 2 + b2n (e 0 3) * 4 + b2n (e 0 4) * 8 + b2n (e 1 2) * 16 + b2n (e 1 3) * 32 + b2n (e 1 4) * 64 + b2n (e 2 3) * 128 + b2n (e 2 4) * 256) := by simp [encode5]; ring
    rw [h]; exact bit_div_mod_bool _ _ 512 (e 3 4) (by decide) (by omega)
  intro a b
  fin_cases a <;> fin_cases b
  all_goals first
    | (simp [mask5Graph, hirr]; done)
    | (change Nat.beq ((encode5 e / 1) % 2) 1 = _; first | exact e01 | (rw [hsym]; exact e01))
    | (change Nat.beq ((encode5 e / 2) % 2) 1 = _; first | exact e02 | (rw [hsym]; exact e02))
    | (change Nat.beq ((encode5 e / 4) % 2) 1 = _; first | exact e03 | (rw [hsym]; exact e03))
    | (change Nat.beq ((encode5 e / 8) % 2) 1 = _; first | exact e04 | (rw [hsym]; exact e04))
    | (change Nat.beq ((encode5 e / 16) % 2) 1 = _; first | exact e12 | (rw [hsym]; exact e12))
    | (change Nat.beq ((encode5 e / 32) % 2) 1 = _; first | exact e13 | (rw [hsym]; exact e13))
    | (change Nat.beq ((encode5 e / 64) % 2) 1 = _; first | exact e14 | (rw [hsym]; exact e14))
    | (change Nat.beq ((encode5 e / 128) % 2) 1 = _; first | exact e23 | (rw [hsym]; exact e23))
    | (change Nat.beq ((encode5 e / 256) % 2) 1 = _; first | exact e24 | (rw [hsym]; exact e24))
    | (change Nat.beq ((encode5 e / 512) % 2) 1 = _; first | exact e34 | (rw [hsym]; exact e34))

private def deg5 (e : Fin 5 → Fin 5 → Bool) (i : Fin 5) : Nat :=
  b2n (e i 0) + b2n (e i 1) + b2n (e i 2) + b2n (e i 3) + b2n (e i 4)

private lemma canonize5 (e : Fin 5 → Fin 5 → Bool)
    (hsym : ∀ a b, e a b = e b a) (hirr : ∀ a, e a a = false)
    (hdeg : ∀ i : Fin 5, deg5 e i ≤ 2)
    (htf : ∀ a b c : Fin 5, e a b = true → e a c = true → e b c = true → False) :
    ∃ (ni : Fin 9) (σ : Fin 5 ≃ Fin 5), ∀ a b : Fin 5, e (σ a) (σ b) = n5Edge ni.1 a.1 b.1 := by
  have hm_lt : encode5 e < 1024 := by
    have hb := b2n_le_one
    have h01 := hb (e 0 1); have h02 := hb (e 0 2); have h03 := hb (e 0 3); have h04 := hb (e 0 4)
    have h12 := hb (e 1 2); have h13 := hb (e 1 3); have h14 := hb (e 1 4)
    have h23 := hb (e 2 3); have h24 := hb (e 2 4); have h34 := hb (e 3 4)
    dsimp only [encode5]; omega
  have hag : ∀ a b : Fin 5, mask5Graph (encode5 e) a.1 b.1 = e a b := mask5Graph_encode5 e hsym hirr
  have hck := canon5_ok_all (encode5 e) hm_lt
  simp only [checkCanon5] at hck
  have hval : isValid5N (mask5Graph (encode5 e)) = true := by
    simp only [isValid5N, Bool.and_eq_true, all5N_iff]
    refine ⟨fun i => ?_, fun a b c => ?_⟩
    · have hdeq : deg5N (mask5Graph (encode5 e)) i.1 = deg5 e i := by
        have h0 : mask5Graph (encode5 e) i.1 0 = e i 0 := hag i 0
        have h1 : mask5Graph (encode5 e) i.1 1 = e i 1 := hag i 1
        have h2 : mask5Graph (encode5 e) i.1 2 = e i 2 := hag i 2
        have h3 : mask5Graph (encode5 e) i.1 3 = e i 3 := hag i 3
        have h4 : mask5Graph (encode5 e) i.1 4 = e i 4 := hag i 4
        simp only [deg5N, deg5, h0, h1, h2, h3, h4]
      rw [hdeq]; exact nat_ble_of_le (hdeg i)
    · rw [hag a b, hag a c, hag b c]
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff]
      by_cases h1 : e a b = true
      · by_cases h2 : e a c = true
        · by_cases h3 : e b c = true
          · exact False.elim (htf a b c h1 h2 h3)
          · right; cases h : e b c <;> simp_all
        · left; right; cases h : e a c <;> simp_all
      · left; left; cases h : e a b <;> simp_all
  rw [if_pos hval] at hck
  simp only [Bool.and_eq_true, all5N_iff] at hck
  let ni : Fin 9 := ⟨walkIdx5N (mask5Graph (encode5 e)), nat_blt_true hck.1.1.1⟩
  have hplt : ∀ i : Fin 5, walkPerm5N (mask5Graph (encode5 e)) i.1 < 5 :=
    fun i => nat_blt_true (hck.1.1.2 i)
  let pf : Fin 5 → Fin 5 := fun i => ⟨walkPerm5N (mask5Graph (encode5 e)) i.1, hplt i⟩
  have hinj : Function.Injective pf := by
    intro i j hij
    have h1 := hck.1.2 i j
    simp only [Bool.or_eq_true] at h1
    rcases h1 with heq | hne
    · exact Fin.ext (nat_beq_true heq)
    · exact False.elim (nat_beq_false hne (congrArg Fin.val hij))
  refine ⟨ni, Equiv.ofBijective pf (Finite.injective_iff_bijective.mp hinj), fun a b => ?_⟩
  change e (pf a) (pf b) = n5Edge ni.1 a.1 b.1
  have h2 := beq_iff_eq.mp (hck.2 a b)
  rw [← hag (pf a) (pf b)]
  exact h2

-- =========================================================================
-- PARAMETRIC CANONICAL GRAPHS (PURE NAT)
-- =========================================================================

private def pair5Has (i x : Nat) : Bool :=
  match i with
  | 0 => Nat.beq x 0 || Nat.beq x 1
  | 1 => Nat.beq x 0 || Nat.beq x 2
  | 2 => Nat.beq x 0 || Nat.beq x 3
  | 3 => Nat.beq x 0 || Nat.beq x 4
  | 4 => Nat.beq x 1 || Nat.beq x 2
  | 5 => Nat.beq x 1 || Nat.beq x 3
  | 6 => Nat.beq x 1 || Nat.beq x 4
  | 7 => Nat.beq x 2 || Nat.beq x 3
  | 8 => Nat.beq x 2 || Nat.beq x 4
  | _ => Nat.beq x 3 || Nat.beq x 4

private def pair4Has (i x : Nat) : Bool :=
  match i with
  | 0 => Nat.beq x 0 || Nat.beq x 1
  | 1 => Nat.beq x 0 || Nat.beq x 2
  | 2 => Nat.beq x 0 || Nat.beq x 3
  | 3 => Nat.beq x 1 || Nat.beq x 2
  | 4 => Nat.beq x 1 || Nat.beq x 3
  | _ => Nat.beq x 2 || Nat.beq x 3

private def sub4Has (i x : Nat) : Bool :=
  match i with
  | 0 => Nat.beq x 0
  | 1 => Nat.beq x 1
  | 2 => Nat.beq x 2
  | 3 => Nat.beq x 3
  | 4 => Nat.beq x 0 || Nat.beq x 1
  | 5 => Nat.beq x 0 || Nat.beq x 2
  | 6 => Nat.beq x 0 || Nat.beq x 3
  | 7 => Nat.beq x 1 || Nat.beq x 2
  | 8 => Nat.beq x 1 || Nat.beq x 3
  | _ => Nat.beq x 2 || Nat.beq x 3

private def edgeD5 (ni i6 i7 u v : Nat) : Bool :=
  let (a, b) := if Nat.ble u v then (u, v) else (v, u)
  if Nat.beq a b then false
  else if Nat.beq a 0 then Nat.ble b 5
  else if Nat.ble b 5 then n5Edge ni (a - 1) (b - 1)
  else if Nat.ble a 5 then
    if Nat.beq b 6 then pair5Has i6 (a - 1) else pair5Has i7 (a - 1)
  else true

private def edgeD4P3 (ni i5 i7 i6 u v : Nat) : Bool :=
  let (a, b) := if Nat.ble u v then (u, v) else (v, u)
  if Nat.beq a b then false
  else if Nat.beq a 0 then Nat.ble b 4
  else if Nat.ble b 4 then n4Edge ni (a - 1) (b - 1)
  else if Nat.ble a 4 then
    if Nat.beq b 5 then pair4Has i5 (a - 1)
    else if Nat.beq b 6 then sub4Has i6 (a - 1)
    else pair4Has i7 (a - 1)
  else (Nat.beq a 5 && Nat.beq b 6) || (Nat.beq a 6 && Nat.beq b 7)

private def edgeD4K3 (ni i5 i6 i7 u v : Nat) : Bool :=
  let (a, b) := if Nat.ble u v then (u, v) else (v, u)
  if Nat.beq a b then false
  else if Nat.beq a 0 then Nat.ble b 4
  else if Nat.ble b 4 then n4Edge ni (a - 1) (b - 1)
  else if Nat.ble a 4 then
    if Nat.beq b 5 then sub4Has i5 (a - 1)
    else if Nat.beq b 6 then sub4Has i6 (a - 1)
    else sub4Has i7 (a - 1)
  else true

-- =========================================================================
-- WITNESS TABLES AND CHUNKED KERNEL CHECKS (ALL <= 64 CASES PER CHUNK)
-- =========================================================================

private def tblD5 : Nat → List (Nat × Cert)
  | 0 => []
  | 1 => []
  | 2 => []
  | 3 => []
  | 4 => [(28, Cert.col 0 1 2 1 1 2 2 0), (37, Cert.col 0 1 2 1 1 2 0 2)]
  | 5 => [(39, Cert.col 0 1 2 1 2 1 2 0)]
  | 6 => [(3, Cert.col 0 1 2 1 2 1 0 2), (6, Cert.g1 3 6 1 0 2 4), (9, Cert.g1 3 6 1 0 2 4), (23, Cert.col 0 1 2 1 2 1 0 2), (26, Cert.q8 6 2 3 0 5 4 7 1), (29, Cert.g1 3 7 5 0 4 2), (34, Cert.col 0 1 2 1 2 1 2 0), (36, Cert.col 0 1 2 1 2 1 2 0), (37, Cert.col 0 1 2 1 2 1 2 0), (39, Cert.col 0 1 2 1 2 1 2 0)]
  | 7 => []
  | 8 => [(3, Cert.g1 2 7 5 0 1 3), (4, Cert.g1 5 6 2 0 1 4), (7, Cert.g1 5 6 2 0 1 4), (9, Cert.g1 5 6 2 0 1 4), (34, Cert.g1 2 6 5 0 1 3), (37, Cert.g1 2 6 5 0 1 3), (39, Cert.g1 2 6 5 0 1 3), (47, Cert.g1 1 6 3 0 2 5), (49, Cert.g1 1 6 3 0 2 5), (79, Cert.g1 2 6 4 0 3 1)]
  | _ => []

private def tblD4P3 : Nat → List (Nat × Cert)
  | 0 => []
  | 1 => [(109, Cert.col 0 1 2 1 1 0 2 0), (118, Cert.col 0 1 2 1 1 2 0 2), (159, Cert.col 0 1 2 1 1 0 2 0), (177, Cert.col 0 1 2 1 1 2 0 2), (236, Cert.col 0 1 2 1 1 0 2 0), (295, Cert.col 0 1 2 1 1 0 2 0)]
  | 2 => [(13, Cert.col 0 1 2 1 2 0 1 0), (19, Cert.moser 7 0 1 2 5 3 4 6), (22, Cert.col 0 1 2 1 2 0 2 0), (29, Cert.moser 7 0 1 2 5 3 4 6), (33, Cert.col 0 1 2 1 2 0 1 0), (39, Cert.moser 7 0 1 2 5 3 4 6), (42, Cert.col 0 1 2 1 2 0 2 0), (49, Cert.moser 7 0 1 2 5 3 4 6), (50, Cert.col 0 1 2 1 2 0 2 0), (51, Cert.col 0 1 2 1 2 0 1 0), (52, Cert.col 0 1 2 1 2 0 2 0), (53, Cert.col 0 1 2 1 2 0 1 0), (55, Cert.col 0 1 2 1 2 0 2 0), (56, Cert.col 0 1 2 2 1 0 2 0), (57, Cert.col 0 1 2 2 1 0 1 0), (58, Cert.col 0 1 2 1 2 0 1 0), (100, Cert.col 0 1 2 1 2 0 2 0), (101, Cert.col 0 1 2 1 2 0 1 0), (102, Cert.col 0 1 2 1 2 0 2 0), (103, Cert.col 0 1 2 1 2 0 1 0), (104, Cert.col 0 1 2 1 2 2 0 1), (106, Cert.col 0 1 2 1 2 2 0 1), (107, Cert.col 0 1 2 1 2 2 0 1), (109, Cert.col 0 1 2 1 2 2 0 1), (111, Cert.col 0 1 2 1 2 0 1 0), (114, Cert.moser 5 0 1 2 6 3 4 7), (150, Cert.col 0 1 2 1 2 0 2 0), (151, Cert.col 0 1 2 1 2 0 1 0), (152, Cert.col 0 1 2 1 2 0 2 0), (153, Cert.col 0 1 2 1 2 0 1 0), (154, Cert.col 0 1 2 2 1 2 0 1), (155, Cert.col 0 1 2 1 2 0 2 0), (158, Cert.col 0 1 2 1 2 0 1 0), (159, Cert.col 0 1 2 2 1 2 0 1), (171, Cert.col 0 1 2 1 2 0 1 0), (174, Cert.moser 5 0 1 2 6 3 4 7), (230, Cert.col 0 1 2 1 2 0 2 0), (234, Cert.moser 5 0 1 2 6 3 4 7), (290, Cert.col 0 1 2 1 2 0 2 0), (294, Cert.moser 5 0 1 2 6 3 4 7)]
  | 3 => [(29, Cert.col 0 1 2 1 1 0 2 0), (53, Cert.col 0 1 2 1 1 0 2 0), (56, Cert.col 0 1 2 1 1 0 2 0), (153, Cert.col 0 1 2 1 1 0 2 0), (159, Cert.col 0 1 2 1 1 0 2 0), (162, Cert.col 0 1 2 1 1 0 2 0), (169, Cert.col 0 1 2 1 1 0 2 0), (170, Cert.col 0 1 2 1 1 0 2 0), (171, Cert.col 0 1 2 1 1 0 1 0), (172, Cert.col 0 1 2 1 1 0 2 0), (173, Cert.col 0 1 2 1 1 0 2 0), (174, Cert.col 0 1 2 1 1 2 0 2), (177, Cert.col 0 1 2 1 1 2 0 2), (178, Cert.col 0 1 2 1 1 2 0 2), (236, Cert.col 0 1 2 1 1 0 2 0), (290, Cert.col 0 1 2 1 1 0 2 0), (296, Cert.col 0 1 2 1 1 0 2 0)]
  | 4 => [(22, Cert.col 0 1 2 1 2 0 2 0), (23, Cert.col 0 1 2 1 2 0 1 0), (29, Cert.g1 3 5 1 0 2 4), (50, Cert.col 0 1 2 1 2 0 2 0), (53, Cert.col 0 1 2 1 2 0 1 0), (56, Cert.g1 3 5 1 0 2 4), (150, Cert.col 0 1 2 1 2 0 2 0), (153, Cert.col 0 1 2 1 2 0 1 0), (170, Cert.col 0 1 2 1 2 0 2 0), (171, Cert.col 0 1 2 1 2 0 1 0), (174, Cert.g1 3 6 1 0 2 4)]
  | 5 => []
  | _ => []

private def tblD4K3 : Nat → List (Nat × Cert)
  | 0 => []
  | 1 => [(589, Cert.col 0 1 2 1 2 2 1 0), (679, Cert.col 0 1 2 2 1 2 1 0)]
  | 2 => [(19, Cert.col 0 1 2 1 2 2 1 0), (28, Cert.col 0 1 2 1 2 0 2 1), (37, Cert.col 0 1 2 1 2 2 1 0), (49, Cert.g1 2 7 5 1 6 0), (79, Cert.col 0 1 2 2 1 2 1 0), (89, Cert.col 0 1 2 1 2 2 1 0), (126, Cert.col 0 1 2 1 2 1 2 0), (135, Cert.col 0 1 2 1 2 0 1 2), (149, Cert.g1 1 7 5 2 6 0), (159, Cert.col 0 1 2 1 2 1 2 0), (169, Cert.col 0 1 2 2 1 1 2 0), (234, Cert.col 0 1 2 1 2 2 1 0), (246, Cert.col 0 1 2 2 1 1 0 2), (248, Cert.col 0 1 2 1 2 2 0 1), (249, Cert.g1 4 6 5 3 7 0), (345, Cert.col 0 1 2 1 2 1 0 2), (347, Cert.col 0 1 2 2 1 2 0 1), (349, Cert.g1 3 6 5 4 7 0), (459, Cert.g1 2 7 6 1 5 0), (469, Cert.g1 2 7 6 1 5 0), (479, Cert.g1 1 7 6 2 5 0), (489, Cert.g1 1 7 6 2 5 0)]
  | 3 => [(39, Cert.col 0 1 2 1 2 2 1 0), (69, Cert.moser 4 1 0 2 3 5 6 7), (89, Cert.col 0 1 2 1 2 2 1 0), (169, Cert.col 0 1 2 1 1 1 0 2), (236, Cert.col 0 1 2 1 2 2 1 0), (268, Cert.col 0 1 2 1 2 2 0 1), (269, Cert.moser 4 3 0 2 1 5 7 6), (349, Cert.moser 3 6 1 2 0 5 7 4), (367, Cert.moser 1 7 2 3 0 5 6 4), (369, Cert.k4 4 5 6 7), (469, Cert.g1 5 3 0 1 2 6), (679, Cert.g1 0 7 6 2 3 1), (689, Cert.k4 4 5 6 7)]
  | 4 => [(3, Cert.col 0 1 2 1 2 0 2 1), (9, Cert.g1 2 7 4 0 3 1), (13, Cert.col 0 1 2 1 2 2 0 1), (19, Cert.col 0 1 2 1 2 2 1 0), (23, Cert.col 0 1 2 1 2 0 2 1), (26, Cert.moser 4 1 0 2 3 5 7 6), (33, Cert.col 0 1 2 1 2 2 0 1), (34, Cert.col 0 1 2 1 2 2 1 0), (36, Cert.col 0 1 2 1 2 2 1 0), (37, Cert.col 0 1 2 1 2 2 1 0), (39, Cert.col 0 1 2 1 2 2 1 0), (49, Cert.g1 3 6 1 0 2 4), (69, Cert.g1 2 7 4 0 3 1), (126, Cert.col 0 1 2 1 2 1 2 0), (136, Cert.moser 1 4 0 3 2 6 7 5), (169, Cert.g1 2 7 4 0 3 1), (234, Cert.col 0 1 2 1 2 2 1 0), (246, Cert.g1 3 6 1 0 2 4), (334, Cert.g1 3 7 1 0 2 4), (346, Cert.g1 3 6 1 0 2 4), (349, Cert.g1 3 6 1 0 2 4), (469, Cert.g1 3 5 1 0 2 4)]
  | 5 => []
  | _ => []

private def checkD5 (ni i6 i7 : Nat) : Bool :=
  checkCase 5 (edgeD5 ni i6 i7) (lookupCert (i6 * 10 + i7) (tblD5 ni))

private def checkD4P3 (ni i5 i7 i6 : Nat) : Bool :=
  checkCase 4 (edgeD4P3 ni i5 i7 i6) (lookupCert (i5 * 60 + i7 * 10 + i6) (tblD4P3 ni))

private def checkD4K3 (ni i5 i6 i7 : Nat) : Bool :=
  checkCase 4 (edgeD4K3 ni i5 i6 i7) (lookupCert (i5 * 100 + i6 * 10 + i7) (tblD4K3 ni))

private lemma d5_ok_0 : allBelow 10 (fun i6 => allBelow 10 (fun i7 => if Nat.ble i6 i7 then checkD5 0 i6 i7 else true)) = true := by decide +kernel
private lemma d5_ok_1 : allBelow 10 (fun i6 => allBelow 10 (fun i7 => if Nat.ble i6 i7 then checkD5 1 i6 i7 else true)) = true := by decide +kernel
private lemma d5_ok_2 : allBelow 10 (fun i6 => allBelow 10 (fun i7 => if Nat.ble i6 i7 then checkD5 2 i6 i7 else true)) = true := by decide +kernel
private lemma d5_ok_3 : allBelow 10 (fun i6 => allBelow 10 (fun i7 => if Nat.ble i6 i7 then checkD5 3 i6 i7 else true)) = true := by decide +kernel
private lemma d5_ok_4 : allBelow 10 (fun i6 => allBelow 10 (fun i7 => if Nat.ble i6 i7 then checkD5 4 i6 i7 else true)) = true := by decide +kernel
private lemma d5_ok_5 : allBelow 10 (fun i6 => allBelow 10 (fun i7 => if Nat.ble i6 i7 then checkD5 5 i6 i7 else true)) = true := by decide +kernel
private lemma d5_ok_6 : allBelow 10 (fun i6 => allBelow 10 (fun i7 => if Nat.ble i6 i7 then checkD5 6 i6 i7 else true)) = true := by decide +kernel
private lemma d5_ok_7 : allBelow 10 (fun i6 => allBelow 10 (fun i7 => if Nat.ble i6 i7 then checkD5 7 i6 i7 else true)) = true := by decide +kernel
private lemma d5_ok_8 : allBelow 10 (fun i6 => allBelow 10 (fun i7 => if Nat.ble i6 i7 then checkD5 8 i6 i7 else true)) = true := by decide +kernel

private lemma d5_ok_all (ni i6 i7 : Nat) (hni : ni < 9) (hi6 : i6 < 10) (hi7 : i7 < 10) (hle : i6 ≤ i7) : checkD5 ni i6 i7 = true := by
  have hble : Nat.ble i6 i7 = true := Nat.ble_eq.mpr hle
  match ni with
  | 0 => have h := allBelow_ok 10 _ (allBelow_ok 10 _ d5_ok_0 i6 hi6) i7 hi7; simpa [hble] using h
  | 1 => have h := allBelow_ok 10 _ (allBelow_ok 10 _ d5_ok_1 i6 hi6) i7 hi7; simpa [hble] using h
  | 2 => have h := allBelow_ok 10 _ (allBelow_ok 10 _ d5_ok_2 i6 hi6) i7 hi7; simpa [hble] using h
  | 3 => have h := allBelow_ok 10 _ (allBelow_ok 10 _ d5_ok_3 i6 hi6) i7 hi7; simpa [hble] using h
  | 4 => have h := allBelow_ok 10 _ (allBelow_ok 10 _ d5_ok_4 i6 hi6) i7 hi7; simpa [hble] using h
  | 5 => have h := allBelow_ok 10 _ (allBelow_ok 10 _ d5_ok_5 i6 hi6) i7 hi7; simpa [hble] using h
  | 6 => have h := allBelow_ok 10 _ (allBelow_ok 10 _ d5_ok_6 i6 hi6) i7 hi7; simpa [hble] using h
  | 7 => have h := allBelow_ok 10 _ (allBelow_ok 10 _ d5_ok_7 i6 hi6) i7 hi7; simpa [hble] using h
  | 8 => have h := allBelow_ok 10 _ (allBelow_ok 10 _ d5_ok_8 i6 hi6) i7 hi7; simpa [hble] using h
  | _ + 9 => omega

private lemma d4p3_ok_0_0 : allBelow 6 (fun i7 => if Nat.ble 0 i7 then allBelow 10 (fun i6 => checkD4P3 0 0 i7 i6) else true) = true := by decide +kernel
private lemma d4p3_ok_0_1 : allBelow 6 (fun i7 => if Nat.ble 1 i7 then allBelow 10 (fun i6 => checkD4P3 0 1 i7 i6) else true) = true := by decide +kernel
private lemma d4p3_ok_0_2 : allBelow 6 (fun i7 => if Nat.ble 2 i7 then allBelow 10 (fun i6 => checkD4P3 0 2 i7 i6) else true) = true := by decide +kernel
private lemma d4p3_ok_0_3 : allBelow 6 (fun i7 => if Nat.ble 3 i7 then allBelow 10 (fun i6 => checkD4P3 0 3 i7 i6) else true) = true := by decide +kernel
private lemma d4p3_ok_0_4 : allBelow 6 (fun i7 => if Nat.ble 4 i7 then allBelow 10 (fun i6 => checkD4P3 0 4 i7 i6) else true) = true := by decide +kernel
private lemma d4p3_ok_0_5 : allBelow 6 (fun i7 => if Nat.ble 5 i7 then allBelow 10 (fun i6 => checkD4P3 0 5 i7 i6) else true) = true := by decide +kernel
private lemma d4p3_ok_1_0 : allBelow 6 (fun i7 => if Nat.ble 0 i7 then allBelow 10 (fun i6 => checkD4P3 1 0 i7 i6) else true) = true := by decide +kernel
private lemma d4p3_ok_1_1 : allBelow 6 (fun i7 => if Nat.ble 1 i7 then allBelow 10 (fun i6 => checkD4P3 1 1 i7 i6) else true) = true := by decide +kernel
private lemma d4p3_ok_1_2 : allBelow 6 (fun i7 => if Nat.ble 2 i7 then allBelow 10 (fun i6 => checkD4P3 1 2 i7 i6) else true) = true := by decide +kernel
private lemma d4p3_ok_1_3 : allBelow 6 (fun i7 => if Nat.ble 3 i7 then allBelow 10 (fun i6 => checkD4P3 1 3 i7 i6) else true) = true := by decide +kernel
private lemma d4p3_ok_1_4 : allBelow 6 (fun i7 => if Nat.ble 4 i7 then allBelow 10 (fun i6 => checkD4P3 1 4 i7 i6) else true) = true := by decide +kernel
private lemma d4p3_ok_1_5 : allBelow 6 (fun i7 => if Nat.ble 5 i7 then allBelow 10 (fun i6 => checkD4P3 1 5 i7 i6) else true) = true := by decide +kernel
private lemma d4p3_ok_2_0 : allBelow 6 (fun i7 => if Nat.ble 0 i7 then allBelow 10 (fun i6 => checkD4P3 2 0 i7 i6) else true) = true := by decide +kernel
private lemma d4p3_ok_2_1 : allBelow 6 (fun i7 => if Nat.ble 1 i7 then allBelow 10 (fun i6 => checkD4P3 2 1 i7 i6) else true) = true := by decide +kernel
private lemma d4p3_ok_2_2 : allBelow 6 (fun i7 => if Nat.ble 2 i7 then allBelow 10 (fun i6 => checkD4P3 2 2 i7 i6) else true) = true := by decide +kernel
private lemma d4p3_ok_2_3 : allBelow 6 (fun i7 => if Nat.ble 3 i7 then allBelow 10 (fun i6 => checkD4P3 2 3 i7 i6) else true) = true := by decide +kernel
private lemma d4p3_ok_2_4 : allBelow 6 (fun i7 => if Nat.ble 4 i7 then allBelow 10 (fun i6 => checkD4P3 2 4 i7 i6) else true) = true := by decide +kernel
private lemma d4p3_ok_2_5 : allBelow 6 (fun i7 => if Nat.ble 5 i7 then allBelow 10 (fun i6 => checkD4P3 2 5 i7 i6) else true) = true := by decide +kernel
private lemma d4p3_ok_3_0 : allBelow 6 (fun i7 => if Nat.ble 0 i7 then allBelow 10 (fun i6 => checkD4P3 3 0 i7 i6) else true) = true := by decide +kernel
private lemma d4p3_ok_3_1 : allBelow 6 (fun i7 => if Nat.ble 1 i7 then allBelow 10 (fun i6 => checkD4P3 3 1 i7 i6) else true) = true := by decide +kernel
private lemma d4p3_ok_3_2 : allBelow 6 (fun i7 => if Nat.ble 2 i7 then allBelow 10 (fun i6 => checkD4P3 3 2 i7 i6) else true) = true := by decide +kernel
private lemma d4p3_ok_3_3 : allBelow 6 (fun i7 => if Nat.ble 3 i7 then allBelow 10 (fun i6 => checkD4P3 3 3 i7 i6) else true) = true := by decide +kernel
private lemma d4p3_ok_3_4 : allBelow 6 (fun i7 => if Nat.ble 4 i7 then allBelow 10 (fun i6 => checkD4P3 3 4 i7 i6) else true) = true := by decide +kernel
private lemma d4p3_ok_3_5 : allBelow 6 (fun i7 => if Nat.ble 5 i7 then allBelow 10 (fun i6 => checkD4P3 3 5 i7 i6) else true) = true := by decide +kernel
private lemma d4p3_ok_4_0 : allBelow 6 (fun i7 => if Nat.ble 0 i7 then allBelow 10 (fun i6 => checkD4P3 4 0 i7 i6) else true) = true := by decide +kernel
private lemma d4p3_ok_4_1 : allBelow 6 (fun i7 => if Nat.ble 1 i7 then allBelow 10 (fun i6 => checkD4P3 4 1 i7 i6) else true) = true := by decide +kernel
private lemma d4p3_ok_4_2 : allBelow 6 (fun i7 => if Nat.ble 2 i7 then allBelow 10 (fun i6 => checkD4P3 4 2 i7 i6) else true) = true := by decide +kernel
private lemma d4p3_ok_4_3 : allBelow 6 (fun i7 => if Nat.ble 3 i7 then allBelow 10 (fun i6 => checkD4P3 4 3 i7 i6) else true) = true := by decide +kernel
private lemma d4p3_ok_4_4 : allBelow 6 (fun i7 => if Nat.ble 4 i7 then allBelow 10 (fun i6 => checkD4P3 4 4 i7 i6) else true) = true := by decide +kernel
private lemma d4p3_ok_4_5 : allBelow 6 (fun i7 => if Nat.ble 5 i7 then allBelow 10 (fun i6 => checkD4P3 4 5 i7 i6) else true) = true := by decide +kernel
private lemma d4p3_ok_5_0 : allBelow 6 (fun i7 => if Nat.ble 0 i7 then allBelow 10 (fun i6 => checkD4P3 5 0 i7 i6) else true) = true := by decide +kernel
private lemma d4p3_ok_5_1 : allBelow 6 (fun i7 => if Nat.ble 1 i7 then allBelow 10 (fun i6 => checkD4P3 5 1 i7 i6) else true) = true := by decide +kernel
private lemma d4p3_ok_5_2 : allBelow 6 (fun i7 => if Nat.ble 2 i7 then allBelow 10 (fun i6 => checkD4P3 5 2 i7 i6) else true) = true := by decide +kernel
private lemma d4p3_ok_5_3 : allBelow 6 (fun i7 => if Nat.ble 3 i7 then allBelow 10 (fun i6 => checkD4P3 5 3 i7 i6) else true) = true := by decide +kernel
private lemma d4p3_ok_5_4 : allBelow 6 (fun i7 => if Nat.ble 4 i7 then allBelow 10 (fun i6 => checkD4P3 5 4 i7 i6) else true) = true := by decide +kernel
private lemma d4p3_ok_5_5 : allBelow 6 (fun i7 => if Nat.ble 5 i7 then allBelow 10 (fun i6 => checkD4P3 5 5 i7 i6) else true) = true := by decide +kernel

private lemma d4p3_ok_all (ni i5 i7 i6 : Nat) (hni : ni < 6) (hi5 : i5 < 6) (hi7 : i7 < 6) (hi6 : i6 < 10) (hle : i5 ≤ i7) : checkD4P3 ni i5 i7 i6 = true := by
  have hble : Nat.ble i5 i7 = true := Nat.ble_eq.mpr hle
  match ni, i5 with
  | 0, 0 => have h := allBelow_ok 6 _ d4p3_ok_0_0 i7 hi7; simp only [hble, ↓reduceIte] at h; exact allBelow_ok 10 _ h i6 hi6
  | 0, 1 => have h := allBelow_ok 6 _ d4p3_ok_0_1 i7 hi7; simp only [hble, ↓reduceIte] at h; exact allBelow_ok 10 _ h i6 hi6
  | 0, 2 => have h := allBelow_ok 6 _ d4p3_ok_0_2 i7 hi7; simp only [hble, ↓reduceIte] at h; exact allBelow_ok 10 _ h i6 hi6
  | 0, 3 => have h := allBelow_ok 6 _ d4p3_ok_0_3 i7 hi7; simp only [hble, ↓reduceIte] at h; exact allBelow_ok 10 _ h i6 hi6
  | 0, 4 => have h := allBelow_ok 6 _ d4p3_ok_0_4 i7 hi7; simp only [hble, ↓reduceIte] at h; exact allBelow_ok 10 _ h i6 hi6
  | 0, 5 => have h := allBelow_ok 6 _ d4p3_ok_0_5 i7 hi7; simp only [hble, ↓reduceIte] at h; exact allBelow_ok 10 _ h i6 hi6
  | 1, 0 => have h := allBelow_ok 6 _ d4p3_ok_1_0 i7 hi7; simp only [hble, ↓reduceIte] at h; exact allBelow_ok 10 _ h i6 hi6
  | 1, 1 => have h := allBelow_ok 6 _ d4p3_ok_1_1 i7 hi7; simp only [hble, ↓reduceIte] at h; exact allBelow_ok 10 _ h i6 hi6
  | 1, 2 => have h := allBelow_ok 6 _ d4p3_ok_1_2 i7 hi7; simp only [hble, ↓reduceIte] at h; exact allBelow_ok 10 _ h i6 hi6
  | 1, 3 => have h := allBelow_ok 6 _ d4p3_ok_1_3 i7 hi7; simp only [hble, ↓reduceIte] at h; exact allBelow_ok 10 _ h i6 hi6
  | 1, 4 => have h := allBelow_ok 6 _ d4p3_ok_1_4 i7 hi7; simp only [hble, ↓reduceIte] at h; exact allBelow_ok 10 _ h i6 hi6
  | 1, 5 => have h := allBelow_ok 6 _ d4p3_ok_1_5 i7 hi7; simp only [hble, ↓reduceIte] at h; exact allBelow_ok 10 _ h i6 hi6
  | 2, 0 => have h := allBelow_ok 6 _ d4p3_ok_2_0 i7 hi7; simp only [hble, ↓reduceIte] at h; exact allBelow_ok 10 _ h i6 hi6
  | 2, 1 => have h := allBelow_ok 6 _ d4p3_ok_2_1 i7 hi7; simp only [hble, ↓reduceIte] at h; exact allBelow_ok 10 _ h i6 hi6
  | 2, 2 => have h := allBelow_ok 6 _ d4p3_ok_2_2 i7 hi7; simp only [hble, ↓reduceIte] at h; exact allBelow_ok 10 _ h i6 hi6
  | 2, 3 => have h := allBelow_ok 6 _ d4p3_ok_2_3 i7 hi7; simp only [hble, ↓reduceIte] at h; exact allBelow_ok 10 _ h i6 hi6
  | 2, 4 => have h := allBelow_ok 6 _ d4p3_ok_2_4 i7 hi7; simp only [hble, ↓reduceIte] at h; exact allBelow_ok 10 _ h i6 hi6
  | 2, 5 => have h := allBelow_ok 6 _ d4p3_ok_2_5 i7 hi7; simp only [hble, ↓reduceIte] at h; exact allBelow_ok 10 _ h i6 hi6
  | 3, 0 => have h := allBelow_ok 6 _ d4p3_ok_3_0 i7 hi7; simp only [hble, ↓reduceIte] at h; exact allBelow_ok 10 _ h i6 hi6
  | 3, 1 => have h := allBelow_ok 6 _ d4p3_ok_3_1 i7 hi7; simp only [hble, ↓reduceIte] at h; exact allBelow_ok 10 _ h i6 hi6
  | 3, 2 => have h := allBelow_ok 6 _ d4p3_ok_3_2 i7 hi7; simp only [hble, ↓reduceIte] at h; exact allBelow_ok 10 _ h i6 hi6
  | 3, 3 => have h := allBelow_ok 6 _ d4p3_ok_3_3 i7 hi7; simp only [hble, ↓reduceIte] at h; exact allBelow_ok 10 _ h i6 hi6
  | 3, 4 => have h := allBelow_ok 6 _ d4p3_ok_3_4 i7 hi7; simp only [hble, ↓reduceIte] at h; exact allBelow_ok 10 _ h i6 hi6
  | 3, 5 => have h := allBelow_ok 6 _ d4p3_ok_3_5 i7 hi7; simp only [hble, ↓reduceIte] at h; exact allBelow_ok 10 _ h i6 hi6
  | 4, 0 => have h := allBelow_ok 6 _ d4p3_ok_4_0 i7 hi7; simp only [hble, ↓reduceIte] at h; exact allBelow_ok 10 _ h i6 hi6
  | 4, 1 => have h := allBelow_ok 6 _ d4p3_ok_4_1 i7 hi7; simp only [hble, ↓reduceIte] at h; exact allBelow_ok 10 _ h i6 hi6
  | 4, 2 => have h := allBelow_ok 6 _ d4p3_ok_4_2 i7 hi7; simp only [hble, ↓reduceIte] at h; exact allBelow_ok 10 _ h i6 hi6
  | 4, 3 => have h := allBelow_ok 6 _ d4p3_ok_4_3 i7 hi7; simp only [hble, ↓reduceIte] at h; exact allBelow_ok 10 _ h i6 hi6
  | 4, 4 => have h := allBelow_ok 6 _ d4p3_ok_4_4 i7 hi7; simp only [hble, ↓reduceIte] at h; exact allBelow_ok 10 _ h i6 hi6
  | 4, 5 => have h := allBelow_ok 6 _ d4p3_ok_4_5 i7 hi7; simp only [hble, ↓reduceIte] at h; exact allBelow_ok 10 _ h i6 hi6
  | 5, 0 => have h := allBelow_ok 6 _ d4p3_ok_5_0 i7 hi7; simp only [hble, ↓reduceIte] at h; exact allBelow_ok 10 _ h i6 hi6
  | 5, 1 => have h := allBelow_ok 6 _ d4p3_ok_5_1 i7 hi7; simp only [hble, ↓reduceIte] at h; exact allBelow_ok 10 _ h i6 hi6
  | 5, 2 => have h := allBelow_ok 6 _ d4p3_ok_5_2 i7 hi7; simp only [hble, ↓reduceIte] at h; exact allBelow_ok 10 _ h i6 hi6
  | 5, 3 => have h := allBelow_ok 6 _ d4p3_ok_5_3 i7 hi7; simp only [hble, ↓reduceIte] at h; exact allBelow_ok 10 _ h i6 hi6
  | 5, 4 => have h := allBelow_ok 6 _ d4p3_ok_5_4 i7 hi7; simp only [hble, ↓reduceIte] at h; exact allBelow_ok 10 _ h i6 hi6
  | 5, 5 => have h := allBelow_ok 6 _ d4p3_ok_5_5 i7 hi7; simp only [hble, ↓reduceIte] at h; exact allBelow_ok 10 _ h i6 hi6
  | _ + 6, _ => omega
  | _, _ + 6 => omega

private lemma d4k3_ok_0_0 : allBelow 10 (fun i6 => if Nat.ble 0 i6 then allBelow 10 (fun i7 => if Nat.ble i6 i7 then checkD4K3 0 0 i6 i7 else true) else true) = true := by decide +kernel
private lemma d4k3_ok_0_1 : allBelow 10 (fun i6 => if Nat.ble 1 i6 then allBelow 10 (fun i7 => if Nat.ble i6 i7 then checkD4K3 0 1 i6 i7 else true) else true) = true := by decide +kernel
private lemma d4k3_ok_0_2 : allBelow 10 (fun i6 => if Nat.ble 2 i6 then allBelow 10 (fun i7 => if Nat.ble i6 i7 then checkD4K3 0 2 i6 i7 else true) else true) = true := by decide +kernel
private lemma d4k3_ok_0_3 : allBelow 10 (fun i6 => if Nat.ble 3 i6 then allBelow 10 (fun i7 => if Nat.ble i6 i7 then checkD4K3 0 3 i6 i7 else true) else true) = true := by decide +kernel
private lemma d4k3_ok_0_4 : allBelow 10 (fun i6 => if Nat.ble 4 i6 then allBelow 10 (fun i7 => if Nat.ble i6 i7 then checkD4K3 0 4 i6 i7 else true) else true) = true := by decide +kernel
private lemma d4k3_ok_0_hi : allBelow 5 (fun r => allBelow 10 (fun i6 => if Nat.ble (r + 5) i6 then allBelow 10 (fun i7 => if Nat.ble i6 i7 then checkD4K3 0 (r + 5) i6 i7 else true) else true)) = true := by decide +kernel
private lemma d4k3_ok_1_0 : allBelow 10 (fun i6 => if Nat.ble 0 i6 then allBelow 10 (fun i7 => if Nat.ble i6 i7 then checkD4K3 1 0 i6 i7 else true) else true) = true := by decide +kernel
private lemma d4k3_ok_1_1 : allBelow 10 (fun i6 => if Nat.ble 1 i6 then allBelow 10 (fun i7 => if Nat.ble i6 i7 then checkD4K3 1 1 i6 i7 else true) else true) = true := by decide +kernel
private lemma d4k3_ok_1_2 : allBelow 10 (fun i6 => if Nat.ble 2 i6 then allBelow 10 (fun i7 => if Nat.ble i6 i7 then checkD4K3 1 2 i6 i7 else true) else true) = true := by decide +kernel
private lemma d4k3_ok_1_3 : allBelow 10 (fun i6 => if Nat.ble 3 i6 then allBelow 10 (fun i7 => if Nat.ble i6 i7 then checkD4K3 1 3 i6 i7 else true) else true) = true := by decide +kernel
private lemma d4k3_ok_1_4 : allBelow 10 (fun i6 => if Nat.ble 4 i6 then allBelow 10 (fun i7 => if Nat.ble i6 i7 then checkD4K3 1 4 i6 i7 else true) else true) = true := by decide +kernel
private lemma d4k3_ok_1_hi : allBelow 5 (fun r => allBelow 10 (fun i6 => if Nat.ble (r + 5) i6 then allBelow 10 (fun i7 => if Nat.ble i6 i7 then checkD4K3 1 (r + 5) i6 i7 else true) else true)) = true := by decide +kernel
private lemma d4k3_ok_2_0 : allBelow 10 (fun i6 => if Nat.ble 0 i6 then allBelow 10 (fun i7 => if Nat.ble i6 i7 then checkD4K3 2 0 i6 i7 else true) else true) = true := by decide +kernel
private lemma d4k3_ok_2_1 : allBelow 10 (fun i6 => if Nat.ble 1 i6 then allBelow 10 (fun i7 => if Nat.ble i6 i7 then checkD4K3 2 1 i6 i7 else true) else true) = true := by decide +kernel
private lemma d4k3_ok_2_2 : allBelow 10 (fun i6 => if Nat.ble 2 i6 then allBelow 10 (fun i7 => if Nat.ble i6 i7 then checkD4K3 2 2 i6 i7 else true) else true) = true := by decide +kernel
private lemma d4k3_ok_2_3 : allBelow 10 (fun i6 => if Nat.ble 3 i6 then allBelow 10 (fun i7 => if Nat.ble i6 i7 then checkD4K3 2 3 i6 i7 else true) else true) = true := by decide +kernel
private lemma d4k3_ok_2_4 : allBelow 10 (fun i6 => if Nat.ble 4 i6 then allBelow 10 (fun i7 => if Nat.ble i6 i7 then checkD4K3 2 4 i6 i7 else true) else true) = true := by decide +kernel
private lemma d4k3_ok_2_hi : allBelow 5 (fun r => allBelow 10 (fun i6 => if Nat.ble (r + 5) i6 then allBelow 10 (fun i7 => if Nat.ble i6 i7 then checkD4K3 2 (r + 5) i6 i7 else true) else true)) = true := by decide +kernel
private lemma d4k3_ok_3_0 : allBelow 10 (fun i6 => if Nat.ble 0 i6 then allBelow 10 (fun i7 => if Nat.ble i6 i7 then checkD4K3 3 0 i6 i7 else true) else true) = true := by decide +kernel
private lemma d4k3_ok_3_1 : allBelow 10 (fun i6 => if Nat.ble 1 i6 then allBelow 10 (fun i7 => if Nat.ble i6 i7 then checkD4K3 3 1 i6 i7 else true) else true) = true := by decide +kernel
private lemma d4k3_ok_3_2 : allBelow 10 (fun i6 => if Nat.ble 2 i6 then allBelow 10 (fun i7 => if Nat.ble i6 i7 then checkD4K3 3 2 i6 i7 else true) else true) = true := by decide +kernel
private lemma d4k3_ok_3_3 : allBelow 10 (fun i6 => if Nat.ble 3 i6 then allBelow 10 (fun i7 => if Nat.ble i6 i7 then checkD4K3 3 3 i6 i7 else true) else true) = true := by decide +kernel
private lemma d4k3_ok_3_4 : allBelow 10 (fun i6 => if Nat.ble 4 i6 then allBelow 10 (fun i7 => if Nat.ble i6 i7 then checkD4K3 3 4 i6 i7 else true) else true) = true := by decide +kernel
private lemma d4k3_ok_3_hi : allBelow 5 (fun r => allBelow 10 (fun i6 => if Nat.ble (r + 5) i6 then allBelow 10 (fun i7 => if Nat.ble i6 i7 then checkD4K3 3 (r + 5) i6 i7 else true) else true)) = true := by decide +kernel
private lemma d4k3_ok_4_0 : allBelow 10 (fun i6 => if Nat.ble 0 i6 then allBelow 10 (fun i7 => if Nat.ble i6 i7 then checkD4K3 4 0 i6 i7 else true) else true) = true := by decide +kernel
private lemma d4k3_ok_4_1 : allBelow 10 (fun i6 => if Nat.ble 1 i6 then allBelow 10 (fun i7 => if Nat.ble i6 i7 then checkD4K3 4 1 i6 i7 else true) else true) = true := by decide +kernel
private lemma d4k3_ok_4_2 : allBelow 10 (fun i6 => if Nat.ble 2 i6 then allBelow 10 (fun i7 => if Nat.ble i6 i7 then checkD4K3 4 2 i6 i7 else true) else true) = true := by decide +kernel
private lemma d4k3_ok_4_3 : allBelow 10 (fun i6 => if Nat.ble 3 i6 then allBelow 10 (fun i7 => if Nat.ble i6 i7 then checkD4K3 4 3 i6 i7 else true) else true) = true := by decide +kernel
private lemma d4k3_ok_4_4 : allBelow 10 (fun i6 => if Nat.ble 4 i6 then allBelow 10 (fun i7 => if Nat.ble i6 i7 then checkD4K3 4 4 i6 i7 else true) else true) = true := by decide +kernel
private lemma d4k3_ok_4_hi : allBelow 5 (fun r => allBelow 10 (fun i6 => if Nat.ble (r + 5) i6 then allBelow 10 (fun i7 => if Nat.ble i6 i7 then checkD4K3 4 (r + 5) i6 i7 else true) else true)) = true := by decide +kernel
private lemma d4k3_ok_5_0 : allBelow 10 (fun i6 => if Nat.ble 0 i6 then allBelow 10 (fun i7 => if Nat.ble i6 i7 then checkD4K3 5 0 i6 i7 else true) else true) = true := by decide +kernel
private lemma d4k3_ok_5_1 : allBelow 10 (fun i6 => if Nat.ble 1 i6 then allBelow 10 (fun i7 => if Nat.ble i6 i7 then checkD4K3 5 1 i6 i7 else true) else true) = true := by decide +kernel
private lemma d4k3_ok_5_2 : allBelow 10 (fun i6 => if Nat.ble 2 i6 then allBelow 10 (fun i7 => if Nat.ble i6 i7 then checkD4K3 5 2 i6 i7 else true) else true) = true := by decide +kernel
private lemma d4k3_ok_5_3 : allBelow 10 (fun i6 => if Nat.ble 3 i6 then allBelow 10 (fun i7 => if Nat.ble i6 i7 then checkD4K3 5 3 i6 i7 else true) else true) = true := by decide +kernel
private lemma d4k3_ok_5_4 : allBelow 10 (fun i6 => if Nat.ble 4 i6 then allBelow 10 (fun i7 => if Nat.ble i6 i7 then checkD4K3 5 4 i6 i7 else true) else true) = true := by decide +kernel
private lemma d4k3_ok_5_hi : allBelow 5 (fun r => allBelow 10 (fun i6 => if Nat.ble (r + 5) i6 then allBelow 10 (fun i7 => if Nat.ble i6 i7 then checkD4K3 5 (r + 5) i6 i7 else true) else true)) = true := by decide +kernel

private lemma d4k3_ok_all (ni i5 i6 i7 : Nat) (hni : ni < 6) (hi5 : i5 < 10) (hi6 : i6 < 10) (hi7 : i7 < 10) (h1 : i5 ≤ i6) (h2 : i6 ≤ i7) : checkD4K3 ni i5 i6 i7 = true := by
  have hb1 : Nat.ble i5 i6 = true := Nat.ble_eq.mpr h1
  have hb2 : Nat.ble i6 i7 = true := Nat.ble_eq.mpr h2
  match ni, i5 with
  | 0, 0 => have h := allBelow_ok 10 _ d4k3_ok_0_0 i6 hi6; simp only [hb1, ↓reduceIte] at h; have h' := allBelow_ok 10 _ h i7 hi7; simpa [hb2] using h'
  | 0, 1 => have h := allBelow_ok 10 _ d4k3_ok_0_1 i6 hi6; simp only [hb1, ↓reduceIte] at h; have h' := allBelow_ok 10 _ h i7 hi7; simpa [hb2] using h'
  | 0, 2 => have h := allBelow_ok 10 _ d4k3_ok_0_2 i6 hi6; simp only [hb1, ↓reduceIte] at h; have h' := allBelow_ok 10 _ h i7 hi7; simpa [hb2] using h'
  | 0, 3 => have h := allBelow_ok 10 _ d4k3_ok_0_3 i6 hi6; simp only [hb1, ↓reduceIte] at h; have h' := allBelow_ok 10 _ h i7 hi7; simpa [hb2] using h'
  | 0, 4 => have h := allBelow_ok 10 _ d4k3_ok_0_4 i6 hi6; simp only [hb1, ↓reduceIte] at h; have h' := allBelow_ok 10 _ h i7 hi7; simpa [hb2] using h'
  | 0, 5 => have hr := allBelow_ok 5 _ d4k3_ok_0_hi 0 (by decide); have h := allBelow_ok 10 _ hr i6 hi6; simp only [hb1, ↓reduceIte] at h; have h' := allBelow_ok 10 _ h i7 hi7; simpa [hb2] using h'
  | 0, 6 => have hr := allBelow_ok 5 _ d4k3_ok_0_hi 1 (by decide); have h := allBelow_ok 10 _ hr i6 hi6; simp only [hb1, ↓reduceIte] at h; have h' := allBelow_ok 10 _ h i7 hi7; simpa [hb2] using h'
  | 0, 7 => have hr := allBelow_ok 5 _ d4k3_ok_0_hi 2 (by decide); have h := allBelow_ok 10 _ hr i6 hi6; simp only [hb1, ↓reduceIte] at h; have h' := allBelow_ok 10 _ h i7 hi7; simpa [hb2] using h'
  | 0, 8 => have hr := allBelow_ok 5 _ d4k3_ok_0_hi 3 (by decide); have h := allBelow_ok 10 _ hr i6 hi6; simp only [hb1, ↓reduceIte] at h; have h' := allBelow_ok 10 _ h i7 hi7; simpa [hb2] using h'
  | 0, 9 => have hr := allBelow_ok 5 _ d4k3_ok_0_hi 4 (by decide); have h := allBelow_ok 10 _ hr i6 hi6; simp only [hb1, ↓reduceIte] at h; have h' := allBelow_ok 10 _ h i7 hi7; simpa [hb2] using h'
  | 1, 0 => have h := allBelow_ok 10 _ d4k3_ok_1_0 i6 hi6; simp only [hb1, ↓reduceIte] at h; have h' := allBelow_ok 10 _ h i7 hi7; simpa [hb2] using h'
  | 1, 1 => have h := allBelow_ok 10 _ d4k3_ok_1_1 i6 hi6; simp only [hb1, ↓reduceIte] at h; have h' := allBelow_ok 10 _ h i7 hi7; simpa [hb2] using h'
  | 1, 2 => have h := allBelow_ok 10 _ d4k3_ok_1_2 i6 hi6; simp only [hb1, ↓reduceIte] at h; have h' := allBelow_ok 10 _ h i7 hi7; simpa [hb2] using h'
  | 1, 3 => have h := allBelow_ok 10 _ d4k3_ok_1_3 i6 hi6; simp only [hb1, ↓reduceIte] at h; have h' := allBelow_ok 10 _ h i7 hi7; simpa [hb2] using h'
  | 1, 4 => have h := allBelow_ok 10 _ d4k3_ok_1_4 i6 hi6; simp only [hb1, ↓reduceIte] at h; have h' := allBelow_ok 10 _ h i7 hi7; simpa [hb2] using h'
  | 1, 5 => have hr := allBelow_ok 5 _ d4k3_ok_1_hi 0 (by decide); have h := allBelow_ok 10 _ hr i6 hi6; simp only [hb1, ↓reduceIte] at h; have h' := allBelow_ok 10 _ h i7 hi7; simpa [hb2] using h'
  | 1, 6 => have hr := allBelow_ok 5 _ d4k3_ok_1_hi 1 (by decide); have h := allBelow_ok 10 _ hr i6 hi6; simp only [hb1, ↓reduceIte] at h; have h' := allBelow_ok 10 _ h i7 hi7; simpa [hb2] using h'
  | 1, 7 => have hr := allBelow_ok 5 _ d4k3_ok_1_hi 2 (by decide); have h := allBelow_ok 10 _ hr i6 hi6; simp only [hb1, ↓reduceIte] at h; have h' := allBelow_ok 10 _ h i7 hi7; simpa [hb2] using h'
  | 1, 8 => have hr := allBelow_ok 5 _ d4k3_ok_1_hi 3 (by decide); have h := allBelow_ok 10 _ hr i6 hi6; simp only [hb1, ↓reduceIte] at h; have h' := allBelow_ok 10 _ h i7 hi7; simpa [hb2] using h'
  | 1, 9 => have hr := allBelow_ok 5 _ d4k3_ok_1_hi 4 (by decide); have h := allBelow_ok 10 _ hr i6 hi6; simp only [hb1, ↓reduceIte] at h; have h' := allBelow_ok 10 _ h i7 hi7; simpa [hb2] using h'
  | 2, 0 => have h := allBelow_ok 10 _ d4k3_ok_2_0 i6 hi6; simp only [hb1, ↓reduceIte] at h; have h' := allBelow_ok 10 _ h i7 hi7; simpa [hb2] using h'
  | 2, 1 => have h := allBelow_ok 10 _ d4k3_ok_2_1 i6 hi6; simp only [hb1, ↓reduceIte] at h; have h' := allBelow_ok 10 _ h i7 hi7; simpa [hb2] using h'
  | 2, 2 => have h := allBelow_ok 10 _ d4k3_ok_2_2 i6 hi6; simp only [hb1, ↓reduceIte] at h; have h' := allBelow_ok 10 _ h i7 hi7; simpa [hb2] using h'
  | 2, 3 => have h := allBelow_ok 10 _ d4k3_ok_2_3 i6 hi6; simp only [hb1, ↓reduceIte] at h; have h' := allBelow_ok 10 _ h i7 hi7; simpa [hb2] using h'
  | 2, 4 => have h := allBelow_ok 10 _ d4k3_ok_2_4 i6 hi6; simp only [hb1, ↓reduceIte] at h; have h' := allBelow_ok 10 _ h i7 hi7; simpa [hb2] using h'
  | 2, 5 => have hr := allBelow_ok 5 _ d4k3_ok_2_hi 0 (by decide); have h := allBelow_ok 10 _ hr i6 hi6; simp only [hb1, ↓reduceIte] at h; have h' := allBelow_ok 10 _ h i7 hi7; simpa [hb2] using h'
  | 2, 6 => have hr := allBelow_ok 5 _ d4k3_ok_2_hi 1 (by decide); have h := allBelow_ok 10 _ hr i6 hi6; simp only [hb1, ↓reduceIte] at h; have h' := allBelow_ok 10 _ h i7 hi7; simpa [hb2] using h'
  | 2, 7 => have hr := allBelow_ok 5 _ d4k3_ok_2_hi 2 (by decide); have h := allBelow_ok 10 _ hr i6 hi6; simp only [hb1, ↓reduceIte] at h; have h' := allBelow_ok 10 _ h i7 hi7; simpa [hb2] using h'
  | 2, 8 => have hr := allBelow_ok 5 _ d4k3_ok_2_hi 3 (by decide); have h := allBelow_ok 10 _ hr i6 hi6; simp only [hb1, ↓reduceIte] at h; have h' := allBelow_ok 10 _ h i7 hi7; simpa [hb2] using h'
  | 2, 9 => have hr := allBelow_ok 5 _ d4k3_ok_2_hi 4 (by decide); have h := allBelow_ok 10 _ hr i6 hi6; simp only [hb1, ↓reduceIte] at h; have h' := allBelow_ok 10 _ h i7 hi7; simpa [hb2] using h'
  | 3, 0 => have h := allBelow_ok 10 _ d4k3_ok_3_0 i6 hi6; simp only [hb1, ↓reduceIte] at h; have h' := allBelow_ok 10 _ h i7 hi7; simpa [hb2] using h'
  | 3, 1 => have h := allBelow_ok 10 _ d4k3_ok_3_1 i6 hi6; simp only [hb1, ↓reduceIte] at h; have h' := allBelow_ok 10 _ h i7 hi7; simpa [hb2] using h'
  | 3, 2 => have h := allBelow_ok 10 _ d4k3_ok_3_2 i6 hi6; simp only [hb1, ↓reduceIte] at h; have h' := allBelow_ok 10 _ h i7 hi7; simpa [hb2] using h'
  | 3, 3 => have h := allBelow_ok 10 _ d4k3_ok_3_3 i6 hi6; simp only [hb1, ↓reduceIte] at h; have h' := allBelow_ok 10 _ h i7 hi7; simpa [hb2] using h'
  | 3, 4 => have h := allBelow_ok 10 _ d4k3_ok_3_4 i6 hi6; simp only [hb1, ↓reduceIte] at h; have h' := allBelow_ok 10 _ h i7 hi7; simpa [hb2] using h'
  | 3, 5 => have hr := allBelow_ok 5 _ d4k3_ok_3_hi 0 (by decide); have h := allBelow_ok 10 _ hr i6 hi6; simp only [hb1, ↓reduceIte] at h; have h' := allBelow_ok 10 _ h i7 hi7; simpa [hb2] using h'
  | 3, 6 => have hr := allBelow_ok 5 _ d4k3_ok_3_hi 1 (by decide); have h := allBelow_ok 10 _ hr i6 hi6; simp only [hb1, ↓reduceIte] at h; have h' := allBelow_ok 10 _ h i7 hi7; simpa [hb2] using h'
  | 3, 7 => have hr := allBelow_ok 5 _ d4k3_ok_3_hi 2 (by decide); have h := allBelow_ok 10 _ hr i6 hi6; simp only [hb1, ↓reduceIte] at h; have h' := allBelow_ok 10 _ h i7 hi7; simpa [hb2] using h'
  | 3, 8 => have hr := allBelow_ok 5 _ d4k3_ok_3_hi 3 (by decide); have h := allBelow_ok 10 _ hr i6 hi6; simp only [hb1, ↓reduceIte] at h; have h' := allBelow_ok 10 _ h i7 hi7; simpa [hb2] using h'
  | 3, 9 => have hr := allBelow_ok 5 _ d4k3_ok_3_hi 4 (by decide); have h := allBelow_ok 10 _ hr i6 hi6; simp only [hb1, ↓reduceIte] at h; have h' := allBelow_ok 10 _ h i7 hi7; simpa [hb2] using h'
  | 4, 0 => have h := allBelow_ok 10 _ d4k3_ok_4_0 i6 hi6; simp only [hb1, ↓reduceIte] at h; have h' := allBelow_ok 10 _ h i7 hi7; simpa [hb2] using h'
  | 4, 1 => have h := allBelow_ok 10 _ d4k3_ok_4_1 i6 hi6; simp only [hb1, ↓reduceIte] at h; have h' := allBelow_ok 10 _ h i7 hi7; simpa [hb2] using h'
  | 4, 2 => have h := allBelow_ok 10 _ d4k3_ok_4_2 i6 hi6; simp only [hb1, ↓reduceIte] at h; have h' := allBelow_ok 10 _ h i7 hi7; simpa [hb2] using h'
  | 4, 3 => have h := allBelow_ok 10 _ d4k3_ok_4_3 i6 hi6; simp only [hb1, ↓reduceIte] at h; have h' := allBelow_ok 10 _ h i7 hi7; simpa [hb2] using h'
  | 4, 4 => have h := allBelow_ok 10 _ d4k3_ok_4_4 i6 hi6; simp only [hb1, ↓reduceIte] at h; have h' := allBelow_ok 10 _ h i7 hi7; simpa [hb2] using h'
  | 4, 5 => have hr := allBelow_ok 5 _ d4k3_ok_4_hi 0 (by decide); have h := allBelow_ok 10 _ hr i6 hi6; simp only [hb1, ↓reduceIte] at h; have h' := allBelow_ok 10 _ h i7 hi7; simpa [hb2] using h'
  | 4, 6 => have hr := allBelow_ok 5 _ d4k3_ok_4_hi 1 (by decide); have h := allBelow_ok 10 _ hr i6 hi6; simp only [hb1, ↓reduceIte] at h; have h' := allBelow_ok 10 _ h i7 hi7; simpa [hb2] using h'
  | 4, 7 => have hr := allBelow_ok 5 _ d4k3_ok_4_hi 2 (by decide); have h := allBelow_ok 10 _ hr i6 hi6; simp only [hb1, ↓reduceIte] at h; have h' := allBelow_ok 10 _ h i7 hi7; simpa [hb2] using h'
  | 4, 8 => have hr := allBelow_ok 5 _ d4k3_ok_4_hi 3 (by decide); have h := allBelow_ok 10 _ hr i6 hi6; simp only [hb1, ↓reduceIte] at h; have h' := allBelow_ok 10 _ h i7 hi7; simpa [hb2] using h'
  | 4, 9 => have hr := allBelow_ok 5 _ d4k3_ok_4_hi 4 (by decide); have h := allBelow_ok 10 _ hr i6 hi6; simp only [hb1, ↓reduceIte] at h; have h' := allBelow_ok 10 _ h i7 hi7; simpa [hb2] using h'
  | 5, 0 => have h := allBelow_ok 10 _ d4k3_ok_5_0 i6 hi6; simp only [hb1, ↓reduceIte] at h; have h' := allBelow_ok 10 _ h i7 hi7; simpa [hb2] using h'
  | 5, 1 => have h := allBelow_ok 10 _ d4k3_ok_5_1 i6 hi6; simp only [hb1, ↓reduceIte] at h; have h' := allBelow_ok 10 _ h i7 hi7; simpa [hb2] using h'
  | 5, 2 => have h := allBelow_ok 10 _ d4k3_ok_5_2 i6 hi6; simp only [hb1, ↓reduceIte] at h; have h' := allBelow_ok 10 _ h i7 hi7; simpa [hb2] using h'
  | 5, 3 => have h := allBelow_ok 10 _ d4k3_ok_5_3 i6 hi6; simp only [hb1, ↓reduceIte] at h; have h' := allBelow_ok 10 _ h i7 hi7; simpa [hb2] using h'
  | 5, 4 => have h := allBelow_ok 10 _ d4k3_ok_5_4 i6 hi6; simp only [hb1, ↓reduceIte] at h; have h' := allBelow_ok 10 _ h i7 hi7; simpa [hb2] using h'
  | 5, 5 => have hr := allBelow_ok 5 _ d4k3_ok_5_hi 0 (by decide); have h := allBelow_ok 10 _ hr i6 hi6; simp only [hb1, ↓reduceIte] at h; have h' := allBelow_ok 10 _ h i7 hi7; simpa [hb2] using h'
  | 5, 6 => have hr := allBelow_ok 5 _ d4k3_ok_5_hi 1 (by decide); have h := allBelow_ok 10 _ hr i6 hi6; simp only [hb1, ↓reduceIte] at h; have h' := allBelow_ok 10 _ h i7 hi7; simpa [hb2] using h'
  | 5, 7 => have hr := allBelow_ok 5 _ d4k3_ok_5_hi 2 (by decide); have h := allBelow_ok 10 _ hr i6 hi6; simp only [hb1, ↓reduceIte] at h; have h' := allBelow_ok 10 _ h i7 hi7; simpa [hb2] using h'
  | 5, 8 => have hr := allBelow_ok 5 _ d4k3_ok_5_hi 3 (by decide); have h := allBelow_ok 10 _ hr i6 hi6; simp only [hb1, ↓reduceIte] at h; have h' := allBelow_ok 10 _ h i7 hi7; simpa [hb2] using h'
  | 5, 9 => have hr := allBelow_ok 5 _ d4k3_ok_5_hi 4 (by decide); have h := allBelow_ok 10 _ hr i6 hi6; simp only [hb1, ↓reduceIte] at h; have h' := allBelow_ok 10 _ h i7 hi7; simpa [hb2] using h'
  | _ + 6, _ => omega
  | _, _ + 10 => omega

-- =========================================================================
-- SUBSET INDEX EXTRACTION LEMMAS
-- =========================================================================

private lemma exists_pair5_idx (f : Fin 5 → Bool)
    (hcard : b2n (f 0) + b2n (f 1) + b2n (f 2) + b2n (f 3) + b2n (f 4) = 2) :
    ∃ i : Fin 10, ∀ x : Fin 5, f x = pair5Has i.1 x.1 := by
  cases h0 : f 0 <;> cases h1 : f 1 <;> cases h2 : f 2 <;> cases h3 : f 3 <;> cases h4 : f 4 <;>
    simp only [h0, h1, h2, h3, h4, b2n_false, b2n_true] at hcard
  all_goals try omega
  · exact ⟨9, fun x => by fin_cases x <;> simp [h0, h1, h2, h3, h4] <;> decide⟩
  · exact ⟨8, fun x => by fin_cases x <;> simp [h0, h1, h2, h3, h4] <;> decide⟩
  · exact ⟨7, fun x => by fin_cases x <;> simp [h0, h1, h2, h3, h4] <;> decide⟩
  · exact ⟨6, fun x => by fin_cases x <;> simp [h0, h1, h2, h3, h4] <;> decide⟩
  · exact ⟨5, fun x => by fin_cases x <;> simp [h0, h1, h2, h3, h4] <;> decide⟩
  · exact ⟨4, fun x => by fin_cases x <;> simp [h0, h1, h2, h3, h4] <;> decide⟩
  · exact ⟨3, fun x => by fin_cases x <;> simp [h0, h1, h2, h3, h4] <;> decide⟩
  · exact ⟨2, fun x => by fin_cases x <;> simp [h0, h1, h2, h3, h4] <;> decide⟩
  · exact ⟨1, fun x => by fin_cases x <;> simp [h0, h1, h2, h3, h4] <;> decide⟩
  · exact ⟨0, fun x => by fin_cases x <;> simp [h0, h1, h2, h3, h4] <;> decide⟩

private lemma exists_pair4_idx (f : Fin 4 → Bool)
    (hcard : b2n (f 0) + b2n (f 1) + b2n (f 2) + b2n (f 3) = 2) :
    ∃ i : Fin 6, ∀ x : Fin 4, f x = pair4Has i.1 x.1 := by
  cases h0 : f 0 <;> cases h1 : f 1 <;> cases h2 : f 2 <;> cases h3 : f 3 <;>
    simp only [h0, h1, h2, h3, b2n_false, b2n_true] at hcard
  all_goals try omega
  · exact ⟨5, fun x => by fin_cases x <;> simp [h0, h1, h2, h3] <;> decide⟩
  · exact ⟨4, fun x => by fin_cases x <;> simp [h0, h1, h2, h3] <;> decide⟩
  · exact ⟨3, fun x => by fin_cases x <;> simp [h0, h1, h2, h3] <;> decide⟩
  · exact ⟨2, fun x => by fin_cases x <;> simp [h0, h1, h2, h3] <;> decide⟩
  · exact ⟨1, fun x => by fin_cases x <;> simp [h0, h1, h2, h3] <;> decide⟩
  · exact ⟨0, fun x => by fin_cases x <;> simp [h0, h1, h2, h3] <;> decide⟩

private lemma exists_sub4_idx (f : Fin 4 → Bool)
    (h1 : 1 ≤ b2n (f 0) + b2n (f 1) + b2n (f 2) + b2n (f 3))
    (h2 : b2n (f 0) + b2n (f 1) + b2n (f 2) + b2n (f 3) ≤ 2) :
    ∃ i : Fin 10, ∀ x : Fin 4, f x = sub4Has i.1 x.1 := by
  cases h0 : f 0 <;> cases h1' : f 1 <;> cases h2' : f 2 <;> cases h3 : f 3 <;>
    simp only [h0, h1', h2', h3, b2n_false, b2n_true] at h1 h2
  all_goals try omega
  · exact ⟨3, fun x => by fin_cases x <;> simp [h0, h1', h2', h3] <;> decide⟩
  · exact ⟨2, fun x => by fin_cases x <;> simp [h0, h1', h2', h3] <;> decide⟩
  · exact ⟨9, fun x => by fin_cases x <;> simp [h0, h1', h2', h3] <;> decide⟩
  · exact ⟨1, fun x => by fin_cases x <;> simp [h0, h1', h2', h3] <;> decide⟩
  · exact ⟨8, fun x => by fin_cases x <;> simp [h0, h1', h2', h3] <;> decide⟩
  · exact ⟨7, fun x => by fin_cases x <;> simp [h0, h1', h2', h3] <;> decide⟩
  · exact ⟨0, fun x => by fin_cases x <;> simp [h0, h1', h2', h3] <;> decide⟩
  · exact ⟨6, fun x => by fin_cases x <;> simp [h0, h1', h2', h3] <;> decide⟩
  · exact ⟨5, fun x => by fin_cases x <;> simp [h0, h1', h2', h3] <;> decide⟩
  · exact ⟨4, fun x => by fin_cases x <;> simp [h0, h1', h2', h3] <;> decide⟩

-- =========================================================================
-- STAR-NORMALIZATION EQUIVALENCE AND PERMUTATION LIFTS
-- =========================================================================

private lemma exists_star_equiv {d : Nat} (hd : d ≤ 7)
    (g : Fin 8 → Fin 8 → Bool) (hirr : ∀ i, g i i = false)
    (v0 : Fin 8) (hdeg : deg8 g v0 = d) :
    ∃ π : Fin 8 ≃ Fin 8,
      π 0 = v0 ∧ ∀ j : Fin 8, g (π 0) (π j) = decide (1 ≤ j.1 ∧ j.1 ≤ d) := by
  let N : Finset (Fin 8) := Finset.univ.filter (fun j => g v0 j = true)
  let M : Finset (Fin 8) := (Finset.univ.erase v0) \ N
  have hN_card : N.card = d := by rw [← deg8_eq_card]; exact hdeg
  have hN_sub : N ⊆ Finset.univ.erase v0 := by
    intro j hj
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ j⟩
    intro heq; subst heq
    have := (Finset.mem_filter.mp hj).2
    rw [hirr] at this; cases this
  have hM_card : M.card = 7 - d := by
    have h1 := Finset.card_sdiff_add_card_eq_card hN_sub
    have h2 : (Finset.univ.erase v0).card = 7 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v0), Finset.card_fin]
    dsimp only [M]; omega
  let eN : Fin d ≃ N := (N.equivFin.trans (finCongr hN_card)).symm
  let eM : Fin (7 - d) ≃ M := (M.equivFin.trans (finCongr hM_card)).symm
  let f : Fin 8 → Fin 8 := fun i =>
    if h0 : i.1 = 0 then v0
    else if h1 : i.1 ≤ d then (eN ⟨i.1 - 1, by omega⟩).1
    else (eM ⟨i.1 - d - 1, by omega⟩).1
  have hf_inj : Function.Injective f := by
    intro a b hab
    by_cases ha0 : a.1 = 0 <;> by_cases hb0 : b.1 = 0
    · exact Fin.ext (by omega)
    · simp only [f, dif_pos ha0, dif_neg hb0] at hab
      exfalso
      split_ifs at hab with hb1
      · have hmem := hN_sub (eN ⟨b.1 - 1, by omega⟩).2
        exact (Finset.mem_erase.mp hmem).1 hab.symm
      · have hmem := (Finset.mem_sdiff.mp (eM ⟨b.1 - d - 1, by omega⟩).2).1
        exact (Finset.mem_erase.mp hmem).1 hab.symm
    · simp only [f, dif_neg ha0, dif_pos hb0] at hab
      exfalso
      split_ifs at hab with ha1
      · have hmem := hN_sub (eN ⟨a.1 - 1, by omega⟩).2
        exact (Finset.mem_erase.mp hmem).1 hab
      · have hmem := (Finset.mem_sdiff.mp (eM ⟨a.1 - d - 1, by omega⟩).2).1
        exact (Finset.mem_erase.mp hmem).1 hab
    · simp only [f, dif_neg ha0, dif_neg hb0] at hab
      by_cases ha1 : a.1 ≤ d <;> by_cases hb1 : b.1 ≤ d
      · simp only [dif_pos ha1, dif_pos hb1] at hab
        have hsub : eN ⟨a.1 - 1, by omega⟩ = eN ⟨b.1 - 1, by omega⟩ := Subtype.ext hab
        have hfin := congrArg Fin.val (eN.injective hsub)
        exact Fin.ext (by dsimp only at hfin; omega)
      · simp only [dif_pos ha1, dif_neg hb1] at hab
        exfalso
        have h1 := (eN ⟨a.1 - 1, by omega⟩).2
        have h2 := (Finset.mem_sdiff.mp (eM ⟨b.1 - d - 1, by omega⟩).2).2
        rw [← hab] at h2; exact h2 h1
      · simp only [dif_neg ha1, dif_pos hb1] at hab
        exfalso
        have h1 := (eN ⟨b.1 - 1, by omega⟩).2
        have h2 := (Finset.mem_sdiff.mp (eM ⟨a.1 - d - 1, by omega⟩).2).2
        rw [hab] at h2; exact h2 h1
      · simp only [dif_neg ha1, dif_neg hb1] at hab
        have hsub : eM ⟨a.1 - d - 1, by omega⟩ = eM ⟨b.1 - d - 1, by omega⟩ := Subtype.ext hab
        have hfin := congrArg Fin.val (eM.injective hsub)
        exact Fin.ext (by dsimp only at hfin; omega)
  let π : Fin 8 ≃ Fin 8 := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨π, by simp [π, f], fun j => ?_⟩
  have hπ0 : π 0 = v0 := by simp [π, f]
  rw [hπ0]
  by_cases hj0 : j.1 = 0
  · have hj_eq : j = 0 := Fin.ext hj0
    subst hj_eq; simp [hπ0, hirr]
  · by_cases hj1 : j.1 ≤ d
    · have hmem : π j ∈ N := by
        change f j ∈ N
        simp only [f, dif_neg hj0, dif_pos hj1]
        exact (eN ⟨j.1 - 1, by omega⟩).2
      have htrue := (Finset.mem_filter.mp hmem).2
      have hdec : decide (1 ≤ j.1 ∧ j.1 ≤ d) = true := decide_eq_true ⟨by omega, hj1⟩
      rw [htrue, hdec]
    · have hnot : π j ∉ N := by
        change f j ∉ N
        simp only [f, dif_neg hj0, dif_neg hj1]
        exact (Finset.mem_sdiff.mp (eM ⟨j.1 - d - 1, by omega⟩).2).2
      have hfalse : g v0 (π j) = false := by
        cases hval : g v0 (π j)
        · rfl
        · exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval⟩))
      have hdec : decide (1 ≤ j.1 ∧ j.1 ≤ d) = false := decide_eq_false (by omega)
      rw [hfalse, hdec]

private noncomputable def liftPerm5 (σ : Fin 5 ≃ Fin 5) : Fin 8 ≃ Fin 8 :=
  Equiv.ofBijective
    (fun i => if h : 1 ≤ i.1 ∧ i.1 ≤ 5 then ⟨(σ ⟨i.1 - 1, by omega⟩).1 + 1, by omega⟩ else i)
    (Finite.injective_iff_bijective.mp (by
      intro a b hab
      by_cases ha : 1 ≤ a.1 ∧ a.1 ≤ 5 <;> by_cases hb : 1 ≤ b.1 ∧ b.1 ≤ 5
      · simp only [dif_pos ha, dif_pos hb, Fin.mk.injEq] at hab
        have h1 : σ ⟨a.1 - 1, by omega⟩ = σ ⟨b.1 - 1, by omega⟩ := Fin.ext (by omega)
        have h2 := congrArg Fin.val (σ.injective h1)
        exact Fin.ext (by dsimp only at h2; omega)
      · simp only [dif_pos ha, dif_neg hb] at hab
        have hval := congrArg Fin.val hab; dsimp only at hval; omega
      · simp only [dif_neg ha, dif_pos hb] at hab
        have hval := congrArg Fin.val hab; dsimp only at hval; omega
      · simp only [dif_neg ha, dif_neg hb] at hab; exact hab))

private noncomputable def liftPerm4 (σ : Fin 4 ≃ Fin 4) : Fin 8 ≃ Fin 8 :=
  Equiv.ofBijective
    (fun i => if h : 1 ≤ i.1 ∧ i.1 ≤ 4 then ⟨(σ ⟨i.1 - 1, by omega⟩).1 + 1, by omega⟩ else i)
    (Finite.injective_iff_bijective.mp (by
      intro a b hab
      by_cases ha : 1 ≤ a.1 ∧ a.1 ≤ 4 <;> by_cases hb : 1 ≤ b.1 ∧ b.1 ≤ 4
      · simp only [dif_pos ha, dif_pos hb, Fin.mk.injEq] at hab
        have h1 : σ ⟨a.1 - 1, by omega⟩ = σ ⟨b.1 - 1, by omega⟩ := Fin.ext (by omega)
        have h2 := congrArg Fin.val (σ.injective h1)
        exact Fin.ext (by dsimp only at h2; omega)
      · simp only [dif_pos ha, dif_neg hb] at hab
        have hval := congrArg Fin.val hab; dsimp only at hval; omega
      · simp only [dif_neg ha, dif_pos hb] at hab
        have hval := congrArg Fin.val hab; dsimp only at hval; omega
      · simp only [dif_neg ha, dif_neg hb] at hab; exact hab))

-- =========================================================================
-- SYMMETRY HELPERS FOR edgeD5 / edgeD4P3 / edgeD4K3
-- =========================================================================

private lemma pair_order_sym (u v : Nat) :
    (if Nat.ble u v = true then (u, v) else (v, u)) =
    (if Nat.ble v u = true then (v, u) else (u, v)) := by
  by_cases h1 : u ≤ v <;> by_cases h2 : v ≤ u
  · have : u = v := by omega
    subst this; rfl
  · rw [if_pos (nat_ble_of_le h1), if_neg (by rw [nat_ble_of_gt h2]; decide)]
  · rw [if_neg (by rw [nat_ble_of_gt h1]; decide), if_pos (nat_ble_of_le h2)]
  · omega

private lemma edgeD5_sym (ni i6 i7 u v : Nat) : edgeD5 ni i6 i7 u v = edgeD5 ni i6 i7 v u := by
  dsimp only [edgeD5]
  rw [pair_order_sym u v]

private lemma edgeD4P3_sym (ni i5 i7 i6 u v : Nat) : edgeD4P3 ni i5 i7 i6 u v = edgeD4P3 ni i5 i7 i6 v u := by
  dsimp only [edgeD4P3]
  rw [pair_order_sym u v]

private lemma edgeD4K3_sym (ni i5 i6 i7 u v : Nat) : edgeD4K3 ni i5 i6 i7 u v = edgeD4K3 ni i5 i6 i7 v u := by
  dsimp only [edgeD4K3]
  rw [pair_order_sym u v]

-- =========================================================================
-- SOLVING MAX DEGREE = 5
-- =========================================================================

private lemma solve_d5 {g : Fin 8 → Fin 8 → Bool} (hg : GoodGraph 5 g)
    (h0 : ∀ j : Fin 8, g 0 j = decide (1 ≤ j.1 ∧ j.1 ≤ 5)) : TargetGoal g := by
  let e : Fin 5 → Fin 5 → Bool := fun a b => g ⟨a.1 + 1, by omega⟩ ⟨b.1 + 1, by omega⟩
  have he_sym : ∀ a b, e a b = e b a := fun a b => hg.sym _ _
  have he_irr : ∀ a, e a a = false := fun a => hg.irr _
  have h0_vals : g 0 0 = false ∧ g 0 1 = true ∧ g 0 2 = true ∧ g 0 3 = true ∧
      g 0 4 = true ∧ g 0 5 = true ∧ g 0 6 = false ∧ g 0 7 = false := by
    refine ⟨by rw [h0]; decide, by rw [h0]; decide, by rw [h0]; decide, by rw [h0]; decide,
      by rw [h0]; decide, by rw [h0]; decide, by rw [h0]; decide, by rw [h0]; decide⟩
  have he_deg : ∀ a : Fin 5, deg5 e a ≤ 2 := by
    intro a
    have hcn := hg.noK23 0 ⟨a.1 + 1, by omega⟩ (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
    have hcn_eq : cn8 g 0 ⟨a.1 + 1, by omega⟩ = deg5 e a := by
      simp only [cn8, deg5, e, h0_vals.1, h0_vals.2.1, h0_vals.2.2.1, h0_vals.2.2.2.1,
        h0_vals.2.2.2.2.1, h0_vals.2.2.2.2.2.1, h0_vals.2.2.2.2.2.2.1, h0_vals.2.2.2.2.2.2.2,
        Bool.false_and, Bool.true_and, b2n_false]
      have s1 : g ⟨a.1 + 1, by omega⟩ 1 = g ⟨a.1 + 1, by omega⟩ ⟨(0 : Fin 5).1 + 1, by omega⟩ := rfl
      have s2 : g ⟨a.1 + 1, by omega⟩ 2 = g ⟨a.1 + 1, by omega⟩ ⟨(1 : Fin 5).1 + 1, by omega⟩ := rfl
      have s3 : g ⟨a.1 + 1, by omega⟩ 3 = g ⟨a.1 + 1, by omega⟩ ⟨(2 : Fin 5).1 + 1, by omega⟩ := rfl
      have s4 : g ⟨a.1 + 1, by omega⟩ 4 = g ⟨a.1 + 1, by omega⟩ ⟨(3 : Fin 5).1 + 1, by omega⟩ := rfl
      have s5 : g ⟨a.1 + 1, by omega⟩ 5 = g ⟨a.1 + 1, by omega⟩ ⟨(4 : Fin 5).1 + 1, by omega⟩ := rfl
      rw [s1, s2, s3, s4, s5]; omega
    omega
  have he_tf : ∀ a b c : Fin 5, e a b = true → e a c = true → e b c = true → False := by
    intro a b c hab hac hbc
    exact hg.noK4 0 ⟨a.1 + 1, by omega⟩ ⟨b.1 + 1, by omega⟩ ⟨c.1 + 1, by omega⟩
      (by rw [h0]; exact decide_eq_true ⟨by dsimp only; omega, by dsimp only; omega⟩)
      (by rw [h0]; exact decide_eq_true ⟨by dsimp only; omega, by dsimp only; omega⟩)
      (by rw [h0]; exact decide_eq_true ⟨by dsimp only; omega, by dsimp only; omega⟩) hab hac hbc
  obtain ⟨ni, σ, hσ⟩ := canonize5 e he_sym he_irr he_deg he_tf
  let π := liftPerm5 σ
  apply targetGoal_of_pullback π
  let g1 : Fin 8 → Fin 8 → Bool := fun u v => g (π u) (π v)
  have hg1 : GoodGraph 5 g1 := goodGraph_pullback hg π
  have h0_1 : ∀ j : Fin 8, g1 0 j = decide (1 ≤ j.1 ∧ j.1 ≤ 5) := by
    intro j
    have hπ0 : π 0 = 0 := by simp [π, liftPerm5]
    dsimp only [g1]; rw [hπ0, h0]
    by_cases hj : 1 ≤ j.1 ∧ j.1 ≤ 5
    · have hπj : (π j).1 = (σ ⟨j.1 - 1, by omega⟩).1 + 1 := by simp [π, liftPerm5, dif_pos hj]
      rw [hπj]; exact (decide_eq_true ⟨by omega, by omega⟩).trans (decide_eq_true hj).symm
    · have hπj : π j = j := by simp [π, liftPerm5, dif_neg hj]
      rw [hπj]
  have hN_1 : ∀ a b : Fin 5, g1 ⟨a.1 + 1, by omega⟩ ⟨b.1 + 1, by omega⟩ = n5Edge ni.1 a.1 b.1 := by
    intro a b
    have ha : π ⟨a.1 + 1, by omega⟩ = ⟨(σ a).1 + 1, by omega⟩ := by
      simp [π, liftPerm5, show 1 ≤ a.1 + 1 ∧ a.1 + 1 ≤ 5 by omega]
    have hb : π ⟨b.1 + 1, by omega⟩ = ⟨(σ b).1 + 1, by omega⟩ := by
      simp [π, liftPerm5, show 1 ≤ b.1 + 1 ∧ b.1 + 1 ≤ 5 by omega]
    dsimp only [g1]; rw [ha, hb]; exact hσ a b
  have hcn_M : ∀ w : Fin 8, w = 6 ∨ w = 7 →
      b2n (g1 w 1) + b2n (g1 w 2) + b2n (g1 w 3) + b2n (g1 w 4) + b2n (g1 w 5) ≤ 2 := by
    intro w hw
    have hw0 : (0 : Fin 8) ≠ w := by rcases hw with rfl | rfl <;> decide
    have hcn := hg1.noK23 0 w hw0
    have h0' : g1 0 0 = false ∧ g1 0 1 = true ∧ g1 0 2 = true ∧ g1 0 3 = true ∧
        g1 0 4 = true ∧ g1 0 5 = true ∧ g1 0 6 = false ∧ g1 0 7 = false := by
      refine ⟨by rw [h0_1]; decide, by rw [h0_1]; decide, by rw [h0_1]; decide, by rw [h0_1]; decide,
        by rw [h0_1]; decide, by rw [h0_1]; decide, by rw [h0_1]; decide, by rw [h0_1]; decide⟩
    simp only [cn8, h0'.1, h0'.2.1, h0'.2.2.1, h0'.2.2.2.1, h0'.2.2.2.2.1, h0'.2.2.2.2.2.1,
      h0'.2.2.2.2.2.2.1, h0'.2.2.2.2.2.2.2, Bool.false_and, Bool.true_and, b2n_false] at hcn
    omega
  have h60 : g1 6 0 = false := by rw [hg1.sym, h0_1]; decide
  have h70 : g1 7 0 = false := by rw [hg1.sym, h0_1]; decide
  have h66 : g1 6 6 = false := hg1.irr 6
  have h77 : g1 7 7 = false := hg1.irr 7
  have hd6 := hg1.deg3 6
  have hd7 := hg1.deg3 7
  have hcn6 := hcn_M 6 (Or.inl rfl)
  have hcn7 := hcn_M 7 (Or.inr rfl)
  simp only [deg8, h60, h66, b2n_false] at hd6
  simp only [deg8, h70, h77, b2n_false] at hd7
  have h67 : g1 6 7 = true := by
    cases h : g1 6 7
    · simp only [h, b2n_false] at hd6; omega
    · rfl
  have h76 : g1 7 6 = true := by rw [hg1.sym]; exact h67
  have h6_eq2 : b2n (g1 6 1) + b2n (g1 6 2) + b2n (g1 6 3) + b2n (g1 6 4) + b2n (g1 6 5) = 2 := by
    simp only [h67, b2n_true] at hd6; omega
  have h7_eq2 : b2n (g1 7 1) + b2n (g1 7 2) + b2n (g1 7 3) + b2n (g1 7 4) + b2n (g1 7 5) = 2 := by
    simp only [h76, b2n_true] at hd7; omega
  obtain ⟨i6, hi6⟩ := exists_pair5_idx (fun x : Fin 5 => g1 6 ⟨x.1 + 1, by omega⟩) h6_eq2
  obtain ⟨i7, hi7⟩ := exists_pair5_idx (fun x : Fin 5 => g1 7 ⟨x.1 + 1, by omega⟩) h7_eq2
  have hfin : ∀ (g2 : Fin 8 → Fin 8 → Bool) (j6 j7 : Fin 10),
      GoodGraph 5 g2 → j6.1 ≤ j7.1 →
      (∀ j : Fin 8, g2 0 j = decide (1 ≤ j.1 ∧ j.1 ≤ 5)) →
      (∀ a b : Fin 5, g2 ⟨a.1 + 1, by omega⟩ ⟨b.1 + 1, by omega⟩ = n5Edge ni.1 a.1 b.1) →
      g2 6 7 = true →
      (∀ x : Fin 5, g2 6 ⟨x.1 + 1, by omega⟩ = pair5Has j6.1 x.1) →
      (∀ x : Fin 5, g2 7 ⟨x.1 + 1, by omega⟩ = pair5Has j7.1 x.1) →
      TargetGoal g2 := by
    intro g2 j6 j7 hg2 hle h02 hN2 h672 hj6 hj7
    have hag : ∀ u v : Fin 8, edgeD5 ni.1 j6.1 j7.1 u.1 v.1 = g2 u v := by
      intro u v
      by_cases huv : u = v
      · subst huv; simp [edgeD5, hg2.irr]
      · wlog hlt : u.1 < v.1 generalizing u v
        · have hlt' : v.1 < u.1 := by have := Fin.val_ne_of_ne huv; omega
          rw [edgeD5_sym, hg2.sym u v]
          exact this v u (Ne.symm huv) hlt'
        · dsimp only [edgeD5]
          rw [if_pos (nat_ble_of_le (Nat.le_of_lt hlt))]
          dsimp only
          rw [if_neg (by rw [nat_beq_of_ne (Nat.ne_of_lt hlt)]; decide)]
          by_cases hu0 : u.1 = 0
          · have hu_eq : u = 0 := Fin.ext hu0; subst hu_eq
            rw [if_pos (by decide), h02]
            by_cases hv5 : v.1 ≤ 5
            · rw [nat_ble_of_le hv5, decide_eq_true ⟨by omega, hv5⟩]
            · rw [nat_ble_of_gt hv5, decide_eq_false (by omega)]
          · rw [if_neg (by rw [nat_beq_of_ne hu0]; decide)]
            by_cases hv5 : v.1 ≤ 5
            · rw [if_pos (nat_ble_of_le hv5)]
              have := hN2 ⟨u.1 - 1, by omega⟩ ⟨v.1 - 1, by omega⟩
              have hu' : (⟨u.1 - 1 + 1, by omega⟩ : Fin 8) = u := Fin.ext (by dsimp only; omega)
              have hv' : (⟨v.1 - 1 + 1, by omega⟩ : Fin 8) = v := Fin.ext (by dsimp only; omega)
              rw [hu', hv'] at this; exact this.symm
            · rw [if_neg (by rw [nat_ble_of_gt hv5]; decide)]
              by_cases hu5 : u.1 ≤ 5
              · rw [if_pos (nat_ble_of_le hu5)]
                by_cases hv6 : v.1 = 6
                · have hv_eq : v = 6 := Fin.ext hv6; subst hv_eq
                  rw [if_pos (by decide), hg2.sym]
                  have := hj6 ⟨u.1 - 1, by omega⟩
                  have hu' : (⟨u.1 - 1 + 1, by omega⟩ : Fin 8) = u := Fin.ext (by dsimp only; omega)
                  rw [hu'] at this; exact this.symm
                · have hv_eq : v = 7 := Fin.ext (by omega); subst hv_eq
                  rw [if_neg (by decide), hg2.sym]
                  have := hj7 ⟨u.1 - 1, by omega⟩
                  have hu' : (⟨u.1 - 1 + 1, by omega⟩ : Fin 8) = u := Fin.ext (by dsimp only; omega)
                  rw [hu'] at this; exact this.symm
              · rw [if_neg (by rw [nat_ble_of_gt hu5]; decide)]
                have hu_eq : u = 6 := Fin.ext (by omega)
                have hv_eq : v = 7 := Fin.ext (by omega)
                subst hu_eq; subst hv_eq; exact h672.symm
    exact sound_checkCase hg2 hag (d5_ok_all ni.1 j6.1 j7.1 ni.2 j6.2 j7.2 hle)
  by_cases hle : i6.1 ≤ i7.1
  · exact hfin g1 i6 i7 hg1 hle h0_1 hN_1 h67 hi6 hi7
  · let sw : Fin 8 ≃ Fin 8 := Equiv.swap 6 7
    apply targetGoal_of_pullback sw
    have hsw_fix : ∀ k : Fin 8, k.1 ≤ 5 → sw k = k := by
      intro k hk
      exact Equiv.swap_apply_of_ne_of_ne (fun h => by subst h; omega) (fun h => by subst h; omega)
    refine hfin (fun u v => g1 (sw u) (sw v)) i7 i6 (goodGraph_pullback hg1 sw) (by omega) ?_ ?_ ?_ ?_ ?_
    · intro j
      rw [hsw_fix 0 (by decide), h0_1]
      by_cases hj : j.1 ≤ 5
      · rw [hsw_fix j hj]
      · have : j = 6 ∨ j = 7 := by omega
        rcases this with rfl | rfl <;> simp [sw]
    · intro a b
      rw [hsw_fix ⟨a.1 + 1, by omega⟩ (by dsimp only; omega),
          hsw_fix ⟨b.1 + 1, by omega⟩ (by dsimp only; omega)]
      exact hN_1 a b
    · simp only [sw, Equiv.swap_apply_left, Equiv.swap_apply_right]; exact h76
    · intro x
      rw [show sw 6 = 7 from Equiv.swap_apply_left 6 7,
          hsw_fix ⟨x.1 + 1, by omega⟩ (by dsimp only; omega)]
      exact hi7 x
    · intro x
      rw [show sw 7 = 6 from Equiv.swap_apply_right 6 7,
          hsw_fix ⟨x.1 + 1, by omega⟩ (by dsimp only; omega)]
      exact hi6 x

-- =========================================================================
-- SOLVING MAX DEGREE = 4
-- =========================================================================

private lemma solve_d4_p3 {ni : Fin 6} {g : Fin 8 → Fin 8 → Bool} (hg : GoodGraph 4 g)
    (h0 : ∀ j : Fin 8, g 0 j = decide (1 ≤ j.1 ∧ j.1 ≤ 4))
    (hN : ∀ a b : Fin 4, g ⟨a.1 + 1, by omega⟩ ⟨b.1 + 1, by omega⟩ = n4Edge ni.1 a.1 b.1)
    (h56 : g 5 6 = true) (h67 : g 6 7 = true) (h57 : g 5 7 = false) : TargetGoal g := by
  have hcn_M : ∀ w : Fin 8, w = 5 ∨ w = 6 ∨ w = 7 →
      b2n (g w 1) + b2n (g w 2) + b2n (g w 3) + b2n (g w 4) ≤ 2 := by
    intro w hw
    have hw0 : (0 : Fin 8) ≠ w := by rcases hw with rfl | rfl | rfl <;> decide
    have hcn := hg.noK23 0 w hw0
    have h0' : g 0 0 = false ∧ g 0 1 = true ∧ g 0 2 = true ∧ g 0 3 = true ∧
        g 0 4 = true ∧ g 0 5 = false ∧ g 0 6 = false ∧ g 0 7 = false := by
      refine ⟨by rw [h0]; decide, by rw [h0]; decide, by rw [h0]; decide, by rw [h0]; decide,
        by rw [h0]; decide, by rw [h0]; decide, by rw [h0]; decide, by rw [h0]; decide⟩
    simp only [cn8, h0'.1, h0'.2.1, h0'.2.2.1, h0'.2.2.2.1, h0'.2.2.2.2.1, h0'.2.2.2.2.2.1,
      h0'.2.2.2.2.2.2.1, h0'.2.2.2.2.2.2.2, Bool.false_and, Bool.true_and, b2n_false] at hcn
    omega
  have h50 : g 5 0 = false := by rw [hg.sym, h0]; decide
  have h60 : g 6 0 = false := by rw [hg.sym, h0]; decide
  have h70 : g 7 0 = false := by rw [hg.sym, h0]; decide
  have h65 : g 6 5 = true := by rw [hg.sym]; exact h56
  have h76 : g 7 6 = true := by rw [hg.sym]; exact h67
  have h75 : g 7 5 = false := by rw [hg.sym]; exact h57
  have hd5 := hg.deg3 5; have hd6 := hg.deg3 6; have hd7 := hg.deg3 7
  have hcn5 := hcn_M 5 (Or.inl rfl)
  have hcn6 := hcn_M 6 (Or.inr (Or.inl rfl))
  have hcn7 := hcn_M 7 (Or.inr (Or.inr rfl))
  simp only [deg8, h50, hg.irr 5, h56, h57, b2n_false, b2n_true] at hd5
  simp only [deg8, h60, hg.irr 6, h65, h67, b2n_false, b2n_true] at hd6
  simp only [deg8, h70, hg.irr 7, h75, h76, b2n_false, b2n_true] at hd7
  have h5_eq2 : b2n (g 5 1) + b2n (g 5 2) + b2n (g 5 3) + b2n (g 5 4) = 2 := by omega
  have h7_eq2 : b2n (g 7 1) + b2n (g 7 2) + b2n (g 7 3) + b2n (g 7 4) = 2 := by omega
  have h6_ge1 : 1 ≤ b2n (g 6 1) + b2n (g 6 2) + b2n (g 6 3) + b2n (g 6 4) := by omega
  obtain ⟨i5, hi5⟩ := exists_pair4_idx (fun x : Fin 4 => g 5 ⟨x.1 + 1, by omega⟩) h5_eq2
  obtain ⟨i7, hi7⟩ := exists_pair4_idx (fun x : Fin 4 => g 7 ⟨x.1 + 1, by omega⟩) h7_eq2
  obtain ⟨i6, hi6⟩ := exists_sub4_idx (fun x : Fin 4 => g 6 ⟨x.1 + 1, by omega⟩) h6_ge1 hcn6
  have hfin : ∀ (g2 : Fin 8 → Fin 8 → Bool) (j5 j7 : Fin 6) (j6 : Fin 10),
      GoodGraph 4 g2 → j5.1 ≤ j7.1 →
      (∀ j : Fin 8, g2 0 j = decide (1 ≤ j.1 ∧ j.1 ≤ 4)) →
      (∀ a b : Fin 4, g2 ⟨a.1 + 1, by omega⟩ ⟨b.1 + 1, by omega⟩ = n4Edge ni.1 a.1 b.1) →
      g2 5 6 = true → g2 6 7 = true → g2 5 7 = false →
      (∀ x : Fin 4, g2 5 ⟨x.1 + 1, by omega⟩ = pair4Has j5.1 x.1) →
      (∀ x : Fin 4, g2 6 ⟨x.1 + 1, by omega⟩ = sub4Has j6.1 x.1) →
      (∀ x : Fin 4, g2 7 ⟨x.1 + 1, by omega⟩ = pair4Has j7.1 x.1) →
      TargetGoal g2 := by
    intro g2 j5 j7 j6 hg2 hle h02 hN2 e56 e67 e57 hj5 hj6 hj7
    have hag : ∀ u v : Fin 8, edgeD4P3 ni.1 j5.1 j7.1 j6.1 u.1 v.1 = g2 u v := by
      intro u v
      by_cases huv : u = v
      · subst huv; simp [edgeD4P3, hg2.irr]
      · wlog hlt : u.1 < v.1 generalizing u v
        · have hlt' : v.1 < u.1 := by have := Fin.val_ne_of_ne huv; omega
          rw [edgeD4P3_sym, hg2.sym u v]
          exact this v u (Ne.symm huv) hlt'
        · dsimp only [edgeD4P3]
          rw [if_pos (nat_ble_of_le (Nat.le_of_lt hlt))]
          dsimp only
          rw [if_neg (by rw [nat_beq_of_ne (Nat.ne_of_lt hlt)]; decide)]
          by_cases hu0 : u.1 = 0
          · have hu_eq : u = 0 := Fin.ext hu0; subst hu_eq
            rw [if_pos (by decide), h02]
            by_cases hv4 : v.1 ≤ 4
            · rw [nat_ble_of_le hv4, decide_eq_true ⟨by omega, hv4⟩]
            · rw [nat_ble_of_gt hv4, decide_eq_false (by omega)]
          · rw [if_neg (by rw [nat_beq_of_ne hu0]; decide)]
            by_cases hv4 : v.1 ≤ 4
            · rw [if_pos (nat_ble_of_le hv4)]
              have := hN2 ⟨u.1 - 1, by omega⟩ ⟨v.1 - 1, by omega⟩
              have hu' : (⟨u.1 - 1 + 1, by omega⟩ : Fin 8) = u := Fin.ext (by dsimp only; omega)
              have hv' : (⟨v.1 - 1 + 1, by omega⟩ : Fin 8) = v := Fin.ext (by dsimp only; omega)
              rw [hu', hv'] at this; exact this.symm
            · rw [if_neg (by rw [nat_ble_of_gt hv4]; decide)]
              by_cases hu4 : u.1 ≤ 4
              · rw [if_pos (nat_ble_of_le hu4)]
                by_cases hv5 : v.1 = 5
                · have hv_eq : v = 5 := Fin.ext hv5; subst hv_eq
                  rw [if_pos (by decide), hg2.sym]
                  have := hj5 ⟨u.1 - 1, by omega⟩
                  have hu' : (⟨u.1 - 1 + 1, by omega⟩ : Fin 8) = u := Fin.ext (by dsimp only; omega)
                  rw [hu'] at this; exact this.symm
                · rw [if_neg (by rw [nat_beq_of_ne hv5]; decide)]
                  by_cases hv6 : v.1 = 6
                  · have hv_eq : v = 6 := Fin.ext hv6; subst hv_eq
                    rw [if_pos (by decide), hg2.sym]
                    have := hj6 ⟨u.1 - 1, by omega⟩
                    have hu' : (⟨u.1 - 1 + 1, by omega⟩ : Fin 8) = u := Fin.ext (by dsimp only; omega)
                    rw [hu'] at this; exact this.symm
                  · have hv_eq : v = 7 := Fin.ext (by omega); subst hv_eq
                    rw [if_neg (by decide), hg2.sym]
                    have := hj7 ⟨u.1 - 1, by omega⟩
                    have hu' : (⟨u.1 - 1 + 1, by omega⟩ : Fin 8) = u := Fin.ext (by dsimp only; omega)
                    rw [hu'] at this; exact this.symm
              · rw [if_neg (by rw [nat_ble_of_gt hu4]; decide)]
                have : (u = 5 ∧ v = 6) ∨ (u = 5 ∧ v = 7) ∨ (u = 6 ∧ v = 7) := by
                  have h1 : u.1 = 5 ∨ u.1 = 6 := by omega
                  rcases h1 with h5 | h6
                  · have h2 : v.1 = 6 ∨ v.1 = 7 := by omega
                    rcases h2 with h6' | h7'
                    · exact Or.inl ⟨Fin.ext h5, Fin.ext h6'⟩
                    · exact Or.inr (Or.inl ⟨Fin.ext h5, Fin.ext h7'⟩)
                  · exact Or.inr (Or.inr ⟨Fin.ext h6, Fin.ext (by omega)⟩)
                rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · rw [e56]; decide
                · rw [e57]; decide
                · rw [e67]; decide
    exact sound_checkCase hg2 hag (d4p3_ok_all ni.1 j5.1 j7.1 j6.1 ni.2 j5.2 j7.2 j6.2 hle)
  by_cases hle : i5.1 ≤ i7.1
  · exact hfin g i5 i7 i6 hg hle h0 hN h56 h67 h57 hi5 hi6 hi7
  · let sw : Fin 8 ≃ Fin 8 := Equiv.swap 5 7
    apply targetGoal_of_pullback sw
    have hsw_fix : ∀ k : Fin 8, k.1 ≤ 4 → sw k = k := by
      intro k hk
      exact Equiv.swap_apply_of_ne_of_ne (fun h => by subst h; omega) (fun h => by subst h; omega)
    have hsw6 : sw 6 = 6 := by decide
    refine hfin (fun u v => g (sw u) (sw v)) i7 i5 i6 (goodGraph_pullback hg sw) (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro j
      rw [hsw_fix 0 (by decide), h0]
      by_cases hj : j.1 ≤ 4
      · rw [hsw_fix j hj]
      · have : j = 5 ∨ j = 6 ∨ j = 7 := by omega
        rcases this with rfl | rfl | rfl <;> decide
    · intro a b
      rw [hsw_fix ⟨a.1 + 1, by omega⟩ (by dsimp only; omega),
          hsw_fix ⟨b.1 + 1, by omega⟩ (by dsimp only; omega)]
      exact hN a b
    · rw [show sw 5 = 7 from Equiv.swap_apply_left 5 7, hsw6]; exact h76
    · rw [hsw6, show sw 7 = 5 from Equiv.swap_apply_right 5 7]; exact h65
    · rw [show sw 5 = 7 from Equiv.swap_apply_left 5 7, show sw 7 = 5 from Equiv.swap_apply_right 5 7]; exact h75
    · intro x; rw [show sw 5 = 7 from Equiv.swap_apply_left 5 7, hsw_fix ⟨x.1 + 1, by omega⟩ (by dsimp only; omega)]; exact hi7 x
    · intro x; rw [hsw6, hsw_fix ⟨x.1 + 1, by omega⟩ (by dsimp only; omega)]; exact hi6 x
    · intro x; rw [show sw 7 = 5 from Equiv.swap_apply_right 5 7, hsw_fix ⟨x.1 + 1, by omega⟩ (by dsimp only; omega)]; exact hi5 x

private lemma solve_d4_k3_sorted {ni : Fin 6} {g : Fin 8 → Fin 8 → Bool} (hg : GoodGraph 4 g)
    (h0 : ∀ j : Fin 8, g 0 j = decide (1 ≤ j.1 ∧ j.1 ≤ 4))
    (hN : ∀ a b : Fin 4, g ⟨a.1 + 1, by omega⟩ ⟨b.1 + 1, by omega⟩ = n4Edge ni.1 a.1 b.1)
    (h56 : g 5 6 = true) (h67 : g 6 7 = true) (h57 : g 5 7 = true)
    (j5 j6 j7 : Fin 10) (h1 : j5.1 ≤ j6.1) (h2 : j6.1 ≤ j7.1)
    (hj5 : ∀ x : Fin 4, g 5 ⟨x.1 + 1, by omega⟩ = sub4Has j5.1 x.1)
    (hj6 : ∀ x : Fin 4, g 6 ⟨x.1 + 1, by omega⟩ = sub4Has j6.1 x.1)
    (hj7 : ∀ x : Fin 4, g 7 ⟨x.1 + 1, by omega⟩ = sub4Has j7.1 x.1) : TargetGoal g := by
  have hag : ∀ u v : Fin 8, edgeD4K3 ni.1 j5.1 j6.1 j7.1 u.1 v.1 = g u v := by
    intro u v
    by_cases huv : u = v
    · subst huv; simp [edgeD4K3, hg.irr]
    · wlog hlt : u.1 < v.1 generalizing u v
      · have hlt' : v.1 < u.1 := by have := Fin.val_ne_of_ne huv; omega
        rw [edgeD4K3_sym, hg.sym u v]
        exact this v u (Ne.symm huv) hlt'
      · dsimp only [edgeD4K3]
        rw [if_pos (nat_ble_of_le (Nat.le_of_lt hlt))]
        dsimp only
        rw [if_neg (by rw [nat_beq_of_ne (Nat.ne_of_lt hlt)]; decide)]
        by_cases hu0 : u.1 = 0
        · have hu_eq : u = 0 := Fin.ext hu0; subst hu_eq
          rw [if_pos (by decide), h0]
          by_cases hv4 : v.1 ≤ 4
          · rw [nat_ble_of_le hv4, decide_eq_true ⟨by omega, hv4⟩]
          · rw [nat_ble_of_gt hv4, decide_eq_false (by omega)]
        · rw [if_neg (by rw [nat_beq_of_ne hu0]; decide)]
          by_cases hv4 : v.1 ≤ 4
          · rw [if_pos (nat_ble_of_le hv4)]
            have := hN ⟨u.1 - 1, by omega⟩ ⟨v.1 - 1, by omega⟩
            have hu' : (⟨u.1 - 1 + 1, by omega⟩ : Fin 8) = u := Fin.ext (by dsimp only; omega)
            have hv' : (⟨v.1 - 1 + 1, by omega⟩ : Fin 8) = v := Fin.ext (by dsimp only; omega)
            rw [hu', hv'] at this; exact this.symm
          · rw [if_neg (by rw [nat_ble_of_gt hv4]; decide)]
            by_cases hu4 : u.1 ≤ 4
            · rw [if_pos (nat_ble_of_le hu4)]
              by_cases hv5 : v.1 = 5
              · have hv_eq : v = 5 := Fin.ext hv5; subst hv_eq
                rw [if_pos (by decide), hg.sym]
                have := hj5 ⟨u.1 - 1, by omega⟩
                have hu' : (⟨u.1 - 1 + 1, by omega⟩ : Fin 8) = u := Fin.ext (by dsimp only; omega)
                rw [hu'] at this; exact this.symm
              · rw [if_neg (by rw [nat_beq_of_ne hv5]; decide)]
                by_cases hv6 : v.1 = 6
                · have hv_eq : v = 6 := Fin.ext hv6; subst hv_eq
                  rw [if_pos (by decide), hg.sym]
                  have := hj6 ⟨u.1 - 1, by omega⟩
                  have hu' : (⟨u.1 - 1 + 1, by omega⟩ : Fin 8) = u := Fin.ext (by dsimp only; omega)
                  rw [hu'] at this; exact this.symm
                · have hv_eq : v = 7 := Fin.ext (by omega); subst hv_eq
                  rw [if_neg (by decide), hg.sym]
                  have := hj7 ⟨u.1 - 1, by omega⟩
                  have hu' : (⟨u.1 - 1 + 1, by omega⟩ : Fin 8) = u := Fin.ext (by dsimp only; omega)
                  rw [hu'] at this; exact this.symm
            · rw [if_neg (by rw [nat_ble_of_gt hu4]; decide)]
              have : (u = 5 ∧ v = 6) ∨ (u = 5 ∧ v = 7) ∨ (u = 6 ∧ v = 7) := by
                have h1' : u.1 = 5 ∨ u.1 = 6 := by omega
                rcases h1' with h5 | h6
                · have h2' : v.1 = 6 ∨ v.1 = 7 := by omega
                  rcases h2' with h6' | h7'
                  · exact Or.inl ⟨Fin.ext h5, Fin.ext h6'⟩
                  · exact Or.inr (Or.inl ⟨Fin.ext h5, Fin.ext h7'⟩)
                · exact Or.inr (Or.inr ⟨Fin.ext h6, Fin.ext (by omega)⟩)
              rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact h56.symm
              · exact h57.symm
              · exact h67.symm
  exact sound_checkCase hg hag (d4k3_ok_all ni.1 j5.1 j6.1 j7.1 ni.2 j5.2 j6.2 j7.2 h1 h2)

private lemma solve_d4_k3 {ni : Fin 6} {g : Fin 8 → Fin 8 → Bool} (hg : GoodGraph 4 g)
    (h0 : ∀ j : Fin 8, g 0 j = decide (1 ≤ j.1 ∧ j.1 ≤ 4))
    (hN : ∀ a b : Fin 4, g ⟨a.1 + 1, by omega⟩ ⟨b.1 + 1, by omega⟩ = n4Edge ni.1 a.1 b.1)
    (h56 : g 5 6 = true) (h67 : g 6 7 = true) (h57 : g 5 7 = true) : TargetGoal g := by
  have hcn_M : ∀ w : Fin 8, w = 5 ∨ w = 6 ∨ w = 7 →
      b2n (g w 1) + b2n (g w 2) + b2n (g w 3) + b2n (g w 4) ≤ 2 := by
    intro w hw
    have hw0 : (0 : Fin 8) ≠ w := by rcases hw with rfl | rfl | rfl <;> decide
    have hcn := hg.noK23 0 w hw0
    have h0' : g 0 0 = false ∧ g 0 1 = true ∧ g 0 2 = true ∧ g 0 3 = true ∧
        g 0 4 = true ∧ g 0 5 = false ∧ g 0 6 = false ∧ g 0 7 = false := by
      refine ⟨by rw [h0]; decide, by rw [h0]; decide, by rw [h0]; decide, by rw [h0]; decide,
        by rw [h0]; decide, by rw [h0]; decide, by rw [h0]; decide, by rw [h0]; decide⟩
    simp only [cn8, h0'.1, h0'.2.1, h0'.2.2.1, h0'.2.2.2.1, h0'.2.2.2.2.1, h0'.2.2.2.2.2.1,
      h0'.2.2.2.2.2.2.1, h0'.2.2.2.2.2.2.2, Bool.false_and, Bool.true_and, b2n_false] at hcn
    omega
  have h50 : g 5 0 = false := by rw [hg.sym, h0]; decide
  have h60 : g 6 0 = false := by rw [hg.sym, h0]; decide
  have h70 : g 7 0 = false := by rw [hg.sym, h0]; decide
  have h65 : g 6 5 = true := by rw [hg.sym]; exact h56
  have h76 : g 7 6 = true := by rw [hg.sym]; exact h67
  have h75 : g 7 5 = true := by rw [hg.sym]; exact h57
  have hd5 := hg.deg3 5; have hd6 := hg.deg3 6; have hd7 := hg.deg3 7
  have hcn5 := hcn_M 5 (Or.inl rfl)
  have hcn6 := hcn_M 6 (Or.inr (Or.inl rfl))
  have hcn7 := hcn_M 7 (Or.inr (Or.inr rfl))
  simp only [deg8, h50, hg.irr 5, h56, h57, b2n_false, b2n_true] at hd5
  simp only [deg8, h60, hg.irr 6, h65, h67, b2n_false, b2n_true] at hd6
  simp only [deg8, h70, hg.irr 7, h75, h76, b2n_false, b2n_true] at hd7
  have h5_ge1 : 1 ≤ b2n (g 5 1) + b2n (g 5 2) + b2n (g 5 3) + b2n (g 5 4) := by omega
  have h6_ge1 : 1 ≤ b2n (g 6 1) + b2n (g 6 2) + b2n (g 6 3) + b2n (g 6 4) := by omega
  have h7_ge1 : 1 ≤ b2n (g 7 1) + b2n (g 7 2) + b2n (g 7 3) + b2n (g 7 4) := by omega
  obtain ⟨i5, hi5⟩ := exists_sub4_idx (fun x : Fin 4 => g 5 ⟨x.1 + 1, by omega⟩) h5_ge1 hcn5
  obtain ⟨i6, hi6⟩ := exists_sub4_idx (fun x : Fin 4 => g 6 ⟨x.1 + 1, by omega⟩) h6_ge1 hcn6
  obtain ⟨i7, hi7⟩ := exists_sub4_idx (fun x : Fin 4 => g 7 ⟨x.1 + 1, by omega⟩) h7_ge1 hcn7
  have hperm : ∀ (a b c : Fin 8) (ja jb jc : Fin 10),
      a ≠ b → a ≠ c → b ≠ c →
      (a = 5 ∨ a = 6 ∨ a = 7) → (b = 5 ∨ b = 6 ∨ b = 7) → (c = 5 ∨ c = 6 ∨ c = 7) →
      ja.1 ≤ jb.1 → jb.1 ≤ jc.1 →
      (∀ x : Fin 4, g a ⟨x.1 + 1, by omega⟩ = sub4Has ja.1 x.1) →
      (∀ x : Fin 4, g b ⟨x.1 + 1, by omega⟩ = sub4Has jb.1 x.1) →
      (∀ x : Fin 4, g c ⟨x.1 + 1, by omega⟩ = sub4Has jc.1 x.1) →
      TargetGoal g := by
    intro a b c ja jb jc hab hac hbc ha hb hc h1 h2 hja hjb hjc
    let f : Fin 8 → Fin 8 := fun i =>
      if i = 5 then a else if i = 6 then b else if i = 7 then c else i
    have hval_ge5 : ∀ u : Fin 8, (u = 5 ∨ u = 6 ∨ u = 7) → 5 ≤ u.1 := by
      rintro u (rfl | rfl | rfl) <;> decide
    have hf_inj : Function.Injective f := by
      intro x y hxy
      have hx5 : ∀ z : Fin 8, z.1 ≤ 4 → f z = z := fun z hz => by
        have h5 : z ≠ 5 := fun h => by subst h; omega
        have h6 : z ≠ 6 := fun h => by subst h; omega
        have h7 : z ≠ 7 := fun h => by subst h; omega
        simp [f, h5, h6, h7]
      have hge5 : ∀ z : Fin 8, ¬ z.1 ≤ 4 → 5 ≤ (f z).1 := fun z hz => by
        have : z = 5 ∨ z = 6 ∨ z = 7 := by omega
        rcases this with rfl | rfl | rfl
        · simp only [f, ↓reduceIte]; exact hval_ge5 a ha
        · simp only [f, Fin.reduceEq, ↓reduceIte]; exact hval_ge5 b hb
        · simp only [f, Fin.reduceEq, ↓reduceIte]; exact hval_ge5 c hc
      by_cases hx : x.1 ≤ 4 <;> by_cases hy : y.1 ≤ 4
      · rw [hx5 x hx, hx5 y hy] at hxy; exact hxy
      · exfalso; rw [hx5 x hx] at hxy; have := hge5 y hy; rw [← hxy] at this; omega
      · exfalso; rw [hx5 y hy] at hxy; have := hge5 x hx; rw [hxy] at this; omega
      · have hx' : x = 5 ∨ x = 6 ∨ x = 7 := by omega
        have hy' : y = 5 ∨ y = 6 ∨ y = 7 := by omega
        rcases hx' with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl <;>
          simp only [f, ↓reduceIte, Fin.reduceEq] at hxy
        · rfl
        · exact absurd hxy hab
        · exact absurd hxy hac
        · exact absurd hxy.symm hab
        · rfl
        · exact absurd hxy hbc
        · exact absurd hxy.symm hac
        · exact absurd hxy.symm hbc
        · rfl
    let π : Fin 8 ≃ Fin 8 := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    apply targetGoal_of_pullback π
    have hfix : ∀ k : Fin 8, k.1 ≤ 4 → π k = k := by
      intro k hk
      change f k = k
      have h5 : k ≠ 5 := fun h => by subst h; omega
      have h6 : k ≠ 6 := fun h => by subst h; omega
      have h7 : k ≠ 7 := fun h => by subst h; omega
      simp [f, h5, h6, h7]
    have hK3_edge : ∀ u v : Fin 8, u ≠ v → (u = 5 ∨ u = 6 ∨ u = 7) → (v = 5 ∨ v = 6 ∨ v = 7) → g u v = true := by
      intro u v huv hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      · exact False.elim (huv rfl)
      · exact h56
      · exact h57
      · exact h65
      · exact False.elim (huv rfl)
      · exact h67
      · exact h75
      · exact h76
      · exact False.elim (huv rfl)
    refine solve_d4_k3_sorted (ni := ni) (goodGraph_pullback hg π) ?_ ?_ ?_ ?_ ?_ ja jb jc h1 h2 ?_ ?_ ?_
    · intro j
      rw [hfix 0 (by decide), h0]
      by_cases hj : j.1 ≤ 4
      · rw [hfix j hj]
      · have hj' : j = 5 ∨ j = 6 ∨ j = 7 := by omega
        have hπj : π j = 5 ∨ π j = 6 ∨ π j = 7 := by
          rcases hj' with rfl | rfl | rfl
          · change a = 5 ∨ a = 6 ∨ a = 7; exact ha
          · change b = 5 ∨ b = 6 ∨ b = 7; exact hb
          · change c = 5 ∨ c = 6 ∨ c = 7; exact hc
        rcases hj' with rfl | rfl | rfl <;> rcases hπj with hπ' | hπ' | hπ' <;> simp [hπ']
    · intro x y
      rw [hfix ⟨x.1 + 1, by omega⟩ (by dsimp only; omega),
          hfix ⟨y.1 + 1, by omega⟩ (by dsimp only; omega)]
      exact hN x y
    · exact hK3_edge a b hab ha hb
    · exact hK3_edge b c hbc hb hc
    · exact hK3_edge a c hac ha hc
    · intro x; rw [hfix ⟨x.1 + 1, by omega⟩ (by dsimp only; omega)]; exact hja x
    · intro x; rw [hfix ⟨x.1 + 1, by omega⟩ (by dsimp only; omega)]; exact hjb x
    · intro x; rw [hfix ⟨x.1 + 1, by omega⟩ (by dsimp only; omega)]; exact hjc x
  by_cases h56le : i5.1 ≤ i6.1
  · by_cases h67le : i6.1 ≤ i7.1
    · exact hperm 5 6 7 i5 i6 i7 (by decide) (by decide) (by decide) (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) h56le h67le hi5 hi6 hi7
    · by_cases h57le : i5.1 ≤ i7.1
      · exact hperm 5 7 6 i5 i7 i6 (by decide) (by decide) (by decide) (Or.inl rfl) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) h57le (by omega) hi5 hi7 hi6
      · exact hperm 7 5 6 i7 i5 i6 (by decide) (by decide) (by decide) (Or.inr (Or.inr rfl)) (Or.inl rfl) (Or.inr (Or.inl rfl)) (by omega) h56le hi7 hi5 hi6
  · by_cases h57le : i5.1 ≤ i7.1
    · exact hperm 6 5 7 i6 i5 i7 (by decide) (by decide) (by decide) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr rfl)) (by omega) h57le hi6 hi5 hi7
    · by_cases h67le : i6.1 ≤ i7.1
      · exact hperm 6 7 5 i6 i7 i5 (by decide) (by decide) (by decide) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (Or.inl rfl) h67le (by omega) hi6 hi7 hi5
      · exact hperm 7 6 5 i7 i6 i5 (by decide) (by decide) (by decide) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) (Or.inl rfl) (by omega) (by omega) hi7 hi6 hi5

private lemma solve_d4 {g : Fin 8 → Fin 8 → Bool} (hg : GoodGraph 4 g)
    (h0 : ∀ j : Fin 8, g 0 j = decide (1 ≤ j.1 ∧ j.1 ≤ 4)) : TargetGoal g := by
  let e : Fin 4 → Fin 4 → Bool := fun a b => g ⟨a.1 + 1, by omega⟩ ⟨b.1 + 1, by omega⟩
  have he_sym : ∀ a b, e a b = e b a := fun a b => hg.sym _ _
  have he_irr : ∀ a, e a a = false := fun a => hg.irr _
  have h0_vals : g 0 0 = false ∧ g 0 1 = true ∧ g 0 2 = true ∧ g 0 3 = true ∧
      g 0 4 = true ∧ g 0 5 = false ∧ g 0 6 = false ∧ g 0 7 = false := by
    refine ⟨by rw [h0]; decide, by rw [h0]; decide, by rw [h0]; decide, by rw [h0]; decide,
      by rw [h0]; decide, by rw [h0]; decide, by rw [h0]; decide, by rw [h0]; decide⟩
  have he_deg : ∀ a : Fin 4, deg4 e a ≤ 2 := by
    intro a
    have hcn := hg.noK23 0 ⟨a.1 + 1, by omega⟩ (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
    have hcn_eq : cn8 g 0 ⟨a.1 + 1, by omega⟩ = deg4 e a := by
      simp only [cn8, deg4, e, h0_vals.1, h0_vals.2.1, h0_vals.2.2.1, h0_vals.2.2.2.1,
        h0_vals.2.2.2.2.1, h0_vals.2.2.2.2.2.1, h0_vals.2.2.2.2.2.2.1, h0_vals.2.2.2.2.2.2.2,
        Bool.false_and, Bool.true_and, b2n_false]
      have s1 : g ⟨a.1 + 1, by omega⟩ 1 = g ⟨a.1 + 1, by omega⟩ ⟨(0 : Fin 4).1 + 1, by omega⟩ := rfl
      have s2 : g ⟨a.1 + 1, by omega⟩ 2 = g ⟨a.1 + 1, by omega⟩ ⟨(1 : Fin 4).1 + 1, by omega⟩ := rfl
      have s3 : g ⟨a.1 + 1, by omega⟩ 3 = g ⟨a.1 + 1, by omega⟩ ⟨(2 : Fin 4).1 + 1, by omega⟩ := rfl
      have s4 : g ⟨a.1 + 1, by omega⟩ 4 = g ⟨a.1 + 1, by omega⟩ ⟨(3 : Fin 4).1 + 1, by omega⟩ := rfl
      rw [s1, s2, s3, s4]; omega
    omega
  have he_tf : ∀ a b c : Fin 4, e a b = true → e a c = true → e b c = true → False := by
    intro a b c hab hac hbc
    exact hg.noK4 0 ⟨a.1 + 1, by omega⟩ ⟨b.1 + 1, by omega⟩ ⟨c.1 + 1, by omega⟩
      (by rw [h0]; exact decide_eq_true ⟨by dsimp only; omega, by dsimp only; omega⟩)
      (by rw [h0]; exact decide_eq_true ⟨by dsimp only; omega, by dsimp only; omega⟩)
      (by rw [h0]; exact decide_eq_true ⟨by dsimp only; omega, by dsimp only; omega⟩) hab hac hbc
  obtain ⟨ni, σ, hσ⟩ := canonize4 e he_sym he_irr he_deg he_tf
  let π := liftPerm4 σ
  apply targetGoal_of_pullback π
  let g1 : Fin 8 → Fin 8 → Bool := fun u v => g (π u) (π v)
  have hg1 : GoodGraph 4 g1 := goodGraph_pullback hg π
  have h0_1 : ∀ j : Fin 8, g1 0 j = decide (1 ≤ j.1 ∧ j.1 ≤ 4) := by
    intro j
    have hπ0 : π 0 = 0 := by simp [π, liftPerm4]
    dsimp only [g1]; rw [hπ0, h0]
    by_cases hj : 1 ≤ j.1 ∧ j.1 ≤ 4
    · have hπj : (π j).1 = (σ ⟨j.1 - 1, by omega⟩).1 + 1 := by simp [π, liftPerm4, dif_pos hj]
      rw [hπj]; exact (decide_eq_true ⟨by omega, by omega⟩).trans (decide_eq_true hj).symm
    · have hπj : π j = j := by simp [π, liftPerm4, dif_neg hj]
      rw [hπj]
  have hN_1 : ∀ a b : Fin 4, g1 ⟨a.1 + 1, by omega⟩ ⟨b.1 + 1, by omega⟩ = n4Edge ni.1 a.1 b.1 := by
    intro a b
    have ha : π ⟨a.1 + 1, by omega⟩ = ⟨(σ a).1 + 1, by omega⟩ := by
      simp [π, liftPerm4, show 1 ≤ a.1 + 1 ∧ a.1 + 1 ≤ 4 by omega]
    have hb : π ⟨b.1 + 1, by omega⟩ = ⟨(σ b).1 + 1, by omega⟩ := by
      simp [π, liftPerm4, show 1 ≤ b.1 + 1 ∧ b.1 + 1 ≤ 4 by omega]
    dsimp only [g1]; rw [ha, hb]; exact hσ a b
  have hcn_M : ∀ w : Fin 8, w = 5 ∨ w = 6 ∨ w = 7 →
      b2n (g1 w 1) + b2n (g1 w 2) + b2n (g1 w 3) + b2n (g1 w 4) ≤ 2 := by
    intro w hw
    have hw0 : (0 : Fin 8) ≠ w := by rcases hw with rfl | rfl | rfl <;> decide
    have hcn := hg1.noK23 0 w hw0
    have h0' : g1 0 0 = false ∧ g1 0 1 = true ∧ g1 0 2 = true ∧ g1 0 3 = true ∧
        g1 0 4 = true ∧ g1 0 5 = false ∧ g1 0 6 = false ∧ g1 0 7 = false := by
      refine ⟨by rw [h0_1]; decide, by rw [h0_1]; decide, by rw [h0_1]; decide, by rw [h0_1]; decide,
        by rw [h0_1]; decide, by rw [h0_1]; decide, by rw [h0_1]; decide, by rw [h0_1]; decide⟩
    simp only [cn8, h0'.1, h0'.2.1, h0'.2.2.1, h0'.2.2.2.1, h0'.2.2.2.2.1, h0'.2.2.2.2.2.1,
      h0'.2.2.2.2.2.2.1, h0'.2.2.2.2.2.2.2, Bool.false_and, Bool.true_and, b2n_false] at hcn
    omega
  have h50 : g1 5 0 = false := by rw [hg1.sym, h0_1]; decide
  have h60 : g1 6 0 = false := by rw [hg1.sym, h0_1]; decide
  have h70 : g1 7 0 = false := by rw [hg1.sym, h0_1]; decide
  have hd5 := hg1.deg3 5; have hd6 := hg1.deg3 6; have hd7 := hg1.deg3 7
  have hcn5 := hcn_M 5 (Or.inl rfl)
  have hcn6 := hcn_M 6 (Or.inr (Or.inl rfl))
  have hcn7 := hcn_M 7 (Or.inr (Or.inr rfl))
  simp only [deg8, h50, hg1.irr 5, b2n_false] at hd5
  simp only [deg8, h60, hg1.irr 6, b2n_false] at hd6
  simp only [deg8, h70, hg1.irr 7, b2n_false] at hd7
  have hsym65 : g1 6 5 = g1 5 6 := hg1.sym 6 5
  have hsym75 : g1 7 5 = g1 5 7 := hg1.sym 7 5
  have hsym76 : g1 7 6 = g1 6 7 := hg1.sym 7 6
  rw [hsym65] at hd6; rw [hsym75, hsym76] at hd7
  cases e56 : g1 5 6 <;> cases e67 : g1 6 7 <;> cases e57 : g1 5 7
  · simp only [e56, e57, b2n_false] at hd5; omega
  · simp only [e56, e67, b2n_false] at hd6; omega
  · simp only [e56, e57, b2n_false] at hd5; omega
  · let sw : Fin 8 ≃ Fin 8 := Equiv.swap 6 7
    refine targetGoal_of_pullback (g := g1) sw ?_
    have hfix : ∀ k : Fin 8, k.1 ≤ 4 → sw k = k := fun k hk =>
      Equiv.swap_apply_of_ne_of_ne (fun h => by subst h; omega) (fun h => by subst h; omega)
    have hsw5 : sw 5 = 5 := by decide
    refine solve_d4_p3 (ni := ni) (g := fun u v => g1 (sw u) (sw v)) (goodGraph_pullback hg1 sw) ?_ ?_ ?_ ?_ ?_
    · intro j; rw [hfix 0 (by decide), h0_1]
      by_cases hj : j.1 ≤ 4
      · rw [hfix j hj]
      · have : j = 5 ∨ j = 6 ∨ j = 7 := by omega
        rcases this with rfl | rfl | rfl <;> decide
    · intro a b; rw [hfix ⟨a.1 + 1, by omega⟩ (by dsimp only; omega), hfix ⟨b.1 + 1, by omega⟩ (by dsimp only; omega)]; exact hN_1 a b
    · rw [hsw5, show sw 6 = 7 from Equiv.swap_apply_left 6 7]; exact e57
    · rw [show sw 6 = 7 from Equiv.swap_apply_left 6 7, show sw 7 = 6 from Equiv.swap_apply_right 6 7, hsym76]; exact e67
    · rw [hsw5, show sw 7 = 6 from Equiv.swap_apply_right 6 7]; exact e56
  · simp only [e67, e57, b2n_false] at hd7; omega
  · let sw : Fin 8 ≃ Fin 8 := Equiv.swap 5 6
    refine targetGoal_of_pullback (g := g1) sw ?_
    have hfix : ∀ k : Fin 8, k.1 ≤ 4 → sw k = k := fun k hk =>
      Equiv.swap_apply_of_ne_of_ne (fun h => by subst h; omega) (fun h => by subst h; omega)
    have hsw7 : sw 7 = 7 := by decide
    refine solve_d4_p3 (ni := ni) (g := fun u v => g1 (sw u) (sw v)) (goodGraph_pullback hg1 sw) ?_ ?_ ?_ ?_ ?_
    · intro j; rw [hfix 0 (by decide), h0_1]
      by_cases hj : j.1 ≤ 4
      · rw [hfix j hj]
      · have : j = 5 ∨ j = 6 ∨ j = 7 := by omega
        rcases this with rfl | rfl | rfl <;> decide
    · intro a b; rw [hfix ⟨a.1 + 1, by omega⟩ (by dsimp only; omega), hfix ⟨b.1 + 1, by omega⟩ (by dsimp only; omega)]; exact hN_1 a b
    · rw [show sw 5 = 6 from Equiv.swap_apply_left 5 6, show sw 6 = 5 from Equiv.swap_apply_right 5 6, hsym65]; exact e56
    · rw [show sw 6 = 5 from Equiv.swap_apply_right 5 6, hsw7]; exact e57
    · rw [show sw 5 = 6 from Equiv.swap_apply_left 5 6, hsw7]; exact e67
  · exact solve_d4_p3 hg1 h0_1 hN_1 e56 e67 e57
  · exact solve_d4_k3 hg1 h0_1 hN_1 e56 e67 e57

open scoped Classical in
theorem solve_h1 : OMA.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro adj hsym hirr hdeg3 hdeg5 hmax4 hnoK4 hnoK23 hnot3 hcrit
  let g : Fin 8 → Fin 8 → Bool := fun i j => decide (adj i j)
  have hg_iff : ∀ i j, g i j = true ↔ adj i j := fun i j => by simp [g]
  have hg_false : ∀ i j, g i j = false ↔ ¬ adj i j := fun i j => by simp [g]
  have hdeg_eq : ∀ i : Fin 8, deg8 g i = (Finset.univ.filter (fun j => adj i j)).card := by
    intro i
    rw [deg8_eq_card]
    apply congrArg Finset.card; ext j; simp [hg_iff]
  have hcn_eq : ∀ a b : Fin 8, cn8 g a b = (Finset.univ.filter (fun c => adj a c ∧ adj b c)).card := by
    intro a b
    rw [cn8_eq_card]
    apply congrArg Finset.card; ext c; simp [hg_iff]
  have hg_sym : ∀ i j, g i j = g j i := by
    intro i j
    cases h1 : g i j <;> cases h2 : g j i
    · rfl
    · exact False.elim (((hg_false i j).mp h1) (hsym j i ((hg_iff j i).mp h2)))
    · exact False.elim (((hg_false j i).mp h2) (hsym i j ((hg_iff i j).mp h1)))
    · rfl
  have hg_irr : ∀ i, g i i = false := fun i => (hg_false i i).mpr (hirr i)
  have hg5 : GoodGraph 5 g :=
    { sym := hg_sym
      irr := hg_irr
      deg3 := fun i => by rw [hdeg_eq]; exact hdeg3 i
      degMax := fun i => by rw [hdeg_eq]; exact hdeg5 i
      noK4 := fun a b c d h1 h2 h3 h4 h5 h6 =>
        hnoK4 a b c d ((hg_iff _ _).mp h1) ((hg_iff _ _).mp h2) ((hg_iff _ _).mp h3)
          ((hg_iff _ _).mp h4) ((hg_iff _ _).mp h5) ((hg_iff _ _).mp h6)
      noK23 := fun a b hab => by rw [hcn_eq]; exact hnoK23 a b hab
      not3 := fun ⟨c, hc⟩ => hnot3 ⟨c, fun i j hij => hc i j ((hg_iff i j).mpr hij)⟩
      crit := fun del => by
        obtain ⟨c, hc⟩ := hcrit del
        exact ⟨c, fun i j hi hj hij => hc i j hi hj ((hg_iff i j).mp hij)⟩ }
  have hres : TargetGoal g := by
    by_cases hex5 : ∃ v0 : Fin 8, deg8 g v0 = 5
    · rcases hex5 with ⟨v0, hv0⟩
      obtain ⟨π, _, hπ⟩ := exists_star_equiv (by decide : 5 ≤ 7) g hg_irr v0 hv0
      exact targetGoal_of_pullback π (solve_d5 (goodGraph_pullback hg5 π) hπ)
    · push Not at hex5
      have hdeg4 : ∀ i : Fin 8, deg8 g i ≤ 4 := by
        intro i; have h5 := hg5.degMax i; have hne := hex5 i; omega
      have hg4 : GoodGraph 4 g := { hg5 with degMax := hdeg4 }
      rcases hmax4 with ⟨v0, hv0⟩
      rw [← hdeg_eq] at hv0
      have hv0_eq : deg8 g v0 = 4 := by have := hdeg4 v0; omega
      obtain ⟨π, _, hπ⟩ := exists_star_equiv (by decide : 4 ≤ 7) g hg_irr v0 hv0_eq
      exact targetGoal_of_pullback π (solve_d4 (goodGraph_pullback hg4 π) hπ)
  rcases hres with ⟨v0, v1, v2, v3, v4, v6, h02, h13, h46, e1, e2, e3, e4, e5, e6, e7, e8, e9, hn⟩ |
    ⟨p, he, n1, n2, n3, n4⟩
  · exact Or.inl ⟨v0, v1, v2, v3, v4, v6, h02, h13, h46,
      (hg_iff _ _).mp e1, (hg_iff _ _).mp e2, (hg_iff _ _).mp e3, (hg_iff _ _).mp e4,
      (hg_iff _ _).mp e5, (hg_iff _ _).mp e6, (hg_iff _ _).mp e7, (hg_iff _ _).mp e8,
      (hg_iff _ _).mp e9, (hg_false _ _).mp hn⟩
  · exact Or.inr ⟨p, fun q hq => (hg_iff _ _).mp (he q hq),
      (hg_false _ _).mp n1, (hg_false _ _).mp n2, (hg_false _ _).mp n3, (hg_false _ _).mp n4⟩

end OMA.P_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 :=
  OMA.P_mo_196319_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1.solve_h1
