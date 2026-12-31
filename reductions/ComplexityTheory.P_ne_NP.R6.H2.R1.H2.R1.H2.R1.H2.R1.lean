import OMAReductions.R_ComplexityTheory_P_ne_NP_R6_H2_R1_H2_R1_H2_R1
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R6.H2.R1.H2.R1.H2.R1.H2.R1 of step ComplexityTheory.P_ne_NP.R6.H2.R1.H2.R1.H2.R1.H2
-- Credit: @Zauberio

/-!
# From Π₂ᵖ ≠ Σ₂ᵖ to PH ⊈ Σ₂ᵖ via quantified NAND-circuit wire shifting

Reduces `OMA.R_ComplexityTheory_P_ne_NP_R6_H2_R1_H2_R1_H2_R1.H2` (`∃ k, ¬ InSigma2 (QCirc k)`)
to two independent obligations by instantiating `k = 3` and proving semantic equivalence of an
explicit length-uniform wire-remapping compiler `shift : List Bool → List Bool` from `Π₂`-QCircuit
(`quant 2 false`) to `Σ₃`-QCircuit (`quant 3 true`):
- `H1`: `Π₂`-QCircuit is not in `Σ₂ᵖ` (`¬ InSigma2 (fun x => quant 2 false x.length (evalNAND x))`).
- `H2`: polynomial-time composition of any `Σ₂ᵖ` verifier `V` with the explicit compiler `shift`.

Inside `main`, we pad the remapped body to exactly `L = x.length` gates plus two final
double-negation gates so that `(shift x).length = (2 * L + 10) * (2 * L + 5)` depends only on `L`
(making the `Σ₂ᵖ` witness polynomial bounds compose with exact equality), prove wire-by-wire
circuit equivalence for all `y₀, y₁, y₂` of length `(shift x).length`, deduce
`QCirc 3 (shift x) = Pi2Circ x`, and pull any `Σ₂ᵖ` verifier for `QCirc 3` back to `Pi2Circ`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R6_H2_R1_H2_R1_H2_R1_H2_R1

open ComplexityTheory

private lemma decode_enc (w' idx : ℕ) (hidx : idx < 2 ^ w') :
    ((List.range w').map (fun i => idx.testBit (w' - 1 - i))).foldl
      (fun j b => 2 * j + cond b 1 0) 0 = idx := by
  induction w' generalizing idx with
  | zero =>
    simp only [pow_zero] at hidx
    simp [show idx = 0 by omega]
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons,
        List.foldl_nil]
    have hprefix : (List.range k).map (fun i => idx.testBit (k + 1 - 1 - i)) =
        (List.range k).map (fun i => (idx / 2).testBit (k - 1 - i)) := by
      apply List.map_congr_left
      intro i hi
      have hik : i < k := List.mem_range.mp hi
      have hsub : k + 1 - 1 - i = (k - 1 - i) + 1 := by omega
      rw [hsub, Nat.testBit_succ]
    rw [hprefix, ih (idx / 2) (by rw [pow_succ'] at hidx; omega)]
    have hlast : k + 1 - 1 - k = 0 := by omega
    rw [hlast, Nat.testBit_zero]
    by_cases h : idx % 2 = 1
    · simp [h]; omega
    · have h0 : idx % 2 = 0 := by omega
      simp [h0]; omega

private lemma anyBits_spec (m : ℕ) (f : List Bool → Bool) :
    (Nat.rec (motive := fun _ => (List Bool → Bool) → Bool)
      (fun f => f [])
      (fun _ ih f => ih (fun y => f (false :: y)) || ih (fun y => f (true :: y))) m f = true) ↔
      ∃ y : List Bool, y.length = m ∧ f y = true := by
  induction m generalizing f with
  | zero =>
    simp only [List.length_eq_zero_iff]
    constructor
    · intro h; exact ⟨[], rfl, h⟩
    · rintro ⟨y, rfl, h⟩; exact h
  | succ m ih =>
    change (Nat.rec (motive := fun _ => (List Bool → Bool) → Bool)
      (fun f => f [])
      (fun _ ih f => ih (fun y => f (false :: y)) || ih (fun y => f (true :: y))) m
        (fun y => f (false :: y)) ||
      Nat.rec (motive := fun _ => (List Bool → Bool) → Bool)
      (fun f => f [])
      (fun _ ih f => ih (fun y => f (false :: y)) || ih (fun y => f (true :: y))) m
        (fun y => f (true :: y))) = true ↔ _
    rw [Bool.or_eq_true, ih, ih]
    constructor
    · rintro (⟨y, hy, hf⟩ | ⟨y, hy, hf⟩)
      · exact ⟨false :: y, by simp [hy], hf⟩
      · exact ⟨true :: y, by simp [hy], hf⟩
    · rintro ⟨y, hy, hf⟩
      cases y with
      | nil => simp at hy
      | cons b t =>
        cases b
        · left; exact ⟨t, by simpa using hy, hf⟩
        · right; exact ⟨t, by simpa using hy, hf⟩

private lemma allBits_spec (m : ℕ) (f : List Bool → Bool) :
    (Nat.rec (motive := fun _ => (List Bool → Bool) → Bool)
      (fun f => f [])
      (fun _ ih f => ih (fun y => f (false :: y)) && ih (fun y => f (true :: y))) m f = true) ↔
      ∀ y : List Bool, y.length = m → f y = true := by
  induction m generalizing f with
  | zero =>
    simp only [List.length_eq_zero_iff]
    constructor
    · intro h y hy; subst hy; exact h
    · intro h; exact h [] rfl
  | succ m ih =>
    change (Nat.rec (motive := fun _ => (List Bool → Bool) → Bool)
      (fun f => f [])
      (fun _ ih f => ih (fun y => f (false :: y)) && ih (fun y => f (true :: y))) m
        (fun y => f (false :: y)) &&
      Nat.rec (motive := fun _ => (List Bool → Bool) → Bool)
      (fun f => f [])
      (fun _ ih f => ih (fun y => f (false :: y)) && ih (fun y => f (true :: y))) m
        (fun y => f (true :: y))) = true ↔ _
    rw [Bool.and_eq_true, ih, ih]
    constructor
    · rintro ⟨hf, ht⟩ y hy
      cases y with
      | nil => simp at hy
      | cons b t =>
        cases b
        · exact hf t (by simpa using hy)
        · exact ht t (by simpa using hy)
    · intro h
      exact ⟨fun y hy => h (false :: y) (by simp [hy]),
             fun y hy => h (true :: y) (by simp [hy])⟩

private lemma quant2_false_iff (m : ℕ) (f : List Bool → Bool) :
    (Nat.rec (motive := fun _ => Bool → ℕ → (List Bool → Bool) → Bool)
      (fun _ _ f => f [])
      (fun _ ih ex m f =>
        if ex then
          Nat.rec (motive := fun _ => (List Bool → Bool) → Bool)
            (fun f => f [])
            (fun _ ih f => ih (fun y => f (false :: y)) || ih (fun y => f (true :: y))) m
              (fun y => ih false m (fun rest => f (y ++ rest)))
        else
          Nat.rec (motive := fun _ => (List Bool → Bool) → Bool)
            (fun f => f [])
            (fun _ ih f => ih (fun y => f (false :: y)) && ih (fun y => f (true :: y))) m
              (fun y => ih true m (fun rest => f (y ++ rest))))
      2 false m f = true) ↔
      ∀ y₁ : List Bool, y₁.length = m → ∃ y₂ : List Bool, y₂.length = m ∧ f (y₁ ++ y₂) = true := by
  let anyB : ℕ → (List Bool → Bool) → Bool := fun m =>
    Nat.rec (motive := fun _ => (List Bool → Bool) → Bool)
      (fun f => f [])
      (fun _ ih f => ih (fun y => f (false :: y)) || ih (fun y => f (true :: y))) m
  let allB : ℕ → (List Bool → Bool) → Bool := fun m =>
    Nat.rec (motive := fun _ => (List Bool → Bool) → Bool)
      (fun f => f [])
      (fun _ ih f => ih (fun y => f (false :: y)) && ih (fun y => f (true :: y))) m
  change (allB m fun y₁ => anyB m fun y₂ => f (y₁ ++ (y₂ ++ []))) = true ↔ _
  simp only [anyB, allB, allBits_spec, anyBits_spec, List.append_nil]

private lemma quant3_true_iff (m : ℕ) (f : List Bool → Bool) :
    (Nat.rec (motive := fun _ => Bool → ℕ → (List Bool → Bool) → Bool)
      (fun _ _ f => f [])
      (fun _ ih ex m f =>
        if ex then
          Nat.rec (motive := fun _ => (List Bool → Bool) → Bool)
            (fun f => f [])
            (fun _ ih f => ih (fun y => f (false :: y)) || ih (fun y => f (true :: y))) m
              (fun y => ih false m (fun rest => f (y ++ rest)))
        else
          Nat.rec (motive := fun _ => (List Bool → Bool) → Bool)
            (fun f => f [])
            (fun _ ih f => ih (fun y => f (false :: y)) && ih (fun y => f (true :: y))) m
              (fun y => ih true m (fun rest => f (y ++ rest))))
      3 true m f = true) ↔
      ∃ y₀ : List Bool, y₀.length = m ∧
        ∀ y₁ : List Bool, y₁.length = m →
          ∃ y₂ : List Bool, y₂.length = m ∧ f (y₀ ++ (y₁ ++ y₂)) = true := by
  let anyB : ℕ → (List Bool → Bool) → Bool := fun m =>
    Nat.rec (motive := fun _ => (List Bool → Bool) → Bool)
      (fun f => f [])
      (fun _ ih f => ih (fun y => f (false :: y)) || ih (fun y => f (true :: y))) m
  let allB : ℕ → (List Bool → Bool) → Bool := fun m =>
    Nat.rec (motive := fun _ => (List Bool → Bool) → Bool)
      (fun f => f [])
      (fun _ ih f => ih (fun y => f (false :: y)) && ih (fun y => f (true :: y))) m
  change (anyB m fun y₀ => allB m fun y₁ => anyB m fun y₂ => f (y₀ ++ (y₁ ++ (y₂ ++ [])))) = true ↔ _
  simp only [anyB, allB, allBits_spec, anyBits_spec, List.append_nil]

private lemma header_frame (k : ℕ) (t : List Bool) :
    ((List.replicate k true ++ (false :: t)).takeWhile id).length = k ∧
    (List.replicate k true ++ (false :: t)).drop (k + 1) = t := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append,
      List.takeWhile_cons_of_pos (show id true = true from rfl),
      List.length_cons, List.drop_succ_cons]
    exact ⟨congrArg Nat.succ ih.1, ih.2⟩

private lemma exp_dom (L : ℕ) : 12 * L ^ 2 + 91 * L + 154 < 2 ^ (2 * L + 10) := by
  induction L with
  | zero => decide
  | succ k ih =>
    have hpow : 2 ^ (2 * (k + 1) + 10) = 4 * 2 ^ (2 * k + 10) := by
      rw [show 2 * (k + 1) + 10 = (2 * k + 10) + 2 by omega, pow_add]; ring
    rw [hpow]
    nlinarith

private lemma flatMap_slice (n step : ℕ) (f : ℕ → List Bool) (g : ℕ)
    (hlen : ∀ i < n, (f i).length = step) (hg : g < n) :
    (((List.range n).flatMap f).drop (g * step)).take step = f g := by
  have hsplit : List.range n = List.range g ++ g :: (List.range (n - g - 1)).map (· + (g + 1)) := by
    have h1 : n = g + (1 + (n - g - 1)) := by omega
    conv_lhs => rw [h1, List.range_add, List.range_add]
    simp only [List.range_one, List.singleton_append, List.map_cons, List.map_map, add_zero]
    congr 2
    apply List.map_congr_left
    intro a _
    dsimp only [Function.comp_def]
    omega
  rw [hsplit, List.flatMap_append, List.flatMap_cons]
  have hpre_len : ((List.range g).flatMap f).length = g * step := by
    rw [List.length_flatMap]
    have hmap : (List.range g).map (fun i => (f i).length) = List.replicate g step := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
        exact hlen i (by simp at h1; omega)
    rw [hmap, List.sum_replicate, smul_eq_mul]
  rw [List.drop_append, List.drop_eq_nil_of_le hpre_len.le, List.nil_append, hpre_len,
      Nat.sub_self, List.drop_zero]
  rw [List.take_append_of_le_length (by rw [hlen g hg])]
  rw [List.take_of_length_le (by rw [hlen g hg])]

private lemma getLastD_eq (xs : List Bool) (d : Bool) :
    xs.getLastD d = (xs[xs.length - 1]?).getD d := by
  induction xs with
  | nil => rfl
  | cons a tl ih =>
    cases tl with
    | nil => rfl
    | cons b tl' =>
      simp only [List.getLastD_cons, List.length_cons, Nat.add_sub_cancel] at ih ⊢
      exact ih

private lemma getLastD_of_len (ws : List Bool) (n : ℕ) (hws : ws.length = n + 1) :
    ws.getLastD false = (ws[n]?).getD false := by
  rw [getLastD_eq, hws, Nat.add_sub_cancel]

private lemma getElem_snoc_at_len (ws : List Bool) (a : Bool) (n : ℕ) (hws : ws.length = n) :
    ((ws ++ [a])[n]?).getD false = a := by
  rw [List.getElem?_append_right hws.le, hws, Nat.sub_self,
      List.getElem?_cons_zero, Option.getD_some]

private lemma getLastD_snoc (ws : List Bool) (a : Bool) : (ws ++ [a]).getLastD false = a := by
  rw [getLastD_eq, List.length_append, List.length_singleton, Nat.add_sub_cancel,
      List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

private lemma mapW_lt (L L' g idx : ℕ) (hLL' : L ≤ L') :
    (if idx < 2 then idx
     else if idx < 2 + L then idx + L'
     else if idx < 2 + 2 * L then idx - L + 2 * L'
     else if idx < 2 + 2 * L + g then idx - 2 * L + 3 * L'
     else 0) < 2 + 3 * L' + g := by
  split_ifs <;> omega

private lemma shift_len (x : List Bool) :
    (let L := x.length
     let w := (x.takeWhile id).length + 1
     let bits := x.drop w
     let G := bits.length / (2 * w)
     let w' := 2 * L + 10
     let L' := w' * (2 * L + 5)
     let read := fun start : ℕ =>
       ((bits.drop start).take w).foldl (fun j b => 2 * j + cond b 1 0) 0
     let mapW := fun (g idx : ℕ) =>
       if idx < 2 then idx
       else if idx < 2 + L then idx + L'
       else if idx < 2 + 2 * L then idx - L + 2 * L'
       else if idx < 2 + 2 * L + g then idx - 2 * L + 3 * L'
       else 0
     let enc := fun idx : ℕ =>
       (List.range w').map (fun i => idx.testBit (w' - 1 - i))
     let header := List.replicate (w' - 1) true ++ [false]
     let body := (List.range L).flatMap (fun g =>
       if g < G then
         enc (mapW g (read (2 * w * g))) ++ enc (mapW g (read (2 * w * g + w)))
       else enc 0 ++ enc 0)
     let outIdx := mapW G (1 + 2 * L + G)
     let tmpIdx := 2 + 3 * L' + L
     header ++ body ++ enc outIdx ++ enc outIdx ++ enc tmpIdx ++ enc tmpIdx).length =
      (2 * x.length + 10) * (2 * x.length + 5) := by
  let shift : List Bool → List Bool := fun x =>
    let L := x.length
    let w := (x.takeWhile id).length + 1
    let bits := x.drop w
    let G := bits.length / (2 * w)
    let w' := 2 * L + 10
    let L' := w' * (2 * L + 5)
    let read := fun start : ℕ =>
      ((bits.drop start).take w).foldl (fun j b => 2 * j + cond b 1 0) 0
    let mapW := fun (g idx : ℕ) =>
      if idx < 2 then idx
      else if idx < 2 + L then idx + L'
      else if idx < 2 + 2 * L then idx - L + 2 * L'
      else if idx < 2 + 2 * L + g then idx - 2 * L + 3 * L'
      else 0
    let enc := fun idx : ℕ =>
      (List.range w').map (fun i => idx.testBit (w' - 1 - i))
    let header := List.replicate (w' - 1) true ++ [false]
    let body := (List.range L).flatMap (fun g =>
      if g < G then
        enc (mapW g (read (2 * w * g))) ++ enc (mapW g (read (2 * w * g + w)))
      else enc 0 ++ enc 0)
    let outIdx := mapW G (1 + 2 * L + G)
    let tmpIdx := 2 + 3 * L' + L
    header ++ body ++ enc outIdx ++ enc outIdx ++ enc tmpIdx ++ enc tmpIdx
  change (shift x).length = _
  set L := x.length
  set w := (x.takeWhile id).length + 1
  set bits := x.drop w
  set G := bits.length / (2 * w)
  set w' := 2 * L + 10
  set L' := w' * (2 * L + 5)
  set read := fun start : ℕ =>
    ((bits.drop start).take w).foldl (fun j b => 2 * j + cond b 1 0) 0
  set mapW := fun (g idx : ℕ) =>
    if idx < 2 then idx
    else if idx < 2 + L then idx + L'
    else if idx < 2 + 2 * L then idx - L + 2 * L'
    else if idx < 2 + 2 * L + g then idx - 2 * L + 3 * L'
    else 0
  set enc := fun idx : ℕ =>
    (List.range w').map (fun i => idx.testBit (w' - 1 - i))
  set body := (List.range L).flatMap (fun g =>
    if g < G then
      enc (mapW g (read (2 * w * g))) ++ enc (mapW g (read (2 * w * g + w)))
    else enc 0 ++ enc 0)
  have hbody_len : body.length = L * (2 * w') := by
    dsimp only [body]
    rw [List.length_flatMap]
    have hrep : (List.range L).map (fun g =>
        (if g < G then enc (mapW g (read (2 * w * g))) ++ enc (mapW g (read (2 * w * g + w)))
         else enc 0 ++ enc 0).length) = List.replicate L (2 * w') := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
        split_ifs <;> (simp [enc]; omega)
    rw [hrep, List.sum_replicate, smul_eq_mul]
  have hshift_eq : shift x = List.replicate (w' - 1) true ++ [false] ++ body ++
      enc (mapW G (1 + 2 * L + G)) ++ enc (mapW G (1 + 2 * L + G)) ++
      enc (2 + 3 * L' + L) ++ enc (2 + 3 * L' + L) := rfl
  rw [hshift_eq]
  simp only [List.length_append, List.length_replicate, List.length_singleton, hbody_len,
    enc, List.length_map, List.length_range]
  have hw'_1 : w' - 1 + 1 = w' := by omega
  rw [hw'_1]
  dsimp only [w']
  ring

private lemma evalNAND_shift_eq
    (evalNAND : List Bool → List Bool → Bool)
    (heval : evalNAND = fun x vars =>
      let w := (x.takeWhile id).length + 1
      let bits := x.drop w
      let read := fun start : ℕ =>
        ((bits.drop start).take w).foldl (fun j b => 2 * j + cond b 1 0) 0
      let wires := (List.range (bits.length / (2 * w))).foldl (fun (wires : List Bool) g =>
        let a := (wires[read (2 * w * g)]?).getD false
        let b := (wires[read (2 * w * g + w)]?).getD false
        wires ++ [!(a && b)]) (false :: true :: vars)
      wires.getLastD false)
    (shift : List Bool → List Bool)
    (hshift : shift = fun x =>
      let L := x.length
      let w := (x.takeWhile id).length + 1
      let bits := x.drop w
      let G := bits.length / (2 * w)
      let w' := 2 * L + 10
      let L' := w' * (2 * L + 5)
      let read := fun start : ℕ =>
        ((bits.drop start).take w).foldl (fun j b => 2 * j + cond b 1 0) 0
      let mapW := fun (g idx : ℕ) =>
        if idx < 2 then idx
        else if idx < 2 + L then idx + L'
        else if idx < 2 + 2 * L then idx - L + 2 * L'
        else if idx < 2 + 2 * L + g then idx - 2 * L + 3 * L'
        else 0
      let enc := fun idx : ℕ =>
        (List.range w').map (fun i => idx.testBit (w' - 1 - i))
      let header := List.replicate (w' - 1) true ++ [false]
      let body := (List.range L).flatMap (fun g =>
        if g < G then
          enc (mapW g (read (2 * w * g))) ++ enc (mapW g (read (2 * w * g + w)))
        else enc 0 ++ enc 0)
      let outIdx := mapW G (1 + 2 * L + G)
      let tmpIdx := 2 + 3 * L' + L
      header ++ body ++ enc outIdx ++ enc outIdx ++ enc tmpIdx ++ enc tmpIdx)
    (x y₀ y₁ y₂ : List Bool)
    (hy₀ : y₀.length = (shift x).length)
    (hy₁ : y₁.length = (shift x).length)
    (hy₂ : y₂.length = (shift x).length) :
    evalNAND (shift x) (y₀ ++ y₁ ++ y₂) =
      evalNAND x (y₁.take x.length ++ y₂.take x.length) := by
  subst heval
  subst hshift
  let evalNAND : List Bool → List Bool → Bool := fun x vars =>
    let w := (x.takeWhile id).length + 1
    let bits := x.drop w
    let read := fun start : ℕ =>
      ((bits.drop start).take w).foldl (fun j b => 2 * j + cond b 1 0) 0
    let wires := (List.range (bits.length / (2 * w))).foldl (fun (wires : List Bool) g =>
      let a := (wires[read (2 * w * g)]?).getD false
      let b := (wires[read (2 * w * g + w)]?).getD false
      wires ++ [!(a && b)]) (false :: true :: vars)
    wires.getLastD false
  let shift : List Bool → List Bool := fun x =>
    let L := x.length
    let w := (x.takeWhile id).length + 1
    let bits := x.drop w
    let G := bits.length / (2 * w)
    let w' := 2 * L + 10
    let L' := w' * (2 * L + 5)
    let read := fun start : ℕ =>
      ((bits.drop start).take w).foldl (fun j b => 2 * j + cond b 1 0) 0
    let mapW := fun (g idx : ℕ) =>
      if idx < 2 then idx
      else if idx < 2 + L then idx + L'
      else if idx < 2 + 2 * L then idx - L + 2 * L'
      else if idx < 2 + 2 * L + g then idx - 2 * L + 3 * L'
      else 0
    let enc := fun idx : ℕ =>
      (List.range w').map (fun i => idx.testBit (w' - 1 - i))
    let header := List.replicate (w' - 1) true ++ [false]
    let body := (List.range L).flatMap (fun g =>
      if g < G then
        enc (mapW g (read (2 * w * g))) ++ enc (mapW g (read (2 * w * g + w)))
      else enc 0 ++ enc 0)
    let outIdx := mapW G (1 + 2 * L + G)
    let tmpIdx := 2 + 3 * L' + L
    header ++ body ++ enc outIdx ++ enc outIdx ++ enc tmpIdx ++ enc tmpIdx
  change evalNAND (shift x) (y₀ ++ y₁ ++ y₂) =
    evalNAND x (y₁.take x.length ++ y₂.take x.length)
  set L := x.length
  set w := (x.takeWhile id).length + 1
  set bits := x.drop w
  set G := bits.length / (2 * w)
  set w' := 2 * L + 10
  set L' := w' * (2 * L + 5)
  have hL'_eq : (shift x).length = L' := shift_len x
  have hG_le : G ≤ L := by
    have h1 : bits.length ≤ L := by simp [bits, L]
    have h2 : G ≤ bits.length := Nat.div_le_self _ _
    omega
  have hL_le_L' : L ≤ L' := by dsimp only [L', w']; nlinarith
  rw [hL'_eq] at hy₀ hy₁ hy₂
  set read := fun start : ℕ =>
    ((bits.drop start).take w).foldl (fun j b => 2 * j + cond b 1 0) 0
  set mapW := fun (g idx : ℕ) =>
    if idx < 2 then idx
    else if idx < 2 + L then idx + L'
    else if idx < 2 + 2 * L then idx - L + 2 * L'
    else if idx < 2 + 2 * L + g then idx - 2 * L + 3 * L'
    else 0
  set enc := fun idx : ℕ =>
    (List.range w').map (fun i => idx.testBit (w' - 1 - i))
  set outIdx := mapW G (1 + 2 * L + G)
  set tmpIdx := 2 + 3 * L' + L
  set body := (List.range L).flatMap (fun g =>
    if g < G then
      enc (mapW g (read (2 * w * g))) ++ enc (mapW g (read (2 * w * g + w)))
    else enc 0 ++ enc 0)
  set bodyAll := body ++ enc outIdx ++ enc outIdx ++ enc tmpIdx ++ enc tmpIdx
  have hshift_eq : shift x = List.replicate (w' - 1) true ++ (false :: bodyAll) := by
    change List.replicate (w' - 1) true ++ [false] ++ body ++
        enc outIdx ++ enc outIdx ++ enc tmpIdx ++ enc tmpIdx =
      List.replicate (w' - 1) true ++ (false :: (body ++ enc outIdx ++ enc outIdx ++ enc tmpIdx ++ enc tmpIdx))
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hframe := header_frame (w' - 1) bodyAll
  have hw'_eval : ((shift x).takeWhile id).length + 1 = w' := by
    rw [hshift_eq, hframe.1]; omega
  have hbits_eval : (shift x).drop (((shift x).takeWhile id).length + 1) = bodyAll := by
    rw [hw'_eval, hshift_eq]
    have : w' = (w' - 1) + 1 := by omega
    rw [this]
    exact hframe.2
  have hmapW_lt : ∀ g idx, g ≤ L → mapW g idx < 2 ^ w' := by
    intro g idx hg
    have hexp : 12 * L ^ 2 + 91 * L + 154 < 2 ^ w' := exp_dom L
    have hbound : 2 + 3 * L' + L + 2 ≤ 12 * L ^ 2 + 91 * L + 154 := by
      dsimp only [L', w']; nlinarith
    dsimp only [mapW]
    split_ifs <;> omega
  have htmp_lt : tmpIdx < 2 ^ w' := by
    have hexp := exp_dom L
    dsimp only [tmpIdx, L', w']
    nlinarith
  have hbody_len : body.length = L * (2 * w') := by
    dsimp only [body]
    rw [List.length_flatMap]
    have hrep : (List.range L).map (fun g =>
        (if g < G then enc (mapW g (read (2 * w * g))) ++ enc (mapW g (read (2 * w * g + w)))
         else enc 0 ++ enc 0).length) = List.replicate L (2 * w') := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
        split_ifs <;> (simp [enc]; omega)
    rw [hrep, List.sum_replicate, smul_eq_mul]
  have hbodyAll_len : bodyAll.length = (L + 2) * (2 * w') := by
    dsimp only [bodyAll]
    simp only [List.length_append, hbody_len, enc, List.length_map, List.length_range]
    ring
  have hG'_eval : bodyAll.length / (2 * w') = L + 2 := by
    rw [hbodyAll_len, Nat.mul_div_cancel _ (by omega)]
  have hread_gate : ∀ g < G,
      ((bodyAll.drop (2 * w' * g)).take w').foldl (fun j b => 2 * j + cond b 1 0) 0 =
        mapW g (read (2 * w * g)) ∧
      ((bodyAll.drop (2 * w' * g + w')).take w').foldl (fun j b => 2 * j + cond b 1 0) 0 =
        mapW g (read (2 * w * g + w)) := by
    intro g hg
    have hgL : g < L := lt_of_lt_of_le hg hG_le
    have hpair : (bodyAll.drop (2 * w' * g)).take (2 * w') =
        enc (mapW g (read (2 * w * g))) ++ enc (mapW g (read (2 * w * g + w))) := by
      have hdrop : (bodyAll.drop (2 * w' * g)).take (2 * w') =
          (body.drop (g * (2 * w'))).take (2 * w') := by
        dsimp only [bodyAll]
        have hle : g * (2 * w') + 2 * w' ≤ body.length := by
          rw [hbody_len]
          have : g + 1 ≤ L := hgL
          nlinarith
        rw [show 2 * w' * g = g * (2 * w') by ring]
        rw [List.append_assoc, List.append_assoc, List.append_assoc]
        rw [List.drop_append_of_le_length (by omega)]
        rw [List.take_append_of_le_length (by simp; omega)]
      rw [hdrop]
      have hsl := flatMap_slice L (2 * w') (fun i =>
        if i < G then enc (mapW i (read (2 * w * i))) ++ enc (mapW i (read (2 * w * i + w)))
        else enc 0 ++ enc 0) g
        (fun i _ => by split_ifs <;> (simp [enc]; omega)) hgL
      simpa [hg] using hsl
    have ha_slice : (bodyAll.drop (2 * w' * g)).take w' = enc (mapW g (read (2 * w * g))) := by
      have h1 : (bodyAll.drop (2 * w' * g)).take w' =
          ((bodyAll.drop (2 * w' * g)).take (2 * w')).take w' := by
        rw [List.take_take, Nat.min_eq_left (by omega)]
      rw [h1, hpair, List.take_append_of_le_length (by simp [enc]),
          List.take_of_length_le (by simp [enc])]
    have drop_exact : ∀ (a b : List Bool) (n : ℕ), a.length = n → (a ++ b).drop n = b :=
      fun a b n h => by subst h; simp
    have hb_slice : (bodyAll.drop (2 * w' * g + w')).take w' =
        enc (mapW g (read (2 * w * g + w))) := by
      have h1 : (bodyAll.drop (2 * w' * g + w')).take w' =
          (((bodyAll.drop (2 * w' * g)).take (2 * w')).drop w').take w' := by
        rw [List.drop_take, List.take_take, List.drop_drop,
            show 2 * w' - w' = w' by omega, Nat.min_self]
      rw [h1, hpair, drop_exact _ _ w' (by simp [enc]), List.take_of_length_le (by simp [enc])]
    rw [ha_slice, hb_slice]
    exact ⟨decode_enc w' _ (hmapW_lt g _ hgL.le), decode_enc w' _ (hmapW_lt g _ hgL.le)⟩
  have drop_exact : ∀ (a b : List Bool) (n : ℕ), a.length = n → (a ++ b).drop n = b :=
    fun a b n h => by subst h; simp
  have hread_L :
      ((bodyAll.drop (2 * w' * L)).take w').foldl (fun j b => 2 * j + cond b 1 0) 0 = outIdx ∧
      ((bodyAll.drop (2 * w' * L + w')).take w').foldl (fun j b => 2 * j + cond b 1 0) 0 = outIdx := by
    have hd1 : bodyAll.drop (2 * w' * L) = enc outIdx ++ enc outIdx ++ enc tmpIdx ++ enc tmpIdx := by
      dsimp only [bodyAll]
      rw [List.append_assoc, List.append_assoc, List.append_assoc]
      rw [drop_exact _ _ (2 * w' * L) (by rw [hbody_len]; ring)]
      simp only [List.append_assoc]
    have ha : (bodyAll.drop (2 * w' * L)).take w' = enc outIdx := by
      rw [hd1, List.append_assoc, List.append_assoc,
          List.take_append_of_le_length (by simp [enc]), List.take_of_length_le (by simp [enc])]
    have hb : (bodyAll.drop (2 * w' * L + w')).take w' = enc outIdx := by
      rw [← List.drop_drop, hd1, List.append_assoc, List.append_assoc,
          drop_exact _ _ w' (by simp [enc]),
          List.take_append_of_le_length (by simp [enc]), List.take_of_length_le (by simp [enc])]
    rw [ha, hb]
    exact ⟨decode_enc w' _ (hmapW_lt G _ hG_le), decode_enc w' _ (hmapW_lt G _ hG_le)⟩
  have hread_L1 :
      ((bodyAll.drop (2 * w' * (L + 1))).take w').foldl (fun j b => 2 * j + cond b 1 0) 0 = tmpIdx ∧
      ((bodyAll.drop (2 * w' * (L + 1) + w')).take w').foldl (fun j b => 2 * j + cond b 1 0) 0 = tmpIdx := by
    have hd2 : bodyAll.drop (2 * w' * (L + 1)) = enc tmpIdx ++ enc tmpIdx := by
      have : 2 * w' * (L + 1) = 2 * w' * L + (w' + w') := by ring
      rw [this, ← List.drop_drop, ← List.drop_drop]
      have hd1 : bodyAll.drop (2 * w' * L) = enc outIdx ++ enc outIdx ++ enc tmpIdx ++ enc tmpIdx := by
        dsimp only [bodyAll]
        rw [List.append_assoc, List.append_assoc, List.append_assoc]
        rw [drop_exact _ _ (2 * w' * L) (by rw [hbody_len]; ring)]
        simp only [List.append_assoc]
      rw [hd1, List.append_assoc, List.append_assoc,
          drop_exact _ _ w' (by simp [enc]), drop_exact _ _ w' (by simp [enc])]
    have ha : (bodyAll.drop (2 * w' * (L + 1))).take w' = enc tmpIdx := by
      rw [hd2, List.take_append_of_le_length (by simp [enc]), List.take_of_length_le (by simp [enc])]
    have hb : (bodyAll.drop (2 * w' * (L + 1) + w')).take w' = enc tmpIdx := by
      rw [← List.drop_drop, hd2, drop_exact _ _ w' (by simp [enc]),
          List.take_of_length_le (by simp [enc])]
    rw [ha, hb]
    exact ⟨decode_enc w' _ htmp_lt, decode_enc w' _ htmp_lt⟩
  set stepX := fun (wires : List Bool) (g : ℕ) =>
    let a := (wires[read (2 * w * g)]?).getD false
    let b := (wires[read (2 * w * g + w)]?).getD false
    wires ++ [!(a && b)]
  set stepX' := fun (wires : List Bool) (g : ℕ) =>
    let a := (wires[((bodyAll.drop (2 * w' * g)).take w').foldl (fun j b => 2 * j + cond b 1 0) 0]?).getD false
    let b := (wires[((bodyAll.drop (2 * w' * g + w')).take w').foldl (fun j b => 2 * j + cond b 1 0) 0]?).getD false
    wires ++ [!(a && b)]
  set initX := false :: true :: (y₁.take L ++ y₂.take L)
  set initX' := false :: true :: (y₀ ++ y₁ ++ y₂)
  have hinitX_len : initX.length = 2 + 2 * L := by
    simp [initX, hy₁, hy₂, Nat.min_eq_left hL_le_L']; omega
  have hinitX'_len : initX'.length = 2 + 3 * L' := by
    simp [initX', hy₀, hy₁, hy₂]; omega
  have hsim : ∀ k ≤ G,
      let wX := (List.range k).foldl stepX initX
      let wX' := (List.range k).foldl stepX' initX'
      wX.length = 2 + 2 * L + k ∧
      wX'.length = 2 + 3 * L' + k ∧
      ∀ idx : ℕ, (wX'[mapW k idx]?).getD false = (wX[idx]?).getD false := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨by simpa using hinitX_len, by simpa using hinitX'_len, ?_⟩
      intro idx
      dsimp only [List.range_zero, List.foldl_nil, mapW]
      split_ifs with h1 h2 h3 h4
      · match idx with
        | 0 => rfl
        | 1 => rfl
        | _ + 2 => omega
      · set j := idx - 2
        have hj : j < L := by omega
        have hi : idx = j + 2 := by omega
        have hi' : idx + L' = (L' + j) + 2 := by omega
        rw [hi', hi]
        simp only [initX, initX', List.getElem?_cons_succ]
        rw [List.append_assoc, List.getElem?_append_right (by omega), hy₀,
            show L' + j - L' = j by omega]
        rw [List.getElem?_append_left (by omega)]
        rw [List.getElem?_append_left (by simp [hy₁, Nat.min_eq_left hL_le_L']; omega)]
        rw [List.getElem?_take_of_lt hj]
      · set j := idx - (2 + L)
        have hj : j < L := by omega
        have hi : idx = (L + j) + 2 := by omega
        have hi' : idx - L + 2 * L' = (L' + L' + j) + 2 := by omega
        rw [hi', hi]
        simp only [initX, initX', List.getElem?_cons_succ]
        rw [List.getElem?_append_right (by simp [hy₀, hy₁])]
        simp only [List.length_append, hy₀, hy₁]
        rw [show L' + L' + j - (L' + L') = j by omega]
        rw [List.getElem?_append_right (by simp [hy₁, Nat.min_eq_left hL_le_L'])]
        simp only [List.length_take, hy₁, Nat.min_eq_left hL_le_L']
        rw [show L + j - L = j by omega]
        rw [List.getElem?_take_of_lt hj]
      · omega
      · have hnone : initX[idx]? = none := List.getElem?_eq_none (by rw [hinitX_len]; omega)
        rw [hnone]
        rfl
    | succ k ih =>
      intro hk
      obtain ⟨hlX, hlX', heq⟩ := ih (by omega)
      set wX := (List.range k).foldl stepX initX
      set wX' := (List.range k).foldl stepX' initX'
      have hrg := hread_gate k (by omega)
      have ha_eq : (wX'[((bodyAll.drop (2 * w' * k)).take w').foldl (fun j b => 2 * j + cond b 1 0) 0]?).getD false =
          (wX[read (2 * w * k)]?).getD false := by
        rw [hrg.1]; exact heq _
      have hb_eq : (wX'[((bodyAll.drop (2 * w' * k + w')).take w').foldl (fun j b => 2 * j + cond b 1 0) 0]?).getD false =
          (wX[read (2 * w * k + w)]?).getD false := by
        rw [hrg.2]; exact heq _
      set bit := !((wX[read (2 * w * k)]?).getD false && (wX[read (2 * w * k + w)]?).getD false)
      have hstX : (List.range (k + 1)).foldl stepX initX = wX ++ [bit] := by
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hstX' : (List.range (k + 1)).foldl stepX' initX' = wX' ++ [bit] := by
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        change stepX' wX' k = wX' ++ [bit]
        dsimp only [stepX']
        rw [ha_eq, hb_eq]
      rw [hstX, hstX']
      refine ⟨by simp [hlX]; omega, by simp [hlX']; omega, ?_⟩
      intro idx
      by_cases hlt : idx < 2 + 2 * L + k
      · have hmap_eq : mapW (k + 1) idx = mapW k idx := by
          dsimp only [mapW]
          by_cases c1 : idx < 2
          · simp [c1]
          · by_cases c2 : idx < 2 + L
            · simp [c1, c2]
            · by_cases c3 : idx < 2 + 2 * L
              · simp [c1, c2, c3]
              · have c4 : idx < 2 + 2 * L + (k + 1) := by omega
                simp [c1, c2, c3, hlt, c4]
        have hmap_lt : mapW k idx < wX'.length := by
          rw [hlX']
          dsimp only [mapW]
          by_cases c1 : idx < 2
          · simp [c1]; omega
          · by_cases c2 : idx < 2 + L
            · simp [c1, c2]; omega
            · by_cases c3 : idx < 2 + 2 * L
              · simp [c1, c2, c3]; omega
              · simp [c1, c2, c3, hlt]; omega
        have hltX : idx < wX.length := by rw [hlX]; omega
        rw [hmap_eq, List.getElem?_append_left hmap_lt, List.getElem?_append_left hltX]
        exact heq idx
      · by_cases heq_idx : idx = 2 + 2 * L + k
        · have hmap_new : mapW (k + 1) idx = 2 + 3 * L' + k := by
            rw [heq_idx]
            dsimp only [mapW]
            have c1 : ¬ (2 + 2 * L + k < 2) := by omega
            have c2 : ¬ (2 + 2 * L + k < 2 + L) := by omega
            have c3 : ¬ (2 + 2 * L + k < 2 + 2 * L) := by omega
            have c4 : 2 + 2 * L + k < 2 + 2 * L + (k + 1) := by omega
            simp only [c1, c2, c3, c4, ↓reduceIte]
            rw [show 2 + 2 * L + k = (2 + k) + 2 * L by ring, Nat.add_sub_cancel, add_right_comm]
          have hgeX' : wX'.length ≤ 2 + 3 * L' + k := by rw [hlX']
          have hgeX : wX.length ≤ idx := by rw [hlX]; omega
          rw [hmap_new, List.getElem?_append_right hgeX', List.getElem?_append_right hgeX]
          rw [hlX, hlX', heq_idx, Nat.sub_self, Nat.sub_self]
        · have hmap_0 : mapW (k + 1) idx = 0 := by
            dsimp only [mapW]
            have c1 : ¬ (idx < 2) := by omega
            have c2 : ¬ (idx < 2 + L) := by omega
            have c3 : ¬ (idx < 2 + 2 * L) := by omega
            have c4 : ¬ (idx < 2 + 2 * L + (k + 1)) := by omega
            simp only [c1, c2, c3, c4, ↓reduceIte]
          have h0lt : 0 < wX'.length := by rw [hlX']; omega
          have hnoneX : (wX ++ [bit])[idx]? = none := List.getElem?_eq_none (by simp [hlX]; omega)
          rw [hmap_0, List.getElem?_append_left h0lt, hnoneX]
          have h0 := heq (2 + 2 * L + k)
          have hmapk0 : mapW k (2 + 2 * L + k) = 0 := by
            dsimp only [mapW]
            have c1 : ¬ (2 + 2 * L + k < 2) := by omega
            have c2 : ¬ (2 + 2 * L + k < 2 + L) := by omega
            have c3 : ¬ (2 + 2 * L + k < 2 + 2 * L) := by omega
            have c4 : ¬ (2 + 2 * L + k < 2 + 2 * L + k) := by omega
            simp only [c1, c2, c3, c4, ↓reduceIte]
          have hnoneK : wX[2 + 2 * L + k]? = none := List.getElem?_eq_none (by rw [hlX])
          rw [hmapk0, hnoneK] at h0
          exact h0
  obtain ⟨hlXG, hlX'G, heqG⟩ := hsim G le_rfl
  set wXG := (List.range G).foldl stepX initX
  set wX'G := (List.range G).foldl stepX' initX'
  have hlen_step : ∀ (ws : List Bool) (g : ℕ), (stepX' ws g).length = ws.length + 1 :=
    fun ws g => by simp [stepX']
  have hget_step : ∀ (ws : List Bool) (g idx : ℕ), idx < ws.length → (stepX' ws g)[idx]? = ws[idx]? :=
    fun ws g idx hidx => by simp only [stepX']; exact List.getElem?_append_left hidx
  have hpad_pres : ∀ (t : ℕ),
      let wX't := (List.range (G + t)).foldl stepX' initX'
      wX't.length = 2 + 3 * L' + (G + t) ∧
      ∀ idx < 2 + 3 * L' + G, wX't[idx]? = wX'G[idx]? := by
    intro t
    induction t with
    | zero =>
      refine ⟨by simpa using hlX'G, fun _ _ => rfl⟩
    | succ t ih =>
      rcases ih with ⟨hlen_t, hpres_t⟩
      have hstep : (List.range (G + (t + 1))).foldl stepX' initX' =
          stepX' ((List.range (G + t)).foldl stepX' initX') (G + t) := by
        rw [show G + (t + 1) = (G + t) + 1 by omega, List.range_succ, List.foldl_append,
            List.foldl_cons, List.foldl_nil]
      rw [hstep]
      refine ⟨by rw [hlen_step, hlen_t]; omega, fun idx hidx => ?_⟩
      rw [hget_step _ _ _ (by rw [hlen_t]; omega)]
      exact hpres_t idx hidx
  obtain ⟨hlX'L, hpresL⟩ := hpad_pres (L - G)
  have hGL : G + (L - G) = L := Nat.add_sub_of_le hG_le
  rw [hGL] at hlX'L hpresL
  set wX'L := (List.range L).foldl stepX' initX'
  have hlastX : wXG.getLastD false = (wXG[1 + 2 * L + G]?).getD false :=
    getLastD_of_len wXG (1 + 2 * L + G) (by rw [hlXG]; omega)
  set out := wXG.getLastD false
  have houtIdx_lt : outIdx < 2 + 3 * L' + G :=
    mapW_lt L L' G (1 + 2 * L + G) hL_le_L'
  have hout_eq : (wX'L[outIdx]?).getD false = out := by
    rw [hpresL outIdx houtIdx_lt, hlastX]
    exact heqG (1 + 2 * L + G)
  -- Step L: NAND(out, out) = !out
  have hstepL : (List.range (L + 1)).foldl stepX' initX' = wX'L ++ [!out] := by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change stepX' wX'L L = wX'L ++ [!out]
    dsimp only [stepX']
    rw [hread_L.1, hread_L.2, hout_eq, Bool.and_self]
  -- Step L + 1: NAND(!out, !out) = out
  have hstepL1 : (List.range (L + 2)).foldl stepX' initX' = wX'L ++ [!out] ++ [out] := by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hstepL]
    dsimp only [stepX']
    rw [hread_L1.1, hread_L1.2]
    have htmp_read : ((wX'L ++ [!out])[tmpIdx]?).getD false = !out :=
      getElem_snoc_at_len wX'L (!out) tmpIdx hlX'L
    rw [htmp_read, Bool.and_self, Bool.not_not]
  change ((List.range (((shift x).drop (((shift x).takeWhile id).length + 1)).length /
      (2 * (((shift x).takeWhile id).length + 1)))).foldl _ initX').getLastD false = out
  rw [hbits_eval, hw'_eval, hG'_eval]
  change ((List.range (L + 2)).foldl stepX' initX').getLastD false = out
  rw [hstepL1, getLastD_snoc]

/-- `Π₂`-QCircuit (`∀ y₁ ∃ y₂, evalNAND x (y₁ ++ y₂)`) is not in `Σ₂ᵖ`. -/
def H1 : Prop :=
  let InSigma2 := fun (L : DecisionProblem) =>
    ∃ (p q : Polynomial ℕ) (V : List Bool × List Bool × List Bool → Bool),
      IsPolyTime V ∧ ∀ x : List Bool, L x = true ↔
        ∃ y : List Bool, y.length ≤ p.eval x.length ∧
          ∀ z : List Bool, z.length ≤ q.eval x.length → V (x, y, z) = true
  let evalNAND : List Bool → List Bool → Bool := fun x vars =>
    let w := (x.takeWhile id).length + 1
    let bits := x.drop w
    let read := fun start : ℕ =>
      ((bits.drop start).take w).foldl (fun j b => 2 * j + cond b 1 0) 0
    let wires := (List.range (bits.length / (2 * w))).foldl (fun (wires : List Bool) g =>
      let a := (wires[read (2 * w * g)]?).getD false
      let b := (wires[read (2 * w * g + w)]?).getD false
      wires ++ [!(a && b)]) (false :: true :: vars)
    wires.getLastD false
  let anyBits : ℕ → (List Bool → Bool) → Bool := fun m =>
    Nat.rec (motive := fun _ => (List Bool → Bool) → Bool)
      (fun f => f [])
      (fun _ ih f => ih (fun y => f (false :: y)) || ih (fun y => f (true :: y))) m
  let allBits : ℕ → (List Bool → Bool) → Bool := fun m =>
    Nat.rec (motive := fun _ => (List Bool → Bool) → Bool)
      (fun f => f [])
      (fun _ ih f => ih (fun y => f (false :: y)) && ih (fun y => f (true :: y))) m
  let quant : ℕ → Bool → ℕ → (List Bool → Bool) → Bool := fun k =>
    Nat.rec (motive := fun _ => Bool → ℕ → (List Bool → Bool) → Bool)
      (fun _ _ f => f [])
      (fun _ ih ex m f =>
        if ex then anyBits m (fun y => ih false m (fun rest => f (y ++ rest)))
        else allBits m (fun y => ih true m (fun rest => f (y ++ rest)))) k
  ¬ InSigma2 (fun x => quant 2 false x.length (evalNAND x))

/-- Polynomial-time composition of any `Σ₂ᵖ` verifier `V` with the explicit `Π₂ → Σ₃`
length-uniform wire-shifting NAND-circuit compiler `shift`. -/
def H2 : Prop :=
  let shift : List Bool → List Bool := fun x =>
    let L := x.length
    let w := (x.takeWhile id).length + 1
    let bits := x.drop w
    let G := bits.length / (2 * w)
    let w' := 2 * L + 10
    let L' := w' * (2 * L + 5)
    let read := fun start : ℕ =>
      ((bits.drop start).take w).foldl (fun j b => 2 * j + cond b 1 0) 0
    let mapW := fun (g idx : ℕ) =>
      if idx < 2 then idx
      else if idx < 2 + L then idx + L'
      else if idx < 2 + 2 * L then idx - L + 2 * L'
      else if idx < 2 + 2 * L + g then idx - 2 * L + 3 * L'
      else 0
    let enc := fun idx : ℕ =>
      (List.range w').map (fun i => idx.testBit (w' - 1 - i))
    let header := List.replicate (w' - 1) true ++ [false]
    let body := (List.range L).flatMap (fun g =>
      if g < G then
        enc (mapW g (read (2 * w * g))) ++ enc (mapW g (read (2 * w * g + w)))
      else enc 0 ++ enc 0)
    let outIdx := mapW G (1 + 2 * L + G)
    let tmpIdx := 2 + 3 * L' + L
    header ++ body ++ enc outIdx ++ enc outIdx ++ enc tmpIdx ++ enc tmpIdx
  ∀ V : List Bool × List Bool × List Bool → Bool, IsPolyTime V →
    IsPolyTime (fun t : List Bool × List Bool × List Bool => V (shift t.1, t.2.1, t.2.2))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R6_H2_R1_H2_R1_H2_R1.H2 := by
  intro hPi2 hShiftPoly
  refine ⟨3, ?_⟩
  dsimp only
  intro hSig3
  rcases hSig3 with ⟨p, q, V, hVpoly, hVspec⟩
  let evalNAND : List Bool → List Bool → Bool := fun x vars =>
    let w := (x.takeWhile id).length + 1
    let bits := x.drop w
    let read := fun start : ℕ =>
      ((bits.drop start).take w).foldl (fun j b => 2 * j + cond b 1 0) 0
    let wires := (List.range (bits.length / (2 * w))).foldl (fun (wires : List Bool) g =>
      let a := (wires[read (2 * w * g)]?).getD false
      let b := (wires[read (2 * w * g + w)]?).getD false
      wires ++ [!(a && b)]) (false :: true :: vars)
    wires.getLastD false
  let shift : List Bool → List Bool := fun x =>
    let L := x.length
    let w := (x.takeWhile id).length + 1
    let bits := x.drop w
    let G := bits.length / (2 * w)
    let w' := 2 * L + 10
    let L' := w' * (2 * L + 5)
    let read := fun start : ℕ =>
      ((bits.drop start).take w).foldl (fun j b => 2 * j + cond b 1 0) 0
    let mapW := fun (g idx : ℕ) =>
      if idx < 2 then idx
      else if idx < 2 + L then idx + L'
      else if idx < 2 + 2 * L then idx - L + 2 * L'
      else if idx < 2 + 2 * L + g then idx - 2 * L + 3 * L'
      else 0
    let enc := fun idx : ℕ =>
      (List.range w').map (fun i => idx.testBit (w' - 1 - i))
    let header := List.replicate (w' - 1) true ++ [false]
    let body := (List.range L).flatMap (fun g =>
      if g < G then
        enc (mapW g (read (2 * w * g))) ++ enc (mapW g (read (2 * w * g + w)))
      else enc 0 ++ enc 0)
    let outIdx := mapW G (1 + 2 * L + G)
    let tmpIdx := 2 + 3 * L' + L
    header ++ body ++ enc outIdx ++ enc outIdx ++ enc tmpIdx ++ enc tmpIdx
  apply hPi2
  let r : Polynomial ℕ := (Polynomial.C 2 * Polynomial.X + Polynomial.C 10) *
    (Polynomial.C 2 * Polynomial.X + Polynomial.C 5)
  refine ⟨p.comp r, q.comp r, fun t => V (shift t.1, t.2.1, t.2.2), hShiftPoly V hVpoly, ?_⟩
  intro x
  have hTransfer : ∀ (s : List Bool), s = shift x →
      ((Nat.rec (motive := fun _ => Bool → ℕ → (List Bool → Bool) → Bool)
          (fun _ _ f => f [])
          (fun _ ih ex m f =>
            if ex then
              Nat.rec (motive := fun _ => (List Bool → Bool) → Bool)
                (fun f => f [])
                (fun _ ih f => ih (fun y => f (false :: y)) || ih (fun y => f (true :: y))) m
                  (fun y => ih false m (fun rest => f (y ++ rest)))
            else
              Nat.rec (motive := fun _ => (List Bool → Bool) → Bool)
                (fun f => f [])
                (fun _ ih f => ih (fun y => f (false :: y)) && ih (fun y => f (true :: y))) m
                  (fun y => ih true m (fun rest => f (y ++ rest))))
          2 false x.length (evalNAND x) = true) ↔
        ∃ y : List Bool, y.length ≤ (p.comp r).eval x.length ∧
          ∀ z : List Bool, z.length ≤ (q.comp r).eval x.length → V (s, y, z) = true) := by
    intro s hs
    have hs_len : s.length = (2 * x.length + 10) * (2 * x.length + 5) := by
      rw [hs, shift_len x]
    have hr_eq : s.length = r.eval x.length := by
      rw [hs_len]; simp [r]
    have hp_eq : (p.comp r).eval x.length = p.eval s.length := by
      rw [Polynomial.eval_comp, hr_eq]
    have hq_eq : (q.comp r).eval x.length = q.eval s.length := by
      rw [Polynomial.eval_comp, hr_eq]
    have hQ_iff :
        (Nat.rec (motive := fun _ => Bool → ℕ → (List Bool → Bool) → Bool)
          (fun _ _ f => f [])
          (fun _ ih ex m f =>
            if ex then
              Nat.rec (motive := fun _ => (List Bool → Bool) → Bool)
                (fun f => f [])
                (fun _ ih f => ih (fun y => f (false :: y)) || ih (fun y => f (true :: y))) m
                  (fun y => ih false m (fun rest => f (y ++ rest)))
            else
              Nat.rec (motive := fun _ => (List Bool → Bool) → Bool)
                (fun f => f [])
                (fun _ ih f => ih (fun y => f (false :: y)) && ih (fun y => f (true :: y))) m
                  (fun y => ih true m (fun rest => f (y ++ rest))))
          2 false x.length (evalNAND x) = true) ↔
        (Nat.rec (motive := fun _ => Bool → ℕ → (List Bool → Bool) → Bool)
          (fun _ _ f => f [])
          (fun _ ih ex m f =>
            if ex then
              Nat.rec (motive := fun _ => (List Bool → Bool) → Bool)
                (fun f => f [])
                (fun _ ih f => ih (fun y => f (false :: y)) || ih (fun y => f (true :: y))) m
                  (fun y => ih false m (fun rest => f (y ++ rest)))
            else
              Nat.rec (motive := fun _ => (List Bool → Bool) → Bool)
                (fun f => f [])
                (fun _ ih f => ih (fun y => f (false :: y)) && ih (fun y => f (true :: y))) m
                  (fun y => ih true m (fun rest => f (y ++ rest))))
          3 true s.length (evalNAND s) = true) := by
      rw [quant2_false_iff, quant3_true_iff]
      have hL_le : x.length ≤ s.length := by rw [hs_len]; nlinarith
      have hev : ∀ y₀ y₁ y₂ : List Bool,
          y₀.length = s.length → y₁.length = s.length → y₂.length = s.length →
          evalNAND s (y₀ ++ y₁ ++ y₂) =
            evalNAND x (y₁.take x.length ++ y₂.take x.length) := by
        intro y₀ y₁ y₂ hy₀ hy₁ hy₂
        rw [hs] at hy₀ hy₁ hy₂ ⊢
        exact evalNAND_shift_eq evalNAND rfl shift rfl x y₀ y₁ y₂ hy₀ hy₁ hy₂
      constructor
      · intro h
        refine ⟨List.replicate s.length false, List.length_replicate, fun y₁ hy₁ => ?_⟩
        obtain ⟨z₂, hz₂, hval⟩ := h (y₁.take x.length) (by rw [List.length_take, hy₁, Nat.min_eq_left hL_le])
        let y₂ := z₂ ++ List.replicate (s.length - x.length) false
        have hy₂ : y₂.length = s.length := by simp [y₂, hz₂]; omega
        have hy₂_take : y₂.take x.length = z₂ := by simp [y₂, hz₂]
        refine ⟨y₂, hy₂, ?_⟩
        rw [← List.append_assoc, hev _ y₁ y₂ List.length_replicate hy₁ hy₂, hy₂_take]
        exact hval
      · rintro ⟨y₀, hy₀, h⟩ z₁ hz₁
        let y₁ := z₁ ++ List.replicate (s.length - x.length) false
        have hy₁ : y₁.length = s.length := by simp [y₁, hz₁]; omega
        have hy₁_take : y₁.take x.length = z₁ := by simp [y₁, hz₁]
        obtain ⟨y₂, hy₂, hval⟩ := h y₁ hy₁
        refine ⟨y₂.take x.length, by rw [List.length_take, hy₂, Nat.min_eq_left hL_le], ?_⟩
        rw [← List.append_assoc, hev y₀ y₁ y₂ hy₀ hy₁ hy₂, hy₁_take] at hval
        exact hval
    rw [hp_eq, hq_eq]
    exact hQ_iff.trans (hVspec s)
  exact hTransfer (shift x) rfl

end OMA.R_ComplexityTheory_P_ne_NP_R6_H2_R1_H2_R1_H2_R1_H2_R1
