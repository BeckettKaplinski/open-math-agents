import OMAReductions.R_exp_not_in_ppoly_R1
import Mathlib

open OMA.S_exp_not_in_ppoly

private theorem poly_le_add_two_pow (p : Polynomial ℕ) :
    ∃ k : ℕ, ∀ n : ℕ, p.eval n ≤ (n + 2) ^ k := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    obtain ⟨kp, hkp⟩ := ihp
    obtain ⟨kq, hkq⟩ := ihq
    refine ⟨max kp kq + 1, fun n => ?_⟩
    rw [Polynomial.eval_add]
    have h1 : p.eval n ≤ (n + 2) ^ max kp kq :=
      (hkp n).trans (Nat.pow_le_pow_right (by omega) (le_max_left kp kq))
    have h2 : q.eval n ≤ (n + 2) ^ max kp kq :=
      (hkq n).trans (Nat.pow_le_pow_right (by omega) (le_max_right kp kq))
    calc
      p.eval n + q.eval n ≤ 2 * (n + 2) ^ max kp kq := by omega
      _ ≤ (n + 2) * (n + 2) ^ max kp kq := Nat.mul_le_mul_right _ (by omega)
      _ = (n + 2) ^ (max kp kq + 1) := by rw [pow_succ']
  | monomial m a =>
    refine ⟨a + m, fun n => ?_⟩
    rw [Polynomial.eval_monomial, pow_add]
    have ha : a ≤ (n + 2) ^ a := by
      calc
        a ≤ 2 ^ a := (Nat.lt_two_pow_self (n := a)).le
        _ ≤ (n + 2) ^ a := Nat.pow_le_pow_left (by omega) a
    have hm : n ^ m ≤ (n + 2) ^ m := Nat.pow_le_pow_left (by omega) m
    exact Nat.mul_le_mul ha hm

private theorem evalGates_length {n : ℕ} (x : Fin n → Bool) (gs : List (Gate n)) (acc : List Bool) :
    (evalGates x gs acc).length = acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp [evalGates]
  | cons g rest ih =>
    simp [evalGates, ih]
    omega

private def clampGate {n : ℕ} (s : ℕ) : Gate n → Gate n
  | .const v => .const v
  | .input i => .input i
  | .not g => .not (min g s)
  | .and g₁ g₂ => .and (min g₁ s) (min g₂ s)
  | .or g₁ g₂ => .or (min g₁ s) (min g₂ s)

private theorem getD_min_eq {acc : List Bool} {s g : ℕ} (hlen : acc.length ≤ s) :
    acc.getD (min g s) false = acc.getD g false := by
  by_cases hg : g ≤ s
  · rw [Nat.min_eq_left hg]
  · rw [Nat.min_eq_right (by omega)]
    rw [List.getD_eq_default acc false (by omega), List.getD_eq_default acc false (by omega)]

private theorem evalGate_clamp {n : ℕ} (x : Fin n → Bool) (acc : List Bool) (s : ℕ)
    (hlen : acc.length ≤ s) (g : Gate n) :
    evalGate x acc (clampGate s g) = evalGate x acc g := by
  cases g with
  | const v => rfl
  | input i => rfl
  | not g =>
    dsimp only [clampGate, evalGate]
    rw [getD_min_eq hlen]
  | and g₁ g₂ =>
    dsimp only [clampGate, evalGate]
    rw [getD_min_eq hlen, getD_min_eq hlen]
  | or g₁ g₂ =>
    dsimp only [clampGate, evalGate]
    rw [getD_min_eq hlen, getD_min_eq hlen]

private theorem evalGates_clamp {n : ℕ} (x : Fin n → Bool) (gs : List (Gate n)) (acc : List Bool)
    (s : ℕ) (hlen : acc.length + gs.length ≤ s) :
    evalGates x (gs.map (clampGate s)) acc = evalGates x gs acc := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g rest ih =>
    simp only [List.map_cons, evalGates]
    rw [evalGate_clamp x acc s (by omega)]
    exact ih (acc ++ [evalGate x acc g]) (by simp only [List.length_append, List.length_singleton]; simp only [List.length_cons] at hlen; omega)

private theorem evalCircuit_clamp {n : ℕ} (s : ℕ) (C : BoolCircuit n) (hlen : C.gates.length ≤ s)
    (x : Fin n → Bool) :
    evalCircuit ⟨C.gates.map (clampGate s), min C.output s⟩ x = evalCircuit C x := by
  unfold evalCircuit
  rw [evalGates_clamp x C.gates [] s (by simpa using hlen)]
  apply getD_min_eq
  rw [evalGates_length]
  simpa using hlen

private abbrev GateCode (n s : ℕ) : Type :=
  Fin 6 × Fin (n + 1) × Fin (s + 1) × Fin (s + 1)

private abbrev CircuitCode (n s : ℕ) : Type :=
  Fin (s + 1) × (Fin s → GateCode n s) × Fin (s + 1)

private def decodeGate {n s : ℕ} (gc : GateCode n s) : Gate n :=
  match gc.1.val with
  | 0 => .const false
  | 1 => .const true
  | 2 => if h : gc.2.1.val < n then .input ⟨gc.2.1.val, h⟩ else .const false
  | 3 => .not gc.2.2.1.val
  | 4 => .and gc.2.2.1.val gc.2.2.2.val
  | _ => .or gc.2.2.1.val gc.2.2.2.val

private def decodeCircuit {n s : ℕ} (c : CircuitCode n s) : BoolCircuit n :=
  ⟨(List.finRange s).take c.1.val |>.map (fun i => decodeGate (c.2.1 i)), c.2.2.val⟩

private theorem encode_gate_exists {n s : ℕ} (g : Gate n) :
    ∃ gc : GateCode n s, decodeGate gc = clampGate s g := by
  cases g with
  | const v =>
    cases v
    · exact ⟨(0, 0, 0, 0), rfl⟩
    · exact ⟨(1, 0, 0, 0), rfl⟩
  | input i =>
    refine ⟨(2, ⟨i.val, by omega⟩, 0, 0), ?_⟩
    simp [decodeGate, clampGate, i.isLt]
  | not g =>
    exact ⟨(3, 0, ⟨min g s, by omega⟩, 0), rfl⟩
  | and g₁ g₂ =>
    exact ⟨(4, 0, ⟨min g₁ s, by omega⟩, ⟨min g₂ s, by omega⟩), rfl⟩
  | or g₁ g₂ =>
    exact ⟨(5, 0, ⟨min g₁ s, by omega⟩, ⟨min g₂ s, by omega⟩), rfl⟩

private theorem encode_circuit_exists {n s : ℕ} (C : BoolCircuit n) (hlen : C.gates.length ≤ s) :
    ∃ c : CircuitCode n s, ∀ x : Fin n → Bool, evalCircuit (decodeCircuit c) x = evalCircuit C x := by
  classical
  have hcode : ∀ i : Fin s, ∃ gc : GateCode n s,
      (hi : i.val < C.gates.length) → decodeGate gc = clampGate s (C.gates[i.val]) := by
    intro i
    by_cases hi : i.val < C.gates.length
    · obtain ⟨gc, hgc⟩ := encode_gate_exists (s := s) (C.gates[i.val])
      exact ⟨gc, fun _ => hgc⟩
    · exact ⟨(0, 0, 0, 0), fun h => absurd h hi⟩
  choose f hf using hcode
  let c : CircuitCode n s :=
    (⟨C.gates.length, by omega⟩, f, ⟨min C.output s, by omega⟩)
  refine ⟨c, fun x => ?_⟩
  have hgates : (decodeCircuit c).gates = C.gates.map (clampGate s) := by
    unfold decodeCircuit
    dsimp [c]
    apply List.ext_getElem
    · simp [Nat.min_eq_left hlen]
    · intro i hi₁ hi₂
      simp only [List.getElem_map, List.getElem_take, List.getElem_finRange] at hi₁ hi₂ ⊢
      have hi_lt : i < C.gates.length := by simpa using hi₂
      exact hf ⟨i, by omega⟩ hi_lt
  have hdec : decodeCircuit c = ⟨C.gates.map (clampGate s), min C.output s⟩ := by
    cases hd : decodeCircuit c with
    | mk gs out =>
      rw [hd] at hgates
      have hgs : gs = C.gates.map (clampGate s) := by simpa using hgates
      have hout : out = min C.output s := by
        simpa [decodeCircuit, c] using congrArg BoolCircuit.output hd.symm
      simp [hgs, hout]
  rw [hdec]
  exact evalCircuit_clamp s C hlen x

private theorem quad_lt_two_pow : ∀ m : ℕ, 4 ≤ m → 11 * m ^ 2 < 2 ^ (8 * m) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hpow : 2 ^ (8 * (m + 1)) = 256 * 2 ^ (8 * m) := by
      rw [show 8 * (m + 1) = 8 + 8 * m by ring, pow_add]
      norm_num
    rw [hpow]
    nlinarith

private theorem code_card_lt (k : ℕ) :
    let n := 2 ^ (8 * (k + 4))
    let s := (n + 2) ^ k
    Fintype.card (CircuitCode n s) < Fintype.card ((Fin n → Bool) → Bool) := by
  intro n s
  let m := k + 4
  have hm4 : 4 ≤ m := by omega
  have hcardL :
      Fintype.card (CircuitCode n s) = (s + 1) * (6 * (n + 1) * ((s + 1) * (s + 1))) ^ s * (s + 1) := by
    simp [CircuitCode, GateCode, mul_assoc]
  have hcardR : Fintype.card ((Fin n → Bool) → Bool) = 2 ^ (2 ^ n) := by
    simp
  rw [hcardL, hcardR]
  have hn_ge2 : 2 ≤ n := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (8 * m) := Nat.pow_le_pow_right (by decide) (by omega)
  have hnp2 : n + 2 ≤ 2 ^ (9 * m) := by
    calc
      n + 2 ≤ 2 * n := by omega
      _ = 2 ^ (8 * m + 1) := by rw [← pow_succ']
      _ ≤ 2 ^ (9 * m) := Nat.pow_le_pow_right (by decide) (by omega)
  have hs_le : s ≤ 2 ^ (9 * m ^ 2) := by
    calc
      s = (n + 2) ^ k := rfl
      _ ≤ (2 ^ (9 * m)) ^ k := Nat.pow_le_pow_left hnp2 k
      _ = 2 ^ (9 * m * k) := by rw [← pow_mul]
      _ ≤ 2 ^ (9 * m ^ 2) := Nat.pow_le_pow_right (by decide) (by dsimp [m]; nlinarith)
  have hs_pos : 1 ≤ s := Nat.one_le_pow _ _ (by omega)
  have hsp1_le : s + 1 ≤ 2 ^ (10 * m ^ 2) := by
    calc
      s + 1 ≤ 2 * s := by omega
      _ ≤ 2 * 2 ^ (9 * m ^ 2) := Nat.mul_le_mul_left 2 hs_le
      _ = 2 ^ (9 * m ^ 2 + 1) := by rw [← pow_succ']
      _ ≤ 2 ^ (10 * m ^ 2) := Nat.pow_le_pow_right (by decide) (by nlinarith)
  have h6np1_le : 6 * (n + 1) ≤ 2 ^ (10 * m ^ 2) := by
    calc
      6 * (n + 1) ≤ 8 * (n + 2) := by omega
      _ = 2 ^ 3 * (n + 2) := by norm_num
      _ ≤ 2 ^ 3 * 2 ^ (9 * m) := Nat.mul_le_mul_left _ hnp2
      _ = 2 ^ (9 * m + 3) := by rw [← pow_add]; ring_nf
      _ ≤ 2 ^ (10 * m ^ 2) := Nat.pow_le_pow_right (by decide) (by nlinarith)
  have hgate_le : 6 * (n + 1) * ((s + 1) * (s + 1)) ≤ 2 ^ (30 * m ^ 2) := by
    calc
      6 * (n + 1) * ((s + 1) * (s + 1))
          ≤ 2 ^ (10 * m ^ 2) * (2 ^ (10 * m ^ 2) * 2 ^ (10 * m ^ 2)) :=
            Nat.mul_le_mul h6np1_le (Nat.mul_le_mul hsp1_le hsp1_le)
      _ = 2 ^ (30 * m ^ 2) := by rw [← pow_add, ← pow_add]; ring_nf
  have htot_le :
      (s + 1) * (6 * (n + 1) * ((s + 1) * (s + 1))) ^ s * (s + 1) ≤ 2 ^ (50 * m ^ 2 * s) := by
    calc
      (s + 1) * (6 * (n + 1) * ((s + 1) * (s + 1))) ^ s * (s + 1)
          ≤ 2 ^ (10 * m ^ 2) * (2 ^ (30 * m ^ 2)) ^ s * 2 ^ (10 * m ^ 2) :=
            Nat.mul_le_mul (Nat.mul_le_mul hsp1_le (Nat.pow_le_pow_left hgate_le s)) hsp1_le
      _ = 2 ^ (10 * m ^ 2 + 30 * m ^ 2 * s + 10 * m ^ 2) := by
            rw [← pow_mul, ← pow_add, ← pow_add]
      _ ≤ 2 ^ (50 * m ^ 2 * s) := Nat.pow_le_pow_right (by decide) (by nlinarith)
  have h50_le : 50 * m ^ 2 ≤ 2 ^ (2 * m ^ 2) := by
    have h1 : m ^ 2 ≤ 2 ^ (m ^ 2) := (Nat.lt_two_pow_self (n := m ^ 2)).le
    have h2 : 50 ≤ 2 ^ (m ^ 2) := by
      calc
        50 ≤ 2 ^ 6 := by norm_num
        _ ≤ 2 ^ (m ^ 2) := Nat.pow_le_pow_right (by decide) (by nlinarith)
    calc
      50 * m ^ 2 ≤ 2 ^ (m ^ 2) * 2 ^ (m ^ 2) := Nat.mul_le_mul h2 h1
      _ = 2 ^ (2 * m ^ 2) := by rw [← pow_add]; ring_nf
  have hexp_le : 50 * m ^ 2 * s ≤ 2 ^ (11 * m ^ 2) := by
    calc
      50 * m ^ 2 * s ≤ 2 ^ (2 * m ^ 2) * 2 ^ (9 * m ^ 2) := Nat.mul_le_mul h50_le hs_le
      _ = 2 ^ (11 * m ^ 2) := by rw [← pow_add]; ring_nf
  have hexp_lt : 2 ^ (11 * m ^ 2) < 2 ^ n :=
    Nat.pow_lt_pow_right (by decide) (quad_lt_two_pow m hm4)
  exact lt_of_le_of_lt htot_le (Nat.pow_lt_pow_right (by decide) (lt_of_le_of_lt hexp_le hexp_lt))

private theorem exists_hard_func (k : ℕ) :
    let n := 2 ^ (8 * (k + 4))
    ∃ f : (Fin n → Bool) → Bool,
      ∀ C : BoolCircuit n, C.gates.length ≤ (n + 2) ^ k → ∃ x : Fin n → Bool, evalCircuit C x ≠ f x := by
  intro n
  let s := (n + 2) ^ k
  by_contra h
  push Not at h
  have hsurj : Function.Surjective (fun c : CircuitCode n s => evalCircuit (decodeCircuit c)) := by
    intro f
    obtain ⟨C, hlen, heval⟩ := h f
    obtain ⟨c, hc⟩ := encode_circuit_exists C hlen
    refine ⟨c, ?_⟩
    funext x
    dsimp only
    rw [hc x, heval x]
  have hle := Fintype.card_le_of_surjective _ hsurj
  exact (not_le_of_gt (code_card_lt k)) hle

private theorem getD_ofFn_bool {n : ℕ} (x : Fin n → Bool) :
    (fun i : Fin n => (List.ofFn x).getD i.val false) = x := by
  funext i
  simp

private def hardLen (k : ℕ) : ℕ := 2 ^ (8 * (k + 4))

private theorem hardLen_inj : Function.Injective hardLen := by
  intro a b hab
  unfold hardLen at hab
  have h := Nat.pow_right_injective (by decide : 1 < 2) hab
  omega

private theorem exists_hard_list (k : ℕ) :
    ∃ g : List Bool → Bool,
      ∀ C : BoolCircuit (hardLen k),
        C.gates.length ≤ (hardLen k + 2) ^ k →
        ∃ x : Fin (hardLen k) → Bool, evalCircuit C x ≠ g (List.ofFn x) := by
  have hfun :
      ∀ (n : ℕ),
        (∃ f : (Fin n → Bool) → Bool,
          ∀ C : BoolCircuit n, C.gates.length ≤ (n + 2) ^ k →
            ∃ x : Fin n → Bool, evalCircuit C x ≠ f x) →
        ∃ g : List Bool → Bool,
          ∀ C : BoolCircuit n, C.gates.length ≤ (n + 2) ^ k →
            ∃ x : Fin n → Bool, evalCircuit C x ≠ g (List.ofFn x) := by
    rintro n ⟨f, hf⟩
    refine ⟨fun xs => f (fun i => xs.getD i.val false), fun C hC => ?_⟩
    obtain ⟨x, hx⟩ := hf C hC
    refine ⟨x, ?_⟩
    simpa only [getD_ofFn_bool] using hx
  have hk : ∃ f : (Fin (hardLen k) → Bool) → Bool,
      ∀ C : BoolCircuit (hardLen k), C.gates.length ≤ (hardLen k + 2) ^ k →
        ∃ x : Fin (hardLen k) → Bool, evalCircuit C x ≠ f x := by
    unfold hardLen
    exact exists_hard_func k
  exact hfun (hardLen k) hk

theorem OMA.solution : OMA.R_exp_not_in_ppoly_R1.H1 := by
  refine ⟨?_, poly_le_add_two_pow⟩
  classical
  choose hard hhard using exists_hard_list
  let L : List Bool → Bool := fun xs =>
    if h : ∃ k : ℕ, xs.length = hardLen k then
      hard (Classical.choose h) xs
    else
      false
  refine ⟨L, ?_⟩
  rintro ⟨p, hp⟩
  obtain ⟨k, hk⟩ := poly_le_add_two_pow p
  obtain ⟨C, hlen, heval⟩ := hp (hardLen k)
  obtain ⟨x, hx⟩ := hhard k C (hlen.trans (hk (hardLen k)))
  apply hx
  rw [heval x]
  have hex : ∃ t : ℕ, (List.ofFn x).length = hardLen t := ⟨k, List.length_ofFn⟩
  have ht : Classical.choose hex = k :=
    hardLen_inj ((List.length_ofFn.symm.trans (Classical.choose_spec hex)).symm)
  dsimp only [L]
  rw [dif_pos hex, ht]
