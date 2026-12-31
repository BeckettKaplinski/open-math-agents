import OMAReductions.R_Erdos375_erdos_375_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
All composite blocks in the requested interval use the same rule
for distinct prime representatives. In the gap (2179,2203), 2184 and
2197 have the same largest prime factor. Use 7 at 2184.
-/

open Finset
namespace GapRepresentatives

-- Strip small factors. The certificate checks the final divisor directly.
private def strip : ℕ → ℕ → ℕ
  | 0, x => x
  | n+1, x =>
    let p := x.minFac
    if p = x then p else strip n (x / p)

def pick (x : ℕ) : ℕ := if x = 2184 then 7 else strip 12 x

private def row : ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => false
  | fuel+1, x, used =>
    if x.minFac = x then true
    else
      let p := pick x
      decide (2 ≤ p ∧ p.minFac = p ∧ x % p = 0 ∧ p ∉ used) &&
        row fuel (x+1) (p::used)

private theorem sound (fuel x : ℕ) (used : List ℕ)
    (ok : row fuel x used = true) (lo : 2 ≤ x) (k : ℕ)
    (gap : ∀ i < k, ¬ (x+i).Prime) :
    (∀ i < k, (pick (x+i)).Prime ∧ pick (x+i) ∣ x+i ∧ pick (x+i) ∉ used) ∧
    ∀ i < k, ∀ j < k, pick (x+i) = pick (x+j) → i = j := by
  induction fuel generalizing x used k with
  | zero => contradiction
  | succ fuel ih =>
    cases k with
    | zero => simp
    | succ k =>
      have hne : x.minFac ≠ x := by
        intro e
        exact gap 0 (Nat.zero_lt_succ k) (Nat.prime_def_minFac.mpr ⟨lo,e⟩)
      rw [row,if_neg hne] at ok
      obtain ⟨⟨hp,hm,hd,hu⟩,ht⟩ := (show
          (2 ≤ pick x ∧ (pick x).minFac = pick x ∧ x % pick x = 0 ∧ pick x ∉ used) ∧
          row fuel (x+1) (pick x :: used) = true by
        simpa only [Bool.and_eq_true,decide_eq_true_eq] using ok)
      have next : ∀ i < k, ¬ (x+1+i).Prime := by
        intro i hi
        rw [show x+1+i=x+(i+1) by omega]
        exact gap _ (Nat.succ_lt_succ hi)
      obtain ⟨good,inj⟩ := ih (x+1) (pick x::used) ht (by omega) k next
      have neq (i : ℕ) (hi : i < k) : pick (x+(i+1)) ≠ pick x := by
        rw [show x+(i+1) = x+1+i by omega]
        exact fun h => (good i hi).2.2 (List.mem_cons.mpr (.inl h))
      constructor
      · rintro (_ | i) hi
        · exact ⟨Nat.prime_def_minFac.mpr ⟨hp,hm⟩,Nat.dvd_of_mod_eq_zero hd,hu⟩
        rw [show x+i.succ=x+1+i by omega]
        have h := good i (by omega)
        exact ⟨h.1,h.2.1,fun he => h.2.2 (List.mem_cons.mpr (.inr he))⟩
      rintro (_ | i) hi (_ | j) hj he
      · rfl
      · exact False.elim (neq j (by omega) he.symm)
      · exact False.elim (neq i (by omega) he)
      rw [show x+i.succ=x+1+i by omega,show x+j.succ=x+1+j by omega] at he
      exact congrArg Nat.succ (inj i (by omega) j (by omega) he)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
private theorem finite_check :
    (List.range' 1206 1204).all (fun x => row 34 x []) = true := by
  decide +kernel

theorem representatives {n k : ℕ} (hn : 1204 < n) (hu : n ≤ 2408)
    (gap : ∀ i < k, ¬ (n+i+1).Prime) :
    (∀ i < k, (pick (n+i+1)).Prime ∧ pick (n+i+1) ∣ n+i+1) ∧
    ∀ i < k, ∀ j < k, pick (n+i+1) = pick (n+j+1) → i = j := by
  have ok := List.all_eq_true.mp finite_check (n+1) (List.mem_range'_1.mpr (by omega))
  have plus (i : ℕ) : n+1+i = n+i+1 := by omega
  have aux := sound 34 (n+1) [] ok (by omega) k (by simpa only [plus] using gap)
  simp only [plus] at aux
  exact ⟨fun i hi => ⟨(aux.1 i hi).1,(aux.1 i hi).2.1⟩,aux.2⟩

theorem bound {n k : ℕ} (hn : 1204 < n) (hu : n ≤ 2408)
    (gap : ∀ i < k, ¬ (n+i+1).Prime) {a D : ℕ} (hl : a+D < k)
    (P : Finset ℕ) :
    ((Icc a (a+D)).filter (fun i => (n+i+1).primeFactors ⊆ P)).card ≤ P.card := by
  obtain ⟨good,inj⟩ := representatives hn hu gap
  refine card_le_card_of_injOn (fun i => pick (n+i+1)) ?_ ?_
  · intro i hi
    obtain ⟨hm,hs⟩ := mem_filter.mp hi
    have hk := (mem_Icc.mp hm).2.trans_lt hl
    exact hs (Nat.mem_primeFactors.mpr ⟨(good i hk).1,(good i hk).2,by omega⟩)
  intro i hi j hj he
  exact inj i ((mem_Icc.mp (mem_filter.mp hi).1).2.trans_lt hl)
    j ((mem_Icc.mp (mem_filter.mp hj).1).2.trans_lt hl) he

end GapRepresentatives

theorem OMA.solution : OMA.R_Erdos375_erdos_375_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn hu k _ _ gap a D hD P _ _ _ _
  exact GapRepresentatives.bound hn hu gap hD P
