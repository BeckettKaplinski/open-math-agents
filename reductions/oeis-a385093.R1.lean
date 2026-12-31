import OMAStatements.S_oeis_a385093

-- Reduction oeis-a385093.R1 of A385093: Primes preceded and followed by gaps whose quotient (value greater or equal to 1) is greater than 2 and less than 3.
-- Credit: @Rahpaka
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a385093_R1

open Filter Finset
open scoped Topology

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3301b4aad2e73f38eda1e35db40dc238aaca991f/reductions/oeis-a383652.R1.lean#L126-L142 (via LTS Wiki)
private theorem nth_density (S : ℕ → Prop) [DecidablePred S] {d : ℝ} (hd : 0 < d)
    (h : Tendsto (fun x : ℕ => (Nat.count S (x + 1) : ℝ) / Nat.primeCounting x) atTop (𝓝 d)) :
    Tendsto (fun n : ℕ => (n : ℝ) / Nat.primeCounting (Nat.nth S (n - 1))) atTop (𝓝 d) := by
  have hInf : {p | S p}.Infinite := by
    intro hfin
    have hup := (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) (hfin.toFinset.card : ℝ)).comp
      Nat.tendsto_primeCounting
    have hu (x : ℕ) : (Nat.count S (x + 1) : ℝ) / Nat.primeCounting x ≤
        (hfin.toFinset.card : ℝ) / Nat.primeCounting x :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.count_le_card hfin (x + 1)) (Nat.cast_nonneg _)
    exact (not_le_of_gt hd) (le_of_tendsto_of_tendsto' h hup hu)
  have ha : Tendsto (fun n : ℕ => Nat.nth S (n - 1)) atTop atTop :=
    (Nat.nth_strictMono hInf).tendsto_atTop.comp (tendsto_sub_atTop_nat 1)
  refine (h.comp ha).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  dsimp only [Function.comp_apply]
  rw [Nat.count_nth_succ_of_infinite hInf, Nat.sub_add_cancel hn]

open OMA.S_oeis_a385093
open scoped Classical

/-- Both gaps are positive, with a harmless tied pair when there is no triple. -/
lemma identify (p : ℕ) (hp : p.Prime) :
    let W := fun p : ℕ =>
    if h : ∃ w : ℕ × ℕ, w.1 < p ∧ p < w.2 ∧ w.2 < 2*p ∧ w.1.Prime ∧ w.2.Prime ∧
        (∀ m ∈ Ioo w.1 p, ¬ m.Prime) ∧ (∀ m ∈ Ioo p w.2, ¬ m.Prime) then
      (p - h.choose.1, h.choose.2 - p)
    else (1,1)
    let u := (W p).1
    let v := (W p).2
    0 < u ∧ 0 < v ∧ (P p ↔ 2 * min u v < max u v ∧ max u v < 3 * min u v) := by
  let T := fun w : ℕ × ℕ => w.1 < p ∧ p < w.2 ∧ w.2 < 2*p ∧ w.1.Prime ∧ w.2.Prime ∧
        (∀ m ∈ Ioo w.1 p, ¬ m.Prime) ∧ (∀ m ∈ Ioo p w.2, ¬ m.Prime)
  have uniq (a b : ℕ × ℕ) (ha : T a) (hb : T b) : a = b := by
    apply Prod.ext
    · rcases lt_trichotomy a.1 b.1 with h|h|h
      · exact False.elim (ha.2.2.2.2.2.1 b.1 (mem_Ioo.mpr ⟨h,hb.1⟩) hb.2.2.2.1)
      · exact h
      · exact False.elim (hb.2.2.2.2.2.1 a.1 (mem_Ioo.mpr ⟨h,ha.1⟩) ha.2.2.2.1)
    · rcases lt_trichotomy a.2 b.2 with h|h|h
      · exact False.elim (hb.2.2.2.2.2.2 a.2 (mem_Ioo.mpr ⟨ha.2.1,h⟩) ha.2.2.2.2.1)
      · exact h
      · exact False.elim (ha.2.2.2.2.2.2 b.2 (mem_Ioo.mpr ⟨hb.2.1,h⟩) hb.2.2.2.2.1)
  have eq : P p ↔ ∃ w, T w ∧ 2 * min (p-w.1) (w.2-p) < max (p-w.1) (w.2-p) ∧
      max (p-w.1) (w.2-p) < 3 * min (p-w.1) (w.2-p) := by
    constructor
    · rintro ⟨_,q,_,r,hr,hq',hr',hl,hh,h1,h2,hm⟩
      exact ⟨(q,r),⟨hl,hh,mem_range.mp hr,hq',hr',h1,h2⟩,hm⟩
    · rintro ⟨⟨q,r⟩,⟨hl,hh,hr,hq',hr',h1,h2⟩,hm⟩
      exact ⟨hp,q,mem_range.mpr hl,r,mem_range.mpr hr,hq',hr',hl,hh,h1,h2,hm⟩
  dsimp only
  by_cases ht : ∃ w, T w
  · rw [dif_pos ht]
    have hc := ht.choose_spec
    refine ⟨Nat.sub_pos_of_lt hc.1,Nat.sub_pos_of_lt hc.2.1,?_⟩
    rw [eq]
    constructor
    · rintro ⟨w,hw,hm⟩
      rwa [uniq _ _ hc hw]
    · exact fun h => ⟨_,hc,h⟩
  · rw [dif_neg ht]
    have hnp : ¬ P p := fun h => (eq.mp h).elim (fun w h => ht ⟨w,h.1⟩)
    simp [hnp]

/- The strict ratio window as two scaling errors and three boundary corrections. -/
set_option maxHeartbeats 1200000 in
lemma window (w : ℕ × ℕ) (hu : 0 < w.1) (hv : 0 < w.2) :
    let E := fun (j : ℕ) (w : ℕ × ℕ) => if j*min w.1 w.2 = max w.1 w.2 then (1:ℝ) else 0
    let T := fun (a b : ℕ) (w : ℕ × ℕ) =>
    (if b*min w.1 w.2 < a*(w.1+w.2) then (1:ℝ) else 0) +
    (if b*max w.1 w.2 < a*(w.1+w.2) then (1:ℝ) else 0)
    let D := fun (a b : ℕ) (w : ℕ × ℕ) => 2*T a (2*b) w - T a b w
    6 * (if 2*min w.1 w.2 < max w.1 w.2 ∧ max w.1 w.2 < 3*min w.1 w.2 then (1:ℝ) else 0) =
      1 + 2*D 2 3 w - 3*D 1 2 w + 3*E 1 w - 2*E 2 w - 6*E 3 w := by
  dsimp only
  split_ifs <;> first | omega | norm_num

/-- Exact-ratio prime triples are negligible for the three boundary ratios. -/
def H1 : Prop :=
  let W := fun p : ℕ =>
    if h : ∃ w : ℕ × ℕ, w.1 < p ∧ p < w.2 ∧ w.2 < 2*p ∧ w.1.Prime ∧ w.2.Prime ∧
        (∀ m ∈ Ioo w.1 p, ¬ m.Prime) ∧ (∀ m ∈ Ioo p w.2, ¬ m.Prime) then
      (p - h.choose.1, h.choose.2 - p)
    else (1,1)
  let E := fun (j : ℕ) (w : ℕ × ℕ) => if j*min w.1 w.2 = max w.1 w.2 then (1:ℝ) else 0
  ∀ j : ℕ, 1 ≤ j → j ≤ 3 → Tendsto (fun n : ℕ =>
    (∑ p ∈ (range (n+1)).filter Nat.Prime, E j (W p)) / (Nat.primeCounting n : ℝ))
    atTop (𝓝 0)

/-- Count both oriented gap shares below a/b. Halving that threshold halves
the asymptotic count, tested only at 1/2 and 2/3. -/
def H2 : Prop :=
  let W := fun p : ℕ =>
    if h : ∃ w : ℕ × ℕ, w.1 < p ∧ p < w.2 ∧ w.2 < 2*p ∧ w.1.Prime ∧ w.2.Prime ∧
        (∀ m ∈ Ioo w.1 p, ¬ m.Prime) ∧ (∀ m ∈ Ioo p w.2, ¬ m.Prime) then
      (p - h.choose.1, h.choose.2 - p)
    else (1,1)
  let T := fun (a b : ℕ) (w : ℕ × ℕ) =>
    (if b*min w.1 w.2 < a*(w.1+w.2) then (1:ℝ) else 0) +
    (if b*max w.1 w.2 < a*(w.1+w.2) then (1:ℝ) else 0)
  let D := fun (a b : ℕ) (w : ℕ × ℕ) => 2*T a (2*b) w - T a b w
  ∀ a b : ℕ, (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) → Tendsto (fun n : ℕ =>
    (∑ p ∈ (range (n+1)).filter Nat.Prime, D a b (W p)) / (Nat.primeCounting n : ℝ))
    atTop (𝓝 0)

set_option maxHeartbeats 900000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a385093.main := by
  intro h₁ h₂
  let W := fun p : ℕ =>
    if h : ∃ w : ℕ × ℕ, w.1 < p ∧ p < w.2 ∧ w.2 < 2*p ∧ w.1.Prime ∧ w.2.Prime ∧
        (∀ m ∈ Ioo w.1 p, ¬ m.Prime) ∧ (∀ m ∈ Ioo p w.2, ¬ m.Prime) then
      (p - h.choose.1, h.choose.2 - p)
    else (1,1)
  let E := fun (j : ℕ) (w : ℕ × ℕ) => if j*min w.1 w.2 = max w.1 w.2 then (1:ℝ) else 0
  let T := fun (a b : ℕ) (w : ℕ × ℕ) =>
    (if b*min w.1 w.2 < a*(w.1+w.2) then (1:ℝ) else 0) +
    (if b*max w.1 w.2 < a*(w.1+w.2) then (1:ℝ) else 0)
  let D := fun (a b : ℕ) (w : ℕ × ℕ) => 2*T a (2*b) w - T a b w
  let S := fun n : ℕ => (range (n+1)).filter Nat.Prime
  let A := fun (f : ℕ × ℕ → ℝ) (n : ℕ) =>
    (∑ p ∈ S n, f (W p)) / (Nat.primeCounting n : ℝ)
  have hE (j : ℕ) (hl : 1 ≤ j) (hu : j ≤ 3) : Tendsto (A (E j)) atTop (𝓝 0) := h₁ j hl hu
  have hD (a b : ℕ) (h : (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3)) :
      Tendsto (A (D a b)) atTop (𝓝 0) := h₂ a b h
  have eq (n : ℕ) :
      6 * (Nat.count P (n+1) : ℝ) = (Nat.primeCounting n : ℝ) +
        2 * (∑ p ∈ S n, D 2 3 (W p)) - 3 * (∑ p ∈ S n, D 1 2 (W p)) +
        3 * (∑ p ∈ S n, E 1 (W p)) - 2 * (∑ p ∈ S n, E 2 (W p)) -
        6 * (∑ p ∈ S n, E 3 (W p)) := by
    have he : (range (n+1)).filter P = (S n).filter P := by
      ext p
      simp only [S, mem_filter]
      exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.2⟩, fun h => ⟨h.1.1,h.2⟩⟩
    have hc : (Nat.primeCounting n : ℝ) = ∑ _p ∈ S n, (1 : ℝ) := by
      simp [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range, S]
    rw [Nat.count_eq_card_filter_range, he, natCast_card_filter, hc]
    simp only [Finset.mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro p hp
    obtain ⟨hu,hv,hp'⟩ := identify p (mem_filter.mp hp).2
    rw [if_congr hp' rfl rfl]
    exact window (W p) hu hv
  apply nth_density P (by norm_num : (0:ℝ) < 1/6)
  have l₁ := (tendsto_const_nhds (x := (1:ℝ))).add ((hD 2 3 (by decide)).const_mul 2)
  have l₂ := l₁.sub ((hD 1 2 (by decide)).const_mul 3)
  have l₃ := l₂.add ((hE 1 (by decide) (by decide)).const_mul 3)
  have l₄ := l₃.sub ((hE 2 (by decide) (by decide)).const_mul 2)
  have l := (l₄.sub ((hE 3 (by decide) (by decide)).const_mul 6)).div_const 6
  simp only [mul_zero, add_zero, sub_zero] at l
  apply l.congr'
  filter_upwards [Nat.tendsto_primeCounting.eventually (eventually_ge_atTop 1)] with n hn
  have hn' : (Nat.primeCounting n : ℝ) ≠ 0 :=
    by exact_mod_cast (show Nat.primeCounting n ≠ 0 by omega)
  dsimp only [A]
  field_simp
  linarith [eq n]

end OMA.R_oeis_a385093_R1
