import OMAStatements.S_oeis_a340525_c2

namespace Row
open Finset OMA.S_oeis_a340525_c2

variable {n k : ℕ}

private def rest (x : Mark n) := x.1.parts - Multiset.replicate x.2.2 x.2.1
private def core (x : Mark n) := (rest x).filter (· ≠ 1)
private def mass (x : Mark n) := x.2.2 * x.2.1

private lemma marked (x : Mark n) :
    x ∈ marks n ↔ x.2.1 ∈ x.1.parts ∧ 1 ≤ x.2.2 ∧ x.2.2 ≤ x.1.parts.count x.2.1 := by
  simp [marks]

private lemma mass_pos {x : Mark n} (h : x ∈ marks n) : 0 < mass x :=
  Nat.mul_pos (marked x |>.mp h).2.1 (x.1.parts_pos ((marked x).mp h).1)

private lemma splitParts {x : Mark n} (h : x ∈ marks n) :
    core x + Multiset.replicate ((rest x).count 1) 1 +
      Multiset.replicate x.2.2 x.2.1 = x.1.parts := by
  have hd : Multiset.replicate x.2.2 x.2.1 ≤ x.1.parts := by
    refine Multiset.le_iff_count.mpr fun a => ?_
    by_cases e : a = x.2.1
    · subst a
      simpa using ((marked x).mp h).2.2
    · simp [Multiset.count_replicate, Ne.symm e]
  have he : core x + Multiset.replicate ((rest x).count 1) 1 = rest x := by
    have hf := Multiset.filter_add_not (Eq 1) (rest x)
    rw [Multiset.filter_eq] at hf
    simpa only [core, ne_eq, eq_comm (a := 1), add_comm] using hf
  rw [he]
  exact Multiset.sub_add_cancel hd

private lemma weight {x : Mark n} (h : x ∈ marks n) :
    (core x).sum + (rest x).count 1 + mass x = n := by
  have e := congrArg Multiset.sum (splitParts h)
  simpa [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mass, x.1.parts_sum] using e

private lemma total (n : ℕ) : (marks n).card = A006128 n := by
  unfold marks A006128
  rw [card_sigma]
  refine sum_congr rfl fun p _ => ?_
  rw [card_sigma]
  simp [Nat.card_Icc]

private def rowData (n k : ℕ) :=
  (Icc 1 (n - k + 1)).sigma fun m =>
    m.divisors ×ˢ ((univ : Finset (Nat.Partition (k - 1))).filter fun q => 1 ∉ q.parts)

private def pack (x : Mark n) (h : x ∈ (marks n).filter fun x => column x = k) :
    Σ _ : ℕ, ℕ × Nat.Partition (k - 1) :=
  ⟨mass x, x.2.1, ⟨core x, by
    intro i hi
    apply x.1.parts_pos
    rw [← splitParts (mem_filter.mp h).1]
    exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl hi))), by
    have hc : (core x).sum + 1 = k := (mem_filter.mp h).2
    omega⟩⟩

private lemma pack_mem (x : Mark n) (h : x ∈ (marks n).filter fun x => column x = k) :
    pack x h ∈ rowData n k := by
  have hx := (mem_filter.mp h).1
  have hc : (core x).sum + 1 = k := (mem_filter.mp h).2
  have hw := weight hx
  have hp := mass_pos hx
  refine mem_sigma.mpr ⟨mem_Icc.mpr ⟨hp, ?_⟩, mem_product.mpr
    ⟨Nat.mem_divisors.mpr ⟨dvd_mul_left _ _, hp.ne'⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩⟩
  · change mass x ≤ n - k + 1
    omega
  · change 1 ∉ core x
    simp [core]

private lemma pack_inj (x : Mark n) (hx : x ∈ (marks n).filter fun x => column x = k)
    (y : Mark n) (hy : y ∈ (marks n).filter fun y => column y = k)
    (e : pack x hx = pack y hy) : x = y := by
  have em : mass x = mass y := congrArg Sigma.fst e
  have ed : x.2.1 = y.2.1 := congrArg (fun z => z.2.1) e
  have ec : core x = core y := congrArg (fun z => z.2.2.parts) e
  have h := (mem_filter.mp hx).1
  have g := (mem_filter.mp hy).1
  have er : x.2.2 = y.2.2 := by
    unfold mass at em
    rw [ed] at em
    exact Nat.eq_of_mul_eq_mul_right (y.1.parts_pos ((marked y).mp g).1) em
  have eo : (rest x).count 1 = (rest y).count 1 := by
    have a := weight h
    rw [ec, em] at a
    have b := weight g
    omega
  have ep : x.1 = y.1 := by
    apply Nat.Partition.ext
    rw [← splitParts h, ← splitParts g, ec, eo, ed, er]
  exact Sigma.ext ep (heq_of_eq (Sigma.ext ed (heq_of_eq er)))

private lemma pack_surj (hk : k ∈ Icc 1 n) (b) (hb : b ∈ rowData n k) :
    ∃ x, ∃ h : x ∈ (marks n).filter fun x => column x = k, pack x h = b := by
  rcases b with ⟨m, d, q⟩
  simp only [rowData, mem_sigma, mem_Icc, mem_product, Nat.mem_divisors,
    mem_filter, mem_univ, true_and] at hb
  obtain ⟨⟨hm, hmax⟩, ⟨hd, _⟩, hq⟩ := hb
  have hdpos := Nat.pos_of_dvd_of_pos hd hm
  have hr := Nat.div_pos (Nat.le_of_dvd hm hd) hdpos
  have hmul := Nat.div_mul_cancel hd
  let ones := Multiset.replicate (n - k + 1 - m) 1
  let extra := Multiset.replicate (m / d) d
  let p : Nat.Partition n := ⟨q.parts + ones + extra, by
    intro i hi
    simp only [ones, extra, Multiset.mem_add, Multiset.mem_replicate] at hi
    rcases hi with (hi | ⟨_, rfl⟩) | ⟨_, rfl⟩
    · exact q.parts_pos hi
    · decide
    · exact hdpos, by
    simp only [ones, extra, Multiset.sum_add, Multiset.sum_replicate,
      smul_eq_mul, mul_one, q.parts_sum, hmul]
    have := mem_Icc.mp hk
    omega⟩
  let x : Mark n := ⟨p, d, m / d⟩
  have hx : x ∈ marks n := by
    rw [marked]
    change d ∈ q.parts + ones + extra ∧ 1 ≤ m / d ∧ m / d ≤ (q.parts + ones + extra).count d
    refine ⟨Multiset.mem_add.mpr (.inr (Multiset.mem_replicate.mpr ⟨hr.ne', rfl⟩)), hr, ?_⟩
    simp [extra, Multiset.count_add]
  have hre : rest x = q.parts + ones := by
    change q.parts + ones + extra - extra = q.parts + ones
    exact add_right_cancel (Multiset.sub_add_cancel (Multiset.le_add_left _ _))
  have hc : core x = q.parts := by
    have ho : ones.filter (· ≠ 1) = 0 := by
      apply Multiset.filter_eq_nil.mpr
      intro a ha
      exact not_not.mpr (Multiset.mem_replicate.mp ha).2
    have he : q.parts.filter (· ≠ 1) = q.parts :=
      Multiset.filter_eq_self.mpr fun a ha e => hq (e ▸ ha)
    rw [core, hre, Multiset.filter_add, ho, he, add_zero]
  have hkx : column x = k := by
    change (core x).sum + 1 = k
    rw [hc, q.parts_sum]
    exact Nat.sub_add_cancel (mem_Icc.mp hk).1
  refine ⟨x, mem_filter.mpr ⟨hx, hkx⟩, Sigma.ext hmul (heq_of_eq ?_)⟩
  exact Prod.ext rfl (Nat.Partition.ext hc)

private lemma entry (hk : k ∈ Icc 1 n) :
    T n k = ((marks n).filter fun x => column x = k).card := by
  rw [card_bij (fun x h => pack x h) pack_mem pack_inj (pack_surj hk)]
  simp [T, A006218, A002865, rowData, card_sigma, sum_mul]

end Row

open OMA.S_oeis_a340525_c2 Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a340525_c2.main := by
  intro n _
  refine ⟨fun _ hk => Row.entry hk, ?_⟩
  rw [← Row.total, card_eq_sum_card_fiberwise (f := column) (t := Icc 1 n) ?_]
  · exact sum_congr rfl fun _ hk => Row.entry hk
  · intro x hx
    have hw := Row.weight (show x ∈ marks n from hx)
    have hp := Row.mass_pos (show x ∈ marks n from hx)
    change (Row.core x).sum + 1 ∈ Icc 1 n
    rw [mem_Icc]
    omega
