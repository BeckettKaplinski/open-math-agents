import OMAReductions.R_oeis_a236440_R1

open OMA.S_oeis_a236440

private lemma partition_split (m : ℕ) :
    distinctPartitionCount m + repeatedPartitionCount m = Fintype.card (Nat.Partition m) := by
  classical
  unfold distinctPartitionCount repeatedPartitionCount
  have hdist : Nat.Partition.distincts m = (Finset.univ.filter fun c : Nat.Partition m => c.parts.Nodup) := by
    ext c
    simp [Nat.Partition.distincts]
  rw [hdist]
  set s1 := Finset.univ.filter fun c : Nat.Partition m => c.parts.Nodup
  set s2 := Finset.univ.filter fun c : Nat.Partition m => ¬ c.parts.Nodup
  have hunion : s1 ∪ s2 = (Finset.univ : Finset (Nat.Partition m)) := by
    ext c
    simp only [s1, s2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_true_intro (em c.parts.Nodup)
  have hdisj : Disjoint s1 s2 := by
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    simp only [s1, s2, Finset.mem_filter] at hc1 hc2
    exact hc2.2 hc1.2
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]

private def r2 : Nat.Partition 2 := ⟨{2}, by simp, by simp⟩
private def r11 : Nat.Partition 2 := ⟨{1, 1}, by simp, by simp⟩

private lemma r_ne : r2 ≠ r11 := by
  intro h
  have hm : (2 : ℕ) ∈ r2.parts := by simp [r2]
  rw [h] at hm; simp [r11] at hm

private lemma part2_univ : (Finset.univ : Finset (Nat.Partition 2)) = {r2, r11} := by
  ext x
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  have hne : x.parts ≠ 0 := fun h0 => by have hs := x.parts_sum; rw [h0] at hs; simp at hs
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
  have hapos : 0 < a := x.parts_pos ha
  set s := x.parts.erase a
  have hc1 : a ::ₘ s = x.parts := Multiset.cons_erase ha
  have hs1 : a + s.sum = 2 := by have hs := x.parts_sum; rw [← hc1, Multiset.sum_cons] at hs; exact hs
  have hs_pos : ∀ u ∈ s, 0 < u := fun u hu => x.parts_pos (Multiset.mem_of_mem_erase hu)
  have hac : a = 1 ∨ a = 2 := by omega
  rcases hac with rfl | rfl
  · have hne2 : s ≠ 0 := fun h0 => by rw [h0] at hs1; simp at hs1
    obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero hne2
    have hbpos : 0 < b := hs_pos b hb
    set t := s.erase b
    have hc2 : b ::ₘ t = s := Multiset.cons_erase hb
    have hs2 : b + t.sum = 1 := by
      have hsum : s.sum = 1 := by omega
      calc b + t.sum = (b ::ₘ t).sum := (Multiset.sum_cons b t).symm
        _ = s.sum := by rw [hc2]
        _ = 1 := hsum
    have hb1 : b = 1 := by omega
    subst hb1
    have ht0 : t = 0 := Multiset.eq_zero_of_forall_notMem (fun u hu => by
      have := hs_pos u (Multiset.mem_of_mem_erase hu); have := Multiset.le_sum_of_mem hu; omega)
    right; ext1; rw [← hc1, ← hc2, ht0]; rfl
  · have hs0 : s = 0 := Multiset.eq_zero_of_forall_notMem (fun u hu => by
      have := hs_pos u hu; have := Multiset.le_sum_of_mem hu; omega)
    left; ext1; rw [← hc1, hs0]; rfl

private def q3 : Nat.Partition 3 := ⟨{3}, by simp, by simp⟩
private def q21 : Nat.Partition 3 := ⟨{2, 1}, by simp, by simp⟩
private def q111 : Nat.Partition 3 := ⟨{1, 1, 1}, by simp, by simp⟩

private lemma q_distinct : q3 ≠ q21 ∧ q3 ≠ q111 ∧ q21 ≠ q111 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; have hm : (3 : ℕ) ∈ q3.parts := by simp [q3]
    rw [h] at hm; simp [q21] at hm
  · intro h; have hm : (3 : ℕ) ∈ q3.parts := by simp [q3]
    rw [h] at hm; simp [q111] at hm
  · intro h; have hm : (2 : ℕ) ∈ q21.parts := by simp [q21]
    rw [h] at hm; simp [q111] at hm

private lemma part3_univ : (Finset.univ : Finset (Nat.Partition 3)) = {q3, q21, q111} := by
  ext x
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  have hne : x.parts ≠ 0 := fun h0 => by have hs := x.parts_sum; rw [h0] at hs; simp at hs
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
  have hapos : 0 < a := x.parts_pos ha
  set s := x.parts.erase a
  have hc1 : a ::ₘ s = x.parts := Multiset.cons_erase ha
  have hs1 : a + s.sum = 3 := by have hs := x.parts_sum; rw [← hc1, Multiset.sum_cons] at hs; exact hs
  have hs_pos : ∀ u ∈ s, 0 < u := fun u hu => x.parts_pos (Multiset.mem_of_mem_erase hu)
  have hac : a = 1 ∨ a = 2 ∨ a = 3 := by omega
  rcases hac with rfl | rfl | rfl
  · have hne2 : s ≠ 0 := fun h0 => by rw [h0] at hs1; simp at hs1
    obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero hne2
    have hbpos : 0 < b := hs_pos b hb
    set t := s.erase b
    have hc2 : b ::ₘ t = s := Multiset.cons_erase hb
    have hs2 : b + t.sum = 2 := by
      have hsum : s.sum = 2 := by omega
      calc b + t.sum = (b ::ₘ t).sum := (Multiset.sum_cons b t).symm
        _ = s.sum := by rw [hc2]
        _ = 2 := hsum
    have ht_pos : ∀ u ∈ t, 0 < u := fun u hu => hs_pos u (Multiset.mem_of_mem_erase hu)
    have hbc : b = 1 ∨ b = 2 := by omega
    rcases hbc with rfl | rfl
    · have hne3 : t ≠ 0 := fun h0 => by rw [h0] at hs2; simp at hs2
      obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero hne3
      have hcpos : 0 < c := ht_pos c hc
      set u := t.erase c
      have hc3 : c ::ₘ u = t := Multiset.cons_erase hc
      have hs3 : c + u.sum = 1 := by
        have hsum : t.sum = 1 := by omega
        calc c + u.sum = (c ::ₘ u).sum := (Multiset.sum_cons c u).symm
          _ = t.sum := by rw [hc3]
          _ = 1 := hsum
      have hc_eq1 : c = 1 := by omega
      subst hc_eq1
      have hu0 : u = 0 := Multiset.eq_zero_of_forall_notMem (fun v hv => by
        have := ht_pos v (Multiset.mem_of_mem_erase hv); have := Multiset.le_sum_of_mem hv; omega)
      right; right; ext1; rw [← hc1, ← hc2, ← hc3, hu0]; rfl
    · have ht0 : t = 0 := Multiset.eq_zero_of_forall_notMem (fun v hv => by
        have := ht_pos v hv; have := Multiset.le_sum_of_mem hv; omega)
      right; left; ext1; rw [← hc1, ← hc2, ht0]
      change ({1, 2} : Multiset ℕ) = {2, 1}
      exact Multiset.pair_comm 1 2
  · have hne2 : s ≠ 0 := fun h0 => by rw [h0] at hs1; simp at hs1
    obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero hne2
    have hbpos : 0 < b := hs_pos b hb
    set t := s.erase b
    have hc2 : b ::ₘ t = s := Multiset.cons_erase hb
    have hs2 : b + t.sum = 1 := by
      have hsum : s.sum = 1 := by omega
      calc b + t.sum = (b ::ₘ t).sum := (Multiset.sum_cons b t).symm
        _ = s.sum := by rw [hc2]
        _ = 1 := hsum
    have hb1 : b = 1 := by omega
    subst hb1
    have ht0 : t = 0 := Multiset.eq_zero_of_forall_notMem (fun v hv => by
      have := hs_pos v (Multiset.mem_of_mem_erase hv); have := Multiset.le_sum_of_mem hv; omega)
    right; left; ext1; rw [← hc1, ← hc2, ht0]; rfl
  · have hs0 : s = 0 := Multiset.eq_zero_of_forall_notMem (fun v hv => by
      have := hs_pos v hv; have := Multiset.le_sum_of_mem hv; omega)
    left; ext1; rw [← hc1, hs0]; rfl

theorem OMA.solution : OMA.R_oeis_a236440_R1.H1 := by
  have hrep2 : repeatedPartitionCount 2 = 1 := by
    unfold repeatedPartitionCount
    rw [part2_univ]
    have hf : ({r2, r11} : Finset (Nat.Partition 2)).filter (fun c => ¬ c.parts.Nodup) = {r11} := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hnd⟩
        · exfalso; exact hnd (by simp [r2])
        · rfl
      · rintro rfl; exact ⟨Or.inr rfl, by simp [r11]⟩
    rw [hf, Finset.card_singleton]
  have hdist2 : distinctPartitionCount 2 = 1 := by
    have hsp := partition_split 2
    rw [← Finset.card_univ, part2_univ, Finset.card_pair r_ne, hrep2] at hsp
    omega
  have hrep3 : repeatedPartitionCount 3 = 1 := by
    unfold repeatedPartitionCount
    rw [part3_univ]
    have hf : ({q3, q21, q111} : Finset (Nat.Partition 3)).filter (fun c => ¬ c.parts.Nodup) = {q111} := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hnd⟩
        · exfalso; exact hnd (by simp [q3])
        · exfalso; exact hnd (by simp [q21])
        · rfl
      · rintro rfl; exact ⟨Or.inr (Or.inr rfl), by simp [q111]⟩
    rw [hf, Finset.card_singleton]
  have hdist3 : distinctPartitionCount 3 = 2 := by
    obtain ⟨d1, d2, d3⟩ := q_distinct
    have hsp := partition_split 3
    rw [← Finset.card_univ, part3_univ, Finset.card_insert_of_notMem (by simp [d1, d2]),
        Finset.card_pair d3, hrep3] at hsp
    omega
  refine ⟨partition_split, ⟨?_, ?_⟩, fun hunb => Set.infinite_of_forall_exists_gt (fun M => ?_)⟩
  · rw [hdist2, hrep2]; norm_num
  · rw [hdist3, hrep3]; norm_num
  · obtain ⟨m, hgt, hp⟩ := hunb (max M 4) (Nat.le_max_right M 4)
    have hMm : M < m := lt_of_le_of_lt (Nat.le_max_left M 4) hgt
    exact ⟨m, ⟨by omega, hp⟩, hMm⟩
