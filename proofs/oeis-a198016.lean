import OMAStatements.S_oeis_a198016
import Mathlib

-- B: counting darts by vertices and faces plus Euler forces excess two on the boundary word, but the prescribed word has excess four.
open OMA.S_oeis_a198016

lemma o {k} {r : Equiv.Perm (Fin k)} {d e} : orbit r d = orbit r e ↔ r.SameCycle d e :=
  ⟨fun h => by simpa [orbit, Equiv.Perm.SameCycle.refl] using congr(e ∈ $h), fun h => by ext x; simpa [orbit] using ⟨h.symm.trans, h.trans⟩⟩

lemma S {k} (r : Equiv.Perm (Fin k)) : ∑ S ∈ orbits r, S.card = k := by
  classical
  trans (Finset.univ : Finset (Fin k)).card
  · convert (Finpartition.ofSetoid (Equiv.Perm.SameCycle.setoid r)).sum_card_parts
    simp [orbits, orbit, Finpartition.ofSetoid, Finpartition.ofSetSetoid, Finset.ext_iff]
    exact fun _ => .rfl
  · simp

lemma C {k} (S : Finset (Finset (Fin k))) (a) (h : ∀ F ∈ S, F.card = a ∨ F.card = a + 1) :
    ∑ F ∈ S, F.card + (S.filter (·.card = a)).card = (a + 1) * S.card := by
  rw [Finset.card_filter, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun F m => (by rcases h F m with h | h <;> simp [h] : _ = a + 1)]
  simp [mul_comm]

lemma B {w M} (h : IsPatch w M) : 2 * w.count 2 = w.length + 2 := by
  obtain ⟨f, _, _, _, _, _, u, s, g, i, p, _, d, m, l⟩ := h
  have a : w.length = (outside M).card := by
    rcases l with l | l <;> simpa [boundaryWord] using congr(($l).length).symm
  have c : (face M).IsCycleOn (outside M) := ⟨Equiv.bijOn _ fun e => by simp [outside, orbit], fun e h f g => by
    simp [outside, orbit] at h g
    exact h.symm.trans g⟩
  have b : w.count 2 = ((orbits M.turn).filter (·.card = 2)).card := by
    trans ((Finset.range (outside M).card).filter fun j => degree M ((face M ^ j) d) = 2).card
    · have : w.count 2 = (boundaryWord M d).count 2 := by rcases l with l | l <;> simp [l]
      rw [this, boundaryWord, List.count, List.countP_map]
      simpa [List.toFinset_range, Function.comp_def, beq_eq_decide] using (List.nodup_range.card_eq_countP (P := fun j => degree M ((face M ^ j) d) = 2)).symm
    · refine Finset.card_nbij (fun j => orbit M.turn ((face M ^ j) d)) ?_ ?_ ?_
      · intro j h
        exact Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), (Finset.mem_filter.1 h).2⟩
      · intro j h k l e
        have := s _ _ ?_ (o.1 e)
        · have := (c.pow_apply_eq_pow_apply m).1 this
          simp at h l
          rwa [Nat.ModEq, Nat.mod_eq_of_lt h.1, Nat.mod_eq_of_lt l.1] at this
        · simp [Equiv.Perm.SameCycle.refl]
      · intro V h
        simp [orbits] at h
        obtain ⟨⟨x, rfl⟩, h⟩ := h
        obtain ⟨e, y, z⟩ := ((g x).resolve_left (by simp [degree, h])).2
        obtain ⟨j, q, rfl⟩ := c.exists_pow_eq m y
        exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 q, by rw [degree, ← o.2 z, h]⟩, (o.2 z).symm⟩
  have v := C (orbits M.turn) 2 (by
    simp only [orbits, Finset.forall_mem_image]
    exact fun x _ => (g x).symm.imp_left And.left)
  have n := C _ _ i
  have t : outside M ∈ orbits (face M) := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have k := Finset.sum_erase_add _ Finset.card t
  have j := Finset.card_erase_add_one t
  have e := Equiv.Perm.two_dvd_card_support (σ := M.flip) (by ext x; simp [pow_two, f])
  rw [(by ext x; simp [f] : M.flip.support = Finset.univ), Finset.card_fin] at e
  rw [S] at v k
  simp only [inside] at *
  omega

lemma N s : (side s).length = 2 * s + 1 ∧ (side s).count 2 = s + 1 := by
  induction s with
  | zero => decide
  | succ s h =>
    simp [side, List.replicate_succ] at *
    omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a198016.main) := by
  intro h
  have (n : ℕ) : IsEmpty (Classes (boundary n)) := ⟨by
    rintro ⟨P⟩
    have := B P.2
    simp [boundary, N] at this
    omega⟩
  have := congr(PowerSeries.coeff (0 + 2) $(h.2))
  rw [(by ext; simp [series] : series = 0), zero_mul, PowerSeries.coeff_mul_X_pow] at this
  simp [map_ofNat] at this
