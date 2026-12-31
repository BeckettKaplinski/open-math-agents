import OMAStatements.S_mo_304776_c2

namespace OMA.S_mo_304776_c2

variable {m l : ℕ}

/- 零宽块不占编号。正向引理需要顶点不重复，反向只需逐项扣除块宽。 -/
private theorem block_rank (w : Fin m → ℕ) {x : Fin m} {r : ℕ} (hr : r < w x)
    {xs : List (Fin m)} (hd : xs.Nodup) (hx : x ∈ xs) :
    offset w x xs + r < mass w xs ∧ locate w xs (offset w x xs + r) = some (x, r) := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    obtain ⟨hy, ht⟩ := List.nodup_cons.mp hd
    rcases List.mem_cons.mp hx with he | hm
    · subst y
      rw [offset, if_pos rfl, zero_add, mass, locate, if_pos hr]
      exact ⟨by omega, rfl⟩
    · have hne : x ≠ y := by rintro rfl; exact hy hm
      obtain ⟨hb, hl⟩ := ih ht hm
      simp only [offset, if_neg hne, mass, locate, add_assoc]
      refine ⟨by omega, ?_⟩
      rw [if_neg (by omega), Nat.add_sub_cancel_left]
      exact hl

private theorem block_cover (w : Fin m → ℕ) (xs : List (Fin m)) (hd : xs.Nodup)
    (k : ℕ) (hk : k < mass w xs) :
    ∃ x r, x ∈ xs ∧ r < w x ∧ offset w x xs + r = k := by
  induction xs generalizing k with
  | nil => simp [mass] at hk
  | cons y ys ih =>
    obtain ⟨hy, ht⟩ := List.nodup_cons.mp hd
    rw [mass] at hk
    by_cases h : k < w y
    · exact ⟨y, k, List.mem_cons_self, h, by simp [offset]⟩
    obtain ⟨x, r, hm, hr, he⟩ := ih ht (k - w y) (by omega)
    have hne : x ≠ y := by rintro rfl; exact hy hm
    refine ⟨x, r, List.mem_cons_of_mem _ hm, hr, ?_⟩
    rw [offset, if_neg hne]
    omega

private theorem mass_bound (w : Fin m → ℕ) (B : ℕ) (h : ∀ x, w x ≤ B)
    (xs : List (Fin m)) : mass w xs ≤ xs.length * B := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih =>
    rw [mass, List.length_cons, Nat.succ_mul, add_comm (xs.length * B)]
    exact Nat.add_le_add (h x) ih

private theorem entry_zero (G : Digraph m) (x z : Fin m) :
    entry (build G 0)[0] x z = if x = z then 1 else 0 := by
  simp [build, entry]

private theorem entry_next (G : Digraph m) (n : ℕ) (x z : Fin m) :
    entry (build G (n + 1))[n + 1] x z =
      mass (branch G (build G n)[n] x z) (List.finRange m) := by
  rw [build, Vector.getElem_push_eq]
  simp [step, entry]

private theorem mass_growth (w : Fin m → ℕ) (n : ℕ)
    (h : ∀ x, w x ≤ 2 ^ (m * n)) :
    mass w (List.finRange m) ≤ 2 ^ (m * (n + 1)) := by
  have hb := mass_bound w _ h (List.finRange m)
  rw [List.length_finRange] at hb
  rw [Nat.mul_succ, pow_add, mul_comm]
  exact hb.trans (Nat.mul_le_mul_right _ (Nat.le_of_lt Nat.lt_two_pow_self))

private theorem entries_bound (G : Digraph m) (n : ℕ) (i : ℕ) (hi : i < n + 1)
    (x z : Fin m) : entry (build G n)[i] x z ≤ 2 ^ (m * i) := by
  induction n generalizing i x z with
  | zero =>
    have : i = 0 := by omega
    subst i
    rw [entry_zero]
    split <;> simp
  | succ n ih =>
    by_cases h : i < n + 1
    · rw [build, Vector.getElem_push_lt h]
      exact ih i h x z
    have : i = n + 1 := by omega
    subst i
    rw [entry_next]
    apply mass_growth
    intro y
    unfold branch
    split
    · exact ih n (by omega) y z
    · exact Nat.zero_le _

private theorem width_bound {a b : ℕ} (h : a ≤ 2 ^ b) : a.size ≤ b + 1 := by
  rw [Nat.size_le, pow_succ]
  have hp : 0 < 2 ^ b := by positivity
  omega

private theorem bits_bound (G : Digraph m) (n : ℕ) :
    tableBits G n ≤ (n + 1) * (m * (m * (m * n + 2))) := by
  calc
    tableBits G n ≤ ∑ _i : Fin (n + 1), ∑ _x : Fin m, ∑ _z : Fin m, (m * n + 2) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro x _
      apply Finset.sum_le_sum
      intro z _
      have hw := width_bound (entries_bound G n i.val i.isLt x z)
      have hle := Nat.mul_le_mul_left m (Nat.le_of_lt_succ i.isLt)
      omega
    _ = _ := by simp

private theorem total_bound (G : Digraph m) (n : ℕ) :
    (total G n).size ≤ m * (n + 1) + 1 :=
  width_bound (mass_growth (starts (build G n)[n]) n fun x =>
    entries_bound G n n (by omega) x x)

private theorem ends_step (G : Digraph m) (z : Fin m) (n : ℕ) (p : Word m (n + 1)) :
    EndsAt G z (n + 1) p ↔ G (p 0) (Fin.tail p 0) = true ∧ EndsAt G z n (Fin.tail p) := by
  constructor
  · intro h
    exact ⟨h.2 0, h.1, fun i => h.2 i.succ⟩
  · rintro ⟨h, he, ha⟩
    refine ⟨he, ?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact h
    | succ j => exact ha j

/- 对游走长度归纳。一旦读到第一条边，余下的编号问题便落在前一层。 -/
private theorem path_rank (G : Digraph m) (z : Fin m) (n : ℕ) (p : Word m n)
    (hp : EndsAt G z n p) :
    rankTo G z n (build G n) p < entry (build G n)[n] (p 0) z ∧
    readTo G z n (build G n) (p 0) (rankTo G z n (build G n) p) = some p := by
  induction n with
  | zero =>
    have he : p 0 = z := hp.1
    rw [rankTo, entry_zero, if_pos he, readTo]
    refine ⟨Nat.zero_lt_one, congrArg some ?_⟩
    funext i
    exact congrArg p (Fin.ext (by omega))
  | succ n ih =>
    obtain ⟨ha, ht⟩ := (ends_step G z n p).mp hp
    obtain ⟨hb, hd⟩ := ih (Fin.tail p) ht
    have hw : rankTo G z n (build G n) (Fin.tail p) <
        branch G (build G n)[n] (p 0) z (Fin.tail p 0) := by
      rw [branch, if_pos ha]
      exact hb
    obtain ⟨hk, hl⟩ := block_rank _ hw (List.nodup_finRange m) (List.mem_finRange _)
    rw [entry_next, rankTo, readTo]
    simp only [build, Vector.getElem_push_lt (Nat.lt_succ_self n), Vector.pop_push]
    refine ⟨hk, ?_⟩
    rw [hl]
    simp only [Option.bind_some, hd, Option.map_some, Fin.cons_self_tail]

private theorem path_cover (G : Digraph m) (z : Fin m) (n : ℕ) (x : Fin m) (k : ℕ)
    (hk : k < entry (build G n)[n] x z) :
    ∃ p : Word m n, p 0 = x ∧ EndsAt G z n p ∧ rankTo G z n (build G n) p = k := by
  induction n generalizing x k with
  | zero =>
    rw [entry_zero] at hk
    split at hk
    · rename_i he
      exact ⟨fun _ => x, rfl, ⟨he, fun i => Fin.elim0 i⟩, by rw [rankTo]; omega⟩
    · omega
  | succ n ih =>
    rw [entry_next] at hk
    obtain ⟨y, r, _, hr, he⟩ := block_cover _ _ (List.nodup_finRange m) k hk
    rw [branch] at hr
    split at hr
    · rename_i ha
      obtain ⟨q, hq, hpath, hrank⟩ := ih y r hr
      refine ⟨Fin.cons (α := fun _ => Fin m) x q, Fin.cons_zero _ _, ?_, ?_⟩
      · rw [ends_step, Fin.cons_zero, Fin.tail_cons, hq]
        exact ⟨ha, hpath⟩
      · rw [rankTo, Fin.cons_zero, Fin.tail_cons, hq]
        simp only [build, Vector.getElem_push_lt (Nat.lt_succ_self n), Vector.pop_push, hrank]
        exact he
    · omega

private theorem cycle_rank (G : Digraph m) (n : ℕ) (p : Closed G n) :
    encode G n p.val < total G n ∧ decode G n (encode G n p.val) = some p.val := by
  obtain ⟨hb, hd⟩ := path_rank G (p.val 0) n p.val p.property
  have hw : rankTo G (p.val 0) n (build G n) p.val <
      starts (build G n)[n] (p.val 0) := hb
  obtain ⟨hk, hl⟩ := block_rank _ hw (List.nodup_finRange m) (List.mem_finRange _)
  refine ⟨hk, ?_⟩
  unfold decode encode
  dsimp only
  rw [hl]
  exact hd

private theorem cycle_cover (G : Digraph m) (n k : ℕ) (hk : k < total G n) :
    ∃ p : Closed G n, encode G n p.val = k := by
  unfold total at hk
  obtain ⟨x, r, _, hr, he⟩ := block_cover _ _ (List.nodup_finRange m) k hk
  obtain ⟨p, hp, hpath, hrank⟩ := path_cover G x n x r hr
  refine ⟨⟨p, by rw [hp]; exact hpath⟩, ?_⟩
  change encode G n p = k
  simp only [encode, hp, hrank]
  exact he

private theorem compact_graph (G : Digraph m) (n : ℕ) : Compact G n := by
  let f : Closed G n → Fin (total G n) := fun p =>
    ⟨encode G n p.val, (cycle_rank G n p).1⟩
  have hf : Function.Bijective f := by
    constructor
    · intro p q he
      have hv : encode G n p.val = encode G n q.val := congrArg Fin.val he
      apply Subtype.ext
      apply Option.some.inj
      exact (cycle_rank G n p).2.symm.trans
        ((congrArg (decode G n) hv).trans (cycle_rank G n q).2)
    · intro k
      obtain ⟨p, hp⟩ := cycle_cover G n k.val k.isLt
      exact ⟨p, Fin.ext hp⟩
  exact ⟨bits_bound G n, total_bound G n, Equiv.ofBijective f hf,
    fun p => ⟨rfl, (cycle_rank G n p).2⟩⟩

/- 两个编号空间只要大小相同，保持自然数编号便给出了具体的互逆算法。 -/
private theorem match_graphs (G : Digraph m) (H : Digraph l) (n : ℕ)
    (hg : Compact G n) (hh : Compact H n)
    (hc : Nat.card (Closed G n) = Nat.card (Closed H n)) :
    ∃ e : Closed G n ≃ Closed H n,
      (∀ p, convertWalk G H n p.val = some (e p).val) ∧
      (∀ q, convertWalk H G n q.val = some (e.symm q).val) := by
  obtain ⟨f, hf⟩ := hg.2.2
  obtain ⟨g, hgo⟩ := hh.2.2
  have ht : total G n = total H n := by
    rwa [Nat.card_congr f, Nat.card_congr g, Nat.card_fin, Nat.card_fin] at hc
  let e := f.trans ((finCongr ht).trans g.symm)
  have equal_rank (p : Closed G n) : (g (e p)).val = (f p).val := by
    change (g (g.symm (finCongr ht (f p)))).val = _
    rw [g.apply_symm_apply]
    rfl
  refine ⟨e, ?_, ?_⟩
  · intro p
    rw [convertWalk, ← (hf p).1, ← equal_rank p]
    exact (hgo (e p)).2
  · intro q
    have he := equal_rank (e.symm q)
    rw [e.apply_symm_apply] at he
    rw [convertWalk, ← (hgo q).1, he]
    exact (hf (e.symm q)).2

end OMA.S_mo_304776_c2

open OMA.S_mo_304776_c2

theorem OMA.solution : type_of% @OMA.S_mo_304776_c2.main := by
  intro m l G H n _
  have hg := compact_graph G n
  have hh := compact_graph H n
  exact ⟨hg, hh, match_graphs G H n hg hh⟩
