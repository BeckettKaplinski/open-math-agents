import OMAStatements.S_mo_467344_c2

namespace OMA.S_mo_467344_c2

private def cmp (x y : Entry) : Bool := decide (x.1 ≤ y.1)

private def future (w : ℕ) (a b z : List Entry) :=
  (a ++ z).merge (b ++ z.map (addItem w)) cmp

private theorem front {d c : ℕ} {m : Machine} {xs : List Entry}
    (h : Run d m xs c) (w : ℕ) (a b : List Entry) :
    ∃ k n u v z r, tick (.stage w a b m) = (pop w n u v, k + 1) ∧
      k ≤ d ∧ c = k + r ∧ Run d n z r ∧
      future w a b xs = future w u v z ∧
      (u = [] → z = []) ∧ (v = [] → z = []) := by
  cases h with
  | done ht hk =>
    exact ⟨_, .stopped, a, b, [], 0, by simp [tick, ht], hk, by omega,
      .done rfl (Nat.zero_le _), rfl, fun _ => rfl, fun _ => rfl⟩
  | @emit m k x n xs c ht hk hr =>
    exact ⟨k, n, a ++ [x], b ++ [addItem w x], xs, c, by simp [tick, ht],
      hk, rfl, hr, by simp [future], by simp, by simp⟩

private theorem nextPop (w : ℕ) (n : Machine) (u v z : List Entry)
    (hu : u = [] → z = []) (hv : v = [] → z = []) :
    (pop w n u v = (none, .stopped) ∧ future w u v z = []) ∨
    ∃ x a b, pop w n u v = (some x, .stage w a b n) ∧
      future w u v z = x :: future w a b z := by
  cases u with
  | nil =>
    specialize hu rfl
    subst z
    cases v with
    | nil => exact .inl ⟨rfl, by simp [future]⟩
    | cons y ys => exact .inr ⟨y, [], ys, rfl, by simp [future]⟩
  | cons x xs =>
    cases v with
    | nil =>
      specialize hv rfl
      subst z
      exact .inr ⟨x, xs, [], rfl, by simp [future]⟩
    | cons y ys =>
      by_cases h : x.1 ≤ y.1
      · exact .inr ⟨x, xs, y :: ys, by simp [pop, h],
          by simp [future, cmp, h]⟩
      · exact .inr ⟨y, x :: xs, ys, by simp [pop, h],
          by simp [future, cmp, h]⟩

private theorem liftRun (w d fuel : ℕ) (a b xs : List Entry) (m : Machine) (c : ℕ)
    (hr : Run d m xs c) (hf : (future w a b xs).length = fuel) :
    ∃ t, Run (d + 1) (.stage w a b m) (future w a b xs) t ∧ t ≤ c + fuel + 1 := by
  induction fuel generalizing a b xs m c with
  | _ =>
    obtain ⟨k, n, u, v, z, r, ht, hk, hc, hn, he, hu, hv⟩ := front hr w a b
    rw [he] at hf ⊢
    rcases nextPop w n u v z hu hv with ⟨hp, hnil⟩ | ⟨x, l, q, hp, hx⟩
    · rw [hp] at ht
      rw [hnil]
      exact ⟨_, .done ht (by omega), by omega⟩
    · rw [hx, List.length_cons] at hf
      first
      | omega
      | rename_i f ih
        obtain ⟨t, hrun, hcost⟩ := ih l q z n r hn (Nat.succ.inj hf)
        rw [hp] at ht
        rw [hx]
        exact ⟨_, .emit ht (by omega) hrun, by omega⟩

private def label (s : List ℕ) : Entry := (s.sum, s)

private theorem ordered (w : ℕ) (xs : List Entry)
    (h : xs.Pairwise (fun a b => a.1 ≤ b.1)) :
    (future w [] [] xs).Pairwise (fun a b => a.1 ≤ b.1) := by
  have h' : (xs.map (addItem w)).Pairwise (fun a b => a.1 ≤ b.1) :=
    List.pairwise_map.mpr (h.imp fun hab => Nat.add_le_add_left hab w)
  have hm := List.pairwise_merge (le := cmp)
    (by simp [cmp]; intros; omega) (by simp [cmp]; intros; omega)
    xs (xs.map (addItem w)) (by simpa [cmp] using h) (by simpa [cmp] using h')
  simpa [future, cmp] using hm

private theorem build (ws : List ℕ) :
    ∃ out cost, Run (ws.length + 1) (start ws) out cost ∧
      cost + (ws.length + 1) ≤ 5 * 2 ^ ws.length ∧
      out.Perm (ws.sublists'.map label) ∧
      out.Pairwise (fun x y => x.1 ≤ y.1) := by
  induction ws with
  | nil =>
    exact ⟨[(0, [])], 1, .emit (k := 1) (c := 0) (m' := .stopped) rfl le_rfl
      (.done rfl (by decide)), by decide, by simp [label], by simp⟩
  | cons w ws ih =>
    obtain ⟨xs, c, hr, hc, hp, hs⟩ := ih
    have perm : (future w [] [] xs).Perm ((w :: ws).sublists'.map label) := by
      simp only [future, List.nil_append, List.sublists'_cons, List.map_append]
      apply (List.merge_perm_append cmp).trans
      apply hp.append
      simpa [List.map_map, Function.comp_def, label, addItem] using hp.map (addItem w)
    obtain ⟨t, ht, hb⟩ := liftRun w _ _ [] [] xs _ _ hr rfl
    refine ⟨_, t, ht, ?_, perm, ordered w xs hs⟩
    have len := perm.length_eq
    simp only [List.length_map, List.length_sublists', List.length_cons, pow_succ] at len
    rw [List.length_cons, pow_succ]
    have : 0 < 2 ^ ws.length := by positivity
    omega

end OMA.S_mo_467344_c2

open OMA.S_mo_467344_c2

theorem OMA.solution : type_of% @OMA.S_mo_467344_c2.main := by
  intro ws hnd hpos
  obtain ⟨out, c, hr, hc, hp, hs⟩ := build ws
  have perm := hp.trans ((List.sublists_perm_sublists' ws).symm.map label)
  refine ⟨out, c, hr, hc, perm, hs, ?_, ?_⟩
  · apply (perm.map Prod.snd).nodup_iff.mpr
    simpa [List.map_map, Function.comp_def, label] using hnd.sublists
  · intro x hx
    obtain ⟨s, hsub, rfl⟩ := List.mem_map.mp (perm.mem_iff.mp hx)
    cases s with
    | nil => simp [label]
    | cons a l =>
      have ha := hpos a ((List.mem_sublists.mp hsub).subset (by simp))
      simp only [label, List.sum_cons]
      omega
