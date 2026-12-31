import OMAStatements.S_mo_200550_c2

open OMA.S_mo_200550_c2

private theorem align (k : ℕ) (f : Word → Vec) (ws : List Word)
    (h : ∀ w ∈ ws, small k w) :
    List.Forall₂ (fun w x => small k w ∧ f w = x) ws (ws.map f) := by
  induction ws with
  | nil => exact .nil
  | cons w ws ih =>
    exact .cons ⟨h w (by simp), rfl⟩ (ih fun u hu => h u (by simp [hu]))

private theorem collectWords (k : ℕ) (f : Word → Vec) (xs : List Vec)
    (h : ∀ x ∈ xs, ∃ w, small k w ∧ f w = x) :
    ∃ ws : List Word, (∀ w ∈ ws, small k w) ∧ ws.map f = xs := by
  induction xs with
  | nil => exact ⟨[], by simp⟩
  | cons x xs ih =>
    obtain ⟨w, hw, he⟩ := h x (by simp)
    obtain ⟨ws, hs, hm⟩ := ih fun y hy => h y (by simp [hy])
    exact ⟨w :: ws, by simp [hw]; exact hs, by simp [he, hm]⟩

private theorem checked {k : ℕ} {xs : List Vec} {r : Report}
    (hr : r ∈ recover k xs) :
    (∀ w ∈ r.2.2.2, small k w) ∧
      r.2.2.2.map (act (Matrix.of r.1) (Matrix.of r.2.1) r.2.2.1) = xs := by
  obtain ⟨n, hn⟩ := Nat.rfindOpt_spec hr
  change checkCode k xs n = some r at hn
  unfold checkCode at hn
  cases hd : (Encodable.decode n : Option Report) with
  | none => simp [hd] at hn
  | some a =>
    simp [hd] at hn
    obtain ⟨h, rfl⟩ := hn
    exact ⟨fun w hw p hp => h.1 w hw p.1 p.2 hp, h.2⟩

theorem OMA.solution : type_of% @OMA.S_mo_200550_c2.main := by
  intro k xs
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro hd
    obtain ⟨r, hr⟩ := Part.dom_iff_mem.mp hd
    obtain ⟨hs, hm⟩ := checked hr
    refine ⟨Matrix.of r.1, Matrix.of r.2.1, r.2.2.1, ?_⟩
    intro x hx
    rw [← hm] at hx
    obtain ⟨w, hw, he⟩ := List.mem_map.mp hx
    exact ⟨w, hs w hw, he⟩
  · rintro ⟨A, B, v, h⟩
    obtain ⟨ws, hs, hm⟩ := collectWords k (act A B v) xs h
    let r : Report := (A, B, v, ws)
    apply Nat.rfindOpt_dom.mpr
    refine ⟨Encodable.encode r, r, ?_⟩
    change checkCode k xs (Encodable.encode r) = some r
    simp only [checkCode, Encodable.encodek]
    exact if_pos ⟨hs, hm⟩
  · intro r hr
    obtain ⟨hs, hm⟩ := checked hr
    rw [← hm]
    exact align k _ _ hs
