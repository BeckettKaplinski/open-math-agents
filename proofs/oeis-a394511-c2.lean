import OMAStatements.S_oeis_a394511_c2

/-!
用矩形构造反驳数值公式。矩形反例的思路见 Kolin Huang 的构造及
Sarvesh Kapre 的《A Lean replication of Huang’s 37-cell shell》。
这里把四个角的正方形也放进洞内，取 3 × 3 个八边形，
这样 25 格洞的外圈只需要 16 个八边形。
-/

namespace OMA.S_oeis_a394511_c2

open Cell

private abbrev Walk (D : Set Cell) := Relation.ReflTransGen (Step D)

private theorem adj_rev {u v : Cell} (h : Adj u v) : Adj v u := by
  cases u <;> cases v <;> simp only [Adj] at * <;> omega

private theorem walk_rev {D : Set Cell} {u v : Cell} (h : Walk D u v) : Walk D v u := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact .head ⟨e.2.1, e.1, adj_rev e.2.2⟩ ih

private theorem from_root {D : Set Cell} (r : Cell) (hr : r ∈ D)
    (h : ∀ v ∈ D, Walk D r v) : CellConnected D :=
  ⟨⟨r, hr⟩, fun u hu v hv => (walk_rev (h u hu)).trans (h v hv)⟩

/-- 沿一行或一列行走，只需核实两个端点之间的格子都在指定集合内。 -/
private theorem along {D : Set Cell} (f : ℤ → Cell)
    (step : ∀ t, Adj (f t) (f (t + 1))) (a b : ℤ)
    (inside : ∀ t, min a b ≤ t → t ≤ max a b → f t ∈ D) :
    Walk D (f a) (f b) := by
  have forward : ∀ u v : ℤ, u ≤ v → (∀ t, u ≤ t → t ≤ v → f t ∈ D) →
      Walk D (f u) (f v) := by
    intro u v huv
    induction v, huv using Int.leInduction with
    | base => intro _; exact .refl
    | succ v hv ih =>
      intro h
      exact .tail (ih fun t hl hr => h t hl (by omega))
        ⟨h v hv (by omega), h _ (by omega) le_rfl, step v⟩
  rcases le_total a b with hab | hba
  · exact forward a b hab (fun t hl hr => inside t (by omega) (by omega))
  · exact walk_rev (forward b a hba (fun t hl hr => inside t (by omega) (by omega)))

private theorem row {D : Set Cell} (a b y : ℤ)
    (h : ∀ t, min a b ≤ t → t ≤ max a b → oct t y ∈ D) :
    Walk D (oct a y) (oct b y) :=
  along (fun t => oct t y) (fun _ => by simp [Adj]) a b h

private theorem col {D : Set Cell} (x a b : ℤ)
    (h : ∀ t, min a b ≤ t → t ≤ max a b → oct x t ∈ D) :
    Walk D (oct x a) (oct x b) :=
  along (fun t => oct x t) (fun _ => by simp [Adj]) a b h

private noncomputable def block (f : ℤ → ℤ → Cell) (l u : ℤ) : Finset Cell :=
  ((Finset.Icc l u) ×ˢ (Finset.Icc l u)).image fun p => f p.1 p.2

private noncomputable def hole : Finset Cell := block oct 1 3 ∪ block Cell.sq 0 3

private noncomputable def ring : Finset Cell := block oct 0 4 \ block oct 1 3

private theorem hole_card : hole.card = 25 := by decide

private theorem ring_card : ring.card = 16 := by decide

@[local simp] private theorem hole_oct (x y : ℤ) :
    oct x y ∈ hole ↔ 1 ≤ x ∧ x ≤ 3 ∧ 1 ≤ y ∧ y ≤ 3 := by
  simp [hole, block, Prod.exists, and_assoc]

@[local simp] private theorem hole_sq (x y : ℤ) :
    Cell.sq x y ∈ hole ↔ 0 ≤ x ∧ x ≤ 3 ∧ 0 ≤ y ∧ y ≤ 3 := by
  simp [hole, block, Prod.exists, and_assoc]

@[local simp] private theorem ring_oct (x y : ℤ) :
    oct x y ∈ ring ↔ 0 ≤ x ∧ x ≤ 4 ∧ 0 ≤ y ∧ y ≤ 4 ∧
      (x = 0 ∨ x = 4 ∨ y = 0 ∨ y = 4) := by
  simp [ring, block, Prod.exists, and_assoc]
  omega

@[local simp] private theorem ring_sq (x y : ℤ) : Cell.sq x y ∉ ring := by
  simp [ring, block]

private theorem separate : Disjoint hole ring := by
  rw [Finset.disjoint_left]
  intro c hc hs
  cases c <;> simp at hc hs
  omega

private theorem covers : corona hole ⊆ (ring : Set Cell) := by
  rintro v ⟨hv, u, hu, h⟩
  cases u <;> cases v <;> simp [Adj] at hv hu h ⊢ <;> omega

/-- 先连通八边形，再把每个正方形接到其中一个相邻八边形。 -/
private theorem via_oct {D : Set Cell} (r : Cell) (hr : r ∈ D)
    (ho : ∀ x y, oct x y ∈ D → Walk D r (oct x y))
    (hs : ∀ i j, Cell.sq i j ∈ D →
      ∃ x y, oct x y ∈ D ∧ Adj (oct x y) (Cell.sq i j)) : CellConnected D := by
  apply from_root r hr
  intro v hv
  cases v with
  | oct x y => exact ho x y hv
  | sq i j =>
    obtain ⟨x, y, hxy, e⟩ := hs i j hv
    exact .tail (ho x y hxy) ⟨hxy, hv, e⟩

private theorem hole_connected : CellConnected (hole : Set Cell) := by
  apply via_oct (oct 1 1) (by simp)
  · intro x y h
    simp at h
    refine (row (D := ↑hole) 1 x 1 ?_).trans (col x 1 y ?_) <;>
      intro t hl hr <;> simp <;> omega
  · intro i j h
    simp at h
    refine ⟨max 1 i, max 1 j, ?_⟩
    simp [Adj]
    omega

private theorem ring_connected : CellConnected (ring : Set Cell) := by
  apply via_oct (oct 0 0) (by simp)
  · intro x y h
    simp at h
    by_cases hx : x = 0 ∨ x = 4
    · refine (row (D := ↑ring) 0 x 0 ?_).trans (col x 0 y ?_) <;>
        intro t hl hr <;> simp <;> omega
    · refine (col (D := ↑ring) 0 0 y ?_).trans (row 0 x y ?_) <;>
        intro t hl hr <;> simp <;> omega
  · simp

@[local simp] private theorem exterior_oct (x y : ℤ) :
    oct x y ∈ exterior hole ring ↔ x < 0 ∨ 4 < x ∨ y < 0 ∨ 4 < y := by
  simp [exterior]
  omega

@[local simp] private theorem exterior_sq (i j : ℤ) :
    Cell.sq i j ∈ exterior hole ring ↔ i < 0 ∨ 3 < i ∨ j < 0 ∨ 3 < j := by
  simp [exterior]
  omega

/-- 外部八边形的行或列至少有一条完全在框外，沿它可走到
第 -1 行或第 -1 列。外部正方形至少有一个角对应框外八边形。 -/
private theorem exterior_connected : CellConnected (exterior hole ring) := by
  apply via_oct (oct (-1) (-1)) (by simp)
  · intro x y h
    simp at h
    by_cases hx : x < 0 ∨ 4 < x
    · refine (row (D := exterior hole ring) (-1) x (-1) ?_).trans (col x (-1) y ?_) <;>
        intro t hl hr <;> simp
      omega
    · refine (col (D := exterior hole ring) (-1) (-1) y ?_).trans (row (-1) x y ?_) <;>
        intro t hl hr <;> simp
      omega
  · intro i j h
    simp at h
    by_cases hneg : i < 0 ∨ j < 0
    · refine ⟨i, j, ?_⟩
      simp [Adj]
      omega
    · refine ⟨i + 1, j + 1, ?_⟩
      simp [Adj]
      omega

theorem bound_at_25 : a 25 ≤ 16 := by
  have witness : 16 ∈ shellSizes 25 :=
    ⟨hole, ring, ⟨hole_card, hole_connected, separate, covers, ring_connected,
      exterior_connected⟩, ring_card⟩
  exact Nat.sInf_le witness

end OMA.S_oeis_a394511_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a394511_c2.main) := by
  intro conjecture
  have h := conjecture.2 25 (by decide)
  have bound := OMA.S_oeis_a394511_c2.bound_at_25
  omega
