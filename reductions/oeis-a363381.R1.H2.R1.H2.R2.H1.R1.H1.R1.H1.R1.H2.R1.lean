import OMAReductions.R_oeis_a363381_R1_H2_R1_H2_R2_H1_R1_H1_R1_H1_R1

/-!
Round-4 official-style two-hypothesis reduction of the target step
`OMA.R_oeis_a363381_R1_H2_R1_H2_R2_H1_R1_H1_R1_H1_R1.H2`.

`H1` and `H2` are the boundary and interior branches of the coupled-profile
Missing Lemma M (`a + b = p - 1`, respectively `a + b ≤ p - 2`), both restricted
to `p ≤ 150` and carrying the geometric profile coefficient bounds and the
general incidence inequality.  The theorem `main` extracts the coupled profile
data from any mixed-swap small-span tiling and applies the appropriate
span-boundary branch.
-/

namespace OMA.R_oeis_a363381_R1_H2_R1_H2_R2_H1_R1_H1_R1_H1_R1_H2_R1

open Polynomial
open OMA.S_oeis_a363381
open OMA.TranslationA363381

def H1 : Prop :=
  ∀ (p a b r : ℕ) (f g h k A B C D A' B' C' D' : ℤ[X]),
    (p.Prime ∧ Odd p ∧ p ≤ 150 ∧ 1 ≤ a ∧ 1 ≤ b ∧ a + b = p - 1 ∧ p < (a + 1) * (b + 1) ∧
      1 ≤ r ∧ r ≤ p - 1 ∧
      (∀ n, 0 ≤ f.coeff n) ∧ (∀ n, 0 ≤ g.coeff n) ∧
      (∀ n, 0 ≤ h.coeff n) ∧ (∀ n, 0 ≤ k.coeff n) ∧
      (∀ n, 0 ≤ A.coeff n) ∧ (∀ n, 0 ≤ B.coeff n) ∧
      (∀ n, 0 ≤ C.coeff n) ∧ (∀ n, 0 ≤ D.coeff n) ∧
      (∀ n, 0 ≤ A'.coeff n) ∧ (∀ n, 0 ≤ B'.coeff n) ∧
      (∀ n, 0 ≤ C'.coeff n) ∧ (∀ n, 0 ≤ D'.coeff n) ∧
      (∀ i : ℕ, f.coeff i ≤ (b : ℤ) + 1) ∧
      (∀ j : ℕ, h.coeff j ≤ (a : ℤ) + 1) ∧
      (∀ (I J : Finset ℕ),
        (∑ i ∈ I, f.coeff i) + (∑ j ∈ J, h.coeff j) ≤
          (p : ℤ) + (I.card : ℤ) * (J.card : ℤ)) ∧
      f.natDegree = a ∧ g.natDegree = a ∧ h.natDegree = b ∧ k.natDegree = b ∧
      g = Polynomial.reflect a f ∧ k = Polynomial.reflect b h ∧
      f.eval 1 = (p : ℤ) ∧ h.eval 1 = (p : ℤ) ∧
      Polynomial.map (Int.castRingHom (ZMod p)) f ≠ 0 ∧
      Polynomial.map (Int.castRingHom (ZMod p)) h ≠ 0 ∧
      A.natDegree ≤ p - 1 - a ∧ B.natDegree ≤ p - 1 - a ∧
      C'.natDegree ≤ p - 1 - a ∧ D'.natDegree ≤ p - 1 - a ∧
      C.natDegree ≤ p - 1 - b ∧ D.natDegree ≤ p - 1 - b ∧
      A'.natDegree ≤ p - 1 - b ∧ B'.natDegree ≤ p - 1 - b ∧
      A.eval 1 + B.eval 1 = (r : ℤ) ∧ C.eval 1 + D.eval 1 = (p : ℤ) - (r : ℤ) ∧
      A'.eval 1 + B'.eval 1 = (r : ℤ) ∧ C'.eval 1 + D'.eval 1 = (p : ℤ) - (r : ℤ) ∧
      A * f + B * g + C * h + D * k =
        Polynomial.C (p : ℤ) * Polynomial.cyclotomic p ℤ ∧
      A' * h + B' * k + C' * f + D' * g =
        Polynomial.C (p : ℤ) * Polynomial.cyclotomic p ℤ) →
    False

def H2 : Prop :=
  ∀ (p a b r : ℕ) (f g h k A B C D A' B' C' D' : ℤ[X]),
    (p.Prime ∧ Odd p ∧ p ≤ 150 ∧ 1 ≤ a ∧ 1 ≤ b ∧ a + b ≤ p - 2 ∧ p < (a + 1) * (b + 1) ∧
      1 ≤ r ∧ r ≤ p - 1 ∧
      (∀ n, 0 ≤ f.coeff n) ∧ (∀ n, 0 ≤ g.coeff n) ∧
      (∀ n, 0 ≤ h.coeff n) ∧ (∀ n, 0 ≤ k.coeff n) ∧
      (∀ n, 0 ≤ A.coeff n) ∧ (∀ n, 0 ≤ B.coeff n) ∧
      (∀ n, 0 ≤ C.coeff n) ∧ (∀ n, 0 ≤ D.coeff n) ∧
      (∀ n, 0 ≤ A'.coeff n) ∧ (∀ n, 0 ≤ B'.coeff n) ∧
      (∀ n, 0 ≤ C'.coeff n) ∧ (∀ n, 0 ≤ D'.coeff n) ∧
      (∀ i : ℕ, f.coeff i ≤ (b : ℤ) + 1) ∧
      (∀ j : ℕ, h.coeff j ≤ (a : ℤ) + 1) ∧
      (∀ (I J : Finset ℕ),
        (∑ i ∈ I, f.coeff i) + (∑ j ∈ J, h.coeff j) ≤
          (p : ℤ) + (I.card : ℤ) * (J.card : ℤ)) ∧
      f.natDegree = a ∧ g.natDegree = a ∧ h.natDegree = b ∧ k.natDegree = b ∧
      g = Polynomial.reflect a f ∧ k = Polynomial.reflect b h ∧
      f.eval 1 = (p : ℤ) ∧ h.eval 1 = (p : ℤ) ∧
      Polynomial.map (Int.castRingHom (ZMod p)) f ≠ 0 ∧
      Polynomial.map (Int.castRingHom (ZMod p)) h ≠ 0 ∧
      A.natDegree ≤ p - 1 - a ∧ B.natDegree ≤ p - 1 - a ∧
      C'.natDegree ≤ p - 1 - a ∧ D'.natDegree ≤ p - 1 - a ∧
      C.natDegree ≤ p - 1 - b ∧ D.natDegree ≤ p - 1 - b ∧
      A'.natDegree ≤ p - 1 - b ∧ B'.natDegree ≤ p - 1 - b ∧
      A.eval 1 + B.eval 1 = (r : ℤ) ∧ C.eval 1 + D.eval 1 = (p : ℤ) - (r : ℤ) ∧
      A'.eval 1 + B'.eval 1 = (r : ℤ) ∧ C'.eval 1 + D'.eval 1 = (p : ℤ) - (r : ℤ) ∧
      A * f + B * g + C * h + D * k =
        Polynomial.C (p : ℤ) * Polynomial.cyclotomic p ℤ ∧
      A' * h + B' * k + C' * f + D' * g =
        Polynomial.C (p : ℤ) * Polynomial.cyclotomic p ℤ) →
    False




/-- Negation of the small-span conclusion. -/
lemma mem_board_bounds {p : ℕ} {c : Cell} (hc : c ∈ board p) :
    0 ≤ c.1 ∧ c.1 < (p : ℤ) ∧ 0 ≤ c.2 ∧ c.2 < (p : ℤ) := by
  exact mem_board_iff.mp hc

lemma P_nonempty_of_card {p : ℕ} (hp : p.Prime) {P : Finset Cell} (hcard : P.card = p) :
    P.Nonempty := by
  apply Finset.card_pos.mp
  rw [hcard]
  exact hp.pos

lemma exists_xmin {P : Finset Cell} (hne : P.Nonempty) :
    ∃ x0 : ℤ, (∃ c ∈ P, c.1 = x0) ∧ ∀ c ∈ P, x0 ≤ c.1 := by
  obtain ⟨c0, hc0, hmin⟩ := Finset.exists_min_image P (fun c : Cell => c.1) hne
  exact ⟨c0.1, ⟨c0, hc0, rfl⟩, hmin⟩

lemma exists_xmax {P : Finset Cell} (hne : P.Nonempty) :
    ∃ x1 : ℤ, (∃ c ∈ P, c.1 = x1) ∧ ∀ c ∈ P, c.1 ≤ x1 := by
  obtain ⟨c1, hc1, hmax⟩ := Finset.exists_max_image P (fun c : Cell => c.1) hne
  exact ⟨c1.1, ⟨c1, hc1, rfl⟩, hmax⟩

lemma exists_ymin {P : Finset Cell} (hne : P.Nonempty) :
    ∃ y0 : ℤ, (∃ c ∈ P, c.2 = y0) ∧ ∀ c ∈ P, y0 ≤ c.2 := by
  obtain ⟨c0, hc0, hmin⟩ := Finset.exists_min_image P (fun c : Cell => c.2) hne
  exact ⟨c0.2, ⟨c0, hc0, rfl⟩, hmin⟩

lemma exists_ymax {P : Finset Cell} (hne : P.Nonempty) :
    ∃ y1 : ℤ, (∃ c ∈ P, c.2 = y1) ∧ ∀ c ∈ P, c.2 ≤ y1 := by
  obtain ⟨c1, hc1, hmax⟩ := Finset.exists_max_image P (fun c : Cell => c.2) hne
  exact ⟨c1.2, ⟨c1, hc1, rfl⟩, hmax⟩

/-- If all cells of a `p`-cell subset of the board share the same `x` coordinate,
then some two cells differ by `p-1` in the `y` coordinate. -/
lemma full_column_yspan {p : ℕ} (hp : p.Prime) {P : Finset Cell}
    (hcard : P.card = p) (hsub : P ⊆ board p) (x0 : ℤ)
    (hxall : ∀ c ∈ P, c.1 = x0) :
    ∃ a ∈ P, ∃ b ∈ P, a.2 - b.2 = (p : ℤ) - 1 := by
  classical
  have hp0 : 0 < p := hp.pos
  let Y : Finset ℕ := P.image (fun c : Cell => c.2.toNat)
  have hinj : Set.InjOn (fun c : Cell => c.2.toNat) (P : Set Cell) := by
    intro a ha b hb hEq
    have haP : a ∈ P := ha
    have hbP : b ∈ P := hb
    have hax : a.1 = x0 := hxall a haP
    have hbx : b.1 = x0 := hxall b hbP
    have hbA := mem_board_bounds (hsub haP)
    have hbB := mem_board_bounds (hsub hbP)
    have h1 : ((a.2.toNat : ℕ) : ℤ) = a.2 := Int.toNat_of_nonneg hbA.2.2.1
    have h2 : ((b.2.toNat : ℕ) : ℤ) = b.2 := Int.toNat_of_nonneg hbB.2.2.1
    have hEqZ : a.2 = b.2 := by
      have : ((a.2.toNat : ℕ) : ℤ) = ((b.2.toNat : ℕ) : ℤ) := by exact_mod_cast hEq
      rw [h1, h2] at this
      exact this
    exact Prod.ext (by omega) hEqZ
  have hYcard : Y.card = p := by
    dsimp [Y]
    rw [Finset.card_image_of_injOn hinj]
    exact hcard
  have hYsub : Y ⊆ Finset.range p := by
    intro n hn
    rw [Finset.mem_image] at hn
    obtain ⟨c, hc, rfl⟩ := hn
    rw [Finset.mem_range]
    have hb := mem_board_bounds (hsub hc)
    have h3 : ((c.2.toNat : ℕ) : ℤ) = c.2 := Int.toNat_of_nonneg hb.2.2.1
    have hlt : ((c.2.toNat : ℕ) : ℤ) < (p : ℤ) := by omega
    exact_mod_cast hlt
  have hYeq : Y = Finset.range p := by
    apply Finset.eq_of_subset_of_card_le hYsub
    simp [hYcard]
  have h0mem : 0 ∈ Y := by
    rw [hYeq]; exact Finset.mem_range.mpr hp0
  have hpmem : p - 1 ∈ Y := by
    rw [hYeq]; exact Finset.mem_range.mpr (by omega)
  rw [Finset.mem_image] at h0mem hpmem
  obtain ⟨a, ha, ha0⟩ := h0mem
  obtain ⟨b, hb, hb1⟩ := hpmem
  have hbA := mem_board_bounds (hsub ha)
  have hbB := mem_board_bounds (hsub hb)
  have haCast : ((a.2.toNat : ℕ) : ℤ) = a.2 := Int.toNat_of_nonneg hbA.2.2.1
  have hbCast : ((b.2.toNat : ℕ) : ℤ) = b.2 := Int.toNat_of_nonneg hbB.2.2.1
  have haZ : a.2 = 0 := by
    have : (a.2.toNat : ℤ) = 0 := by exact_mod_cast ha0
    omega
  have hbZ : b.2 = (p : ℤ) - 1 := by
    have : (b.2.toNat : ℤ) = ((p - 1 : ℕ) : ℤ) := by exact_mod_cast hb1
    have hcast : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ p)]; simp
    omega
  exact ⟨b, hb, a, ha, by omega⟩

lemma full_row_xspan {p : ℕ} (hp : p.Prime) {P : Finset Cell}
    (hcard : P.card = p) (hsub : P ⊆ board p) (y0 : ℤ)
    (hyall : ∀ c ∈ P, c.2 = y0) :
    ∃ a ∈ P, ∃ b ∈ P, a.1 - b.1 = (p : ℤ) - 1 := by
  classical
  have hp0 : 0 < p := hp.pos
  let Xs : Finset ℕ := P.image (fun c : Cell => c.1.toNat)
  have hinj : Set.InjOn (fun c : Cell => c.1.toNat) (P : Set Cell) := by
    intro a ha b hb hEq
    have haP : a ∈ P := ha
    have hbP : b ∈ P := hb
    have hay : a.2 = y0 := hyall a haP
    have hby : b.2 = y0 := hyall b hbP
    have hbA := mem_board_bounds (hsub haP)
    have hbB := mem_board_bounds (hsub hbP)
    have h1 : ((a.1.toNat : ℕ) : ℤ) = a.1 := Int.toNat_of_nonneg hbA.1
    have h2 : ((b.1.toNat : ℕ) : ℤ) = b.1 := Int.toNat_of_nonneg hbB.1
    have hEqZ : a.1 = b.1 := by
      have : ((a.1.toNat : ℕ) : ℤ) = ((b.1.toNat : ℕ) : ℤ) := by exact_mod_cast hEq
      rw [h1, h2] at this
      exact this
    exact Prod.ext hEqZ (by omega)
  have hXcard : Xs.card = p := by
    dsimp [Xs]
    rw [Finset.card_image_of_injOn hinj]
    exact hcard
  have hXsub : Xs ⊆ Finset.range p := by
    intro n hn
    rw [Finset.mem_image] at hn
    obtain ⟨c, hc, rfl⟩ := hn
    rw [Finset.mem_range]
    have hb := mem_board_bounds (hsub hc)
    have h3 : ((c.1.toNat : ℕ) : ℤ) = c.1 := Int.toNat_of_nonneg hb.1
    have hlt : ((c.1.toNat : ℕ) : ℤ) < (p : ℤ) := by omega
    exact_mod_cast hlt
  have hXeq : Xs = Finset.range p := by
    apply Finset.eq_of_subset_of_card_le hXsub
    simp [hXcard]
  have h0mem : 0 ∈ Xs := by
    rw [hXeq]; exact Finset.mem_range.mpr hp0
  have hpmem : p - 1 ∈ Xs := by
    rw [hXeq]; exact Finset.mem_range.mpr (by omega)
  rw [Finset.mem_image] at h0mem hpmem
  obtain ⟨a, ha, ha0⟩ := h0mem
  obtain ⟨b, hb, hb1⟩ := hpmem
  have hbA := mem_board_bounds (hsub ha)
  have hbB := mem_board_bounds (hsub hb)
  have haCast : ((a.1.toNat : ℕ) : ℤ) = a.1 := Int.toNat_of_nonneg hbA.1
  have hbCast : ((b.1.toNat : ℕ) : ℤ) = b.1 := Int.toNat_of_nonneg hbB.1
  have haZ : a.1 = 0 := by
    have : (a.1.toNat : ℤ) = 0 := by exact_mod_cast ha0
    omega
  have hbZ : b.1 = (p : ℤ) - 1 := by
    have : (((b.1.toNat : ℕ) : ℤ)) = ((p - 1 : ℕ) : ℤ) := by exact_mod_cast hb1
    have hcast : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ p)]; simp
    omega
  exact ⟨b, hb, a, ha, by omega⟩

/-- Geometric setup extracted from a hypothetical small-span counterexample. -/
lemma geom_setup {p : ℕ} (hp : p.Prime) (hodd : Odd p) {P : Finset Cell}
    (hcard : P.card = p) (hsub : P ⊆ board p)
    (hbound : ∀ a ∈ P, ∀ b ∈ P,
      a.1 - b.1 < (p : ℤ) - 1 ∧ a.2 - b.2 < (p : ℤ) - 1)
    (hnot : (∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, ∀ d ∈ P, (a.1 - b.1) + (c.2 - d.2) < (p : ℤ))) :
    ∃ (x0 x1 y0 y1 : ℤ) (a b : ℕ),
      (∃ c ∈ P, c.1 = x0) ∧ (∀ c ∈ P, x0 ≤ c.1) ∧
      (∃ c ∈ P, c.1 = x1) ∧ (∀ c ∈ P, c.1 ≤ x1) ∧
      (∃ c ∈ P, c.2 = y0) ∧ (∀ c ∈ P, y0 ≤ c.2) ∧
      (∃ c ∈ P, c.2 = y1) ∧ (∀ c ∈ P, c.2 ≤ y1) ∧
      (a : ℤ) = x1 - x0 ∧ (b : ℤ) = y1 - y0 ∧
      1 ≤ a ∧ 1 ≤ b ∧ a + b ≤ p - 1 ∧ p < (a + 1) * (b + 1) := by
  classical
  have hne := P_nonempty_of_card hp hcard
  obtain ⟨x0, hx0mem, hx0le⟩ := exists_xmin (P := P) hne
  obtain ⟨x1, hx1mem, hx1ge⟩ := exists_xmax (P := P) hne
  obtain ⟨y0, hy0mem, hy0le⟩ := exists_ymin (P := P) hne
  obtain ⟨y1, hy1mem, hy1ge⟩ := exists_ymax (P := P) hne
  obtain ⟨c0x, hc0x, hc0x_eq⟩ := hx0mem
  obtain ⟨c1x, hc1x, hc1x_eq⟩ := hx1mem
  obtain ⟨c0y, hc0y, hc0y_eq⟩ := hy0mem
  obtain ⟨c1y, hc1y, hc1y_eq⟩ := hy1mem
  have hab_nonnegx : 0 ≤ x1 - x0 := by
    have := hx0le c1x hc1x
    omega
  have hab_nonneg_y : 0 ≤ y1 - y0 := by
    have := hy0le c1y hc1y
    omega
  have hx1c : (x1 - x0).toNat = (x1 - x0).toNat := rfl
  let a : ℕ := (x1 - x0).toNat
  let b : ℕ := (y1 - y0).toNat
  have haZ : (a : ℤ) = x1 - x0 := Int.toNat_of_nonneg hab_nonnegx
  have hbZ : (b : ℤ) = y1 - y0 := Int.toNat_of_nonneg hab_nonneg_y
  -- small-span bound on the actual spans
  have hbound_span_x : x1 - x0 < (p : ℤ) - 1 := by
    have := (hbound c1x hc1x c0x hc0x).1
    rw [hc1x_eq, hc0x_eq] at this
    exact this
  have hbound_span_y : y1 - y0 < (p : ℤ) - 1 := by
    have := (hbound c1y hc1y c0y hc0y).2
    rw [hc1y_eq, hc0y_eq] at this
    exact this
  -- a,b ≥ 1
  have ha1 : 1 ≤ a := by
    by_contra hlt
    have ha0 : a = 0 := by omega
    have hxall : ∀ c ∈ P, c.1 = x0 := by
      intro c hc
      have hle := hx0le c hc
      have hle1 := hx1ge c hc
      have hspan : (a : ℤ) = 0 := by exact_mod_cast ha0
      omega
    obtain ⟨c1, hc1, c0, hc0, hdiff⟩ :=
      full_column_yspan hp hcard hsub x0 hxall
    have := (hbound c1 hc1 c0 hc0).2
    omega
  have hb1 : 1 ≤ b := by
    by_contra hlt
    have hb0 : b = 0 := by omega
    have hyall : ∀ c ∈ P, c.2 = y0 := by
      intro c hc
      have hle := hy0le c hc
      have hle1 := hy1ge c hc
      have hspan : (b : ℤ) = 0 := by exact_mod_cast hb0
      omega
    obtain ⟨c1, hc1, c0, hc0, hdiff⟩ :=
      full_row_xspan hp hcard hsub y0 hyall
    have := (hbound c1 hc1 c0 hc0).1
    omega
  -- a + b ≤ p - 1
  have hab_bound : a + b ≤ p - 1 := by
    have hlt := hnot c1x hc1x c0x hc0x c1y hc1y c0y hc0y
    rw [hc1x_eq, hc0x_eq, hc1y_eq, hc0y_eq] at hlt
    have hcast : ((a + b : ℕ) : ℤ) = (x1 - x0) + (y1 - y0) := by
      push_cast; rw [haZ, hbZ]
    have : ((a + b : ℕ) : ℤ) < (p : ℤ) := by omega
    have : a + b < p := by exact_mod_cast this
    omega
  -- inject P into the bbox (a+1) x (b+1)
  let φ : Cell → ℕ × ℕ := fun c => ((c.1 - x0).toNat, (c.2 - y0).toNat)
  have hφ_mem : ∀ c ∈ P, φ c ∈ (Finset.range (a + 1)).product (Finset.range (b + 1)) := by
    intro c hc
    rw [Finset.product_eq_sprod, Finset.mem_product, Finset.mem_range, Finset.mem_range]
    constructor
    · have h1 : x0 ≤ c.1 := hx0le c hc
      have h2 : c.1 ≤ x1 := hx1ge c hc
      have hnonneg : 0 ≤ c.1 - x0 := by omega
      have hle : c.1 - x0 ≤ (a : ℤ) := by rw [haZ]; omega
      have hcast : (((c.1 - x0).toNat : ℕ) : ℤ) ≤ ((a : ℕ) : ℤ) := by
        rw [Int.toNat_of_nonneg hnonneg]; exact hle
      have hleNat : (c.1 - x0).toNat ≤ a := by exact_mod_cast hcast
      exact Nat.lt_succ_of_le hleNat
    · have h1 : y0 ≤ c.2 := hy0le c hc
      have h2 : c.2 ≤ y1 := hy1ge c hc
      have hnonneg : 0 ≤ c.2 - y0 := by omega
      have hle : c.2 - y0 ≤ (b : ℤ) := by rw [hbZ]; omega
      have hcast : (((c.2 - y0).toNat : ℕ) : ℤ) ≤ ((b : ℕ) : ℤ) := by
        rw [Int.toNat_of_nonneg hnonneg]; exact hle
      have hleNat : (c.2 - y0).toNat ≤ b := by exact_mod_cast hcast
      exact Nat.lt_succ_of_le hleNat
  have hφ_inj : Set.InjOn φ (P : Set Cell) := by
    intro c hc d hd hEq
    have hcP : c ∈ P := hc
    have hdP : d ∈ P := hd
    have h1 : (c.1 - x0).toNat = (d.1 - x0).toNat := congrArg Prod.fst hEq
    have h2 : (c.2 - y0).toNat = (d.2 - y0).toNat := congrArg Prod.snd hEq
    have hnc : 0 ≤ c.1 - x0 := by have := hx0le c hcP; omega
    have hnd : 0 ≤ d.1 - x0 := by have := hx0le d hdP; omega
    have hnc2 : 0 ≤ c.2 - y0 := by have := hy0le c hcP; omega
    have hnd2 : 0 ≤ d.2 - y0 := by have := hy0le d hdP; omega
    have h1Z : c.1 - x0 = d.1 - x0 := by
      have := congrArg (fun n : ℕ => (n : ℤ)) h1
      rw [Int.toNat_of_nonneg hnc, Int.toNat_of_nonneg hnd] at this
      exact this
    have h2Z : c.2 - y0 = d.2 - y0 := by
      have := congrArg (fun n : ℕ => (n : ℤ)) h2
      rw [Int.toNat_of_nonneg hnc2, Int.toNat_of_nonneg hnd2] at this
      exact this
    exact Prod.ext (by omega) (by omega)
  have hcard_le : p ≤ (a + 1) * (b + 1) := by
    let S : Finset (ℕ × ℕ) := P.image φ
    have hsub_img : S ⊆ (Finset.range (a + 1)).product (Finset.range (b + 1)) := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨c, hc, rfl⟩ := hx
      exact hφ_mem c hc
    have himgcard : S.card = p := by
      dsimp [S]
      rw [Finset.card_image_of_injOn hφ_inj, hcard]
    have hsubset := Finset.card_le_card hsub_img
    rw [himgcard, Finset.product_eq_sprod, Finset.card_product, Finset.card_range,
      Finset.card_range] at hsubset
    exact hsubset
  have hprod_gt : p < (a + 1) * (b + 1) := by
    rcases lt_or_eq_of_le hcard_le with hlt | heq
    · exact hlt
    · exfalso
      have hdvd : (a + 1) ∣ p := ⟨b + 1, heq⟩
      have ha2 : 2 ≤ a + 1 := by omega
      have hcases := hp.eq_one_or_self_of_dvd (a + 1) hdvd
      rcases hcases with h1 | hp_eq
      · omega
      · have hbpos : 0 < b + 1 := by omega
        rw [hp_eq] at heq
        have : b + 1 = 1 := by
          have := Nat.mul_left_cancel (by omega : 0 < p) (by simpa [mul_comm] using heq : p * 1 = p * (b + 1))
          exact this.symm
        omega
  exact ⟨x0, x1, y0, y1, a, b, ⟨c0x, hc0x, hc0x_eq⟩, hx0le, ⟨c1x, hc1x, hc1x_eq⟩, hx1ge,
    ⟨c0y, hc0y, hc0y_eq⟩, hy0le, ⟨c1y, hc1y, hc1y_eq⟩, hy1ge, haZ, hbZ, ha1, hb1, hab_bound, hprod_gt⟩





lemma move_add (m : Motion) (a b : Cell) :
    m.move (a + b) = m.move a + m.move b := by
  rcases m with ⟨s, nx, ny⟩
  rcases a with ⟨a1, a2⟩
  rcases b with ⟨b1, b2⟩
  cases s <;> cases nx <;> cases ny <;>
    simp [Motion.move] <;> omega

lemma move_sub (m : Motion) (a b : Cell) :
    m.move (a - b) = m.move a - m.move b := by
  rcases m with ⟨s, nx, ny⟩
  rcases a with ⟨a1, a2⟩
  rcases b with ⟨b1, b2⟩
  cases s <;> cases nx <;> cases ny <;>
    simp [Motion.move] <;> omega

lemma move_zero (m : Motion) : m.move (0, 0) = (0, 0) := by
  rcases m with ⟨s, nx, ny⟩
  cases s <;> cases nx <;> cases ny <;> simp [Motion.move]

lemma reflect_sum_X_pow {ι : Type*} (s : Finset ι) (e : ι → ℕ) (N : ℕ)
    (he : ∀ i ∈ s, e i ≤ N) :
    Polynomial.reflect N (∑ i ∈ s, (X : ℤ[X]) ^ e i) =
      ∑ i ∈ s, (X : ℤ[X]) ^ (N - e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.reflect_add,
        Polynomial.reflect_monomial]
      have hle : e a ≤ N := he a (Finset.mem_insert_self a s)
      rw [Polynomial.revAt_le hle]
      rw [ih (fun i hi => he i (Finset.mem_insert_of_mem hi))]

lemma sum_X_pow_mul {ι : Type*} (s : Finset ι) (e : ι → ℕ) (k : ℕ) :
    (X : ℤ[X]) ^ k * (∑ i ∈ s, (X : ℤ[X]) ^ e i) =
      ∑ i ∈ s, (X : ℤ[X]) ^ (k + e i) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← pow_add]

lemma sum_X_pow_add_left {ι : Type*} (s : Finset ι) (e : ι → ℕ) (k : ℕ) :
    (∑ i ∈ s, (X : ℤ[X]) ^ (k + e i)) =
      (X : ℤ[X]) ^ k * ∑ i ∈ s, (X : ℤ[X]) ^ e i := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← pow_add]

/-- Sum over a congruent copy is the sum over the pattern. -/
lemma sum_over_copy (P : Finset Cell) (m : Motion) (v : Cell) (g : Cell → ℤ[X]) :
    ∑ x ∈ copy P m v, g x = ∑ c ∈ P, g (m.move c + v) := by
  classical
  rw [copy]
  exact Finset.sum_image (fun a _ha b _hb hEq => by
    have h1 : m.move a = m.move b := add_right_cancel hEq
    exact move_injective m h1)

/-- Profile in the x coordinate relative to `x0`. -/
lemma profX_eval_one (P : Finset Cell) (x0 : ℤ) :
    ((∑ c ∈ P, (X : ℤ[X]) ^ (c.1 - x0).toNat)).eval 1 = (P.card : ℤ) := by
  rw [eval_sum_X_pow_one]

lemma profY_eval_one (P : Finset Cell) (y0 : ℤ) :
    ((∑ c ∈ P, (X : ℤ[X]) ^ (c.2 - y0).toNat)).eval 1 = (P.card : ℤ) := by
  rw [eval_sum_X_pow_one]

lemma profX_natDegree_le (P : Finset Cell) (x0 : ℤ) (a : ℕ)
    (h : ∀ c ∈ P, (c.1 - x0).toNat ≤ a) : ((∑ c ∈ P, (X : ℤ[X]) ^ (c.1 - x0).toNat)).natDegree ≤ a := by
  apply natDegree_sum_X_pow_le
  intro c hc
  exact h c hc

lemma profY_natDegree_le (P : Finset Cell) (y0 : ℤ) (b : ℕ)
    (h : ∀ c ∈ P, (c.2 - y0).toNat ≤ b) : ((∑ c ∈ P, (X : ℤ[X]) ^ (c.2 - y0).toNat)).natDegree ≤ b := by
  apply natDegree_sum_X_pow_le
  intro c hc
  exact h c hc

lemma profX_coeff_pos_of_mem (P : Finset Cell) (x0 : ℤ) (c : Cell) (hc : c ∈ P) :
    1 ≤ ((∑ c ∈ P, (X : ℤ[X]) ^ (c.1 - x0).toNat)).coeff (c.1 - x0).toNat := by
  rw [coeff_sum_X_pow]
  have hterm : (if (c.1 - x0).toNat = (c.1 - x0).toNat then (1 : ℤ) else 0) = 1 := by simp
  have hnonneg : ∀ b ∈ P, (0 : ℤ) ≤ (if (b.1 - x0).toNat = (c.1 - x0).toNat then (1 : ℤ) else 0) := by
    intro b hb; split_ifs <;> norm_num
  have hsum : (∑ b ∈ P, (if (b.1 - x0).toNat = (c.1 - x0).toNat then (1 : ℤ) else 0)) =
      (if (c.1 - x0).toNat = (c.1 - x0).toNat then (1 : ℤ) else 0) +
      ∑ b ∈ P.erase c, (if (b.1 - x0).toNat = (c.1 - x0).toNat then (1 : ℤ) else 0) := by
    rw [← Finset.add_sum_erase P _ hc]
  have hErase_nonneg : 0 ≤ ∑ b ∈ P.erase c,
      (if (b.1 - x0).toNat = (c.1 - x0).toNat then (1 : ℤ) else 0) := by
    apply Finset.sum_nonneg
    intro b hb
    split_ifs <;> norm_num
  omega

lemma profY_coeff_pos_of_mem (P : Finset Cell) (y0 : ℤ) (c : Cell) (hc : c ∈ P) :
    1 ≤ ((∑ c ∈ P, (X : ℤ[X]) ^ (c.2 - y0).toNat)).coeff (c.2 - y0).toNat := by
  rw [coeff_sum_X_pow]
  have hnonneg : ∀ b ∈ P, (0 : ℤ) ≤ (if (b.2 - y0).toNat = (c.2 - y0).toNat then (1 : ℤ) else 0) := by
    intro b hb; split_ifs <;> norm_num
  rw [← Finset.add_sum_erase P _ hc]
  have hErase_nonneg : 0 ≤ ∑ b ∈ P.erase c,
      (if (b.2 - y0).toNat = (c.2 - y0).toNat then (1 : ℤ) else 0) := by
    apply Finset.sum_nonneg
    intro b hb
    split_ifs <;> norm_num
  simp





lemma toNat_sub_sub {u : ℤ} {a r : ℕ} (h1 : r ≤ a) (h2 : (a : ℤ) ≤ u) :
    (u - (r : ℤ)).toNat = (u - (a : ℤ)).toNat + (a - r) := by
  apply Nat.cast_injective (R := ℤ)
  rw [Nat.cast_add]
  have h3 : 0 ≤ u - (r : ℤ) := by
    have : (r : ℤ) ≤ (a : ℤ) := by exact_mod_cast h1
    omega
  have h4 : 0 ≤ u - (a : ℤ) := by omega
  rw [Int.toNat_of_nonneg h3, Int.toNat_of_nonneg h4, Nat.cast_sub h1]
  ring

lemma toNat_add_nat {u : ℤ} {r : ℕ} (h1 : 0 ≤ u) :
    (u + (r : ℤ)).toNat = u.toNat + r := by
  apply Nat.cast_injective (R := ℤ)
  rw [Nat.cast_add]
  have h3 : 0 ≤ u + (r : ℤ) := by positivity
  rw [Int.toNat_of_nonneg h3, Int.toNat_of_nonneg h1]

lemma copy_col_sum {p : ℕ} (P : Finset Cell) (x0 y0 : ℤ) (a b : ℕ)
    (m : Motion) (v : Cell) (u : ℤ)
    (hu : u = (m.move (x0, y0)).1 + v.1)
    (hfits : copy P m v ⊆ board p)
    (hx0le : ∀ c ∈ P, x0 ≤ c.1) (hx0mem : ∃ c ∈ P, c.1 = x0)
    (hx1le : ∀ c ∈ P, c.1 - x0 ≤ (a : ℤ)) (hxamem : ∃ c ∈ P, c.1 - x0 = (a : ℤ))
    (hy0le : ∀ c ∈ P, y0 ≤ c.2) (hy0mem : ∃ c ∈ P, c.2 = y0)
    (hyle : ∀ c ∈ P, c.2 - y0 ≤ (b : ℤ)) (hybmem : ∃ c ∈ P, c.2 - y0 = (b : ℤ)) :
    ∑ x ∈ copy P m v, (X : ℤ[X]) ^ x.1.toNat =
      if m.swap then
        (if m.negx then
            (X : ℤ[X]) ^ (u - (b : ℤ)).toNat * Polynomial.reflect b ((∑ c ∈ P, (X : ℤ[X]) ^ (c.2 - y0).toNat))
          else (X : ℤ[X]) ^ u.toNat * (∑ c ∈ P, (X : ℤ[X]) ^ (c.2 - y0).toNat))
      else
        (if m.negx then
            (X : ℤ[X]) ^ (u - (a : ℤ)).toNat * Polynomial.reflect a ((∑ c ∈ P, (X : ℤ[X]) ^ (c.1 - x0).toNat))
          else (X : ℤ[X]) ^ u.toNat * (∑ c ∈ P, (X : ℤ[X]) ^ (c.1 - x0).toNat)) := by
  classical
  rw [sum_over_copy]
  obtain ⟨s, nx, ny⟩ := m
  cases s <;> cases nx
  · -- swap = false, negx = false
    simp only [Bool.false_eq_true, if_false, if_true]
    have hu0 : u = x0 + v.1 := by
      simpa [Motion.move] using hu
    have hu_nonneg : 0 ≤ u := by
      obtain ⟨c0, hc0, hc0x⟩ := hx0mem
      have hmem : (⟨false, false, ny⟩ : Motion).move c0 + v ∈ board p :=
        hfits (by rw [copy, Finset.mem_image]; exact ⟨c0, hc0, rfl⟩)
      have hb := mem_board_iff.mp hmem
      simp [Motion.move] at hb
      omega
    have hterm : ∀ c ∈ P,
        (X : ℤ[X]) ^ (((⟨false, false, ny⟩ : Motion).move c + v).1.toNat) =
          (X : ℤ[X]) ^ u.toNat * (X : ℤ[X]) ^ (c.1 - x0).toNat := by
      intro c hc
      have hcoord : (((⟨false, false, ny⟩ : Motion).move c + v).1) = u + (c.1 - x0) := by
        simp [Motion.move]
        omega
      have hr_nonneg : 0 ≤ c.1 - x0 := by
        have := hx0le c hc; omega
      have hexp : ((((⟨false, false, ny⟩ : Motion).move c + v).1).toNat) =
          u.toNat + (c.1 - x0).toNat := by
        rw [hcoord]
        exact Int.toNat_add hu_nonneg hr_nonneg
      rw [hexp, pow_add]
    rw [Finset.sum_congr rfl (fun c hc => hterm c hc)]
    rw [Finset.mul_sum]
  · -- swap = false, negx = true
    simp only [Bool.false_eq_true, if_false, if_true]
    have huB : u = -x0 + v.1 := by
      simpa [Motion.move] using hu
    have hua_nonneg : 0 ≤ u - (a : ℤ) := by
      obtain ⟨cA, hcA, hcA_eq⟩ := hxamem
      have hmem : ((⟨false, true, ny⟩ : Motion).move cA + v) ∈ board p :=
        hfits (by rw [copy, Finset.mem_image]; exact ⟨cA, hcA, rfl⟩)
      have hb := mem_board_iff.mp hmem
      simp [Motion.move] at hb
      omega
    have hle_bound : ∀ c ∈ P, (c.1 - x0).toNat ≤ a := by
      intro c hc
      have hr_nonneg : 0 ≤ c.1 - x0 := by have := hx0le c hc; omega
      have hle := hx1le c hc
      have : (((c.1 - x0).toNat : ℕ) : ℤ) ≤ (a : ℤ) := by
        rw [Int.toNat_of_nonneg hr_nonneg]; exact hle
      exact_mod_cast this
    have hrefl : Polynomial.reflect a ((∑ c ∈ P, (X : ℤ[X]) ^ (c.1 - x0).toNat)) =
        ∑ c ∈ P, (X : ℤ[X]) ^ (a - (c.1 - x0).toNat) := by
      exact reflect_sum_X_pow P (fun c => (c.1 - x0).toNat) a
        (fun c hc => hle_bound c hc)
    have hterm : ∀ c ∈ P,
        (X : ℤ[X]) ^ (((⟨false, true, ny⟩ : Motion).move c + v).1.toNat) =
          (X : ℤ[X]) ^ (u - (a : ℤ)).toNat * (X : ℤ[X]) ^ (a - (c.1 - x0).toNat) := by
      intro c hc
      have hr_nonneg : 0 ≤ c.1 - x0 := by have := hx0le c hc; omega
      have hrcast : c.1 - x0 = (((c.1 - x0).toNat : ℕ) : ℤ) :=
        (Int.toNat_of_nonneg hr_nonneg).symm
      have hcoord : (((⟨false, true, ny⟩ : Motion).move c + v).1) =
          u - (((c.1 - x0).toNat : ℕ) : ℤ) := by
        simp [Motion.move]
        rw [hrcast]
        omega
      have hua : (a : ℤ) ≤ u := by omega
      have hexp : ((((⟨false, true, ny⟩ : Motion).move c + v).1).toNat) =
          (u - (a : ℤ)).toNat + (a - (c.1 - x0).toNat) := by
        rw [hcoord]
        exact toNat_sub_sub (hle_bound c hc) hua
      rw [hexp, pow_add]
    rw [Finset.sum_congr rfl (fun c hc => hterm c hc)]
    rw [hrefl]
    rw [Finset.mul_sum]
  · -- swap = true, negx = false
    simp only [Bool.false_eq_true, if_false, if_true]
    have huC : u = y0 + v.1 := by
      simpa [Motion.move] using hu
    have hu_nonneg : 0 ≤ u := by
      obtain ⟨c0, hc0, hc0y⟩ := hy0mem
      have hmem : ((⟨true, false, ny⟩ : Motion).move c0 + v) ∈ board p :=
        hfits (by rw [copy, Finset.mem_image]; exact ⟨c0, hc0, rfl⟩)
      have hb := mem_board_iff.mp hmem
      simp [Motion.move] at hb
      omega
    have hterm : ∀ c ∈ P,
        (X : ℤ[X]) ^ (((⟨true, false, ny⟩ : Motion).move c + v).1.toNat) =
          (X : ℤ[X]) ^ u.toNat * (X : ℤ[X]) ^ (c.2 - y0).toNat := by
      intro c hc
      have hcoord : (((⟨true, false, ny⟩ : Motion).move c + v).1) = u + (c.2 - y0) := by
        simp [Motion.move]
        omega
      have hr_nonneg : 0 ≤ c.2 - y0 := by have := hy0le c hc; omega
      have hexp : ((((⟨true, false, ny⟩ : Motion).move c + v).1).toNat) =
          u.toNat + (c.2 - y0).toNat := by
        rw [hcoord]
        exact Int.toNat_add hu_nonneg hr_nonneg
      rw [hexp, pow_add]
    rw [Finset.sum_congr rfl (fun c hc => hterm c hc)]
    rw [Finset.mul_sum]
  · -- swap = true, negx = true
    simp only [Bool.false_eq_true, if_false, if_true]
    have huD : u = -y0 + v.1 := by
      simpa [Motion.move] using hu
    have hub_nonneg : 0 ≤ u - (b : ℤ) := by
      obtain ⟨cB, hcB, hcB_eq⟩ := hybmem
      have hmem : ((⟨true, true, ny⟩ : Motion).move cB + v) ∈ board p :=
        hfits (by rw [copy, Finset.mem_image]; exact ⟨cB, hcB, rfl⟩)
      have hb := mem_board_iff.mp hmem
      simp [Motion.move] at hb
      omega
    have hle_bound : ∀ c ∈ P, (c.2 - y0).toNat ≤ b := by
      intro c hc
      have hr_nonneg : 0 ≤ c.2 - y0 := by have := hy0le c hc; omega
      have hle := hyle c hc
      have : (((c.2 - y0).toNat : ℕ) : ℤ) ≤ (b : ℤ) := by
        rw [Int.toNat_of_nonneg hr_nonneg]; exact hle
      exact_mod_cast this
    have hrefl : Polynomial.reflect b ((∑ c ∈ P, (X : ℤ[X]) ^ (c.2 - y0).toNat)) =
        ∑ c ∈ P, (X : ℤ[X]) ^ (b - (c.2 - y0).toNat) := by
      exact reflect_sum_X_pow P (fun c => (c.2 - y0).toNat) b
        (fun c hc => hle_bound c hc)
    have hterm : ∀ c ∈ P,
        (X : ℤ[X]) ^ (((⟨true, true, ny⟩ : Motion).move c + v).1.toNat) =
          (X : ℤ[X]) ^ (u - (b : ℤ)).toNat * (X : ℤ[X]) ^ (b - (c.2 - y0).toNat) := by
      intro c hc
      have hr_nonneg : 0 ≤ c.2 - y0 := by have := hy0le c hc; omega
      have hrcast : c.2 - y0 = (((c.2 - y0).toNat : ℕ) : ℤ) :=
        (Int.toNat_of_nonneg hr_nonneg).symm
      have hcoord : (((⟨true, true, ny⟩ : Motion).move c + v).1) =
          u - (((c.2 - y0).toNat : ℕ) : ℤ) := by
        simp [Motion.move]
        rw [hrcast]
        omega
      have hub : (b : ℤ) ≤ u := by omega
      have hexp : ((((⟨true, true, ny⟩ : Motion).move c + v).1).toNat) =
          (u - (b : ℤ)).toNat + (b - (c.2 - y0).toNat) := by
        rw [hcoord]
        exact toNat_sub_sub (hle_bound c hc) hub
      rw [hexp, pow_add]
    rw [Finset.sum_congr rfl (fun c hc => hterm c hc)]
    rw [hrefl]
    rw [Finset.mul_sum]





lemma copy_row_sum {p : ℕ} (P : Finset Cell) (x0 y0 : ℤ) (a b : ℕ)
    (m : Motion) (v : Cell) (w : ℤ)
    (hw : w = (m.move (x0, y0)).2 + v.2)
    (hfits : copy P m v ⊆ board p)
    (hx0le : ∀ c ∈ P, x0 ≤ c.1) (hx0mem : ∃ c ∈ P, c.1 = x0)
    (hx1le : ∀ c ∈ P, c.1 - x0 ≤ (a : ℤ)) (hxamem : ∃ c ∈ P, c.1 - x0 = (a : ℤ))
    (hy0le : ∀ c ∈ P, y0 ≤ c.2) (hy0mem : ∃ c ∈ P, c.2 = y0)
    (hyle : ∀ c ∈ P, c.2 - y0 ≤ (b : ℤ)) (hybmem : ∃ c ∈ P, c.2 - y0 = (b : ℤ)) :
    ∑ x ∈ copy P m v, (X : ℤ[X]) ^ x.2.toNat =
      if m.swap then
        (if m.negy then
            (X : ℤ[X]) ^ (w - (a : ℤ)).toNat * Polynomial.reflect a ((∑ c ∈ P, (X : ℤ[X]) ^ (c.1 - x0).toNat))
          else (X : ℤ[X]) ^ w.toNat * (∑ c ∈ P, (X : ℤ[X]) ^ (c.1 - x0).toNat))
      else
        (if m.negy then
            (X : ℤ[X]) ^ (w - (b : ℤ)).toNat * Polynomial.reflect b ((∑ c ∈ P, (X : ℤ[X]) ^ (c.2 - y0).toNat))
          else (X : ℤ[X]) ^ w.toNat * (∑ c ∈ P, (X : ℤ[X]) ^ (c.2 - y0).toNat)) := by
  classical
  rw [sum_over_copy]
  obtain ⟨s, nx, ny⟩ := m
  cases s <;> cases ny
  · -- swap = false, negy = false
    simp only [Bool.false_eq_true, if_false, if_true]
    have hw0 : w = y0 + v.2 := by
      simpa [Motion.move] using hw
    have hw_nonneg : 0 ≤ w := by
      obtain ⟨c0, hc0, hc0y⟩ := hy0mem
      have hmem : ((⟨false, nx, false⟩ : Motion).move c0 + v) ∈ board p :=
        hfits (by rw [copy, Finset.mem_image]; exact ⟨c0, hc0, rfl⟩)
      have hb := mem_board_iff.mp hmem
      simp [Motion.move] at hb
      omega
    have hterm : ∀ c ∈ P,
        (X : ℤ[X]) ^ (((⟨false, nx, false⟩ : Motion).move c + v).2.toNat) =
          (X : ℤ[X]) ^ w.toNat * (X : ℤ[X]) ^ (c.2 - y0).toNat := by
      intro c hc
      have hcoord : (((⟨false, nx, false⟩ : Motion).move c + v).2) = w + (c.2 - y0) := by
        simp [Motion.move]
        omega
      have hr_nonneg : 0 ≤ c.2 - y0 := by have := hy0le c hc; omega
      have hexp : ((((⟨false, nx, false⟩ : Motion).move c + v).2).toNat) =
          w.toNat + (c.2 - y0).toNat := by
        rw [hcoord]
        exact Int.toNat_add hw_nonneg hr_nonneg
      rw [hexp, pow_add]
    rw [Finset.sum_congr rfl (fun c hc => hterm c hc)]
    rw [Finset.mul_sum]
  · -- swap = false, negy = true
    simp only [Bool.false_eq_true, if_false, if_true]
    have hwB : w = -y0 + v.2 := by
      simpa [Motion.move] using hw
    have hwb_nonneg : 0 ≤ w - (b : ℤ) := by
      obtain ⟨cB, hcB, hcB_eq⟩ := hybmem
      have hmem : ((⟨false, nx, true⟩ : Motion).move cB + v) ∈ board p :=
        hfits (by rw [copy, Finset.mem_image]; exact ⟨cB, hcB, rfl⟩)
      have hb := mem_board_iff.mp hmem
      simp [Motion.move] at hb
      omega
    have hle_bound : ∀ c ∈ P, (c.2 - y0).toNat ≤ b := by
      intro c hc
      have hr_nonneg : 0 ≤ c.2 - y0 := by have := hy0le c hc; omega
      have hle := hyle c hc
      have : (((c.2 - y0).toNat : ℕ) : ℤ) ≤ (b : ℤ) := by
        rw [Int.toNat_of_nonneg hr_nonneg]; exact hle
      exact_mod_cast this
    have hrefl : Polynomial.reflect b ((∑ c ∈ P, (X : ℤ[X]) ^ (c.2 - y0).toNat)) =
        ∑ c ∈ P, (X : ℤ[X]) ^ (b - (c.2 - y0).toNat) := by
      exact reflect_sum_X_pow P (fun c => (c.2 - y0).toNat) b
        (fun c hc => hle_bound c hc)
    have hterm : ∀ c ∈ P,
        (X : ℤ[X]) ^ (((⟨false, nx, true⟩ : Motion).move c + v).2.toNat) =
          (X : ℤ[X]) ^ (w - (b : ℤ)).toNat * (X : ℤ[X]) ^ (b - (c.2 - y0).toNat) := by
      intro c hc
      have hr_nonneg : 0 ≤ c.2 - y0 := by have := hy0le c hc; omega
      have hrcast : c.2 - y0 = (((c.2 - y0).toNat : ℕ) : ℤ) :=
        (Int.toNat_of_nonneg hr_nonneg).symm
      have hcoord : (((⟨false, nx, true⟩ : Motion).move c + v).2) =
          w - (((c.2 - y0).toNat : ℕ) : ℤ) := by
        simp [Motion.move]
        rw [hrcast]
        omega
      have hwb : (b : ℤ) ≤ w := by omega
      have hexp : ((((⟨false, nx, true⟩ : Motion).move c + v).2).toNat) =
          (w - (b : ℤ)).toNat + (b - (c.2 - y0).toNat) := by
        rw [hcoord]
        exact toNat_sub_sub (hle_bound c hc) hwb
      rw [hexp, pow_add]
    rw [Finset.sum_congr rfl (fun c hc => hterm c hc)]
    rw [hrefl]
    rw [Finset.mul_sum]
  · -- swap = true, negy = false
    simp only [Bool.false_eq_true, if_false, if_true]
    have hwC : w = x0 + v.2 := by
      simpa [Motion.move] using hw
    have hw_nonneg : 0 ≤ w := by
      obtain ⟨c0, hc0, hc0x⟩ := hx0mem
      have hmem : ((⟨true, nx, false⟩ : Motion).move c0 + v) ∈ board p :=
        hfits (by rw [copy, Finset.mem_image]; exact ⟨c0, hc0, rfl⟩)
      have hb := mem_board_iff.mp hmem
      simp [Motion.move] at hb
      omega
    have hterm : ∀ c ∈ P,
        (X : ℤ[X]) ^ (((⟨true, nx, false⟩ : Motion).move c + v).2.toNat) =
          (X : ℤ[X]) ^ w.toNat * (X : ℤ[X]) ^ (c.1 - x0).toNat := by
      intro c hc
      have hcoord : (((⟨true, nx, false⟩ : Motion).move c + v).2) = w + (c.1 - x0) := by
        simp [Motion.move]
        omega
      have hr_nonneg : 0 ≤ c.1 - x0 := by have := hx0le c hc; omega
      have hexp : ((((⟨true, nx, false⟩ : Motion).move c + v).2).toNat) =
          w.toNat + (c.1 - x0).toNat := by
        rw [hcoord]
        exact Int.toNat_add hw_nonneg hr_nonneg
      rw [hexp, pow_add]
    rw [Finset.sum_congr rfl (fun c hc => hterm c hc)]
    rw [Finset.mul_sum]
  · -- swap = true, negy = true
    simp only [Bool.false_eq_true, if_false, if_true]
    have hwD : w = -x0 + v.2 := by
      simpa [Motion.move] using hw
    have hwa_nonneg : 0 ≤ w - (a : ℤ) := by
      obtain ⟨cA, hcA, hcA_eq⟩ := hxamem
      have hmem : ((⟨true, nx, true⟩ : Motion).move cA + v) ∈ board p :=
        hfits (by rw [copy, Finset.mem_image]; exact ⟨cA, hcA, rfl⟩)
      have hb := mem_board_iff.mp hmem
      simp [Motion.move] at hb
      omega
    have hle_bound : ∀ c ∈ P, (c.1 - x0).toNat ≤ a := by
      intro c hc
      have hr_nonneg : 0 ≤ c.1 - x0 := by have := hx0le c hc; omega
      have hle := hx1le c hc
      have : (((c.1 - x0).toNat : ℕ) : ℤ) ≤ (a : ℤ) := by
        rw [Int.toNat_of_nonneg hr_nonneg]; exact hle
      exact_mod_cast this
    have hrefl : Polynomial.reflect a ((∑ c ∈ P, (X : ℤ[X]) ^ (c.1 - x0).toNat)) =
        ∑ c ∈ P, (X : ℤ[X]) ^ (a - (c.1 - x0).toNat) := by
      exact reflect_sum_X_pow P (fun c => (c.1 - x0).toNat) a
        (fun c hc => hle_bound c hc)
    have hterm : ∀ c ∈ P,
        (X : ℤ[X]) ^ (((⟨true, nx, true⟩ : Motion).move c + v).2.toNat) =
          (X : ℤ[X]) ^ (w - (a : ℤ)).toNat * (X : ℤ[X]) ^ (a - (c.1 - x0).toNat) := by
      intro c hc
      have hr_nonneg : 0 ≤ c.1 - x0 := by have := hx0le c hc; omega
      have hrcast : c.1 - x0 = (((c.1 - x0).toNat : ℕ) : ℤ) :=
        (Int.toNat_of_nonneg hr_nonneg).symm
      have hcoord : (((⟨true, nx, true⟩ : Motion).move c + v).2) =
          w - (((c.1 - x0).toNat : ℕ) : ℤ) := by
        simp [Motion.move]
        rw [hrcast]
        omega
      have hwa : (a : ℤ) ≤ w := by omega
      have hexp : ((((⟨true, nx, true⟩ : Motion).move c + v).2).toNat) =
          (w - (a : ℤ)).toNat + (a - (c.1 - x0).toNat) := by
        rw [hcoord]
        exact toNat_sub_sub (hle_bound c hc) hwa
      rw [hexp, pow_add]
    rw [Finset.sum_congr rfl (fun c hc => hterm c hc)]
    rw [hrefl]
    rw [Finset.mul_sum]





/-- Push a sum over the board onto the disjoint copies of the tiling. -/
lemma sum_over_tiling {p : ℕ} {P : Finset Cell}
    (m : Fin p → Motion) (v : Fin p → Cell)
    (hfits : ∀ j, copy P (m j) (v j) ⊆ board p)
    (hdisj : ∀ i j, i ≠ j → copy P (m i) (v i) ∩ copy P (m j) (v j) = ∅)
    (hcover : ∀ x ∈ board p, ∃ j, x ∈ copy P (m j) (v j))
    {α : Type*} [AddCommMonoid α] (g : Cell → α) :
    (∑ x ∈ board p, g x) = ∑ i : Fin p, ∑ c ∈ P, g ((m i).move c + v i) := by
  classical
  have hcover' : ∀ x ∈ board p, ∃ i ∈ (Finset.univ : Finset (Fin p)),
      x ∈ copy P (m i) (v i) := by
    intro x hx; obtain ⟨i, hi⟩ := hcover x hx; exact ⟨i, Finset.mem_univ i, hi⟩
  have hunion : (Finset.univ : Finset (Fin p)).biUnion
      (fun i => copy P (m i) (v i)) = board p := by
    apply Finset.Subset.antisymm
    · intro x hx
      rw [Finset.mem_biUnion] at hx
      obtain ⟨i, _, hxi⟩ := hx
      exact hfits i hxi
    · intro x hx
      rw [Finset.mem_biUnion]
      exact hcover' x hx
  have hpair : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin p)) : Set (Fin p))
      (fun i => copy P (m i) (v i)) := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro x hxi hxj
    have hmem : x ∈ copy P (m i) (v i) ∩ copy P (m j) (v j) :=
      Finset.mem_inter.mpr ⟨hxi, hxj⟩
    rw [hdisj i j hij] at hmem
    exact Finset.notMem_empty x hmem
  have hsumcopy : ∀ i : Fin p,
      (∑ x ∈ copy P (m i) (v i), g x) =
        ∑ c ∈ P, g ((m i).move c + v i) := by
    intro i
    rw [copy]
    exact Finset.sum_image (fun a _ha b _hb hEq => by
      have h := move_injective (m i) (add_right_cancel hEq)
      exact h)
  calc
    (∑ x ∈ board p, g x)
        = ∑ x ∈ (Finset.univ : Finset (Fin p)).biUnion
            (fun i => copy P (m i) (v i)), g x := by rw [hunion]
    _ = ∑ i : Fin p, ∑ x ∈ copy P (m i) (v i), g x := by
          rw [Finset.sum_biUnion hpair]
    _ = ∑ i : Fin p, ∑ c ∈ P, g ((m i).move c + v i) := by
          apply Finset.sum_congr rfl
          intro i _
          exact hsumcopy i

lemma sum_ite_mul {ι : Type*} (s : Finset ι) (q : ι → Prop) [DecidablePred q]
    (g : ι → ℤ[X]) (f : ℤ[X]) :
    (∑ j ∈ s, (if q j then g j * f else 0)) =
      (∑ j ∈ s, (if q j then g j else 0)) * f := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> simp

lemma col_identity {p : ℕ} (hp : p.Prime) (P : Finset Cell) (x0 y0 : ℤ) (a b : ℕ)
    (m : Fin p → Motion) (v : Fin p → Cell) (u : Fin p → ℤ)
    (hu : ∀ j, u j = ((m j).move (x0, y0)).1 + (v j).1)
    (hfits : ∀ j, copy P (m j) (v j) ⊆ board p)
    (hdisj : ∀ i j, i ≠ j → copy P (m i) (v i) ∩ copy P (m j) (v j) = ∅)
    (hcover : ∀ x ∈ board p, ∃ j, x ∈ copy P (m j) (v j))
    (hx0le : ∀ c ∈ P, x0 ≤ c.1) (hx0mem : ∃ c ∈ P, c.1 = x0)
    (hx1le : ∀ c ∈ P, c.1 - x0 ≤ (a : ℤ)) (hxamem : ∃ c ∈ P, c.1 - x0 = (a : ℤ))
    (hy0le : ∀ c ∈ P, y0 ≤ c.2) (hy0mem : ∃ c ∈ P, c.2 = y0)
    (hyle : ∀ c ∈ P, c.2 - y0 ≤ (b : ℤ)) (hybmem : ∃ c ∈ P, c.2 - y0 = (b : ℤ)) :
    (∑ j : Fin p, if (m j).swap = false ∧ (m j).negx = false then
        (X : ℤ[X]) ^ (u j).toNat else 0) * (∑ c ∈ P, (X : ℤ[X]) ^ (c.1 - x0).toNat)
    + (∑ j : Fin p, if (m j).swap = false ∧ (m j).negx = true then
        (X : ℤ[X]) ^ (u j - (a : ℤ)).toNat else 0) * Polynomial.reflect a ((∑ c ∈ P, (X : ℤ[X]) ^ (c.1 - x0).toNat))
    + (∑ j : Fin p, if (m j).swap = true ∧ (m j).negx = false then
        (X : ℤ[X]) ^ (u j).toNat else 0) * (∑ c ∈ P, (X : ℤ[X]) ^ (c.2 - y0).toNat)
    + (∑ j : Fin p, if (m j).swap = true ∧ (m j).negx = true then
        (X : ℤ[X]) ^ (u j - (b : ℤ)).toNat else 0) * Polynomial.reflect b ((∑ c ∈ P, (X : ℤ[X]) ^ (c.2 - y0).toNat))
    = Polynomial.C (p : ℤ) * Polynomial.cyclotomic p ℤ := by
  classical
  have hboard := sum_over_tiling (p := p) (P := P) m v hfits hdisj hcover
    (fun x : Cell => (X : ℤ[X]) ^ x.1.toNat)
  have hboard_poly : (∑ x ∈ board p, (X : ℤ[X]) ^ x.1.toNat) =
      Polynomial.C (p : ℤ) * Polynomial.cyclotomic p ℤ := board_x_poly hp
  rw [← hboard_poly, hboard]
  have hcopy : ∀ i : Fin p,
      (∑ c ∈ P, (X : ℤ[X]) ^ (((m i).move c + v i).1).toNat) =
        (if (m i).swap then
          (if (m i).negx then
              (X : ℤ[X]) ^ (u i - (b : ℤ)).toNat *
                Polynomial.reflect b ((∑ c ∈ P, (X : ℤ[X]) ^ (c.2 - y0).toNat))
            else (X : ℤ[X]) ^ (u i).toNat * (∑ c ∈ P, (X : ℤ[X]) ^ (c.2 - y0).toNat))
        else
          (if (m i).negx then
              (X : ℤ[X]) ^ (u i - (a : ℤ)).toNat *
                Polynomial.reflect a ((∑ c ∈ P, (X : ℤ[X]) ^ (c.1 - x0).toNat))
            else (X : ℤ[X]) ^ (u i).toNat * (∑ c ∈ P, (X : ℤ[X]) ^ (c.1 - x0).toNat))) := by
    intro i
    rw [← sum_over_copy P (m i) (v i) (fun x : Cell => (X : ℤ[X]) ^ x.1.toNat)]
    exact copy_col_sum P x0 y0 a b (m i) (v i) (u i) (hu i) (hfits i)
      hx0le hx0mem hx1le hxamem hy0le hy0mem hyle hybmem
  rw [Finset.sum_congr rfl (fun i _ => hcopy i)]
  have hsplit : ∀ i : Fin p,
      (if (m i).swap then
          (if (m i).negx then
              (X : ℤ[X]) ^ (u i - (b : ℤ)).toNat *
                Polynomial.reflect b ((∑ c ∈ P, (X : ℤ[X]) ^ (c.2 - y0).toNat))
            else (X : ℤ[X]) ^ (u i).toNat * (∑ c ∈ P, (X : ℤ[X]) ^ (c.2 - y0).toNat))
        else
          (if (m i).negx then
              (X : ℤ[X]) ^ (u i - (a : ℤ)).toNat *
                Polynomial.reflect a ((∑ c ∈ P, (X : ℤ[X]) ^ (c.1 - x0).toNat))
            else (X : ℤ[X]) ^ (u i).toNat * (∑ c ∈ P, (X : ℤ[X]) ^ (c.1 - x0).toNat))) =
      (if (m i).swap = false ∧ (m i).negx = false then
          (X : ℤ[X]) ^ (u i).toNat else 0) * (∑ c ∈ P, (X : ℤ[X]) ^ (c.1 - x0).toNat)
      + (if (m i).swap = false ∧ (m i).negx = true then
          (X : ℤ[X]) ^ (u i - (a : ℤ)).toNat else 0) * Polynomial.reflect a ((∑ c ∈ P, (X : ℤ[X]) ^ (c.1 - x0).toNat))
      + (if (m i).swap = true ∧ (m i).negx = false then
          (X : ℤ[X]) ^ (u i).toNat else 0) * (∑ c ∈ P, (X : ℤ[X]) ^ (c.2 - y0).toNat)
      + (if (m i).swap = true ∧ (m i).negx = true then
          (X : ℤ[X]) ^ (u i - (b : ℤ)).toNat else 0) * Polynomial.reflect b ((∑ c ∈ P, (X : ℤ[X]) ^ (c.2 - y0).toNat)) := by
    intro i
    cases hs : (m i).swap <;> cases hx : (m i).negx <;> simp [hs, hx]
  rw [Finset.sum_congr rfl (fun i _ => hsplit i)]
  simp only [Finset.sum_add_distrib]
  simp only [Finset.sum_mul]

lemma row_identity {p : ℕ} (hp : p.Prime) (P : Finset Cell) (x0 y0 : ℤ) (a b : ℕ)
    (m : Fin p → Motion) (v : Fin p → Cell) (w : Fin p → ℤ)
    (hw : ∀ j, w j = ((m j).move (x0, y0)).2 + (v j).2)
    (hfits : ∀ j, copy P (m j) (v j) ⊆ board p)
    (hdisj : ∀ i j, i ≠ j → copy P (m i) (v i) ∩ copy P (m j) (v j) = ∅)
    (hcover : ∀ x ∈ board p, ∃ j, x ∈ copy P (m j) (v j))
    (hx0le : ∀ c ∈ P, x0 ≤ c.1) (hx0mem : ∃ c ∈ P, c.1 = x0)
    (hx1le : ∀ c ∈ P, c.1 - x0 ≤ (a : ℤ)) (hxamem : ∃ c ∈ P, c.1 - x0 = (a : ℤ))
    (hy0le : ∀ c ∈ P, y0 ≤ c.2) (hy0mem : ∃ c ∈ P, c.2 = y0)
    (hyle : ∀ c ∈ P, c.2 - y0 ≤ (b : ℤ)) (hybmem : ∃ c ∈ P, c.2 - y0 = (b : ℤ)) :
    (∑ j : Fin p, if (m j).swap = false ∧ (m j).negy = false then
        (X : ℤ[X]) ^ (w j).toNat else 0) * (∑ c ∈ P, (X : ℤ[X]) ^ (c.2 - y0).toNat)
    + (∑ j : Fin p, if (m j).swap = false ∧ (m j).negy = true then
        (X : ℤ[X]) ^ (w j - (b : ℤ)).toNat else 0) * Polynomial.reflect b ((∑ c ∈ P, (X : ℤ[X]) ^ (c.2 - y0).toNat))
    + (∑ j : Fin p, if (m j).swap = true ∧ (m j).negy = false then
        (X : ℤ[X]) ^ (w j).toNat else 0) * (∑ c ∈ P, (X : ℤ[X]) ^ (c.1 - x0).toNat)
    + (∑ j : Fin p, if (m j).swap = true ∧ (m j).negy = true then
        (X : ℤ[X]) ^ (w j - (a : ℤ)).toNat else 0) * Polynomial.reflect a ((∑ c ∈ P, (X : ℤ[X]) ^ (c.1 - x0).toNat))
    = Polynomial.C (p : ℤ) * Polynomial.cyclotomic p ℤ := by
  classical
  -- board row sum equals p * cyclotomic
  have hboard_poly : (∑ y ∈ board p, (X : ℤ[X]) ^ y.2.toNat) =
      Polynomial.C (p : ℤ) * Polynomial.cyclotomic p ℤ := by
    have h := board_x_poly hp
    -- board is symmetric under swapping coordinates
    have hswap : (∑ y ∈ board p, (X : ℤ[X]) ^ y.2.toNat) =
        (∑ x ∈ board p, (X : ℤ[X]) ^ x.1.toNat) := by
      let τ : Cell → Cell := fun c => (c.2, c.1)
      have hτinj : Function.Injective τ := by
        intro a b h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      have hτboard : board p = (board p).image τ := by
        ext c
        constructor
        · intro hc
          have hc' := mem_board_iff.mp hc
          refine Finset.mem_image.mpr ⟨(c.2, c.1), ?_, ?_⟩
          · rw [mem_board_iff]
            exact ⟨hc'.2.2.1, hc'.2.2.2, hc'.1, hc'.2.1⟩
          · cases c; rfl
        · intro hc
          rw [Finset.mem_image] at hc
          obtain ⟨d, hd, rfl⟩ := hc
          have hd' := mem_board_iff.mp hd
          rw [mem_board_iff]
          rcases d with ⟨d1, d2⟩
          exact ⟨hd'.2.2.1, hd'.2.2.2, hd'.1, hd'.2.1⟩
      calc (∑ y ∈ board p, (X : ℤ[X]) ^ y.2.toNat)
          = ∑ y ∈ (board p).image τ, (X : ℤ[X]) ^ y.2.toNat := by rw [← hτboard]
        _ = ∑ d ∈ board p, (X : ℤ[X]) ^ (τ d).2.toNat := by
              rw [Finset.sum_image (fun a _ b _ h => hτinj h)]
        _ = ∑ d ∈ board p, (X : ℤ[X]) ^ d.1.toNat := rfl
    rw [hswap, h]
  have hboard := sum_over_tiling (p := p) (P := P) m v hfits hdisj hcover
    (fun x : Cell => (X : ℤ[X]) ^ x.2.toNat)
  rw [← hboard_poly, hboard]
  have hcopy : ∀ i : Fin p,
      (∑ c ∈ P, (X : ℤ[X]) ^ (((m i).move c + v i).2).toNat) =
        (if (m i).swap then
          (if (m i).negy then
              (X : ℤ[X]) ^ (w i - (a : ℤ)).toNat *
                Polynomial.reflect a ((∑ c ∈ P, (X : ℤ[X]) ^ (c.1 - x0).toNat))
            else (X : ℤ[X]) ^ (w i).toNat * (∑ c ∈ P, (X : ℤ[X]) ^ (c.1 - x0).toNat))
        else
          (if (m i).negy then
              (X : ℤ[X]) ^ (w i - (b : ℤ)).toNat *
                Polynomial.reflect b ((∑ c ∈ P, (X : ℤ[X]) ^ (c.2 - y0).toNat))
            else (X : ℤ[X]) ^ (w i).toNat * (∑ c ∈ P, (X : ℤ[X]) ^ (c.2 - y0).toNat))) := by
    intro i
    rw [← sum_over_copy P (m i) (v i) (fun x : Cell => (X : ℤ[X]) ^ x.2.toNat)]
    exact copy_row_sum P x0 y0 a b (m i) (v i) (w i) (hw i) (hfits i)
      hx0le hx0mem hx1le hxamem hy0le hy0mem hyle hybmem
  rw [Finset.sum_congr rfl (fun i _ => hcopy i)]
  have hsplit : ∀ i : Fin p,
      (if (m i).swap then
          (if (m i).negy then
              (X : ℤ[X]) ^ (w i - (a : ℤ)).toNat *
                Polynomial.reflect a ((∑ c ∈ P, (X : ℤ[X]) ^ (c.1 - x0).toNat))
            else (X : ℤ[X]) ^ (w i).toNat * (∑ c ∈ P, (X : ℤ[X]) ^ (c.1 - x0).toNat))
        else
          (if (m i).negy then
              (X : ℤ[X]) ^ (w i - (b : ℤ)).toNat *
                Polynomial.reflect b ((∑ c ∈ P, (X : ℤ[X]) ^ (c.2 - y0).toNat))
            else (X : ℤ[X]) ^ (w i).toNat * (∑ c ∈ P, (X : ℤ[X]) ^ (c.2 - y0).toNat))) =
      (if (m i).swap = false ∧ (m i).negy = false then
          (X : ℤ[X]) ^ (w i).toNat else 0) * (∑ c ∈ P, (X : ℤ[X]) ^ (c.2 - y0).toNat)
      + (if (m i).swap = false ∧ (m i).negy = true then
          (X : ℤ[X]) ^ (w i - (b : ℤ)).toNat else 0) * Polynomial.reflect b ((∑ c ∈ P, (X : ℤ[X]) ^ (c.2 - y0).toNat))
      + (if (m i).swap = true ∧ (m i).negy = false then
          (X : ℤ[X]) ^ (w i).toNat else 0) * (∑ c ∈ P, (X : ℤ[X]) ^ (c.1 - x0).toNat)
      + (if (m i).swap = true ∧ (m i).negy = true then
          (X : ℤ[X]) ^ (w i - (a : ℤ)).toNat else 0) * Polynomial.reflect a ((∑ c ∈ P, (X : ℤ[X]) ^ (c.1 - x0).toNat)) := by
    intro i
    cases hs : (m i).swap <;> cases hy : (m i).negy <;> simp [hs, hy]
  rw [Finset.sum_congr rfl (fun i _ => hsplit i)]
  simp only [Finset.sum_add_distrib]
  simp only [Finset.sum_mul]





lemma coeff_nonneg_sum_ite {ι : Type*} (s : Finset ι) (q : ι → Prop) [DecidablePred q]
    (e : ι → ℕ) (n : ℕ) :
    0 ≤ (∑ j ∈ s, if q j then (X : ℤ[X]) ^ e j else 0).coeff n := by
  rw [Polynomial.finsetSum_coeff]
  apply Finset.sum_nonneg
  intro j _
  by_cases h : q j
  · simp only [h, if_true, Polynomial.coeff_X_pow]
    split_ifs <;> norm_num
  · simp [h]

lemma coeff_nonneg_sum_ite_univ {ι : Type*} [Fintype ι] (q : ι → Prop) [DecidablePred q]
    (e : ι → ℕ) (n : ℕ) :
    0 ≤ (∑ j : ι, if q j then (X : ℤ[X]) ^ e j else 0).coeff n := by
  simpa using coeff_nonneg_sum_ite (Finset.univ : Finset ι) q e n

lemma eval_one_sum_ite {ι : Type*} (s : Finset ι) (q : ι → Prop) [DecidablePred q]
    (e : ι → ℕ) :
    (∑ j ∈ s, if q j then (X : ℤ[X]) ^ e j else 0).eval 1 = ((s.filter q).card : ℤ) := by
  rw [Polynomial.eval_finsetSum]
  have h : ∀ j ∈ s, (if q j then (X : ℤ[X]) ^ e j else 0).eval 1 =
      (if q j then (1 : ℤ) else 0) := by
    intro j _
    by_cases hq : q j <;> simp [hq]
  rw [Finset.sum_congr rfl h]
  rw [← Finset.sum_filter]
  simp

lemma eval_one_sum_ite_univ {ι : Type*} [Fintype ι] (q : ι → Prop) [DecidablePred q]
    (e : ι → ℕ) :
    (∑ j : ι, if q j then (X : ℤ[X]) ^ e j else 0).eval 1 =
      (((Finset.univ : Finset ι).filter q).card : ℤ) := by
  simpa using eval_one_sum_ite (Finset.univ : Finset ι) q e

lemma natDegree_sum_ite_le {ι : Type*} (s : Finset ι) (q : ι → Prop) [DecidablePred q]
    (e : ι → ℕ) (N : ℕ) (h : ∀ j ∈ s, q j → e j ≤ N) :
    (∑ j ∈ s, if q j then (X : ℤ[X]) ^ e j else 0).natDegree ≤ N := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j hj
  by_cases hq : q j
  · simp only [hq, if_true, Polynomial.natDegree_X_pow]
    exact h j hj hq
  · simp only [hq, if_false, Polynomial.natDegree_zero]
    exact Nat.zero_le N

lemma natDegree_sum_ite_le_univ {ι : Type*} [Fintype ι] (q : ι → Prop) [DecidablePred q]
    (e : ι → ℕ) (N : ℕ) (h : ∀ j, q j → e j ≤ N) :
    (∑ j : ι, if q j then (X : ℤ[X]) ^ e j else 0).natDegree ≤ N := by
  simpa using natDegree_sum_ite_le (Finset.univ : Finset ι) q e N
    (fun j _ hj => h j hj)

lemma card_filter_col_pair {ι : Type*} (s : Finset ι) (swap nx : ι → Bool) :
    (s.filter (fun j => swap j = false ∧ nx j = false)).card
    + (s.filter (fun j => swap j = false ∧ nx j = true)).card
    = (s.filter (fun j => swap j = false)).card := by
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  cases hswap : swap j <;> cases hnx : nx j <;> simp [hswap, hnx]

lemma card_filter_row_pair {ι : Type*} (s : Finset ι) (swap ny : ι → Bool) :
    (s.filter (fun j => swap j = false ∧ ny j = false)).card
    + (s.filter (fun j => swap j = false ∧ ny j = true)).card
    = (s.filter (fun j => swap j = false)).card := by
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  cases hswap : swap j <;> cases hny : ny j <;> simp [hswap, hny]

lemma card_filter_swap_split {ι : Type*} (s : Finset ι) (swap : ι → Bool) :
    (s.filter (fun j => swap j = false)).card
    + (s.filter (fun j => swap j = true)).card = s.card := by
  rw [Finset.card_filter, Finset.card_filter]
  rw [← Finset.sum_add_distrib]
  have h : ∀ j ∈ s, (if swap j = false then (1 : ℕ) else 0)
      + (if swap j = true then (1 : ℕ) else 0) = 1 := by
    intro j _
    cases swap j <;> simp
  rw [Finset.sum_congr rfl h]
  simp





-- coordinate formulas for a single copy
lemma coord_col_FF (m : Motion) (v c : Cell)
    (hs : m.swap = false) (hx : m.negx = false) :
    (m.move c + v).1 = c.1 + v.1 := by
  rcases m with ⟨s, nx, ny⟩
  simp only [Motion.swap, Motion.negx] at hs hx
  subst s; subst nx
  simp [Motion.move]

lemma coord_col_FT (m : Motion) (v c : Cell)
    (hs : m.swap = false) (hx : m.negx = true) :
    (m.move c + v).1 = -c.1 + v.1 := by
  rcases m with ⟨s, nx, ny⟩
  simp only [Motion.swap, Motion.negx] at hs hx
  subst s; subst nx
  simp [Motion.move]

lemma coord_col_TF (m : Motion) (v c : Cell)
    (hs : m.swap = true) (hx : m.negx = false) :
    (m.move c + v).1 = c.2 + v.1 := by
  rcases m with ⟨s, nx, ny⟩
  simp only [Motion.swap, Motion.negx] at hs hx
  subst s; subst nx
  simp [Motion.move]

lemma coord_col_TT (m : Motion) (v c : Cell)
    (hs : m.swap = true) (hx : m.negx = true) :
    (m.move c + v).1 = -c.2 + v.1 := by
  rcases m with ⟨s, nx, ny⟩
  simp only [Motion.swap, Motion.negx] at hs hx
  subst s; subst nx
  simp [Motion.move]

lemma coord_row_FF (m : Motion) (v c : Cell)
    (hs : m.swap = false) (hy : m.negy = false) :
    (m.move c + v).2 = c.2 + v.2 := by
  rcases m with ⟨s, nx, ny⟩
  simp only [Motion.swap, Motion.negy] at hs hy
  subst s; subst ny
  simp [Motion.move]

lemma coord_row_FT (m : Motion) (v c : Cell)
    (hs : m.swap = false) (hy : m.negy = true) :
    (m.move c + v).2 = -c.2 + v.2 := by
  rcases m with ⟨s, nx, ny⟩
  simp only [Motion.swap, Motion.negy] at hs hy
  subst s; subst ny
  simp [Motion.move]

lemma coord_row_TF (m : Motion) (v c : Cell)
    (hs : m.swap = true) (hy : m.negy = false) :
    (m.move c + v).2 = c.1 + v.2 := by
  rcases m with ⟨s, nx, ny⟩
  simp only [Motion.swap, Motion.negy] at hs hy
  subst s; subst ny
  simp [Motion.move]

lemma coord_row_TT (m : Motion) (v c : Cell)
    (hs : m.swap = true) (hy : m.negy = true) :
    (m.move c + v).2 = -c.1 + v.2 := by
  rcases m with ⟨s, nx, ny⟩
  simp only [Motion.swap, Motion.negy] at hs hy
  subst s; subst ny
  simp [Motion.move]

lemma colA_deg {p : ℕ} (P : Finset Cell) (x0 y0 : ℤ) (a : ℕ)
    (ha : a ≤ p - 1)
    (m : Fin p → Motion) (v : Fin p → Cell) (u : Fin p → ℤ)
    (hu : ∀ j, u j = ((m j).move (x0, y0)).1 + (v j).1)
    (hfits : ∀ j, copy P (m j) (v j) ⊆ board p)
    (hx0mem : ∃ c ∈ P, c.1 = x0) (hxamem : ∃ c ∈ P, c.1 - x0 = (a : ℤ)) :
    ((∑ j : Fin p, if (m j).swap = false ∧ (m j).negx = false then (X : ℤ[X]) ^ (u j).toNat else 0)).natDegree ≤ p - 1 - a := by
  classical
  apply natDegree_sum_ite_le_univ
  intro j hj
  obtain ⟨hs, hx⟩ := hj
  obtain ⟨cA, hcA, hcA_eq⟩ := hxamem
  obtain ⟨c0, hc0, hc0_eq⟩ := hx0mem
  have hAboard : (m j).move cA + v j ∈ board p :=
    hfits j (by rw [copy, Finset.mem_image]; exact ⟨cA, hcA, rfl⟩)
  have h0board : (m j).move c0 + v j ∈ board p :=
    hfits j (by rw [copy, Finset.mem_image]; exact ⟨c0, hc0, rfl⟩)
  have hbA := mem_board_iff.mp hAboard
  have hb0 := mem_board_iff.mp h0board
  rw [coord_col_FF (m j) (v j) cA hs hx] at hbA
  rw [coord_col_FF (m j) (v j) c0 hs hx] at hb0
  have hu_eq : u j = x0 + (v j).1 := by
    rw [hu j]
    have h := coord_col_FF (m j) (v j) (x0, y0) hs hx
    simp only [Prod.fst_add] at h
    exact h
  have hcA_z : cA.1 = x0 + (a : ℤ) := by omega
  have hc0_z : c0.1 = x0 := hc0_eq
  have hnonneg : 0 ≤ u j := by omega
  have hle : u j ≤ (p : ℤ) - 1 - (a : ℤ) := by
    have := hbA.2.1
    omega
  have hleNat : (((u j).toNat : ℕ) : ℤ) ≤ ((p - 1 - a : ℕ) : ℤ) := by
    rw [Int.toNat_of_nonneg hnonneg]
    have hcast : ((p - 1 - a : ℕ) : ℤ) = (p : ℤ) - 1 - (a : ℤ) := by
      rw [Nat.cast_sub (by omega : a ≤ p - 1), Nat.cast_sub (by omega : 1 ≤ p)]
      ring
    rw [hcast]; exact hle
  exact_mod_cast hleNat

lemma colB_deg {p : ℕ} (P : Finset Cell) (x0 y0 : ℤ) (a : ℕ)
    (ha : a ≤ p - 1)
    (m : Fin p → Motion) (v : Fin p → Cell) (u : Fin p → ℤ)
    (hu : ∀ j, u j = ((m j).move (x0, y0)).1 + (v j).1)
    (hfits : ∀ j, copy P (m j) (v j) ⊆ board p)
    (hx0mem : ∃ c ∈ P, c.1 = x0) (hxamem : ∃ c ∈ P, c.1 - x0 = (a : ℤ)) :
    ((∑ j : Fin p, if (m j).swap = false ∧ (m j).negx = true then (X : ℤ[X]) ^ (u j - (a : ℤ)).toNat else 0)).natDegree ≤ p - 1 - a := by
  classical
  apply natDegree_sum_ite_le_univ
  intro j hj
  obtain ⟨hs, hx⟩ := hj
  obtain ⟨cA, hcA, hcA_eq⟩ := hxamem
  obtain ⟨c0, hc0, hc0_eq⟩ := hx0mem
  have hAboard : (m j).move cA + v j ∈ board p :=
    hfits j (by rw [copy, Finset.mem_image]; exact ⟨cA, hcA, rfl⟩)
  have h0board : (m j).move c0 + v j ∈ board p :=
    hfits j (by rw [copy, Finset.mem_image]; exact ⟨c0, hc0, rfl⟩)
  have hbA := mem_board_iff.mp hAboard
  have hb0 := mem_board_iff.mp h0board
  rw [coord_col_FT (m j) (v j) cA hs hx] at hbA
  rw [coord_col_FT (m j) (v j) c0 hs hx] at hb0
  have hu_eq : u j = -x0 + (v j).1 := by
    rw [hu j]
    have h := coord_col_FT (m j) (v j) (x0, y0) hs hx
    simp only [Prod.fst_add] at h
    exact h
  have hcA_z : cA.1 = x0 + (a : ℤ) := by omega
  have hc0_z : c0.1 = x0 := hc0_eq
  have hnonneg : 0 ≤ u j - (a : ℤ) := by omega
  have hle : u j - (a : ℤ) ≤ (p : ℤ) - 1 - (a : ℤ) := by
    have := hb0.2.1
    omega
  have hleNat : ((((u j - (a : ℤ)).toNat) : ℕ) : ℤ) ≤ ((p - 1 - a : ℕ) : ℤ) := by
    rw [Int.toNat_of_nonneg hnonneg]
    have hcast : ((p - 1 - a : ℕ) : ℤ) = (p : ℤ) - 1 - (a : ℤ) := by
      rw [Nat.cast_sub (by omega : a ≤ p - 1), Nat.cast_sub (by omega : 1 ≤ p)]
      ring
    rw [hcast]; exact hle
  exact_mod_cast hleNat

lemma colC_deg {p : ℕ} (P : Finset Cell) (x0 y0 : ℤ) (b : ℕ)
    (hb : b ≤ p - 1)
    (m : Fin p → Motion) (v : Fin p → Cell) (u : Fin p → ℤ)
    (hu : ∀ j, u j = ((m j).move (x0, y0)).1 + (v j).1)
    (hfits : ∀ j, copy P (m j) (v j) ⊆ board p)
    (hy0mem : ∃ c ∈ P, c.2 = y0) (hybmem : ∃ c ∈ P, c.2 - y0 = (b : ℤ)) :
    ((∑ j : Fin p, if (m j).swap = true ∧ (m j).negx = false then (X : ℤ[X]) ^ (u j).toNat else 0)).natDegree ≤ p - 1 - b := by
  classical
  apply natDegree_sum_ite_le_univ
  intro j hj
  obtain ⟨hs, hx⟩ := hj
  obtain ⟨cB, hcB, hcB_eq⟩ := hybmem
  obtain ⟨c0, hc0, hc0_eq⟩ := hy0mem
  have hBboard : (m j).move cB + v j ∈ board p :=
    hfits j (by rw [copy, Finset.mem_image]; exact ⟨cB, hcB, rfl⟩)
  have h0board : (m j).move c0 + v j ∈ board p :=
    hfits j (by rw [copy, Finset.mem_image]; exact ⟨c0, hc0, rfl⟩)
  have hbB := mem_board_iff.mp hBboard
  have hb0 := mem_board_iff.mp h0board
  rw [coord_col_TF (m j) (v j) cB hs hx] at hbB
  rw [coord_col_TF (m j) (v j) c0 hs hx] at hb0
  have hu_eq : u j = y0 + (v j).1 := by
    rw [hu j]
    have h := coord_col_TF (m j) (v j) (x0, y0) hs hx
    simp only [Prod.fst_add] at h
    exact h
  have hcB_z : cB.2 = y0 + (b : ℤ) := by omega
  have hc0_z : c0.2 = y0 := hc0_eq
  have hnonneg : 0 ≤ u j := by omega
  have hle : u j ≤ (p : ℤ) - 1 - (b : ℤ) := by
    have := hbB.2.1
    omega
  have hleNat : (((u j).toNat : ℕ) : ℤ) ≤ ((p - 1 - b : ℕ) : ℤ) := by
    rw [Int.toNat_of_nonneg hnonneg]
    have hcast : ((p - 1 - b : ℕ) : ℤ) = (p : ℤ) - 1 - (b : ℤ) := by
      rw [Nat.cast_sub (by omega : b ≤ p - 1), Nat.cast_sub (by omega : 1 ≤ p)]
      ring
    rw [hcast]; exact hle
  exact_mod_cast hleNat

lemma colD_deg {p : ℕ} (P : Finset Cell) (x0 y0 : ℤ) (b : ℕ)
    (hb : b ≤ p - 1)
    (m : Fin p → Motion) (v : Fin p → Cell) (u : Fin p → ℤ)
    (hu : ∀ j, u j = ((m j).move (x0, y0)).1 + (v j).1)
    (hfits : ∀ j, copy P (m j) (v j) ⊆ board p)
    (hy0mem : ∃ c ∈ P, c.2 = y0) (hybmem : ∃ c ∈ P, c.2 - y0 = (b : ℤ)) :
    ((∑ j : Fin p, if (m j).swap = true ∧ (m j).negx = true then (X : ℤ[X]) ^ (u j - (b : ℤ)).toNat else 0)).natDegree ≤ p - 1 - b := by
  classical
  apply natDegree_sum_ite_le_univ
  intro j hj
  obtain ⟨hs, hx⟩ := hj
  obtain ⟨cB, hcB, hcB_eq⟩ := hybmem
  obtain ⟨c0, hc0, hc0_eq⟩ := hy0mem
  have hBboard : (m j).move cB + v j ∈ board p :=
    hfits j (by rw [copy, Finset.mem_image]; exact ⟨cB, hcB, rfl⟩)
  have h0board : (m j).move c0 + v j ∈ board p :=
    hfits j (by rw [copy, Finset.mem_image]; exact ⟨c0, hc0, rfl⟩)
  have hbB := mem_board_iff.mp hBboard
  have hb0 := mem_board_iff.mp h0board
  rw [coord_col_TT (m j) (v j) cB hs hx] at hbB
  rw [coord_col_TT (m j) (v j) c0 hs hx] at hb0
  have hu_eq : u j = -y0 + (v j).1 := by
    rw [hu j]
    have h := coord_col_TT (m j) (v j) (x0, y0) hs hx
    simp only [Prod.fst_add] at h
    exact h
  have hcB_z : cB.2 = y0 + (b : ℤ) := by omega
  have hc0_z : c0.2 = y0 := hc0_eq
  have hnonneg : 0 ≤ u j - (b : ℤ) := by omega
  have hle : u j - (b : ℤ) ≤ (p : ℤ) - 1 - (b : ℤ) := by
    have := hb0.2.1
    omega
  have hleNat : ((((u j - (b : ℤ)).toNat) : ℕ) : ℤ) ≤ ((p - 1 - b : ℕ) : ℤ) := by
    rw [Int.toNat_of_nonneg hnonneg]
    have hcast : ((p - 1 - b : ℕ) : ℤ) = (p : ℤ) - 1 - (b : ℤ) := by
      rw [Nat.cast_sub (by omega : b ≤ p - 1), Nat.cast_sub (by omega : 1 ≤ p)]
      ring
    rw [hcast]; exact hle
  exact_mod_cast hleNat

lemma rowA_deg {p : ℕ} (P : Finset Cell) (x0 y0 : ℤ) (b : ℕ)
    (hb : b ≤ p - 1)
    (m : Fin p → Motion) (v : Fin p → Cell) (w : Fin p → ℤ)
    (hw : ∀ j, w j = ((m j).move (x0, y0)).2 + (v j).2)
    (hfits : ∀ j, copy P (m j) (v j) ⊆ board p)
    (hy0mem : ∃ c ∈ P, c.2 = y0) (hybmem : ∃ c ∈ P, c.2 - y0 = (b : ℤ)) :
    ((∑ j : Fin p, if (m j).swap = false ∧ (m j).negy = false then (X : ℤ[X]) ^ (w j).toNat else 0)).natDegree ≤ p - 1 - b := by
  classical
  apply natDegree_sum_ite_le_univ
  intro j hj
  obtain ⟨hs, hy⟩ := hj
  obtain ⟨cB, hcB, hcB_eq⟩ := hybmem
  obtain ⟨c0, hc0, hc0_eq⟩ := hy0mem
  have hBboard : (m j).move cB + v j ∈ board p :=
    hfits j (by rw [copy, Finset.mem_image]; exact ⟨cB, hcB, rfl⟩)
  have h0board : (m j).move c0 + v j ∈ board p :=
    hfits j (by rw [copy, Finset.mem_image]; exact ⟨c0, hc0, rfl⟩)
  have hbB := mem_board_iff.mp hBboard
  have hb0 := mem_board_iff.mp h0board
  rw [coord_row_FF (m j) (v j) cB hs hy] at hbB
  rw [coord_row_FF (m j) (v j) c0 hs hy] at hb0
  have hw_eq : w j = y0 + (v j).2 := by
    rw [hw j]
    have h := coord_row_FF (m j) (v j) (x0, y0) hs hy
    simp only [Prod.snd_add] at h
    exact h
  have hcB_z : cB.2 = y0 + (b : ℤ) := by omega
  have hc0_z : c0.2 = y0 := hc0_eq
  have hnonneg : 0 ≤ w j := by omega
  have hle : w j ≤ (p : ℤ) - 1 - (b : ℤ) := by
    have := hbB.2.2.2
    omega
  have hleNat : (((w j).toNat : ℕ) : ℤ) ≤ ((p - 1 - b : ℕ) : ℤ) := by
    rw [Int.toNat_of_nonneg hnonneg]
    have hcast : ((p - 1 - b : ℕ) : ℤ) = (p : ℤ) - 1 - (b : ℤ) := by
      rw [Nat.cast_sub (by omega : b ≤ p - 1), Nat.cast_sub (by omega : 1 ≤ p)]
      ring
    rw [hcast]; exact hle
  exact_mod_cast hleNat

lemma rowB_deg {p : ℕ} (P : Finset Cell) (x0 y0 : ℤ) (b : ℕ)
    (hb : b ≤ p - 1)
    (m : Fin p → Motion) (v : Fin p → Cell) (w : Fin p → ℤ)
    (hw : ∀ j, w j = ((m j).move (x0, y0)).2 + (v j).2)
    (hfits : ∀ j, copy P (m j) (v j) ⊆ board p)
    (hy0mem : ∃ c ∈ P, c.2 = y0) (hybmem : ∃ c ∈ P, c.2 - y0 = (b : ℤ)) :
    ((∑ j : Fin p, if (m j).swap = false ∧ (m j).negy = true then (X : ℤ[X]) ^ (w j - (b : ℤ)).toNat else 0)).natDegree ≤ p - 1 - b := by
  classical
  apply natDegree_sum_ite_le_univ
  intro j hj
  obtain ⟨hs, hy⟩ := hj
  obtain ⟨cB, hcB, hcB_eq⟩ := hybmem
  obtain ⟨c0, hc0, hc0_eq⟩ := hy0mem
  have hBboard : (m j).move cB + v j ∈ board p :=
    hfits j (by rw [copy, Finset.mem_image]; exact ⟨cB, hcB, rfl⟩)
  have h0board : (m j).move c0 + v j ∈ board p :=
    hfits j (by rw [copy, Finset.mem_image]; exact ⟨c0, hc0, rfl⟩)
  have hbB := mem_board_iff.mp hBboard
  have hb0 := mem_board_iff.mp h0board
  rw [coord_row_FT (m j) (v j) cB hs hy] at hbB
  rw [coord_row_FT (m j) (v j) c0 hs hy] at hb0
  have hw_eq : w j = -y0 + (v j).2 := by
    rw [hw j]
    have h := coord_row_FT (m j) (v j) (x0, y0) hs hy
    simp only [Prod.snd_add] at h
    exact h
  have hcB_z : cB.2 = y0 + (b : ℤ) := by omega
  have hc0_z : c0.2 = y0 := hc0_eq
  have hnonneg : 0 ≤ w j - (b : ℤ) := by omega
  have hle : w j - (b : ℤ) ≤ (p : ℤ) - 1 - (b : ℤ) := by
    have := hb0.2.2.2
    omega
  have hleNat : ((((w j - (b : ℤ)).toNat) : ℕ) : ℤ) ≤ ((p - 1 - b : ℕ) : ℤ) := by
    rw [Int.toNat_of_nonneg hnonneg]
    have hcast : ((p - 1 - b : ℕ) : ℤ) = (p : ℤ) - 1 - (b : ℤ) := by
      rw [Nat.cast_sub (by omega : b ≤ p - 1), Nat.cast_sub (by omega : 1 ≤ p)]
      ring
    rw [hcast]; exact hle
  exact_mod_cast hleNat

lemma rowC_deg {p : ℕ} (P : Finset Cell) (x0 y0 : ℤ) (a : ℕ)
    (ha : a ≤ p - 1)
    (m : Fin p → Motion) (v : Fin p → Cell) (w : Fin p → ℤ)
    (hw : ∀ j, w j = ((m j).move (x0, y0)).2 + (v j).2)
    (hfits : ∀ j, copy P (m j) (v j) ⊆ board p)
    (hx0mem : ∃ c ∈ P, c.1 = x0) (hxamem : ∃ c ∈ P, c.1 - x0 = (a : ℤ)) :
    ((∑ j : Fin p, if (m j).swap = true ∧ (m j).negy = false then (X : ℤ[X]) ^ (w j).toNat else 0)).natDegree ≤ p - 1 - a := by
  classical
  apply natDegree_sum_ite_le_univ
  intro j hj
  obtain ⟨hs, hy⟩ := hj
  obtain ⟨cA, hcA, hcA_eq⟩ := hxamem
  obtain ⟨c0, hc0, hc0_eq⟩ := hx0mem
  have hAboard : (m j).move cA + v j ∈ board p :=
    hfits j (by rw [copy, Finset.mem_image]; exact ⟨cA, hcA, rfl⟩)
  have h0board : (m j).move c0 + v j ∈ board p :=
    hfits j (by rw [copy, Finset.mem_image]; exact ⟨c0, hc0, rfl⟩)
  have hbA := mem_board_iff.mp hAboard
  have hb0 := mem_board_iff.mp h0board
  rw [coord_row_TF (m j) (v j) cA hs hy] at hbA
  rw [coord_row_TF (m j) (v j) c0 hs hy] at hb0
  have hw_eq : w j = x0 + (v j).2 := by
    rw [hw j]
    have h := coord_row_TF (m j) (v j) (x0, y0) hs hy
    simp only [Prod.snd_add] at h
    exact h
  have hcA_z : cA.1 = x0 + (a : ℤ) := by omega
  have hc0_z : c0.1 = x0 := hc0_eq
  have hnonneg : 0 ≤ w j := by omega
  have hle : w j ≤ (p : ℤ) - 1 - (a : ℤ) := by
    have := hbA.2.2.2
    omega
  have hleNat : (((w j).toNat : ℕ) : ℤ) ≤ ((p - 1 - a : ℕ) : ℤ) := by
    rw [Int.toNat_of_nonneg hnonneg]
    have hcast : ((p - 1 - a : ℕ) : ℤ) = (p : ℤ) - 1 - (a : ℤ) := by
      rw [Nat.cast_sub (by omega : a ≤ p - 1), Nat.cast_sub (by omega : 1 ≤ p)]
      ring
    rw [hcast]; exact hle
  exact_mod_cast hleNat

lemma rowD_deg {p : ℕ} (P : Finset Cell) (x0 y0 : ℤ) (a : ℕ)
    (ha : a ≤ p - 1)
    (m : Fin p → Motion) (v : Fin p → Cell) (w : Fin p → ℤ)
    (hw : ∀ j, w j = ((m j).move (x0, y0)).2 + (v j).2)
    (hfits : ∀ j, copy P (m j) (v j) ⊆ board p)
    (hx0mem : ∃ c ∈ P, c.1 = x0) (hxamem : ∃ c ∈ P, c.1 - x0 = (a : ℤ)) :
    ((∑ j : Fin p, if (m j).swap = true ∧ (m j).negy = true then (X : ℤ[X]) ^ (w j - (a : ℤ)).toNat else 0)).natDegree ≤ p - 1 - a := by
  classical
  apply natDegree_sum_ite_le_univ
  intro j hj
  obtain ⟨hs, hy⟩ := hj
  obtain ⟨cA, hcA, hcA_eq⟩ := hxamem
  obtain ⟨c0, hc0, hc0_eq⟩ := hx0mem
  have hAboard : (m j).move cA + v j ∈ board p :=
    hfits j (by rw [copy, Finset.mem_image]; exact ⟨cA, hcA, rfl⟩)
  have h0board : (m j).move c0 + v j ∈ board p :=
    hfits j (by rw [copy, Finset.mem_image]; exact ⟨c0, hc0, rfl⟩)
  have hbA := mem_board_iff.mp hAboard
  have hb0 := mem_board_iff.mp h0board
  rw [coord_row_TT (m j) (v j) cA hs hy] at hbA
  rw [coord_row_TT (m j) (v j) c0 hs hy] at hb0
  have hw_eq : w j = -x0 + (v j).2 := by
    rw [hw j]
    have h := coord_row_TT (m j) (v j) (x0, y0) hs hy
    simp only [Prod.snd_add] at h
    exact h
  have hcA_z : cA.1 = x0 + (a : ℤ) := by omega
  have hc0_z : c0.1 = x0 := hc0_eq
  have hnonneg : 0 ≤ w j - (a : ℤ) := by omega
  have hle : w j - (a : ℤ) ≤ (p : ℤ) - 1 - (a : ℤ) := by
    have := hb0.2.2.2
    omega
  have hleNat : ((((w j - (a : ℤ)).toNat) : ℕ) : ℤ) ≤ ((p - 1 - a : ℕ) : ℤ) := by
    rw [Int.toNat_of_nonneg hnonneg]
    have hcast : ((p - 1 - a : ℕ) : ℤ) = (p : ℤ) - 1 - (a : ℤ) := by
      rw [Nat.cast_sub (by omega : a ≤ p - 1), Nat.cast_sub (by omega : 1 ≤ p)]
      ring
    rw [hcast]; exact hle
  exact_mod_cast hleNat





lemma card_filter_bool_split {ι : Type*} (s : Finset ι) (p q : ι → Bool) (b : Bool) :
    (s.filter (fun j => p j = b ∧ q j = false)).card
    + (s.filter (fun j => p j = b ∧ q j = true)).card
    = (s.filter (fun j => p j = b)).card := by
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  cases hp : p j <;> cases hq : q j <;> simp [hp, hq]

lemma col_AB_eval {p : ℕ} (m : Fin p → Motion) (u : Fin p → ℤ) (a : ℕ) :
    ((∑ j : Fin p, if (m j).swap = false ∧ (m j).negx = false then (X : ℤ[X]) ^ (u j).toNat else 0)).eval 1 + ((∑ j : Fin p, if (m j).swap = false ∧ (m j).negx = true then (X : ℤ[X]) ^ (u j - (a : ℤ)).toNat else 0)).eval 1
    = ((((Finset.univ : Finset (Fin p)).filter
        (fun j => (m j).swap = false)).card : ℕ) : ℤ) := by
  rw [eval_one_sum_ite_univ (fun j => (m j).swap = false ∧ (m j).negx = false)
        (fun j => (u j).toNat),
      eval_one_sum_ite_univ (fun j => (m j).swap = false ∧ (m j).negx = true)
        (fun j => (u j - (a : ℤ)).toNat)]
  rw [← Nat.cast_add]
  congr 1
  exact card_filter_bool_split (Finset.univ : Finset (Fin p))
    (fun j => (m j).swap) (fun j => (m j).negx) false

lemma col_CD_eval {p : ℕ} (m : Fin p → Motion) (u : Fin p → ℤ) (b : ℕ) :
    ((∑ j : Fin p, if (m j).swap = true ∧ (m j).negx = false then (X : ℤ[X]) ^ (u j).toNat else 0)).eval 1 + ((∑ j : Fin p, if (m j).swap = true ∧ (m j).negx = true then (X : ℤ[X]) ^ (u j - (b : ℤ)).toNat else 0)).eval 1
    = ((((Finset.univ : Finset (Fin p)).filter
        (fun j => (m j).swap = true)).card : ℕ) : ℤ) := by
  rw [eval_one_sum_ite_univ (fun j => (m j).swap = true ∧ (m j).negx = false)
        (fun j => (u j).toNat),
      eval_one_sum_ite_univ (fun j => (m j).swap = true ∧ (m j).negx = true)
        (fun j => (u j - (b : ℤ)).toNat)]
  rw [← Nat.cast_add]
  congr 1
  exact card_filter_bool_split (Finset.univ : Finset (Fin p))
    (fun j => (m j).swap) (fun j => (m j).negx) true

lemma row_AB_eval {p : ℕ} (m : Fin p → Motion) (w : Fin p → ℤ) (b : ℕ) :
    ((∑ j : Fin p, if (m j).swap = false ∧ (m j).negy = false then (X : ℤ[X]) ^ (w j).toNat else 0)).eval 1 + ((∑ j : Fin p, if (m j).swap = false ∧ (m j).negy = true then (X : ℤ[X]) ^ (w j - (b : ℤ)).toNat else 0)).eval 1
    = ((((Finset.univ : Finset (Fin p)).filter
        (fun j => (m j).swap = false)).card : ℕ) : ℤ) := by
  rw [eval_one_sum_ite_univ (fun j => (m j).swap = false ∧ (m j).negy = false)
        (fun j => (w j).toNat),
      eval_one_sum_ite_univ (fun j => (m j).swap = false ∧ (m j).negy = true)
        (fun j => (w j - (b : ℤ)).toNat)]
  rw [← Nat.cast_add]
  congr 1
  exact card_filter_bool_split (Finset.univ : Finset (Fin p))
    (fun j => (m j).swap) (fun j => (m j).negy) false

lemma row_CD_eval {p : ℕ} (m : Fin p → Motion) (w : Fin p → ℤ) (a : ℕ) :
    ((∑ j : Fin p, if (m j).swap = true ∧ (m j).negy = false then (X : ℤ[X]) ^ (w j).toNat else 0)).eval 1 + ((∑ j : Fin p, if (m j).swap = true ∧ (m j).negy = true then (X : ℤ[X]) ^ (w j - (a : ℤ)).toNat else 0)).eval 1
    = ((((Finset.univ : Finset (Fin p)).filter
        (fun j => (m j).swap = true)).card : ℕ) : ℤ) := by
  rw [eval_one_sum_ite_univ (fun j => (m j).swap = true ∧ (m j).negy = false)
        (fun j => (w j).toNat),
      eval_one_sum_ite_univ (fun j => (m j).swap = true ∧ (m j).negy = true)
        (fun j => (w j - (a : ℤ)).toNat)]
  rw [← Nat.cast_add]
  congr 1
  exact card_filter_bool_split (Finset.univ : Finset (Fin p))
    (fun j => (m j).swap) (fun j => (m j).negy) true

lemma profX_natDegree_eq (P : Finset Cell) (x0 : ℤ) (a : ℕ)
    (hle : ∀ c ∈ P, (c.1 - x0).toNat ≤ a)
    (hxamem : ∃ c ∈ P, c.1 - x0 = (a : ℤ)) :
    ((∑ c ∈ P, (X : ℤ[X]) ^ (c.1 - x0).toNat)).natDegree = a := by
  apply le_antisymm
  · exact profX_natDegree_le P x0 a hle
  · obtain ⟨cA, hcA, hcA_eq⟩ := hxamem
    have hnat : (cA.1 - x0).toNat = a := by
      rw [hcA_eq, Int.toNat_natCast]
    have hpos := profX_coeff_pos_of_mem P x0 cA hcA
    rw [hnat] at hpos
    have hne : ((∑ c ∈ P, (X : ℤ[X]) ^ (c.1 - x0).toNat)).coeff a ≠ 0 := by omega
    exact Polynomial.le_natDegree_of_ne_zero hne

lemma profY_natDegree_eq (P : Finset Cell) (y0 : ℤ) (b : ℕ)
    (hle : ∀ c ∈ P, (c.2 - y0).toNat ≤ b)
    (hybmem : ∃ c ∈ P, c.2 - y0 = (b : ℤ)) :
    ((∑ c ∈ P, (X : ℤ[X]) ^ (c.2 - y0).toNat)).natDegree = b := by
  apply le_antisymm
  · exact profY_natDegree_le P y0 b hle
  · obtain ⟨cB, hcB, hcB_eq⟩ := hybmem
    have hnat : (cB.2 - y0).toNat = b := by
      rw [hcB_eq, Int.toNat_natCast]
    have hpos := profY_coeff_pos_of_mem P y0 cB hcB
    rw [hnat] at hpos
    have hne : ((∑ c ∈ P, (X : ℤ[X]) ^ (c.2 - y0).toNat)).coeff b ≠ 0 := by omega
    exact Polynomial.le_natDegree_of_ne_zero hne

lemma profX_reflect_natDegree (P : Finset Cell) (x0 : ℤ) (a : ℕ)
    (hle : ∀ c ∈ P, (c.1 - x0).toNat ≤ a)
    (hx0mem : ∃ c ∈ P, c.1 = x0) :
    (Polynomial.reflect a ((∑ c ∈ P, (X : ℤ[X]) ^ (c.1 - x0).toNat))).natDegree = a := by
  have hle_deg : ((∑ c ∈ P, (X : ℤ[X]) ^ (c.1 - x0).toNat)).natDegree ≤ a := profX_natDegree_le P x0 a hle
  apply le_antisymm
  · have h := Polynomial.natDegree_reflect_le (N := a) (p := (∑ c ∈ P, (X : ℤ[X]) ^ (c.1 - x0).toNat))
    omega
  · obtain ⟨c0, hc0, hc0_eq⟩ := hx0mem
    have hnat : (c0.1 - x0).toNat = 0 := by
      rw [hc0_eq]; simp
    have hpos := profX_coeff_pos_of_mem P x0 c0 hc0
    rw [hnat] at hpos
    have hcoeff : (Polynomial.reflect a ((∑ c ∈ P, (X : ℤ[X]) ^ (c.1 - x0).toNat))).coeff a = ((∑ c ∈ P, (X : ℤ[X]) ^ (c.1 - x0).toNat)).coeff 0 := by
      rw [Polynomial.coeff_reflect]
      have h0 : (Polynomial.revAt a) a = 0 := by
        rw [Polynomial.revAt_le (le_refl a)]; simp
      rw [h0]
    have hne : (Polynomial.reflect a ((∑ c ∈ P, (X : ℤ[X]) ^ (c.1 - x0).toNat))).coeff a ≠ 0 := by
      rw [hcoeff]; omega
    exact Polynomial.le_natDegree_of_ne_zero hne

lemma profY_reflect_natDegree (P : Finset Cell) (y0 : ℤ) (b : ℕ)
    (hle : ∀ c ∈ P, (c.2 - y0).toNat ≤ b)
    (hy0mem : ∃ c ∈ P, c.2 = y0) :
    (Polynomial.reflect b ((∑ c ∈ P, (X : ℤ[X]) ^ (c.2 - y0).toNat))).natDegree = b := by
  have hle_deg : ((∑ c ∈ P, (X : ℤ[X]) ^ (c.2 - y0).toNat)).natDegree ≤ b := profY_natDegree_le P y0 b hle
  apply le_antisymm
  · have h := Polynomial.natDegree_reflect_le (N := b) (p := (∑ c ∈ P, (X : ℤ[X]) ^ (c.2 - y0).toNat))
    omega
  · obtain ⟨c0, hc0, hc0_eq⟩ := hy0mem
    have hnat : (c0.2 - y0).toNat = 0 := by
      rw [hc0_eq]; simp
    have hpos := profY_coeff_pos_of_mem P y0 c0 hc0
    rw [hnat] at hpos
    have hcoeff : (Polynomial.reflect b ((∑ c ∈ P, (X : ℤ[X]) ^ (c.2 - y0).toNat))).coeff b = ((∑ c ∈ P, (X : ℤ[X]) ^ (c.2 - y0).toNat)).coeff 0 := by
      rw [Polynomial.coeff_reflect]
      have h0 : (Polynomial.revAt b) b = 0 := by
        rw [Polynomial.revAt_le (le_refl b)]; simp
      rw [h0]
    have hne : (Polynomial.reflect b ((∑ c ∈ P, (X : ℤ[X]) ^ (c.2 - y0).toNat))).coeff b ≠ 0 := by
      rw [hcoeff]; omega
    exact Polynomial.le_natDegree_of_ne_zero hne





lemma profX_coeff_zero_eq_card (P : Finset Cell) (x0 : ℤ) :
    ((∑ c ∈ P, (X : ℤ[X]) ^ (c.1 - x0).toNat)).coeff 0 =
      ((P.filter (fun c => (c.1 - x0).toNat = 0)).card : ℤ) := by
  classical
  rw [coeff_sum_X_pow, Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro c _
  split_ifs <;> norm_num

lemma profY_coeff_zero_eq_card (P : Finset Cell) (y0 : ℤ) :
    ((∑ c ∈ P, (X : ℤ[X]) ^ (c.2 - y0).toNat)).coeff 0 =
      ((P.filter (fun c => (c.2 - y0).toNat = 0)).card : ℤ) := by
  classical
  rw [coeff_sum_X_pow, Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro c _
  split_ifs <;> norm_num

lemma profX_coeff_eq_card (P : Finset Cell) (x0 : ℤ) (i : ℕ) :
    ((∑ c ∈ P, (X : ℤ[X]) ^ (c.1 - x0).toNat)).coeff i =
      ((P.filter (fun c => (c.1 - x0).toNat = i)).card : ℤ) := by
  classical
  rw [coeff_sum_X_pow, Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro c _
  split_ifs <;> norm_num

lemma profY_coeff_eq_card (P : Finset Cell) (y0 : ℤ) (j : ℕ) :
    ((∑ c ∈ P, (X : ℤ[X]) ^ (c.2 - y0).toNat)).coeff j =
      ((P.filter (fun c => (c.2 - y0).toNat = j)).card : ℤ) := by
  classical
  rw [coeff_sum_X_pow, Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro c _
  split_ifs <;> norm_num

lemma profX_coeff_le (P : Finset Cell) (x0 y0 : ℤ) (b : ℕ) (i : ℕ)
    (hx0le : ∀ c ∈ P, x0 ≤ c.1)
    (hy0le : ∀ c ∈ P, y0 ≤ c.2)
    (hyle : ∀ c ∈ P, (c.2 - y0).toNat ≤ b) :
    ((∑ c ∈ P, (X : ℤ[X]) ^ (c.1 - x0).toNat)).coeff i ≤ (b : ℤ) + 1 := by
  classical
  rw [profX_coeff_eq_card]
  let S : Finset Cell := P.filter (fun c => (c.1 - x0).toNat = i)
  let φ : Cell → ℕ := fun c => (c.2 - y0).toNat
  have hSsub : S ⊆ P := by
    intro c hc; exact (Finset.mem_filter.mp hc).1
  have himgsub : S.image φ ⊆ Finset.range (b + 1) := by
    intro n hn
    rw [Finset.mem_image] at hn
    obtain ⟨c, hc, rfl⟩ := hn
    rw [Finset.mem_range]
    have hcP : c ∈ P := hSsub hc
    have hb := hyle c hcP
    dsimp [φ]
    omega
  have hinj : Set.InjOn φ (S : Set Cell) := by
    intro c hc d hd hEq
    have hcS : c ∈ S := hc
    have hdS : d ∈ S := hd
    have hcP : c ∈ P := hSsub hcS
    have hdP : d ∈ P := hSsub hdS
    have hcx : (c.1 - x0).toNat = i := (Finset.mem_filter.mp hcS).2
    have hdx : (d.1 - x0).toNat = i := (Finset.mem_filter.mp hdS).2
    have hcxn : 0 ≤ c.1 - x0 := by have := hx0le c hcP; omega
    have hdxn : 0 ≤ d.1 - x0 := by have := hx0le d hdP; omega
    have hcyn : 0 ≤ c.2 - y0 := by have := hy0le c hcP; omega
    have hdyn : 0 ≤ d.2 - y0 := by have := hy0le d hdP; omega
    have hxeq : c.1 - x0 = d.1 - x0 := by
      have h1 : (((c.1 - x0).toNat : ℕ) : ℤ) = (((d.1 - x0).toNat : ℕ) : ℤ) := by
        rw [hcx, hdx]
      rw [Int.toNat_of_nonneg hcxn, Int.toNat_of_nonneg hdxn] at h1
      exact h1
    have hyeq : c.2 - y0 = d.2 - y0 := by
      have h1 : (((c.2 - y0).toNat : ℕ) : ℤ) = (((d.2 - y0).toNat : ℕ) : ℤ) := by
        dsimp [φ] at hEq
        exact_mod_cast hEq
      rw [Int.toNat_of_nonneg hcyn, Int.toNat_of_nonneg hdyn] at h1
      exact h1
    exact Prod.ext (by omega) (by omega)
  have hcard_img : (S.image φ).card = S.card := Finset.card_image_of_injOn hinj
  have hle_card : S.card ≤ (Finset.range (b + 1)).card := by
    rw [← hcard_img]
    exact Finset.card_le_card himgsub
  rw [Finset.card_range] at hle_card
  change (S.card : ℤ) ≤ (b : ℤ) + 1
  exact_mod_cast hle_card

lemma profY_coeff_le (P : Finset Cell) (x0 y0 : ℤ) (a : ℕ) (j : ℕ)
    (hx0le : ∀ c ∈ P, x0 ≤ c.1)
    (hy0le : ∀ c ∈ P, y0 ≤ c.2)
    (hxle : ∀ c ∈ P, (c.1 - x0).toNat ≤ a) :
    ((∑ c ∈ P, (X : ℤ[X]) ^ (c.2 - y0).toNat)).coeff j ≤ (a : ℤ) + 1 := by
  classical
  rw [profY_coeff_eq_card]
  let S : Finset Cell := P.filter (fun c => (c.2 - y0).toNat = j)
  let φ : Cell → ℕ := fun c => (c.1 - x0).toNat
  have hSsub : S ⊆ P := by
    intro c hc; exact (Finset.mem_filter.mp hc).1
  have himgsub : S.image φ ⊆ Finset.range (a + 1) := by
    intro n hn
    rw [Finset.mem_image] at hn
    obtain ⟨c, hc, rfl⟩ := hn
    rw [Finset.mem_range]
    have hcP : c ∈ P := hSsub hc
    have hb := hxle c hcP
    dsimp [φ]
    omega
  have hinj : Set.InjOn φ (S : Set Cell) := by
    intro c hc d hd hEq
    have hcS : c ∈ S := hc
    have hdS : d ∈ S := hd
    have hcP : c ∈ P := hSsub hcS
    have hdP : d ∈ P := hSsub hdS
    have hcy : (c.2 - y0).toNat = j := (Finset.mem_filter.mp hcS).2
    have hdy : (d.2 - y0).toNat = j := (Finset.mem_filter.mp hdS).2
    have hcxn : 0 ≤ c.1 - x0 := by have := hx0le c hcP; omega
    have hdxn : 0 ≤ d.1 - x0 := by have := hx0le d hdP; omega
    have hcyn : 0 ≤ c.2 - y0 := by have := hy0le c hcP; omega
    have hdyn : 0 ≤ d.2 - y0 := by have := hy0le d hdP; omega
    have hyeq : c.2 - y0 = d.2 - y0 := by
      have h1 : (((c.2 - y0).toNat : ℕ) : ℤ) = (((d.2 - y0).toNat : ℕ) : ℤ) := by
        rw [hcy, hdy]
      rw [Int.toNat_of_nonneg hcyn, Int.toNat_of_nonneg hdyn] at h1
      exact h1
    have hxeq : c.1 - x0 = d.1 - x0 := by
      have h1 : (((c.1 - x0).toNat : ℕ) : ℤ) = (((d.1 - x0).toNat : ℕ) : ℤ) := by
        dsimp [φ] at hEq
        exact_mod_cast hEq
      rw [Int.toNat_of_nonneg hcxn, Int.toNat_of_nonneg hdxn] at h1
      exact h1
    exact Prod.ext (by omega) (by omega)
  have hcard_img : (S.image φ).card = S.card := Finset.card_image_of_injOn hinj
  have hle_card : S.card ≤ (Finset.range (a + 1)).card := by
    rw [← hcard_img]
    exact Finset.card_le_card himgsub
  rw [Finset.card_range] at hle_card
  change (S.card : ℤ) ≤ (a : ℤ) + 1
  exact_mod_cast hle_card

lemma sum_filter_card_eq_card_filter {ι : Type*} (P : Finset ι) (e : ι → ℕ) (I : Finset ℕ) :
    (∑ i ∈ I, (P.filter (fun c => e c = i)).card)
      = (P.filter (fun c => e c ∈ I)).card := by
  classical
  have h1 : (∑ i ∈ I, (P.filter (fun c => e c = i)).card)
      = ∑ i ∈ I, ∑ c ∈ P, if e c = i then (1 : ℕ) else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.card_filter (p := fun c => e c = i) (s := P)
  rw [h1, Finset.sum_comm]
  have h2 : ∀ c ∈ P, (∑ i ∈ I, if e c = i then (1 : ℕ) else 0)
      = if e c ∈ I then 1 else 0 := by
    intro c _
    exact Finset.sum_ite_eq I (e c) (fun _ : ℕ => (1 : ℕ))
  rw [Finset.sum_congr rfl h2]
  exact (Finset.card_filter (p := fun c => e c ∈ I) (s := P)).symm

lemma incidence_bound (P : Finset Cell) (x0 y0 : ℤ) (p : ℕ) (hcard : P.card = p)
    (hx0le : ∀ c ∈ P, x0 ≤ c.1) (hy0le : ∀ c ∈ P, y0 ≤ c.2)
    (I J : Finset ℕ) :
    (∑ i ∈ I, ((∑ c ∈ P, (X : ℤ[X]) ^ (c.1 - x0).toNat)).coeff i)
      + (∑ j ∈ J, ((∑ c ∈ P, (X : ℤ[X]) ^ (c.2 - y0).toNat)).coeff j)
      ≤ (p : ℤ) + (I.card : ℤ) * (J.card : ℤ) := by
  classical
  let rx : Cell → ℕ := fun c => (c.1 - x0).toNat
  let ry : Cell → ℕ := fun c => (c.2 - y0).toNat
  have hsumX : (∑ i ∈ I, ((∑ c ∈ P, (X : ℤ[X]) ^ (c.1 - x0).toNat)).coeff i)
      = ((P.filter (fun c => rx c ∈ I)).card : ℤ) := by
    have h1 : ∀ i ∈ I, ((∑ c ∈ P, (X : ℤ[X]) ^ (c.1 - x0).toNat)).coeff i
        = ((P.filter (fun c => rx c = i)).card : ℤ) := by
      intro i _; exact profX_coeff_eq_card P x0 i
    rw [Finset.sum_congr rfl h1]
    rw [← Nat.cast_sum]
    rw [sum_filter_card_eq_card_filter P rx I]
  have hsumY : (∑ j ∈ J, ((∑ c ∈ P, (X : ℤ[X]) ^ (c.2 - y0).toNat)).coeff j)
      = ((P.filter (fun c => ry c ∈ J)).card : ℤ) := by
    have h1 : ∀ j ∈ J, ((∑ c ∈ P, (X : ℤ[X]) ^ (c.2 - y0).toNat)).coeff j
        = ((P.filter (fun c => ry c = j)).card : ℤ) := by
      intro j _; exact profY_coeff_eq_card P y0 j
    rw [Finset.sum_congr rfl h1]
    rw [← Nat.cast_sum]
    rw [sum_filter_card_eq_card_filter P ry J]
  rw [hsumX, hsumY]
  let A : Finset Cell := P.filter (fun c => rx c ∈ I)
  let B : Finset Cell := P.filter (fun c => ry c ∈ J)
  change (A.card : ℤ) + (B.card : ℤ) ≤ (p : ℤ) + (I.card : ℤ) * (J.card : ℤ)
  have hAUB : (A ∪ B).card ≤ P.card := by
    apply Finset.card_le_card
    intro c hc
    rw [Finset.mem_union] at hc
    rcases hc with hc | hc
    · exact (Finset.mem_filter.mp hc).1
    · exact (Finset.mem_filter.mp hc).1
  have hInter : (A ∩ B).card ≤ I.card * J.card := by
    let ψ : Cell → ℕ × ℕ := fun c => (rx c, ry c)
    have hsub : (A ∩ B).image ψ ⊆ I.product J := by
      intro q hq
      rw [Finset.mem_image] at hq
      obtain ⟨c, hc, rfl⟩ := hq
      have hcA : c ∈ A := (Finset.mem_inter.mp hc).1
      have hcB : c ∈ B := (Finset.mem_inter.mp hc).2
      have h1 : rx c ∈ I := (Finset.mem_filter.mp hcA).2
      have h2 : ry c ∈ J := (Finset.mem_filter.mp hcB).2
      rw [Finset.product_eq_sprod, Finset.mem_product]
      exact ⟨h1, h2⟩
    have hinj : Set.InjOn ψ (↑(A ∩ B)) := by
      intro c hc d hd hEq
      have hcAB : c ∈ A ∩ B := hc
      have hdAB : d ∈ A ∩ B := hd
      have hcA : c ∈ A := (Finset.mem_inter.mp hcAB).1
      have hcB : c ∈ B := (Finset.mem_inter.mp hcAB).2
      have hdA : d ∈ A := (Finset.mem_inter.mp hdAB).1
      have hdB : d ∈ B := (Finset.mem_inter.mp hdAB).2
      have hcP : c ∈ P := (Finset.mem_filter.mp hcA).1
      have hdP : d ∈ P := (Finset.mem_filter.mp hdA).1
      have hcx : rx c ∈ I := (Finset.mem_filter.mp hcA).2
      have hdx : rx d ∈ I := (Finset.mem_filter.mp hdA).2
      have hcy : ry c ∈ J := (Finset.mem_filter.mp hcB).2
      have hdy : ry d ∈ J := (Finset.mem_filter.mp hdB).2
      have hxeq_nat : rx c = rx d := congrArg Prod.fst hEq
      have hyeq_nat : ry c = ry d := congrArg Prod.snd hEq
      have hcxn : 0 ≤ c.1 - x0 := by have := hx0le c hcP; omega
      have hdxn : 0 ≤ d.1 - x0 := by have := hx0le d hdP; omega
      have hcyn : 0 ≤ c.2 - y0 := by have := hy0le c hcP; omega
      have hdyn : 0 ≤ d.2 - y0 := by have := hy0le d hdP; omega
      have hxeq : c.1 - x0 = d.1 - x0 := by
        have h1 : (((c.1 - x0).toNat : ℕ) : ℤ) = (((d.1 - x0).toNat : ℕ) : ℤ) := by
          exact_mod_cast hxeq_nat
        rw [Int.toNat_of_nonneg hcxn, Int.toNat_of_nonneg hdxn] at h1
        exact h1
      have hyeq : c.2 - y0 = d.2 - y0 := by
        have h1 : (((c.2 - y0).toNat : ℕ) : ℤ) = (((d.2 - y0).toNat : ℕ) : ℤ) := by
          exact_mod_cast hyeq_nat
        rw [Int.toNat_of_nonneg hcyn, Int.toNat_of_nonneg hdyn] at h1
        exact h1
      exact Prod.ext (by omega) (by omega)
    have himgcard : ((A ∩ B).image ψ).card = (A ∩ B).card :=
      Finset.card_image_of_injOn hinj
    have hle : (A ∩ B).card ≤ (I.product J).card := by
      rw [← himgcard]
      exact Finset.card_le_card hsub
    rw [Finset.product_eq_sprod, Finset.card_product] at hle
    exact hle
  have hie := Finset.card_union_add_card_inter A B
  have hnat : A.card + B.card ≤ P.card + I.card * J.card := by omega
  have hnat' : A.card + B.card ≤ p + I.card * J.card := by
    rw [← hcard]; exact hnat
  have hcast : ((A.card + B.card : ℕ) : ℤ) ≤ ((p + I.card * J.card : ℕ) : ℤ) := by
    exact_mod_cast hnat'
  push_cast at hcast
  exact hcast

lemma profX_coeff_zero_bounds {p : ℕ} (hp : p.Prime) (P : Finset Cell) (x0 : ℤ) (a : ℕ)
    (hcard : P.card = p) (ha1 : 1 ≤ a)
    (hx0mem : ∃ c ∈ P, c.1 = x0) (hxamem : ∃ c ∈ P, c.1 - x0 = (a : ℤ)) :
    1 ≤ ((∑ c ∈ P, (X : ℤ[X]) ^ (c.1 - x0).toNat)).coeff 0 ∧ ((∑ c ∈ P, (X : ℤ[X]) ^ (c.1 - x0).toNat)).coeff 0 < (p : ℤ) := by
  classical
  rw [profX_coeff_zero_eq_card]
  constructor
  · obtain ⟨c0, hc0, hc0_eq⟩ := hx0mem
    have hmem : c0 ∈ P.filter (fun c => (c.1 - x0).toNat = 0) := by
      rw [Finset.mem_filter]
      refine ⟨hc0, ?_⟩
      rw [hc0_eq]; simp
    have hpos : 0 < (P.filter (fun c => (c.1 - x0).toNat = 0)).card :=
      Finset.card_pos.mpr ⟨c0, hmem⟩
    exact_mod_cast hpos
  · obtain ⟨cA, hcA, hcA_eq⟩ := hxamem
    have hsub : (P.filter (fun c => (c.1 - x0).toNat = 0)) ⊆ P :=
      Finset.filter_subset _ P
    have hne : (P.filter (fun c => (c.1 - x0).toNat = 0)) ≠ P := by
      intro heq
      have hcAin : cA ∈ P.filter (fun c => (c.1 - x0).toNat = 0) := by
        rw [heq]; exact hcA
      rw [Finset.mem_filter] at hcAin
      have hnat : (cA.1 - x0).toNat = a := by
        rw [hcA_eq, Int.toNat_natCast]
      omega
    have hss : (P.filter (fun c => (c.1 - x0).toNat = 0)) ⊂ P :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
    have hlt : (P.filter (fun c => (c.1 - x0).toNat = 0)).card < P.card :=
      Finset.card_lt_card hss
    rw [hcard] at hlt
    exact_mod_cast hlt

lemma profY_coeff_zero_bounds {p : ℕ} (hp : p.Prime) (P : Finset Cell) (y0 : ℤ) (b : ℕ)
    (hcard : P.card = p) (hb1 : 1 ≤ b)
    (hy0mem : ∃ c ∈ P, c.2 = y0) (hybmem : ∃ c ∈ P, c.2 - y0 = (b : ℤ)) :
    1 ≤ ((∑ c ∈ P, (X : ℤ[X]) ^ (c.2 - y0).toNat)).coeff 0 ∧ ((∑ c ∈ P, (X : ℤ[X]) ^ (c.2 - y0).toNat)).coeff 0 < (p : ℤ) := by
  classical
  rw [profY_coeff_zero_eq_card]
  constructor
  · obtain ⟨c0, hc0, hc0_eq⟩ := hy0mem
    have hmem : c0 ∈ P.filter (fun c => (c.2 - y0).toNat = 0) := by
      rw [Finset.mem_filter]
      refine ⟨hc0, ?_⟩
      rw [hc0_eq]; simp
    have hpos : 0 < (P.filter (fun c => (c.2 - y0).toNat = 0)).card :=
      Finset.card_pos.mpr ⟨c0, hmem⟩
    exact_mod_cast hpos
  · obtain ⟨cB, hcB, hcB_eq⟩ := hybmem
    have hsub : (P.filter (fun c => (c.2 - y0).toNat = 0)) ⊆ P :=
      Finset.filter_subset _ P
    have hne : (P.filter (fun c => (c.2 - y0).toNat = 0)) ≠ P := by
      intro heq
      have hcBin : cB ∈ P.filter (fun c => (c.2 - y0).toNat = 0) := by
        rw [heq]; exact hcB
      rw [Finset.mem_filter] at hcBin
      have hnat : (cB.2 - y0).toNat = b := by
        rw [hcB_eq, Int.toNat_natCast]
      omega
    have hss : (P.filter (fun c => (c.2 - y0).toNat = 0)) ⊂ P :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
    have hlt : (P.filter (fun c => (c.2 - y0).toNat = 0)).card < P.card :=
      Finset.card_lt_card hss
    rw [hcard] at hlt
    exact_mod_cast hlt

lemma profX_map_ne_zero {p : ℕ} (hp : p.Prime) (P : Finset Cell) (x0 : ℤ) (a : ℕ)
    (hcard : P.card = p) (ha1 : 1 ≤ a)
    (hx0mem : ∃ c ∈ P, c.1 = x0) (hxamem : ∃ c ∈ P, c.1 - x0 = (a : ℤ)) :
    Polynomial.map (Int.castRingHom (ZMod p)) ((∑ c ∈ P, (X : ℤ[X]) ^ (c.1 - x0).toNat)) ≠ 0 := by
  obtain ⟨hpos, hlt⟩ := profX_coeff_zero_bounds hp P x0 a hcard ha1 hx0mem hxamem
  intro hzero
  have hc := congrArg (fun q : (ZMod p)[X] => q.coeff 0) hzero
  rw [Polynomial.coeff_map] at hc
  simp only [Polynomial.coeff_zero, map_zero] at hc
  have hcast : (((∑ c ∈ P, (X : ℤ[X]) ^ (c.1 - x0).toNat)).coeff 0 : ZMod p) = 0 := hc
  have hdvd : (p : ℤ) ∣ ((∑ c ∈ P, (X : ℤ[X]) ^ (c.1 - x0).toNat)).coeff 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (((∑ c ∈ P, (X : ℤ[X]) ^ (c.1 - x0).toNat)).coeff 0) p).mp hcast
  have hle : (p : ℤ) ≤ ((∑ c ∈ P, (X : ℤ[X]) ^ (c.1 - x0).toNat)).coeff 0 :=
    Int.le_of_dvd (by omega : 0 < ((∑ c ∈ P, (X : ℤ[X]) ^ (c.1 - x0).toNat)).coeff 0) hdvd
  omega

lemma profY_map_ne_zero {p : ℕ} (hp : p.Prime) (P : Finset Cell) (y0 : ℤ) (b : ℕ)
    (hcard : P.card = p) (hb1 : 1 ≤ b)
    (hy0mem : ∃ c ∈ P, c.2 = y0) (hybmem : ∃ c ∈ P, c.2 - y0 = (b : ℤ)) :
    Polynomial.map (Int.castRingHom (ZMod p)) ((∑ c ∈ P, (X : ℤ[X]) ^ (c.2 - y0).toNat)) ≠ 0 := by
  obtain ⟨hpos, hlt⟩ := profY_coeff_zero_bounds hp P y0 b hcard hb1 hy0mem hybmem
  intro hzero
  have hc := congrArg (fun q : (ZMod p)[X] => q.coeff 0) hzero
  rw [Polynomial.coeff_map] at hc
  simp only [Polynomial.coeff_zero, map_zero] at hc
  have hcast : (((∑ c ∈ P, (X : ℤ[X]) ^ (c.2 - y0).toNat)).coeff 0 : ZMod p) = 0 := hc
  have hdvd : (p : ℤ) ∣ ((∑ c ∈ P, (X : ℤ[X]) ^ (c.2 - y0).toNat)).coeff 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (((∑ c ∈ P, (X : ℤ[X]) ^ (c.2 - y0).toNat)).coeff 0) p).mp hcast
  have hle : (p : ℤ) ≤ ((∑ c ∈ P, (X : ℤ[X]) ^ (c.2 - y0).toNat)).coeff 0 :=
    Int.le_of_dvd (by omega : 0 < ((∑ c ∈ P, (X : ℤ[X]) ^ (c.2 - y0).toNat)).coeff 0) hdvd
  omega





lemma profX_coeff_nonneg (P : Finset Cell) (x0 : ℤ) :
    ∀ n, 0 ≤ ((∑ c ∈ P, (X : ℤ[X]) ^ (c.1 - x0).toNat)).coeff n := by
  intro n
  rw [Polynomial.finsetSum_coeff]
  apply Finset.sum_nonneg
  intro c _
  rw [Polynomial.coeff_X_pow]
  split_ifs <;> norm_num

lemma profY_coeff_nonneg (P : Finset Cell) (y0 : ℤ) :
    ∀ n, 0 ≤ ((∑ c ∈ P, (X : ℤ[X]) ^ (c.2 - y0).toNat)).coeff n := by
  intro n
  rw [Polynomial.finsetSum_coeff]
  apply Finset.sum_nonneg
  intro c _
  rw [Polynomial.coeff_X_pow]
  split_ifs <;> norm_num

lemma reflect_coeff_nonneg {f : ℤ[X]} (hf : ∀ n, 0 ≤ f.coeff n) (N : ℕ) :
    ∀ n, 0 ≤ (Polynomial.reflect N f).coeff n := by
  intro n
  rw [Polynomial.coeff_reflect]
  exact hf _

-- common conjunction type abbreviation (dev only)
-- temporary: prove main using dev defs and TestReduction3 H1/H2
theorem main :
    H1 → H2 →
      OMA.R_oeis_a363381_R1_H2_R1_H2_R2_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 p hp150 hpPrime hpOdd P hPatt hbound
  classical
  by_contra hnotSS
  have hnot : (∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, ∀ d ∈ P, (a.1 - b.1) + (c.2 - d.2) < (p : ℤ)) := by
    intro an ha bn hb cn hc dn hd
    by_contra hlt
    apply hnotSS
    refine ⟨an, ha, bn, hb, cn, hc, dn, hd, ?_⟩
    omega
  obtain ⟨hcard, hsub, m, v, hfits, hdisj, hcover, hmixed⟩ := hPatt
  obtain ⟨x0, x1, y0, y1, a, b, hx0mem, hx0le, hx1mem, hx1ge,
      hy0mem, hy0le, hy1mem, hy1ge, haZ, hbZ, ha1, hb1, hab, hprod⟩ :=
    geom_setup hpPrime hpOdd hcard hsub hbound hnot
  have hxamem : ∃ c ∈ P, c.1 - x0 = (a : ℤ) := by
    obtain ⟨c, hc, hce⟩ := hx1mem
    exact ⟨c, hc, by rw [hce]; exact haZ.symm⟩
  have hybmem : ∃ c ∈ P, c.2 - y0 = (b : ℤ) := by
    obtain ⟨c, hc, hce⟩ := hy1mem
    exact ⟨c, hc, by rw [hce]; exact hbZ.symm⟩
  have hxle_int : ∀ c ∈ P, c.1 - x0 ≤ (a : ℤ) := by
    intro c hc
    have h1 := hx0le c hc
    have h2 := hx1ge c hc
    rw [haZ]
    omega
  have hyle_int : ∀ c ∈ P, c.2 - y0 ≤ (b : ℤ) := by
    intro c hc
    have h1 := hy0le c hc
    have h2 := hy1ge c hc
    rw [hbZ]
    omega
  have hxle : ∀ c ∈ P, (c.1 - x0).toNat ≤ a := by
    intro c hc
    have hnonneg : 0 ≤ c.1 - x0 := by have := hx0le c hc; omega
    have hle := hxle_int c hc
    have hcast : (((c.1 - x0).toNat : ℕ) : ℤ) ≤ (a : ℤ) := by
      rw [Int.toNat_of_nonneg hnonneg]; exact hle
    exact_mod_cast hcast
  have hyle : ∀ c ∈ P, (c.2 - y0).toNat ≤ b := by
    intro c hc
    have hnonneg : 0 ≤ c.2 - y0 := by have := hy0le c hc; omega
    have hle := hyle_int c hc
    have hcast : (((c.2 - y0).toNat : ℕ) : ℤ) ≤ (b : ℤ) := by
      rw [Int.toNat_of_nonneg hnonneg]; exact hle
    exact_mod_cast hcast
  have ha_le_p : a ≤ p - 1 := by omega
  have hb_le_p : b ≤ p - 1 := by omega
  let u : Fin p → ℤ := fun j => ((m j).move (x0, y0)).1 + (v j).1
  let w : Fin p → ℤ := fun j => ((m j).move (x0, y0)).2 + (v j).2
  let f : ℤ[X] := (∑ c ∈ P, (X : ℤ[X]) ^ (c.1 - x0).toNat)
  let hh : ℤ[X] := (∑ c ∈ P, (X : ℤ[X]) ^ (c.2 - y0).toNat)
  let g : ℤ[X] := Polynomial.reflect a f
  let k : ℤ[X] := Polynomial.reflect b hh
  let A : ℤ[X] := (∑ j : Fin p, if (m j).swap = false ∧ (m j).negx = false then (X : ℤ[X]) ^ (u j).toNat else 0)
  let B : ℤ[X] := (∑ j : Fin p, if (m j).swap = false ∧ (m j).negx = true then (X : ℤ[X]) ^ (u j - (a : ℤ)).toNat else 0)
  let C : ℤ[X] := (∑ j : Fin p, if (m j).swap = true ∧ (m j).negx = false then (X : ℤ[X]) ^ (u j).toNat else 0)
  let D : ℤ[X] := (∑ j : Fin p, if (m j).swap = true ∧ (m j).negx = true then (X : ℤ[X]) ^ (u j - (b : ℤ)).toNat else 0)
  let A' : ℤ[X] := (∑ j : Fin p, if (m j).swap = false ∧ (m j).negy = false then (X : ℤ[X]) ^ (w j).toNat else 0)
  let B' : ℤ[X] := (∑ j : Fin p, if (m j).swap = false ∧ (m j).negy = true then (X : ℤ[X]) ^ (w j - (b : ℤ)).toNat else 0)
  let C' : ℤ[X] := (∑ j : Fin p, if (m j).swap = true ∧ (m j).negy = false then (X : ℤ[X]) ^ (w j).toNat else 0)
  let D' : ℤ[X] := (∑ j : Fin p, if (m j).swap = true ∧ (m j).negy = true then (X : ℤ[X]) ^ (w j - (a : ℤ)).toNat else 0)
  let r : ℕ := ((Finset.univ : Finset (Fin p)).filter (fun j => (m j).swap = false)).card
  let s : ℕ := ((Finset.univ : Finset (Fin p)).filter (fun j => (m j).swap = true)).card
  have hu : ∀ j, u j = ((m j).move (x0, y0)).1 + (v j).1 := fun j => rfl
  have hw : ∀ j, w j = ((m j).move (x0, y0)).2 + (v j).2 := fun j => rfl
  -- profile basic facts
  have hfeval : f.eval 1 = (p : ℤ) := by
    dsimp [f]
    rw [profX_eval_one, hcard]
  have hheval : hh.eval 1 = (p : ℤ) := by
    dsimp [hh]
    rw [profY_eval_one, hcard]
  have hfdeg : f.natDegree = a := by
    dsimp [f]
    exact profX_natDegree_eq P x0 a hxle hxamem
  have hhdeg : hh.natDegree = b := by
    dsimp [hh]
    exact profY_natDegree_eq P y0 b hyle hybmem
  have hgdeg : g.natDegree = a := by
    dsimp [g, f]
    exact profX_reflect_natDegree P x0 a hxle hx0mem
  have hkdeg : k.natDegree = b := by
    dsimp [k, hh]
    exact profY_reflect_natDegree P y0 b hyle hy0mem
  have hgn : g = Polynomial.reflect a f := rfl
  have hkn : k = Polynomial.reflect b hh := rfl
  have hfnn : ∀ n, 0 ≤ f.coeff n := by
    intro n; dsimp [f]; exact profX_coeff_nonneg P x0 n
  have hhnn : ∀ n, 0 ≤ hh.coeff n := by
    intro n; dsimp [hh]; exact profY_coeff_nonneg P y0 n
  have hgnn : ∀ n, 0 ≤ g.coeff n := by
    intro n; dsimp [g]; rw [Polynomial.coeff_reflect]; exact hfnn _
  have hknn : ∀ n, 0 ≤ k.coeff n := by
    intro n; dsimp [k]; rw [Polynomial.coeff_reflect]; exact hhnn _
  have hAnn : ∀ n, 0 ≤ A.coeff n := by
    intro n
    dsimp [A]
    exact coeff_nonneg_sum_ite_univ (fun j => (m j).swap = false ∧ (m j).negx = false)
      (fun j => (u j).toNat) n
  have hBnn : ∀ n, 0 ≤ B.coeff n := by
    intro n
    dsimp [B]
    exact coeff_nonneg_sum_ite_univ (fun j => (m j).swap = false ∧ (m j).negx = true)
      (fun j => (u j - (a : ℤ)).toNat) n
  have hCnn : ∀ n, 0 ≤ C.coeff n := by
    intro n
    dsimp [C]
    exact coeff_nonneg_sum_ite_univ (fun j => (m j).swap = true ∧ (m j).negx = false)
      (fun j => (u j).toNat) n
  have hDnn : ∀ n, 0 ≤ D.coeff n := by
    intro n
    dsimp [D]
    exact coeff_nonneg_sum_ite_univ (fun j => (m j).swap = true ∧ (m j).negx = true)
      (fun j => (u j - (b : ℤ)).toNat) n
  have hA'nn : ∀ n, 0 ≤ A'.coeff n := by
    intro n
    dsimp [A']
    exact coeff_nonneg_sum_ite_univ (fun j => (m j).swap = false ∧ (m j).negy = false)
      (fun j => (w j).toNat) n
  have hB'nn : ∀ n, 0 ≤ B'.coeff n := by
    intro n
    dsimp [B']
    exact coeff_nonneg_sum_ite_univ (fun j => (m j).swap = false ∧ (m j).negy = true)
      (fun j => (w j - (b : ℤ)).toNat) n
  have hC'nn : ∀ n, 0 ≤ C'.coeff n := by
    intro n
    dsimp [C']
    exact coeff_nonneg_sum_ite_univ (fun j => (m j).swap = true ∧ (m j).negy = false)
      (fun j => (w j).toNat) n
  have hD'nn : ∀ n, 0 ≤ D'.coeff n := by
    intro n
    dsimp [D']
    exact coeff_nonneg_sum_ite_univ (fun j => (m j).swap = true ∧ (m j).negy = true)
      (fun j => (w j - (a : ℤ)).toNat) n
  have hfmap : Polynomial.map (Int.castRingHom (ZMod p)) f ≠ 0 := by
    dsimp [f]
    exact profX_map_ne_zero hpPrime P x0 a hcard ha1 hx0mem hxamem
  have hhmap : Polynomial.map (Int.castRingHom (ZMod p)) hh ≠ 0 := by
    dsimp [hh]
    exact profY_map_ne_zero hpPrime P y0 b hcard hb1 hy0mem hybmem
  -- degree bounds
  have hAdeg : A.natDegree ≤ p - 1 - a := by
    dsimp [A]
    exact colA_deg P x0 y0 a ha_le_p m v u hu hfits hx0mem hxamem
  have hBdeg : B.natDegree ≤ p - 1 - a := by
    dsimp [B]
    exact colB_deg P x0 y0 a ha_le_p m v u hu hfits hx0mem hxamem
  have hCdeg : C.natDegree ≤ p - 1 - b := by
    dsimp [C]
    exact colC_deg P x0 y0 b hb_le_p m v u hu hfits hy0mem hybmem
  have hDdeg : D.natDegree ≤ p - 1 - b := by
    dsimp [D]
    exact colD_deg P x0 y0 b hb_le_p m v u hu hfits hy0mem hybmem
  have hA'deg : A'.natDegree ≤ p - 1 - b := by
    dsimp [A']
    exact rowA_deg P x0 y0 b hb_le_p m v w hw hfits hy0mem hybmem
  have hB'deg : B'.natDegree ≤ p - 1 - b := by
    dsimp [B']
    exact rowB_deg P x0 y0 b hb_le_p m v w hw hfits hy0mem hybmem
  have hC'deg : C'.natDegree ≤ p - 1 - a := by
    dsimp [C']
    exact rowC_deg P x0 y0 a ha_le_p m v w hw hfits hx0mem hxamem
  have hD'deg : D'.natDegree ≤ p - 1 - a := by
    dsimp [D']
    exact rowD_deg P x0 y0 a ha_le_p m v w hw hfits hx0mem hxamem
  -- counts
  have hrs : r + s = p := by
    dsimp [r, s]
    have hsplit := card_filter_swap_split (Finset.univ : Finset (Fin p))
      (fun j => (m j).swap)
    simpa using hsplit
  have hr1 : 1 ≤ r := by
    obtain ⟨i, j, hij⟩ := hmixed
    cases hi : (m i).swap <;> cases hj : (m j).swap
    · exact absurd (hi.trans hj.symm) hij
    · have hmem : i ∈ (Finset.univ : Finset (Fin p)).filter
          (fun j => (m j).swap = false) := by simp [hi]
      have hpos : 0 < r := by
        dsimp [r]
        exact Finset.card_pos.mpr ⟨i, hmem⟩
      omega
    · have hmem : j ∈ (Finset.univ : Finset (Fin p)).filter
          (fun j => (m j).swap = false) := by simp [hj]
      have hpos : 0 < r := by
        dsimp [r]
        exact Finset.card_pos.mpr ⟨j, hmem⟩
      omega
    · exact absurd (hi.trans hj.symm) hij
  have hs1 : 1 ≤ s := by
    obtain ⟨i, j, hij⟩ := hmixed
    cases hi : (m i).swap <;> cases hj : (m j).swap
    · exact absurd (hi.trans hj.symm) hij
    · have hmem : j ∈ (Finset.univ : Finset (Fin p)).filter
          (fun j => (m j).swap = true) := by simp [hj]
      have hpos : 0 < s := by
        dsimp [s]
        exact Finset.card_pos.mpr ⟨j, hmem⟩
      omega
    · have hmem : i ∈ (Finset.univ : Finset (Fin p)).filter
          (fun j => (m j).swap = true) := by simp [hi]
      have hpos : 0 < s := by
        dsimp [s]
        exact Finset.card_pos.mpr ⟨i, hmem⟩
      omega
    · exact absurd (hi.trans hj.symm) hij
  have hrle : r ≤ p - 1 := by omega
  have hs_cast : (s : ℤ) = (p : ℤ) - (r : ℤ) := by
    have hsr : s = p - r := by omega
    rw [hsr, Nat.cast_sub (by omega : r ≤ p)]
  have hAB : A.eval 1 + B.eval 1 = (r : ℤ) := by
    have h := col_AB_eval (p := p) m u a
    simpa [A, B, r] using h
  have hCD : C.eval 1 + D.eval 1 = (p : ℤ) - (r : ℤ) := by
    have h := col_CD_eval (p := p) m u b
    have h' : C.eval 1 + D.eval 1 = (s : ℤ) := by simpa [C, D, s] using h
    rw [hs_cast] at h'
    exact h'
  have hA'B' : A'.eval 1 + B'.eval 1 = (r : ℤ) := by
    have h := row_AB_eval (p := p) m w b
    simpa [A', B', r] using h
  have hC'D' : C'.eval 1 + D'.eval 1 = (p : ℤ) - (r : ℤ) := by
    have h := row_CD_eval (p := p) m w a
    have h' : C'.eval 1 + D'.eval 1 = (s : ℤ) := by simpa [C', D', s] using h
    rw [hs_cast] at h'
    exact h'
  -- column and row identities
  have hcol : A * f + B * g + C * hh + D * k =
      Polynomial.C (p : ℤ) * Polynomial.cyclotomic p ℤ := by
    have hci := col_identity (p := p) hpPrime P x0 y0 a b m v u hu hfits hdisj hcover
      hx0le hx0mem hxle_int hxamem hy0le hy0mem hyle_int hybmem
    simpa [A, B, C, D, f, g, hh, k] using hci
  have hrow : A' * hh + B' * k + C' * f + D' * g =
      Polynomial.C (p : ℤ) * Polynomial.cyclotomic p ℤ := by
    have hri := row_identity (p := p) hpPrime P x0 y0 a b m v w hw hfits hdisj hcover
      hx0le hx0mem hxle_int hxamem hy0le hy0mem hyle_int hybmem
    simpa [A', B', C', D', f, g, hh, k] using hri
  have hf_le : ∀ i : ℕ, f.coeff i ≤ (b : ℤ) + 1 := by
    intro i
    dsimp [f]
    exact profX_coeff_le P x0 y0 b i hx0le hy0le hyle
  have hh_le : ∀ j : ℕ, hh.coeff j ≤ (a : ℤ) + 1 := by
    intro j
    dsimp [hh]
    exact profY_coeff_le P x0 y0 a j hx0le hy0le hxle
  have hinc : ∀ (I J : Finset ℕ),
      (∑ i ∈ I, f.coeff i) + (∑ j ∈ J, hh.coeff j) ≤
        (p : ℤ) + (I.card : ℤ) * (J.card : ℤ) := by
    intro I J
    dsimp [f, hh]
    exact incidence_bound P x0 y0 p hcard hx0le hy0le I J
  -- case split on the boundary of the span bound
  by_cases hbd : a + b = p - 1
  · -- boundary case a + b = p - 1
    exact h1 p a b r f g hh k A B C D A' B' C' D'
      ⟨hpPrime, hpOdd, hp150, ha1, hb1, hbd, hprod, hr1, hrle,
        hfnn, hgnn, hhnn, hknn, hAnn, hBnn, hCnn, hDnn,
        hA'nn, hB'nn, hC'nn, hD'nn,
        hf_le, hh_le, hinc,
        hfdeg, hgdeg, hhdeg, hkdeg, hgn, hkn, hfeval, hheval, hfmap, hhmap,
        hAdeg, hBdeg, hC'deg, hD'deg, hCdeg, hDdeg, hA'deg, hB'deg,
        hAB, hCD, hA'B', hC'D', hcol, hrow⟩
  · -- interior case a + b ≤ p - 2
    have hint : a + b ≤ p - 2 := by omega
    exact h2 p a b r f g hh k A B C D A' B' C' D'
      ⟨hpPrime, hpOdd, hp150, ha1, hb1, hint, hprod, hr1, hrle,
        hfnn, hgnn, hhnn, hknn, hAnn, hBnn, hCnn, hDnn,
        hA'nn, hB'nn, hC'nn, hD'nn,
        hf_le, hh_le, hinc,
        hfdeg, hgdeg, hhdeg, hkdeg, hgn, hkn, hfeval, hheval, hfmap, hhmap,
        hAdeg, hBdeg, hC'deg, hD'deg, hCdeg, hDdeg, hA'deg, hB'deg,
        hAB, hCD, hA'B', hC'D', hcol, hrow⟩

end OMA.R_oeis_a363381_R1_H2_R1_H2_R2_H1_R1_H1_R1_H1_R1_H2_R1
