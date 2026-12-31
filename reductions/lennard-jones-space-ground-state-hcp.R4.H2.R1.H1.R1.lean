import OMAReductions.R_lennard_jones_space_ground_state_hcp_R4_H2_R1

-- Reduction lennard-jones-space-ground-state-hcp.R4.H2.R1.H1.R1 of step lennard-jones-space-ground-state-hcp.R4.H2.R1.H1
-- Credit: @0thomas

namespace OMA.R_lennard_jones_space_ground_state_hcp_R4_H2_R1_H1_R1

/-  From local transfer inequalities to separated finite extremizers

The only comparison left in H1 has a single unbounded natural parameter.
At size n it uses a rational grid of (n^2 + 1)^3 sites, 10*n+1 explicitly
specified HCP trials and finitely many subset tests. Both the vertical
and the lateral cutoffs of the trial panel are n. A small additive slack
allows discretization of the spacing.

The proof below works in the reverse direction needed for a reduction.
It starts with any finite requested window, chooses a denominator for
it, and takes a large averaging box at that denominator. Only after
choosing its size do we refine the mesh and embed this box into one
of the grids in H1. This order of choices keeps the boundary term small.

H2 concerns the environment of just one particle. H3 concerns the full
energy for a bounded population. Neither involves any lattice sums.
-/

open Finset

/-- For each grid size, try one of 10 n + 1 layer spacings. The optimal
scale on the compact trial interval is given explicitly. It suffices to
compare against separated populations that are stable under insertion,
deletion, exchange and rigid translations of any occupied subset. -/
def H1 : Prop :=
  ∀ n : ℕ, 16 ≤ n →
    let I := Icc (0 : ℤ) ((n^2 : ℕ) : ℤ)
    let U := (I ×ˢ I ×ˢ I).image (fun u =>
      ![(u.1 : ℚ)/n, (u.2.1 : ℚ)/n, (u.2.2 : ℚ)/n])
    let s (z : Fin 3 → ℚ) := ∑ i, z i ^ 2
    let F (z : Fin 3 → ℚ) := (s z ^ 3)⁻¹ - (s z ^ 6)⁻¹ / 2
    let R (Y : Finset (Fin 3 → ℚ)) (x : Fin 3 → ℚ) := ∑ y ∈ Y, F (y-x)
    let A (Y : Finset (Fin 3 → ℚ)) := ∑ x ∈ Y, R Y x
    ∃ i ∈ range (10*n+1),
      let g := 33/50 + (i : ℚ)/(1000*(n : ℚ))
      let S := (Icc (-(n : ℤ)) n) ×ˢ (Icc (-(n : ℤ)) n)
      let L (d k : ℕ) (b : Bool) : ℚ := ∑ u ∈ S,
        let x := (u.1 : ℚ)
        let y := (u.2 : ℚ)
        let r := x^2+x*y+y^2+(if b then x+y+1/3 else 0)+g*(k : ℚ)^2
        (r^d)⁻¹
      let C (d : ℕ) := L d 0 false + 2 * ∑ k ∈ Ico 1 (n+1), L d k (decide (k%2 = 1))
      let a := max (59/50) (min (6/5) (C 3 / C 6))
      let B := a * C 3 - a^2/2 * C 6 + 5/(n : ℚ)
      8611/1000 ≤ B ∧ ∀ Y ∈ U.powerset, 1312 ≤ Y.card →
        (∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → (141/200 : ℚ)^2 ≤ s (y-x)) →
        (∀ x ∈ Y, A Y / Y.card ≤ 2 * R Y x) →
        (∀ z ∈ U, z ∉ Y → 2 * R Y z ≤ A Y / Y.card) →
        (∀ x ∈ Y, ∀ z ∈ U, z ∉ Y → R (Y.erase x) z ≤ R Y x) →
        (∀ X ∈ Y.powerset, ∀ x ∈ X, ∀ z ∈ U,
          let Z := (Y \ X) ∪ X.image (fun w => w-x+z)
          Z ⊆ U → Z.card = Y.card → A Z ≤ A Y) →
        A Y ≤ Y.card * B

/-- If two sites lie too close together, some site has a low
total interaction with the rest of the population. -/
def H2 : Prop :=
  ∀ Y : Finset (Fin 3 → ℚ),
    let s (z : Fin 3 → ℚ) := ∑ i, z i ^ 2
    let F (z : Fin 3 → ℚ) := (s z ^ 3)⁻¹ - (s z ^ 6)⁻¹ / 2
    (∃ x ∈ Y, ∃ y ∈ Y, x ≠ y ∧ s (y-x) < (141/200 : ℚ)^2) →
    ∃ x ∈ Y, 2 * ∑ y ∈ Y, F (y-x) ≤ 17/2

/-- Finite population estimate below the bulk binding of HCP. -/
def H3 : Prop :=
  ∀ Y : Finset (Fin 3 → ℚ), Y.card ≤ 1311 →
    let s (z : Fin 3 → ℚ) := ∑ i, z i ^ 2
    let F (z : Fin 3 → ℚ) := (s z ^ 3)⁻¹ - (s z ^ 6)⁻¹ / 2
    (∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → (141/200 : ℚ)^2 ≤ s (y-x)) →
    ∑ x ∈ Y, ∑ y ∈ Y, F (y-x) ≤ (Y.card : ℚ) * (8611/1000)

/-- If the comparison fails, maximize binding per site in the box.
In particular, every deletion costs at least that average. Only one
site with a small interaction is needed to exclude all short bonds. -/
lemma extreme_sets (h₂ : H2) (h₃ : H3) (U : Finset (Fin 3 → ℚ)) (b : ℚ)
    (hb : 8611/1000 ≤ b) :
    let s (z : Fin 3 → ℚ) := ∑ i, z i ^ 2
    let F (z : Fin 3 → ℚ) := (s z ^ 3)⁻¹ - (s z ^ 6)⁻¹ / 2
    let R (Y : Finset (Fin 3 → ℚ)) (x : Fin 3 → ℚ) := ∑ y ∈ Y, F (y-x)
    let A (Y : Finset (Fin 3 → ℚ)) := ∑ x ∈ Y, R Y x
    (∀ Y ∈ U.powerset, 1312 ≤ Y.card →
        (∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → (141/200 : ℚ)^2 ≤ s (y-x)) →
        (∀ x ∈ Y, A Y / Y.card ≤ 2 * R Y x) →
        (∀ z ∈ U, z ∉ Y → 2 * R Y z ≤ A Y / Y.card) →
        (∀ x ∈ Y, ∀ z ∈ U, z ∉ Y → R (Y.erase x) z ≤ R Y x) →
        (∀ X ∈ Y.powerset, ∀ x ∈ X, ∀ z ∈ U,
          let Z := (Y \ X) ∪ X.image (fun w => w-x+z)
          Z ⊆ U → Z.card = Y.card → A Z ≤ A Y) →
        A Y ≤ Y.card * b) →
      ∀ Y ⊆ U, A Y ≤ Y.card * b := by
  intro s F R A h Z hZ
  by_contra! hbad
  have hz : (0 : ℚ) < Z.card := by
    by_cases hz : Z = ∅
    · simp [A,hz] at hbad
    exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hz)
  obtain ⟨Y,hY,hmax⟩ := U.powerset.exists_max_image
    (fun Y => A Y / Y.card) ⟨Z,mem_powerset.mpr hZ⟩
  have hU := mem_powerset.mp hY
  let r := A Y / Y.card
  have hr : b < r := lt_of_lt_of_le ((lt_div_iff₀ hz).mpr (by rwa [mul_comm]))
    (hmax Z (mem_powerset.mpr hZ))
  have hy : (0 : ℚ) < Y.card := by
    by_contra! hy
    have hc : (Y.card : ℚ) = 0 := le_antisymm hy (by positivity)
    simp only [r,hc,div_zero] at hr
    linarith
  have hA : A Y = Y.card * r := by
    unfold r
    rw [mul_div_cancel₀ _ hy.ne']
  have hl (W : Finset (Fin 3 → ℚ)) (hw : W ⊆ U) : A W ≤ W.card * r := by
    rcases W.eq_empty_or_nonempty with rfl | hw'
    · simp [A]
    have hp : (0 : ℚ) < W.card := by exact_mod_cast card_pos.mpr hw'
    rw [mul_comm, ← div_le_iff₀ hp]
    exact hmax W (mem_powerset.mpr hw)
  have he (x y : Fin 3 → ℚ) : F (x-y) = F (y-x) := by
    rw [← neg_sub y x]
    simp only [F,s,Pi.neg_apply,neg_sq]
  have h₀ : F 0 = 0 := by simp [F,s]
  have hin (W : Finset (Fin 3 → ℚ)) (z : Fin 3 → ℚ) (hz : z ∉ W) :
      A (insert z W) = A W + 2 * R W z := by
    have hi (x : Fin 3 → ℚ) : R (insert z W) x = F (x-z) + R W x := by
      unfold R
      rw [sum_insert hz,he]
    unfold A
    rw [sum_insert hz]
    simp only [hi, sub_self,h₀,zero_add,sum_add_distrib]
    unfold R
    ring
  have hout (x) (hx : x ∈ Y) : A Y = A (Y.erase x) + 2 * R Y x := by
    have hi := hin (Y.erase x) x (notMem_erase x Y)
    rw [insert_erase hx] at hi
    have heq : R (Y.erase x) x = R Y x := by
      unfold R
      rw [← sum_erase_add _ _ hx,sub_self,h₀,add_zero]
    rwa [heq] at hi
  have remove (x) (hx : x ∈ Y) : r ≤ 2 * R Y x := by
    have hu := hl _ ((erase_subset x Y).trans hU)
    have hc : (Y.erase x).card + 1 = Y.card := card_erase_add_one hx
    have hc' : ((Y.erase x).card : ℚ) + 1 = Y.card := by exact_mod_cast hc
    rw [← hc',add_mul,one_mul] at hA
    linarith only [hu,hA,hout x hx]
  have hs : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → (141/200 : ℚ)^2 ≤ s (y-x) := by
    intro x hx y hy hne
    by_contra! hf
    obtain ⟨z,hz,hclose⟩ := h₂ Y ⟨x,hx,y,hy,hne,hf⟩
    change 2 * R Y z ≤ 17/2 at hclose
    linarith only [hb,hr,hclose,remove z hz]
  have hlt : Y.card * b < A Y := hA.symm ▸ mul_lt_mul_of_pos_left hr hy
  have hpop : 1312 ≤ Y.card := by
    by_contra! hn
    exact hlt.not_ge ((h₃ Y (by omega) hs).trans (mul_le_mul_of_nonneg_left hb hy.le))
  refine hlt.not_ge (h Y hY hpop hs remove ?_ ?_ ?_)
  · intro z hz hn
    have hu := hl _ (insert_subset hz hU)
    rw [hin Y z hn,card_insert_of_notMem hn,Nat.cast_add,Nat.cast_one,add_mul,one_mul] at hu
    change 2 * R Y z ≤ r
    linarith only [hu,hA]
  · intro x hx z hz hn
    have hu := hl _ (insert_subset hz ((erase_subset x Y).trans hU))
    have hm : z ∉ Y.erase x := fun h => hn (mem_of_mem_erase h)
    rw [hin _ _ hm,card_insert_of_notMem hm,card_erase_add_one hx] at hu
    linarith only [hu,hA,hout x hx]
  · intro X _ x _ z _ T ht hcard
    exact (hl T ht).trans_eq (by rw [hcard, ← hA])

/- Average over translations containing the origin. Divide each outgoing
payment equally between the sites in that copy of the box. Re-rooting at
a recipient recovers the same copy, so all incoming payments can be
bounded by one finite-set comparison. -/
set_option maxHeartbeats 32000000 in
lemma local_accounts {G : Type} [AddCommGroup G] [DecidableEq G]
    (A D : Finset G) (f : G → ℚ) (b : ℚ) (ha : A.Nonempty)
    (hd : ∀ u ∈ A, ∀ v ∈ A, u-v ∈ D)
    (hc : ∀ Y ⊆ A, ∑ x ∈ Y, ∑ y ∈ Y, f (y-x) ≤ Y.card * b) :
    let E := ∑ z ∈ D, max (f z) 0 *
      (1 - ((A.filter (fun t => t+z ∈ A)).card : ℚ) / A.card)
    ∃ T : Finset G → G → ℚ, ∀ Y : Finset G, 0 ∈ Y →
      ∑ z ∈ Y ∩ D, f z ≤ b + E + ∑ z ∈ Y ∩ D, (T (Y ∩ D) z -
        T ((Y.image (fun v => v-z)) ∩ D) (-z)) := by
  intro E
  let covers (U W : Finset G) := ∀ u ∈ U, ∀ v ∈ U, u-v ∈ W
  let rooted (P : Finset G) (z : G) := P.image (fun v => v-z)
  let clip (U P : Finset G) (t : G) := P.filter (fun v => t+v ∈ U)
  let overlap (U : Finset G) (z : G) := U.filter (fun t => t+z ∈ U)
  let missed (U : Finset G) (z : G) := 1 - ((overlap U z).card : ℚ) / U.card
  let excess (U W : Finset G) (F : G → ℚ) :=
    ∑ z ∈ W, max (F z) 0 * missed U z

  let binding (F : G → ℚ) (Y : Finset G) := ∑ x ∈ Y, ∑ y ∈ Y, F (y-x)
  let share (U : Finset G) (F : G → ℚ) (P : Finset G) (t : G) :=
    (∑ v ∈ clip U P t, F v) / (clip U P t).card
  let flow (U : Finset G) (F : G → ℚ) (P : Finset G) (z : G) :=
    (∑ t ∈ overlap U z, share U F P t) / U.card

  have clip_contains {U P : Finset G} {t : G} (ht : t ∈ U) (hp : 0 ∈ P) :
      0 ∈ clip U P t := mem_filter.mpr ⟨hp, by simpa using ht⟩

  have clip_inter {U W : Finset G} (hw : covers U W) {t : G} (ht : t ∈ U) (P : Finset G) :
      clip U (P ∩ W) t = clip U P t := by
    ext v
    simp only [clip,mem_filter,mem_inter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by simpa using hw (t+v) h.2 t ht⟩,h.2⟩⟩

  have clip_rooted (U P : Finset G) (t z : G) :
      clip U (rooted P z) (t+z) = rooted (clip U P t) z := by
    ext w
    simp only [clip, rooted, mem_filter, mem_image]
    constructor
    · rintro ⟨⟨v,hv,rfl⟩,ht⟩
      exact ⟨v,⟨hv,by simpa [add_assoc] using ht⟩,rfl⟩
    · rintro ⟨v,⟨hv,ht⟩,rfl⟩
      exact ⟨⟨v,hv,rfl⟩,by simpa [add_assoc] using ht⟩

  have share_rooted (U P : Finset G) (F : G → ℚ) (t z : G) :
      share U F (rooted P z) (t+z) =
        (∑ v ∈ clip U P t, F (v-z)) / (clip U P t).card := by
    have hi : Function.Injective (fun v => v-z) := sub_left_injective (b := z)
    unfold share
    rw [clip_rooted]
    unfold rooted
    rw [sum_image hi.injOn, card_image_of_injective _ hi]

  have reindex_back {U W : Finset G} (hw : covers U W) (F : G → ℚ) (P : Finset G) (z : G) :
      flow U F (rooted P z ∩ W) (-z) =
        (∑ t ∈ overlap U z, (∑ v ∈ clip U P t, F (v-z)) / (clip U P t).card) / U.card := by
    unfold flow
    congr 1
    symm
    apply sum_bij (fun t _ => t+z)
    · intro t ht
      obtain ⟨ht,hz⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨hz,by simpa [add_assoc] using ht⟩
    · exact fun _ _ _ _ h => add_right_cancel h
    · intro t ht
      obtain ⟨ht,hz⟩ := mem_filter.mp ht
      exact ⟨t + -z,mem_filter.mpr ⟨hz,by simpa [add_assoc] using ht⟩,by simp [add_assoc]⟩
    · intro t ht
      have hh := (mem_filter.mp ht).2
      have he : share U F (rooted P z ∩ W) (t+z) = share U F (rooted P z) (t+z) := by
        unfold share
        rw [clip_inter hw hh]
      rw [he,share_rooted]

  have incidence (U P : Finset G) (f : G → G → ℚ) :
      ∑ z ∈ P, ∑ t ∈ overlap U z, f t z =
      ∑ t ∈ U, ∑ z ∈ clip U P t, f t z := by
    simp only [overlap,clip,sum_filter]
    exact sum_comm

  have binding_translate (F : G → ℚ) (Y : Finset G) (t : G) :
      binding F (Y.image (t+·)) = binding F Y := by
    have hh : Function.Injective (t+·) := fun _ _ h => add_left_cancel h
    unfold binding
    rw [sum_image hh.injOn]
    simp only [sum_image hh.injOn, add_sub_add_left_eq_sub]

  have cell_bound {U P : Finset G} {F : G → ℚ} {b : ℚ}
      (h : ∀ Y ⊆ U, binding F Y ≤ Y.card * b) {t : G} (ht : t ∈ U) (hp : 0 ∈ P) :
      ∑ z ∈ clip U P t, (∑ v ∈ clip U P t, F (v-z)) / (clip U P t).card ≤ b := by
    have hm : (clip U P t).Nonempty := ⟨0,clip_contains ht hp⟩
    have hh : 0 < ((clip U P t).card : ℚ) := by exact_mod_cast card_pos.mpr hm
    have hi : Function.Injective (t+·) := fun _ _ h' => add_left_cancel h'
    have hu : (clip U P t).image (t+·) ⊆ U := image_subset_iff.mpr fun _ hd => (mem_filter.mp hd).2
    have hc := h _ hu
    rw [binding_translate,card_image_of_injective _ hi] at hc
    rw [← sum_div,div_le_iff₀ hh,mul_comm b]
    exact hc

  have avg_le {U : Finset G} (hu : U.Nonempty) (f : G → ℚ) (b : ℚ) (h : ∀ t ∈ U, f t ≤ b) :
      (∑ t ∈ U, f t) / U.card ≤ b := by
    have hp : (0 : ℚ) < U.card := by exact_mod_cast card_pos.mpr hu
    rw [div_le_iff₀ hp,mul_comm b]
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum h

  have incoming {U W P : Finset G} {F : G → ℚ} {b : ℚ}
      (hu : U.Nonempty) (hw : covers U W) (hp : 0 ∈ P)
      (h : ∀ Y ⊆ U, binding F Y ≤ Y.card * b) :
      ∑ z ∈ P ∩ W, flow U F (rooted P z ∩ W) (-z) ≤ b := by
    simp only [reindex_back hw, ← sum_div]
    rw [incidence U (P ∩ W) (fun t z => (∑ v ∈ clip U P t, F (v-z)) / (clip U P t).card)]
    refine avg_le hu _ b fun t ht => ?_
    rw [clip_inter hw ht]
    exact cell_bound h ht hp

  have outgoing {U P : Finset G} (F : G → ℚ) (hp : 0 ∈ P) :
      ∑ z ∈ P, flow U F P z = ∑ z ∈ P, F z * (((overlap U z).card : ℚ) / U.card) := by
    unfold flow
    simp only [← mul_div_assoc, ← sum_div]
    congr 1
    rw [incidence U P (fun t _ => share U F P t)]
    have he (z : G) : F z * (overlap U z).card = ∑ _t ∈ overlap U z, F z := by
      rw [sum_const,nsmul_eq_mul,mul_comm]
    simp only [he]
    rw [incidence U P (fun _ z => F z)]
    refine sum_congr rfl fun t ht => ?_
    have hm : (clip U P t).Nonempty := ⟨0,clip_contains ht hp⟩
    have hh : 0 < ((clip U P t).card : ℚ) := by exact_mod_cast card_pos.mpr hm
    rw [sum_const, nsmul_eq_mul]
    unfold share
    rw [mul_div_cancel₀ _ hh.ne']

  have missed_nonneg (U : Finset G) (z : G) : 0 ≤ missed U z := by
    by_cases hu : U.Nonempty
    · have hh : (0 : ℚ) < U.card := by exact_mod_cast card_pos.mpr hu
      apply sub_nonneg.mpr
      rw [div_le_one hh]
      exact_mod_cast card_le_card (show overlap U z ⊆ U from filter_subset _ _)
    · simp [missed,not_nonempty_iff_eq_empty.mp hu]

  have excess_bound {U W : Finset G} (F : G → ℚ) (P : Finset G) :
      ∑ z ∈ P ∩ W, F z * missed U z ≤ excess U W F := by
    unfold excess
    refine le_trans (sum_le_sum (s := P ∩ W) (fun z _ =>
      mul_le_mul_of_nonneg_right (le_max_left (F z) 0) (missed_nonneg U z))) ?_
    exact sum_le_sum_of_subset_of_nonneg inter_subset_right
      (fun z _ _ => mul_nonneg (le_max_right _ _) (missed_nonneg U z))

  /- The expected payment from one site to another is the sender's local row
      sum divided equally among occupied sites in the translated tile. Incoming
      payments see the very same tile from the opposite endpoint. -/
  have tile_transfer {U W P : Finset G} {F : G → ℚ} {b : ℚ}
      (hu : U.Nonempty) (hw : covers U W) (hp : 0 ∈ P)
      (h : ∀ Y ⊆ U, binding F Y ≤ Y.card * b) :
      ∑ z ∈ P ∩ W, F z ≤ b + excess U W F +
        ∑ z ∈ P ∩ W, (flow U F (P ∩ W) z - flow U F (rooted P z ∩ W) (-z)) := by
    obtain ⟨t,ht⟩ := hu
    have h₀ : 0 ∈ W := by simpa using hw t ht t ht
    have hP : 0 ∈ P ∩ W := mem_inter.mpr ⟨hp,h₀⟩
    have he : ∑ z ∈ P ∩ W, F z = (∑ z ∈ P ∩ W, flow U F (P ∩ W) z) +
        ∑ z ∈ P ∩ W, F z * missed U z := by
      rw [outgoing F hP, ← sum_add_distrib]
      refine sum_congr rfl fun z _ => ?_
      unfold missed
      ring
    rw [he,sum_sub_distrib]
    linarith only [excess_bound (U := U) (W := W) F P, incoming ⟨t,ht⟩ hw hp h]

  exact ⟨flow A f, fun Y hp => tile_transfer (F := f) (b := b) ha hd hp hc⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76b9877c11ec66b814c091634f0e85de0aafe6c9/reductions/mo-152689.R3.lean#L2566-L2579 (via LTS Wiki)
lemma rat_eq_int_mul_of_den_dvd {q : ℚ} {D : ℕ} (h : q.den ∣ D) :
    ∃ z : ℤ, (z : ℚ) = (D : ℚ) * q := by
  obtain ⟨t, ht⟩ := h
  refine ⟨(t : ℤ) * q.num, ?_⟩
  have hDpos : (D : ℚ) = (q.den : ℚ) * (t : ℚ) := by
    rw [ht]
    push_cast
    ring
  have hq : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
  calc
    (((t : ℤ) * q.num : ℤ) : ℚ) = (t : ℚ) * (q.num : ℚ) := by push_cast; ring
    _ = (t : ℚ) * (q * (q.den : ℚ)) := by rw [hq]
    _ = ((q.den : ℚ) * (t : ℚ)) * q := by ring
    _ = (D : ℚ) * q := by rw [hDpos]

/- First choose a common denominator for the requested displacements.
The averaging box can be many times finer than their physical extent.
In dimension three the positive part of the sixth-power tail has a
finite first moment. Thus the loss from averaging is O(q^4 / L) at
fixed denominator q, with L the integer side length. -/
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
lemma rational_box (V : Finset (Fin 3 → ℚ)) (ε : ℚ) (hε : 0 < ε) :
    let F (z : Fin 3 → ℚ) := let s := ∑ i, z i ^ 2
      (s ^ 3)⁻¹ - (s ^ 6)⁻¹ / 2
    ∃ n : ℕ, 16 ≤ n ∧
      let I := Icc (0 : ℤ) ((n^2 : ℕ) : ℤ)
      let U := (I ×ˢ I ×ˢ I).image (fun u =>
        ![(u.1 : ℚ)/n, (u.2.1 : ℚ)/n, (u.2.2 : ℚ)/n])
      ∃ A D : Finset (Fin 3 → ℚ), insert 0 V ⊆ D ∧ A ⊆ U ∧ A.Nonempty ∧
        (∀ u ∈ A, ∀ v ∈ A, u-v ∈ D) ∧
        10 / (n : ℚ) + (∑ z ∈ D, max (F z) 0 *
          (1 - ((A.filter (fun t => t+z ∈ A)).card : ℚ) / A.card)) ≤ ε := by
  intro F
  let covers (U W : Finset (Fin 3 → ℚ)) := ∀ u ∈ U, ∀ v ∈ U, u-v ∈ W
  let overlap (U : Finset (Fin 3 → ℚ)) (z : Fin 3 → ℚ) := U.filter (fun t => t+z ∈ U)
  let missed (U : Finset (Fin 3 → ℚ)) (z : Fin 3 → ℚ) := 1 - ((overlap U z).card : ℚ) / U.card
  let excess (U W : Finset (Fin 3 → ℚ)) (F : (Fin 3 → ℚ) → ℚ) :=
    ∑ z ∈ W, max (F z) 0 * missed U z
  let grid (q : ℕ) (u : ℤ × ℤ × ℤ) : Fin 3 → ℚ :=
    ![(u.1 : ℚ)/q, (u.2.1 : ℚ)/q, (u.2.2 : ℚ)/q]
  let rad (u : ℤ × ℤ × ℤ) := max u.1.natAbs (max u.2.1.natAbs u.2.2.natAbs)
  let spanInt (a b : ℤ) := Icc a b
  have spanInt_eq (a b : ℤ) : spanInt a b = Icc a b := rfl

  let cube (n : ℕ) : Finset (ℤ × ℤ × ℤ) :=
    spanInt (-(n : ℤ)) n ×ˢ spanInt (-(n : ℤ)) n ×ˢ spanInt (-(n : ℤ)) n
  let octant (n : ℕ) : Finset (ℤ × ℤ × ℤ) :=
    spanInt 0 (n : ℤ) ×ˢ spanInt 0 (n : ℤ) ×ˢ spanInt 0 (n : ℤ)
  let window (q n : ℕ) := (cube n).image (grid q)
  let tile (q n : ℕ) := (octant n).image (grid q)

  have grid_inj {q : ℕ} (hq : 0 < q) : Function.Injective (grid q) := by
    rintro ⟨i,j,k⟩ ⟨l,m,n⟩ he
    have hh : (q : ℚ) ≠ 0 := by positivity
    have x := congrFun he 0
    have y := congrFun he 1
    have z := congrFun he 2
    simp [grid,div_left_inj' hh] at x y z
    exact Prod.ext x (Prod.ext y z)

  have grid_add (q : ℕ) (u v : ℤ × ℤ × ℤ) : grid q (u+v) = grid q u + grid q v := by
    funext i
    fin_cases i <;> simp [grid,add_div]

  have grid_sub (q : ℕ) (u v : ℤ × ℤ × ℤ) : grid q (u-v) = grid q u - grid q v := by
    funext i
    fin_cases i <;> simp [grid,sub_div]

  have mem_cube (u : ℤ × ℤ × ℤ) (n : ℕ) : u ∈ cube n ↔ rad u ≤ n := by
    simp only [cube,spanInt_eq,mem_product,mem_Icc,rad]
    omega

  have card_cube (n : ℕ) : (cube n).card = (2*n+1)^3 := by
    have h : (Icc (-(n : ℤ)) n).card = 2*n+1 := by rw [Int.card_Icc]; omega
    unfold cube
    rw [card_product,card_product,spanInt_eq,h]
    ring

  have card_octant (n : ℕ) : (octant n).card = (n+1)^3 := by
    have h : (Icc 0 (n : ℤ)).card = n+1 := by rw [Int.card_Icc]; omega
    unfold octant
    rw [card_product,card_product,spanInt_eq,h]
    ring

  have card_tile {q : ℕ} (hq : 0 < q) (n : ℕ) : (tile q n).card = (n+1)^3 := by
    unfold tile
    rw [card_image_of_injective _ (grid_inj hq),card_octant]

  have tile_nonempty {q : ℕ} (hq : 0 < q) (n : ℕ) : (tile q n).Nonempty :=
    card_pos.mp (by rw [card_tile hq]; positivity)

  have tile_cover (q n : ℕ) : covers (tile q n) (window q n) := by
    intro u hu v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    refine mem_image.mpr ⟨x-y,?_,grid_sub q x y⟩
    simp only [octant,cube,spanInt_eq,mem_product,mem_Icc,Prod.fst_sub,Prod.snd_sub] at hx hy ⊢
    omega

  have common_grid (V : Finset (Fin 3 → ℚ)) :
      ∃ q R : ℕ, 0 < q ∧ ∀ n : ℕ, R ≤ n → V ⊆ window q n := by
    let q := ∏ z ∈ V, ∏ i, (z i).den
    have hq : 0 < q := prod_pos fun z _ => prod_pos fun i _ => Rat.den_pos _
    have hw (z : Fin 3 → ℚ) (hz : z ∈ V) : ∃ w : ℤ × ℤ × ℤ, grid q w = z := by
      have hd (i : Fin 3) : (z i).den ∣ q :=
        dvd_trans (dvd_prod_of_mem (fun j => (z j).den) (mem_univ i))
          (dvd_prod_of_mem (fun y : (Fin 3 → ℚ) => ∏ j, (y j).den) hz)
      choose v hv using fun i => rat_eq_int_mul_of_den_dvd (hd i)
      refine ⟨(v 0,v 1,v 2),?_⟩
      funext i
      fin_cases i <;> simp [grid,hv,mul_div_cancel_left₀ _ (by positivity : (q : ℚ) ≠ 0)]
    choose! w hw using hw
    refine ⟨q,V.sup (fun z => rad (w z)),hq,?_⟩
    intro n hn z hz
    exact mem_image.mpr ⟨w z,(mem_cube _ _).mpr
      ((Finset.le_sup (f := fun z => rad (w z)) hz).trans hn),hw z hz⟩

  have push_inside {d : ℤ} {n m : ℕ} (hd : d.natAbs ≤ m) {i : ℤ}
      (hi : i ∈ Icc 0 ((n-m : ℕ) : ℤ)) (hm : m ≤ n) :
      i + max (-d) 0 ∈ Icc 0 (n : ℤ) ∧ i + max (-d) 0 + d ∈ Icc 0 (n : ℤ) := by
    simp only [mem_Icc] at hi ⊢
    omega

  let offset (u : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (max (-u.1) 0, max (-u.2.1) 0, max (-u.2.2) 0)

  have good_card {q n : ℕ} (hq : 0 < q) (u : ℤ × ℤ × ℤ) (hu : rad u ≤ n) :
      (n-rad u+1)^3 ≤ (overlap (tile q n) (grid q u)).card := by
    rw [← card_octant]
    refine card_le_card_of_injOn (fun i => grid q (i+offset u)) ?_ ?_
    · intro i hi
      change i ∈ octant (n-rad u) at hi
      have h₁ : i + offset u ∈ octant n ∧ i + offset u + u ∈ octant n := by
        simp only [octant,spanInt_eq,mem_product,offset,Prod.fst_add,Prod.snd_add] at hi ⊢
        have ha := push_inside (show u.1.natAbs ≤ rad u by unfold rad; omega) hi.1 hu
        have hb := push_inside (show u.2.1.natAbs ≤ rad u by unfold rad; omega) hi.2.1 hu
        have hc := push_inside (show u.2.2.natAbs ≤ rad u by unfold rad; omega) hi.2.2 hu
        exact ⟨⟨ha.1,hb.1,hc.1⟩,ha.2,hb.2,hc.2⟩
      exact mem_filter.mpr ⟨mem_image_of_mem _ h₁.1,mem_image.mpr ⟨_,h₁.2,grid_add _ _ _⟩⟩
    · intro i _ j _ h
      exact add_right_cancel (grid_inj hq h)

  have missed_bound {q n : ℕ} (hq : 0 < q) (u : ℤ × ℤ × ℤ) (hu : rad u ≤ n) :
      missed (tile q n) (grid q u) ≤ 3 * rad u / ((n : ℚ)+1) := by
    let L : ℚ := n + (1 : ℚ)
    let m : ℚ := rad u
    let J : ℚ := (overlap (tile q n) (grid q u)).card
    have hp : 0 < L := by unfold L; positivity
    have hm : m ≤ L := by
      have hh : (rad u : ℚ) ≤ n := by exact_mod_cast hu
      unfold m L
      linarith
    have he : (L-m)^3 ≤ J := by
      have hh : (((n-rad u+1)^3 : ℕ) : ℚ) ≤ J := by unfold J; exact_mod_cast good_card hq u hu
      rw [Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_sub hu] at hh
      simpa only [L,m,add_sub_right_comm] using hh
    have hx : L^3 - 3*m*L^2 ≤ J := by
      nlinarith only [he,mul_nonneg (sq_nonneg m) (by linarith : 0 ≤ 3*L-m)]
    unfold missed
    rw [card_tile hq,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
    change 1-J/L^3 ≤ 3*m/L
    field_simp
    linarith

  let lj (z : Fin 3 → ℚ) :=
    let s := ∑ i, z i ^ 2
    (s ^ 3)⁻¹ - (s ^ 6)⁻¹ / 2

  have lj_square (z : Fin 3 → ℚ) :
      lj z = (1 - (((∑ i, z i ^ 2)^3)⁻¹ - 1)^2) / 2 := by
    let s := ∑ i, z i ^ 2
    change (s^3)⁻¹ - (s^6)⁻¹ / 2 = (1 - ((s^3)⁻¹ - 1)^2)/2
    rw [show (s^6)⁻¹ = ((s^3)⁻¹)^2 by rw [inv_pow,← pow_mul]]
    ring

  have lj_le_half (z : Fin 3 → ℚ) : lj z ≤ 1/2 := by
    rw [lj_square]
    linarith [sq_nonneg (((∑ i, z i^2)^3)⁻¹ - 1)]

  have grid_radius (q : ℕ) (u : ℤ × ℤ × ℤ) :
      ((rad u : ℚ) / q)^2 ≤ ∑ i, (grid q u i)^2 := by
    have ha (d : ℤ) : ((d.natAbs : ℚ) / q)^2 = ((d : ℚ)/q)^2 := by
      simp [div_pow]
    rw [Fin.sum_univ_three]
    simp only [rad,grid,Matrix.cons_val_zero,Matrix.cons_val_one]
    rcases max_choice u.1.natAbs (max u.2.1.natAbs u.2.2.natAbs) with h | h <;> rw [h]
    · rw [ha]
      nlinarith [sq_nonneg ((u.2.1 : ℚ)/q),sq_nonneg ((u.2.2 : ℚ)/q)]
    rcases max_choice u.2.1.natAbs u.2.2.natAbs with h | h <;> rw [h,ha] <;>
      simp <;> nlinarith [sq_nonneg ((u.1 : ℚ)/q),
        sq_nonneg ((u.2.1 : ℚ)/q),sq_nonneg ((u.2.2 : ℚ)/q)]

  have lj_decay {q : ℕ} (hq : 0 < q) (u : ℤ × ℤ × ℤ) (hu : 0 < rad u) :
      lj (grid q u) ≤ (q : ℚ)^6 / (rad u : ℚ)^6 := by
    let r := ∑ i, (grid q u i)^2
    have hh : 0 < ((rad u : ℚ) / q)^2 := by positivity
    have he : (((rad u : ℚ)/q)^2)^3 ≤ r^3 :=
      pow_le_pow_left₀ hh.le (grid_radius q u) 3
    have hb : (r^3)⁻¹ ≤ ((((rad u : ℚ)/q)^2)^3)⁻¹ := by
      rw [inv_le_inv₀ (by exact lt_of_lt_of_le (pow_pos hh 3) he) (by positivity)]
      exact he
    change (r^3)⁻¹ - (r^6)⁻¹ / 2 ≤ _
    apply (sub_le_self _ (by positivity : 0 ≤ (r^6)⁻¹ / 2)).trans
    refine hb.trans_eq ?_
    rw [← pow_mul, div_pow,inv_div]

  let stripe (m : ℕ) := cube (m+1) \ cube m
  let weight (q : ℕ) (u : ℤ × ℤ × ℤ) := max (lj (grid q u)) 0 * (rad u : ℚ)
  let moment (q n : ℕ) := ∑ u ∈ cube n, weight q u

  have cube_subset {m n : ℕ} (h : m ≤ n) : cube m ⊆ cube n :=
    fun u hu => (mem_cube u n).mpr (((mem_cube u m).mp hu).trans h)

  have stripe_card (m : ℕ) : (stripe m).card ≤ 26*(m+1)^2 := by
    unfold stripe
    rw [card_sdiff_of_subset (cube_subset (Nat.le_succ m)),card_cube,card_cube]
    rw [Nat.sub_le_iff_le_add]
    nlinarith [Nat.zero_le m]

  have stripe_rad {m : ℕ} {u : ℤ × ℤ × ℤ} (hu : u ∈ stripe m) : rad u = m+1 := by
    simp only [stripe,mem_sdiff,mem_cube] at hu
    omega

  have weight_nonneg (q : ℕ) (u : ℤ × ℤ × ℤ) : 0 ≤ weight q u :=
    mul_nonneg (le_max_right _ _) (Nat.cast_nonneg _)

  have inner {q : ℕ} (hq : 0 < q) : moment q q ≤ 27/2 * (q : ℚ)^4 := by
    have hh : ∑ u ∈ cube q, weight q u ≤ ∑ _u ∈ cube q, (1/2 : ℚ)*q := by
      refine sum_le_sum fun u hu => ?_
      have hm : (rad u : ℚ) ≤ q := by exact_mod_cast (mem_cube _ _).mp hu
      exact mul_le_mul (max_le (lj_le_half _) (by norm_num)) hm (Nat.cast_nonneg _) (by norm_num)
    rw [sum_const,nsmul_eq_mul,card_cube] at hh
    push_cast at hh
    have he : 2*(q : ℚ)+1 ≤ 3*q := by
      have hu : (1 : ℚ) ≤ q := by exact_mod_cast hq
      linarith
    refine hh.trans ?_
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he 3)
      (by positivity : 0 ≤ (1/2 : ℚ)*q)).trans_eq (by ring)

  have stripe_weight {q : ℕ} (hq : 0 < q) (m : ℕ) (hm : 1 ≤ m) :
      ∑ u ∈ stripe m, weight q u ≤
        13*(q : ℚ)^6 * (1/(m : ℚ)^2 - 1/((m : ℚ)+1)^2) := by
    have hp : (0 : ℚ) < m := by exact_mod_cast hm
    have he : (0 : ℚ) < (m : ℚ)+1 := by positivity
    have hc : ((stripe m).card : ℚ) ≤ 26 * ((m : ℚ)+1)^2 := by exact_mod_cast stripe_card m
    have hd : 2/((m : ℚ)+1)^3 ≤ 1/(m : ℚ)^2 - 1/((m : ℚ)+1)^2 := by
      field_simp
      nlinarith
    calc
      _ ≤ ∑ _u ∈ stripe m, (q : ℚ)^6/((m : ℚ)+1)^6 * ((m : ℚ)+1) := by
        refine sum_le_sum fun u hu => ?_
        have hr := stripe_rad hu
        have hh := lj_decay hq u (by omega)
        unfold weight
        rw [hr,Nat.cast_add,Nat.cast_one] at hh ⊢
        exact mul_le_mul_of_nonneg_right (max_le hh (by positivity)) he.le
      _ = ((stripe m).card : ℚ) * ((q : ℚ)^6/((m : ℚ)+1)^6 * ((m : ℚ)+1)) := by
        rw [sum_const,nsmul_eq_mul]
      _ ≤ 26*((m : ℚ)+1)^2 * ((q : ℚ)^6/((m : ℚ)+1)^6 * ((m : ℚ)+1)) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
      _ = 13*(q : ℚ)^6 * (2/((m : ℚ)+1)^3) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)

  have moment_long {q : ℕ} (hq : 0 < q) (n : ℕ) (hn : q ≤ n) :
      moment q n ≤ 53/2 * (q : ℚ)^4 - 13*(q : ℚ)^6/(n : ℚ)^2 := by
    induction n, hn using Nat.le_induction with
    | base =>
      have hh := inner hq
      apply hh.trans_eq
      have hp : (0 : ℚ) < q := by exact_mod_cast hq
      field_simp
      ring
    | succ m hm ih =>
      have h : moment q (m+1) = (∑ u ∈ stripe m, weight q u) + moment q m :=
        (sum_sdiff (cube_subset (Nat.le_succ m))).symm
      rw [h,Nat.cast_add,Nat.cast_one]
      exact (add_le_add (stripe_weight hq m (by omega)) ih).trans_eq (by ring)

  have moment_bound {q : ℕ} (hq : 0 < q) (n : ℕ) :
      moment q n ≤ 53/2 * (q : ℚ)^4 := by
    refine le_trans (b := moment q (max q n)) ?_ ?_
    · exact sum_le_sum_of_subset_of_nonneg (cube_subset (le_max_right _ _)) (fun u _ _ =>
        weight_nonneg q u)
    · exact (moment_long hq _ (le_max_left q n)).trans (sub_le_self _ (by positivity))

  have excess_rate {q : ℕ} (hq : 0 < q) (n : ℕ) :
      excess (tile q n) (window q n) lj ≤ 80 * (q : ℚ)^4 / ((n : ℚ)+1) := by
    unfold excess window
    rw [sum_image (grid_inj hq).injOn]
    calc
      _ ≤ ∑ u ∈ cube n, 3 / ((n : ℚ)+1) * weight q u := by
        refine sum_le_sum fun u hu => ?_
        have hh := missed_bound hq u ((mem_cube _ _).mp hu)
        exact (mul_le_mul_of_nonneg_left hh (le_max_right (lj (grid q u)) 0)).trans_eq
          (by unfold weight; ring)
      _ = 3/((n : ℚ)+1) * moment q n := by rw [← mul_sum]
      _ ≤ 3/((n : ℚ)+1) * (53/2 * (q : ℚ)^4) :=
        mul_le_mul_of_nonneg_left (moment_bound hq n) (by positivity)
      _ ≤ _ := by
        field_simp
        norm_num

  let enlarge (k : ℕ) (u : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
    ((k : ℤ)*u.1,(k : ℤ)*u.2.1,(k : ℤ)*u.2.2)

  have enlarged_grid {k : ℕ} (hk : 0 < k) (q : ℕ) (u : ℤ × ℤ × ℤ) :
      grid (q*k) (enlarge k u) = grid q u := by
    funext i
    have hh : (k : ℚ) ≠ 0 := by positivity
    fin_cases i <;> simp [grid,enlarge] <;> field_simp

  obtain ⟨q,R,hq,hR⟩ := common_grid (insert 0 V)
  obtain ⟨K,hK⟩ := exists_nat_gt ((80 * (q : ℚ)^4 + 10) / ε)
  let L := max K (max R 16)
  have hk : K ≤ L := le_max_left _ _
  have hr : R ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hl : 16 ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  have hl' : 0 < L := by omega
  have hn : L ≤ q * L := Nat.le_mul_of_pos_left L hq
  refine ⟨q * L, hl.trans hn, tile q L, window q L, hR L hr, ?_,
    tile_nonempty hq L, tile_cover q L, ?_⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    refine mem_image.mpr ⟨enlarge L x, ?_, enlarged_grid hl' q x⟩
    have mul_bound (a : ℤ) (ha : 0 ≤ a ∧ a ≤ (L : ℤ)) :
        0 ≤ (L : ℤ) * a ∧ (L : ℤ) * a ≤ (( (q*L)^2 : ℕ) : ℤ) := by
      refine ⟨mul_nonneg (by positivity) ha.1, ?_⟩
      apply le_trans (mul_le_mul_of_nonneg_left ha.2 (by positivity : 0 ≤ (L : ℤ)))
      simpa only [sq] using (show (L : ℤ)^2 ≤ (((q * L)^2 : ℕ) : ℤ) by
        exact_mod_cast Nat.pow_le_pow_left hn 2)
    simp only [octant,spanInt_eq,mem_product,mem_Icc] at hx
    simp only [mem_product,mem_Icc,enlarge]
    exact ⟨mul_bound _ hx.1,mul_bound _ hx.2.1,mul_bound _ hx.2.2⟩
  · have hh : (0 : ℚ) < L := by exact_mod_cast hl'
    have hL : (80 * (q : ℚ)^4 + 10) / ε ≤ (L : ℚ) :=
      hK.le.trans (by exact_mod_cast hk)
    have h₁ : 10 / ((q*L : ℕ) : ℚ) ≤ 10 / (L : ℚ) :=
      div_le_div_of_nonneg_left (by norm_num) hh (by exact_mod_cast hn)
    have h₂ : 80 * (q : ℚ)^4 / ((L : ℚ)+1) ≤ 80 * (q : ℚ)^4 / (L : ℚ) :=
      div_le_div_of_nonneg_left (by positivity) hh (by linarith)
    refine (add_le_add h₁ ((excess_rate hq L).trans h₂)).trans ?_
    rw [add_comm, ← add_div, div_le_iff₀ hh, mul_comm ε]
    exact (div_le_iff₀ hε).mp hL

/- Take the optimum scale for the witness spacing and realize the
alternating panel by the two-cycle on the first two registries. -/
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem main : H1 → H2 → H3 → OMA.R_lennard_jones_space_ground_state_hcp_R4_H2_R1.H1 := by
  intro h₁ h₂ h₃ V ε hε
  obtain ⟨n,hn,A,D,hd,hu,ha,hw,hl⟩ := rational_box V ε hε
  let I := Icc (0 : ℤ) ((n^2 : ℕ) : ℤ)
  let U := (I ×ˢ I ×ˢ I).image (fun u =>
    ![(u.1 : ℚ)/n, (u.2.1 : ℚ)/n, (u.2.2 : ℚ)/n])
  let s (z : Fin 3 → ℚ) := ∑ i, z i ^ 2
  let F (z : Fin 3 → ℚ) := (s z ^ 3)⁻¹ - (s z ^ 6)⁻¹ / 2
  have hp : 0 < n := by omega
  obtain ⟨i,hi,hb,hm⟩ := h₁ n hn
  let g := 33/50 + (i : ℚ)/(1000*(n : ℚ))
  let S := (Icc (-(n : ℤ)) n) ×ˢ (Icc (-(n : ℤ)) n)
  let L (d k : ℕ) (b : Bool) : ℚ := ∑ u ∈ S,
    let x := (u.1 : ℚ)
    let y := (u.2 : ℚ)
    let r := x^2+x*y+y^2+(if b then x+y+1/3 else 0)+g*(k : ℚ)^2
    (r^d)⁻¹
  let C (d : ℕ) := L d 0 false + 2 * ∑ k ∈ Ico 1 (n+1), L d k (decide (k%2 = 1))
  let a := max (59/50) (min (6/5) (C 3 / C 6))
  let B := a * C 3 - a^2/2 * C 6 + 5/(n : ℚ)
  have hc := extreme_sets h₂ h₃ U B hb hm
  obtain ⟨T,ht⟩ := local_accounts A D F B ha hw (fun Y hY => hc Y (hY.trans hu))
  have hg : 33/50 ≤ g := le_add_of_nonneg_right (by positivity)
  have hg' : g ≤ 67/100 := by
    have hh : (i : ℚ) ≤ 10*n := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
    have h : (i : ℚ)/(1000*(n : ℚ)) ≤ 1/100 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [hh]
    unfold g
    linarith only [h]
  let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let c (j : Fin 2) : Fin 3 := ⟨j.val,Nat.lt_succ_of_lt j.isLt⟩
  have hs : ∀ j, c (σ j) ≠ c j := by unfold c σ; decide
  have halt (j : Fin 2) (k : ℕ) : (c (σ^[k] j) ≠ c j) ↔ k%2 = 1 := by
    induction k using Nat.twoStepInduction with
    | zero => simp
    | one => simpa using hs j
    | more k ih _ =>
      rw [Function.iterate_succ_apply,Function.iterate_succ_apply,
        show σ (σ j) = j from Equiv.swap_apply_self _ _ _,show (k+2)%2 = k%2 by omega]
      exact ih
  refine ⟨D,hd,T,g,a,hg,hg',le_max_left _ _,max_le (by norm_num) (min_le_left _ _),
    n,n,2,hn,by omega,by decide,σ,c,hs,?_⟩
  intro S' L' F' B' P _ hP
  have he (k : ℕ) (b : Bool) : L' k b = a * L 3 k b - a^2/2 * L 6 k b := by
    unfold L' L
    rw [mul_sum,mul_sum,← sum_sub_distrib]
  have hB : B = B' + 5/(n : ℚ) := by
    unfold B B' C
    simp only [halt, sum_const, card_univ, Fintype.card_fin,nsmul_eq_mul,← mul_sum,
      he,sum_sub_distrib]
    push_cast
    ring
  let E := ∑ z ∈ D, max (F z) 0 *
    (1 - ((A.filter (fun t => t+z ∈ A)).card : ℚ) / A.card)
  have hle : 10 / (n : ℚ) + E ≤ ε := hl
  have hb' : B + E ≤ B' + ε := by
    have hdiv : 5/(n : ℚ) ≤ 10/n := div_le_div_of_nonneg_right (by norm_num) (by positivity)
    linarith only [hB,hle,hdiv]
  exact (ht P hP).trans (add_le_add hb' le_rfl)


end OMA.R_lennard_jones_space_ground_state_hcp_R4_H2_R1_H1_R1
