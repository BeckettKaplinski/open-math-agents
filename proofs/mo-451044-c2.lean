import OMAStatements.S_mo_451044_c2

open Set Filter OMA.S_mo_451044_c2
open scoped NNReal SetRel Uniformity

namespace GaugeConstruction

-- The dyadic construction follows Mathlib.Topology.Metrizable.Uniformity
-- (Yury Kudryashov), localized to one prescribed entourage.
private theorem gauge {X : Type} [UniformSpace X] (V : SetRel X X) (hV : V ∈ 𝓤 X) :
    ∃ d : X → X → ℝ, (∀ x, d x x = 0) ∧ (∀ x y, 0 ≤ d x y) ∧
      (∀ x y, d x y = d y x) ∧ (∀ x y z, d x z ≤ d x y + d y z) ∧
      (∀ x y, d x y ≤ 1) ∧ (∀ ε : ℝ, 0 < ε → {p : X × X | d p.1 p.2 < ε} ∈ 𝓤 X) ∧
      (∀ x y, d x y < 1 / 2 → (x,y) ∈ V) := by
  classical
  let E := {s : SetRel X X // s ∈ 𝓤 X}
  have aux (s : E) : ∃ t : E, t.val.IsSymm ∧ t.val ○ t.val ○ t.val ⊆ s.val := by
    obtain ⟨t, ht, hs, hc⟩ := comp_comp_symm_mem_uniformity_sets s.property
    exact ⟨⟨t, ht⟩, hs, hc⟩
  choose step hs hc using aux
  let W : ℕ → E := Nat.rec (motive := fun _ => E) ⟨V,hV⟩ (fun _ s => step s)
  let U (n : ℕ) := (step (W n)).val
  have hu (n : ℕ) : U n ∈ 𝓤 X := (step (W n)).property
  have sym (n : ℕ) : (U n).IsSymm := hs (W n)
  have sub (n : ℕ) : U n ⊆ (W n).val := by
    intro p hp
    exact hc (W n) ⟨p.1, ⟨p.1, refl_mem_uniformity (hu n), refl_mem_uniformity (hu n)⟩, hp⟩
  have anti : Antitone U := antitone_nat_of_succ_le fun n => sub (n+1)
  have comp (n : ℕ) : U (n+1) ○ U (n+1) ○ U (n+1) ⊆ U n := hc (W (n+1))
  let d : X → X → ℝ≥0 := fun x y => if h : ∃ n, (x, y) ∉ U n then (1 / 2) ^ Nat.find h else 0
  have self (x) : d x x = 0 := dif_neg fun ⟨n,hn⟩ => hn (refl_mem_uniformity (hu n))
  have comm x y : d x y = d y x := by simp only [d, (U _).comm]
  have hr : (1 / 2 : ℝ≥0) ∈ Ioo (0 : ℝ≥0) 1 := ⟨half_pos one_pos, NNReal.half_lt_self one_ne_zero⟩
  let I := PseudoMetricSpace.ofPreNNDist d self comm
  have upper : ∀ x y, dist x y ≤ d x y := PseudoMetricSpace.dist_ofPreNNDist_le _ _ _
  have level : ∀ {x y : X} {n : ℕ}, (1 / 2) ^ n ≤ d x y ↔ (x, y) ∉ U n := by
    intro x y n
    dsimp only [d]
    split_ifs with h
    · rw [(pow_right_strictAnti₀ hr.1 hr.2).le_iff_ge, Nat.find_le_iff]
      exact ⟨fun ⟨m, hmn, hm⟩ hn => hm (anti hmn hn), fun h => ⟨n, le_rfl, h⟩⟩
    · push Not at h
      simp only [h, not_true, (pow_pos hr.1 _).not_ge]
  have lower : ∀ x y, ↑(d x y) ≤ 2 * dist x y := by
    refine PseudoMetricSpace.le_two_mul_dist_ofPreNNDist _ _ _ fun a b c e => ?_
    by_cases H : ∃ n, (a, e) ∉ U n
    · refine (dif_pos H).trans_le ?_
      rw [← div_le_iff₀' zero_lt_two, ← mul_one_div (_ ^ _), ← pow_succ]
      simp only [le_max_iff, level, ← not_and_or]
      rintro ⟨hab, hbc, hce⟩
      exact Nat.find_spec H (comp (Nat.find H) ⟨c, ⟨b, hab, hbc⟩, hce⟩)
    · exact (dif_neg H).trans_le zero_le
  refine ⟨dist, dist_self, fun _ _ => dist_nonneg, dist_comm, dist_triangle, ?_, ?_, ?_⟩
  · intro x y
    apply (upper x y).trans
    rw [← NNReal.coe_one, NNReal.coe_le_coe]
    dsimp only [d]
    split
    · exact pow_le_one₀ (by positivity) hr.2.le
    · exact zero_le_one
  · intro ε hε
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (show ((1/2 : ℝ≥0) : ℝ) < 1 by norm_num)
    refine mem_of_superset (hu n) fun p hp => (upper _ _).trans_lt (lt_trans ?_ hn)
    rwa [← NNReal.coe_pow, NNReal.coe_lt_coe, ← not_le, level, Classical.not_not]
  · intro x y h
    apply sub 0
    by_contra hxy
    have h1 : (1 : ℝ) ≤ d x y := by simpa using NNReal.coe_le_coe.mpr ((@level x y 0).mpr hxy)
    linarith [lower x y]

end GaugeConstruction

open GaugeConstruction

theorem OMA.solution : type_of% @OMA.S_mo_451044_c2.main := by
  intro A U B inst u b
  constructor
  · rintro ⟨T, hid, hcomp, hu, hl, hr, he⟩
    let D := {d : A → A → ℝ | Compatible u b d ∧
      ∀ ε : ℝ, 0 < ε → {p : A × A | d p.1 p.2 < ε} ∈ 𝓤 A}
    refine ⟨D, fun _ hd => hd.1, ⟨?_⟩⟩
    intro V
    constructor
    · intro hV
      obtain ⟨d, h0, hn, hs, ht, h1, hb, hv⟩ := gauge V hV
      -- Take the supremum over the entire translation monoid.
      let : Nonempty T := ⟨⟨id, hid⟩⟩
      let ρ (x y : A) := ⨆ f : T, d (f.val x) (f.val y)
      have le (x y : A) (f : A → A) (hf : f ∈ T) : d (f x) (f y) ≤ ρ x y :=
        le_ciSup (f := fun g : T => d (g.val x) (g.val y))
          ⟨1, by rintro _ ⟨g, rfl⟩; exact h1 _ _⟩ (⟨f,hf⟩ : T)
      have base (x y : A) : d x y ≤ ρ x y := le x y id hid
      have tri (x y z : A) : ρ x z ≤ ρ x y + ρ y z :=
        ciSup_le fun f => (ht _ (f.val y) _).trans
          (add_le_add (le x y f.val f.property) (le y z f.val f.property))
      have act (g) (hg : g ∈ T) (x y : A) : ρ (g x) (g y) ≤ ρ x y :=
        ciSup_le fun f => le x y (f.val ∘ g) (hcomp _ f.property _ hg)
      have rev (x y : A) : ρ x y ≤ ρ y x :=
        ciSup_le fun f => (hs _ _).trans_le (le y x f.val f.property)
      refine ⟨(ρ, 1/2), ⟨⟨?_, ?_⟩, by norm_num⟩, fun p hp =>
        hv _ _ ((base p.1 p.2).trans_lt hp)⟩
      · refine ⟨fun x => le_antisymm (ciSup_le fun f => (h0 _).le)
            ((hn x x).trans (base x x)), fun x y => (hn x y).trans (base x y),
            fun x y => le_antisymm (rev x y) (rev y x), tri, fun i => act _ (hu i), ?_⟩
        intro i x y z w
        exact (tri _ (b i y z) _).trans (add_le_add (act _ (hr i z) x y) (act _ (hl i y) z w))
      · intro ε hε
        refine mem_of_superset (he _ (hb _ (half_pos hε))) fun p hp => ?_
        show ρ p.1 p.2 < ε
        exact lt_of_le_of_lt (ciSup_le fun f => le_of_lt (hp f.val f.property)) (half_lt_self hε)
    · rintro ⟨⟨d, ε⟩, ⟨hd, hε⟩, hsub⟩
      exact mem_of_superset (hd.2 ε hε) hsub
  · rintro ⟨D, hd, hb⟩
    -- All simultaneous contractions form an equicontinuous monoid.
    let T := {f : A → A | ∀ d ∈ D, ∀ x y, d (f x) (f y) ≤ d x y}
    refine ⟨T, fun _ _ _ _ => le_rfl, ?_, ?_, ?_, ?_, ?_⟩
    · intro f hf g hg d h x y
      exact (hf d h (g x) (g y)).trans (hg d h x y)
    · intro i d h x y
      exact (hd d h).2.2.2.2.1 i x y
    · intro i a d h x y
      simpa only [(hd d h).1, zero_add] using (hd d h).2.2.2.2.2 i a a x y
    · intro i a d h x y
      simpa only [(hd d h).1, add_zero] using (hd d h).2.2.2.2.2 i x y a a
    · intro V hV
      obtain ⟨⟨d, ε⟩, ⟨h, hε⟩, hsub⟩ := hb.mem_iff.mp hV
      refine mem_of_superset (hb.mem_of_mem (i := (d,ε)) ⟨h,hε⟩) ?_
      intro p hp f hf
      exact hsub (show d (f p.1) (f p.2) < ε from (hf d h _ _).trans_lt hp)
