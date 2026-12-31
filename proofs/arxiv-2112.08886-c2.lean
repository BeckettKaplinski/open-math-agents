import OMAStatements.S_arxiv_2112_08886_c2

/-! # Proof of `arxiv-2112.08886-c2`

Self-contained proof of:
1. Parent Lemma 2.5 (`thm:Phicvx`): abstract `Φ`-convexity / biconjugation `iff`.
2. Hiriart-Urruty style identity (`thm:hiriart_urruty`): from Fenchel-Moreau and `iSup_comm`.
3. Main duality (`thm:anisotropic_smoothness`): `(a) ↔ (b) ↔ (c) ↔ (d)` for any `C¹`
   super-coercive Legendre reference function `φ` on `ℝⁿ` with full-domain `C¹` conjugate `φ*`
   and any `f ∈ Γ₀(ℝⁿ)`. Fenchel-Moreau is proved directly via `geometric_hahn_banach_point_closed`;
   infimal-convolution duality `(h + φ*)* = h* □ φ` is proved directly via
   `geometric_hahn_banach_open` and super-coercivity of `φ*`; `C¹` smoothness of `g □ φ` is proved
   directly from existence/uniqueness/continuity of the minimizer, the mean value theorem, and
   continuity of `∇φ`.
4. Counterexample (`ex:counter_duality_bregman`): `φ(x) = |x₀|³/3` on `ℝ¹`, `f(x) = φ(x) + x₀`,
   with explicit midpoint violations of convexity for `f* - φ*` at `±1/4` and for `φ* - f*` at
   `3/4, 5/4` using `√3 < 7/4` and `√5 < 9/4` (`3(7/4) + 5(9/4) - 2 = 29/2 < 16`).
-/

open OMA.S_arxiv_2112_08886_c2 Filter Topology

namespace Arxiv2112Proof

/-! ## Part 1: Parent Lemma 2.5 (`thm:Phicvx`) -/

private theorem lemma_2_5 {X Y : Type} [Nonempty X] [Nonempty Y]
    (Φ : X → Y → ℝ) (f : X → EReal) :
    (leftConvex Φ f ↔ rightConj Φ (leftConj Φ f) = f) ∧
    (rightConj Φ (leftConj Φ f) = f ↔ ∃ g : Y → EReal, f = rightConj Φ g) := by
  have hle_biconj : ∀ (h : X → EReal), ∀ x, rightConj Φ (leftConj Φ h) x ≤ h x := by
    intro h x
    refine iSup_le fun y => ?_
    have hy : (Φ x y : EReal) - h x ≤ leftConj Φ h y := le_iSup (fun x' => (Φ x' y : EReal) - h x') x
    cases hh : h x with
    | bot =>
      have htop : leftConj Φ h y = ⊤ :=
        top_unique (by rw [hh] at hy; simpa using hy)
      rw [htop]; simp
    | top => exact le_top
    | coe a =>
      cases hl : leftConj Φ h y with
      | bot =>
        rw [hh, hl] at hy
        exact absurd hy (not_le_of_gt (EReal.bot_lt_coe _))
      | top => simp
      | coe b =>
        rw [hh, hl] at hy
        have h' : Φ x y - a ≤ b := by exact_mod_cast hy
        change ((Φ x y - b : ℝ) : EReal) ≤ (a : EReal)
        exact_mod_cast (show Φ x y - b ≤ a by linarith)
  have hbiconj_mono : ∀ {h1 h2 : X → EReal}, (∀ x, h1 x ≤ h2 x) →
      ∀ y, leftConj Φ h2 y ≤ leftConj Φ h1 y := fun h y =>
    iSup_mono fun x => EReal.sub_le_sub le_rfl (h x)
  have hright_biconj : ∀ (g : Y → EReal), rightConj Φ (leftConj Φ (rightConj Φ g)) = rightConj Φ g := by
    intro g; funext x
    refine le_antisymm (hle_biconj (rightConj Φ g) x) ?_
    refine iSup_le fun y => ?_
    have hxy : leftConj Φ (rightConj Φ g) y ≤ g y := by
      refine iSup_le fun x' => ?_
      have hx' : (Φ x' y : EReal) - g y ≤ rightConj Φ g x' :=
        le_iSup (fun y' => (Φ x' y' : EReal) - g y') y
      cases hg : g y with
      | bot =>
        have htop : rightConj Φ g x' = ⊤ :=
          top_unique (by rw [hg] at hx'; simpa using hx')
        rw [htop]; simp
      | top => exact le_top
      | coe a =>
        cases hr : rightConj Φ g x' with
        | bot =>
          rw [hg, hr] at hx'
          exact absurd hx' (not_le_of_gt (EReal.bot_lt_coe _))
        | top => simp
        | coe b =>
          rw [hg, hr] at hx'
          have h' : Φ x' y - a ≤ b := by exact_mod_cast hx'
          change ((Φ x' y - b : ℝ) : EReal) ≤ (a : EReal)
          exact_mod_cast (show Φ x' y - b ≤ a by linarith)
    exact le_trans (EReal.sub_le_sub le_rfl hxy)
      (le_iSup (fun y' => (Φ x y' : EReal) - leftConj Φ (rightConj Φ g) y') y)
  have h_env_eq : ∀ S : Set (Y × ℝ), ∃ g : Y → EReal, envelope Φ S = rightConj Φ g := by
    intro S
    refine ⟨fun y => ⨅ (p : S) (_ : p.val.1 = y), (p.val.2 : EReal), ?_⟩
    funext x
    refine le_antisymm ?_ ?_
    · refine iSup_le fun p => ?_
      have hgle : (⨅ (q : S) (_ : q.val.1 = p.val.1), (q.val.2 : EReal)) ≤ (p.val.2 : EReal) :=
        iInf_le_of_le p (iInf_le_of_le rfl le_rfl)
      rw [EReal.coe_sub]
      exact le_trans (EReal.sub_le_sub le_rfl hgle)
        (le_iSup (fun y => (Φ x y : EReal) - ⨅ (q : S) (_ : q.val.1 = y), (q.val.2 : EReal)) p.val.1)
    · refine iSup_le fun y => ?_
      set gy : EReal := ⨅ (p : S) (_ : p.val.1 = y), (p.val.2 : EReal)
      cases hgy : gy with
      | top =>
        change (Φ x y : EReal) - gy ≤ envelope Φ S x
        rw [hgy]; simp
      | bot =>
        refine le_of_forall_lt fun r hr => ?_
        have hlt : gy < ((Φ x y - (r.toReal + 1) : ℝ) : EReal) := by
          rw [hgy]; exact EReal.bot_lt_coe _
        obtain ⟨p, hp'⟩ := iInf_lt_iff.mp hlt
        obtain ⟨hp, hplt⟩ := iInf_lt_iff.mp hp'
        have hp_r : p.val.2 < Φ x y - (r.toReal + 1) := by exact_mod_cast hplt
        have hle_env : ((Φ x p.val.1 - p.val.2 : ℝ) : EReal) ≤ envelope Φ S x :=
          le_iSup (fun q : S => ((Φ x q.val.1 - q.val.2 : ℝ) : EReal)) p
        rw [hp] at hle_env
        cases hr_c : r with
        | bot => exact lt_of_lt_of_le (EReal.bot_lt_coe _) hle_env
        | top => rw [hr_c] at hr; exact absurd hr (not_lt_of_ge le_top)
        | coe a =>
          rw [hr_c] at hr
          have : (a : EReal) < ((Φ x y - p.val.2 : ℝ) : EReal) := by
            rw [hr_c, EReal.toReal_coe] at hp_r
            exact_mod_cast (show a < Φ x y - p.val.2 by linarith)
          exact lt_of_lt_of_le this hle_env
      | coe b =>
        refine le_of_forall_lt fun r hr => ?_
        cases hr_c : r with
        | bot =>
          have : ∃ p : S, p.val.1 = y := by
            by_contra hne; push Not at hne
            have htop : gy = ⊤ := by simp [gy, hne]
            rw [hgy] at htop; exact EReal.coe_ne_top b htop
          obtain ⟨p, _⟩ := this
          exact lt_of_lt_of_le (EReal.bot_lt_coe _)
            (le_iSup (fun q : S => ((Φ x q.val.1 - q.val.2 : ℝ) : EReal)) p)
        | top => rw [hr_c] at hr; exact absurd hr (not_lt_of_ge le_top)
        | coe a =>
          rw [hr_c] at hr
          have ha : a < Φ x y - b := by
            change (a : EReal) < (Φ x y : EReal) - gy at hr
            rw [hgy, ← EReal.coe_sub] at hr
            exact_mod_cast hr
          have hlt : gy < ((Φ x y - a : ℝ) : EReal) := by
            rw [hgy]; exact_mod_cast (show b < Φ x y - a by linarith)
          obtain ⟨p, hp'⟩ := iInf_lt_iff.mp hlt
          obtain ⟨hp, hplt⟩ := iInf_lt_iff.mp hp'
          have hp_r : p.val.2 < Φ x y - a := by exact_mod_cast hplt
          have hle_env : ((Φ x p.val.1 - p.val.2 : ℝ) : EReal) ≤ envelope Φ S x :=
            le_iSup (fun q : S => ((Φ x q.val.1 - q.val.2 : ℝ) : EReal)) p
          rw [hp] at hle_env
          exact lt_of_lt_of_le (by exact_mod_cast (show a < Φ x y - p.val.2 by linarith)) hle_env
  have h_right_env : ∀ g : Y → EReal, ∃ S : Set (Y × ℝ), rightConj Φ g = envelope Φ S := by
    intro g
    refine ⟨{p : Y × ℝ | g p.1 ≤ (p.2 : EReal)}, ?_⟩
    funext x
    refine le_antisymm ?_ ?_
    · refine iSup_le fun y => ?_
      cases hgy : g y with
      | top => simp
      | coe b =>
        have hmem : (y, b) ∈ {p : Y × ℝ | g p.1 ≤ (p.2 : EReal)} := by simp [hgy]
        exact le_iSup (fun q : {p : Y × ℝ | g p.1 ≤ (p.2 : EReal)} =>
          ((Φ x q.val.1 - q.val.2 : ℝ) : EReal)) ⟨(y, b), hmem⟩
      | bot =>
        refine le_of_forall_lt fun r hr => ?_
        cases hr_c : r with
        | bot =>
          have hmem : (y, (0 : ℝ)) ∈ {p : Y × ℝ | g p.1 ≤ (p.2 : EReal)} := by simp [hgy]
          exact lt_of_lt_of_le (EReal.bot_lt_coe _)
            (le_iSup (fun q : {p : Y × ℝ | g p.1 ≤ (p.2 : EReal)} =>
              ((Φ x q.val.1 - q.val.2 : ℝ) : EReal)) ⟨(y, 0), hmem⟩)
        | top => rw [hr_c] at hr; exact absurd hr (not_lt_of_ge le_top)
        | coe a =>
          let b : ℝ := Φ x y - (a + 1)
          have hmem : (y, b) ∈ {p : Y × ℝ | g p.1 ≤ (p.2 : EReal)} := by simp [hgy]
          have hle_env : ((Φ x y - b : ℝ) : EReal) ≤
              envelope Φ {p : Y × ℝ | g p.1 ≤ (p.2 : EReal)} x :=
            le_iSup (fun q : {p : Y × ℝ | g p.1 ≤ (p.2 : EReal)} =>
              ((Φ x q.val.1 - q.val.2 : ℝ) : EReal)) ⟨(y, b), hmem⟩
          exact lt_of_lt_of_le (by exact_mod_cast (show a < Φ x y - b by dsimp [b]; linarith)) hle_env
    · refine iSup_le fun p => ?_
      rw [EReal.coe_sub]
      exact le_trans (EReal.sub_le_sub le_rfl p.prop)
        (le_iSup (fun y => (Φ x y : EReal) - g y) p.val.1)
  have h12 : leftConvex Φ f → rightConj Φ (leftConj Φ f) = f := by
    rintro ⟨S, rfl⟩
    obtain ⟨g, hg⟩ := h_env_eq S
    rw [hg, hright_biconj]
  have h23 : rightConj Φ (leftConj Φ f) = f → ∃ g : Y → EReal, f = rightConj Φ g :=
    fun h => ⟨leftConj Φ f, h.symm⟩
  have h31 : (∃ g : Y → EReal, f = rightConj Φ g) → leftConvex Φ f := by
    rintro ⟨g, rfl⟩; exact h_right_env g
  exact ⟨⟨h12, fun h => h31 (h23 h)⟩, ⟨h23, fun h => h12 (h31 h)⟩⟩

/-! ## Part 2: EReal & Convex Analysis Helpers -/

private theorem ereal_eq_of_forall_coe_le {a b : EReal}
    (h : ∀ r : ℝ, (r : EReal) ≤ a ↔ (r : EReal) ≤ b) : a = b := by
  refine le_antisymm ?_ ?_
  · refine le_of_forall_lt fun r hr => ?_
    obtain ⟨s, hrs, hsr⟩ := EReal.lt_iff_exists_real_btwn.mp hr
    exact lt_of_lt_of_le hrs ((h s).mp hsr.le)
  · refine le_of_forall_lt fun r hr => ?_
    obtain ⟨s, hrs, hsr⟩ := EReal.lt_iff_exists_real_btwn.mp hr
    exact lt_of_lt_of_le hrs ((h s).mpr hsr.le)

private theorem ereal_eq_of_forall_le_coe {a b : EReal}
    (h : ∀ r : ℝ, a ≤ (r : EReal) ↔ b ≤ (r : EReal)) : a = b := by
  refine le_antisymm ?_ ?_
  · by_contra hlt; push Not at hlt
    obtain ⟨s, hbs, hsa⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
    exact not_le_of_gt hsa ((h s).mpr hbs.le)
  · by_contra hlt; push Not at hlt
    obtain ⟨s, has, hsb⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
    exact not_le_of_gt hsb ((h s).mp has.le)

private theorem ereal_add_coe_sub_coe (a : EReal) (c : ℝ) :
    (a + (c : EReal)) - (c : EReal) = a := by
  cases a <;> simp [← EReal.coe_add, ← EReal.coe_sub]

private theorem ereal_sub_coe_add_coe (a : EReal) (c : ℝ) :
    (a - (c : EReal)) + (c : EReal) = a := by
  cases a <;> simp [← EReal.coe_add, ← EReal.coe_sub]

private theorem ereal_add_le_right {a b c : EReal} (h : a ≤ b) : a + c ≤ b + c :=
  add_le_add h le_rfl

private theorem le_fenchelConj {n : ℕ} (f : Space n → EReal) (x v : Space n) :
    ((inner ℝ x v : ℝ) : EReal) - f x ≤ fenchelConj f v := by
  unfold fenchelConj; exact le_iSup_of_le x le_rfl

private theorem ereal_iSup_add_coe {ι : Type*} (f : ι → EReal) (c : ℝ) :
    (⨆ i, f i) + (c : EReal) = ⨆ i, (f i + (c : EReal)) := by
  refine le_antisymm ?_ (iSup_le fun i => ereal_add_le_right (le_iSup f i))
  have h : ⨆ i, f i ≤ (⨆ i, (f i + (c : EReal))) - (c : EReal) := by
    refine iSup_le fun i => ?_
    have hi : f i + (c : EReal) ≤ ⨆ j, (f j + (c : EReal)) := le_iSup (fun j => f j + (c : EReal)) i
    calc f i = (f i + (c : EReal)) - (c : EReal) := (ereal_add_coe_sub_coe _ _).symm
      _ ≤ (⨆ j, (f j + (c : EReal))) - (c : EReal) := EReal.sub_le_sub hi le_rfl
  calc (⨆ i, f i) + (c : EReal)
      ≤ ((⨆ j, (f j + (c : EReal))) - (c : EReal)) + (c : EReal) := ereal_add_le_right h
    _ = ⨆ j, (f j + (c : EReal)) := ereal_sub_coe_add_coe _ _

private theorem ereal_iSup_sub_coe {ι : Type*} (f : ι → EReal) (c : ℝ) :
    (⨆ i, f i) - (c : EReal) = ⨆ i, (f i - (c : EReal)) := by
  have := ereal_iSup_add_coe f (-c)
  simpa [sub_eq_add_neg, EReal.coe_neg] using this

private theorem ereal_coe_add_iSup {ι : Type*} (c : ℝ) (f : ι → EReal) :
    (c : EReal) + ⨆ i, f i = ⨆ i, ((c : EReal) + f i) := by
  simpa [add_comm] using ereal_iSup_add_coe f c

private theorem ereal_coe_sub_iInf {ι : Type*} (c : ℝ) (f : ι → EReal) :
    (c : EReal) - ⨅ i, f i = ⨆ i, ((c : EReal) - f i) := by
  refine ereal_eq_of_forall_coe_le fun r => ?_
  constructor
  · intro hr
    by_cases hinf : ⨅ i, f i = ⊥
    · have h : ∀ M : ℝ, ∃ i, f i < (M : EReal) := fun M => by
        have : ⨅ i, f i < (M : EReal) := by rw [hinf]; exact EReal.bot_lt_coe M
        exact iInf_lt_iff.mp this
      obtain ⟨i, hi⟩ := h (c - r)
      refine le_trans ?_ (le_iSup (fun j => (c : EReal) - f j) i)
      cases hf : f i with
      | bot => simp
      | top => rw [hf] at hi; exact absurd hi (not_lt_of_ge le_top)
      | coe a =>
        rw [hf] at hi
        have : a < c - r := by exact_mod_cast hi
        change (r : EReal) ≤ ((c - a : ℝ) : EReal)
        exact_mod_cast (by linarith : r ≤ c - a)
    · cases hI : ⨅ i, f i with
      | bot => exact absurd hI hinf
      | top =>
        rw [hI] at hr; simp at hr
      | coe b =>
        rw [hI] at hr
        have hrb : r ≤ c - b := by exact_mod_cast hr
        refine le_of_forall_lt fun s hs => ?_
        cases hs_c : s with
        | bot =>
          have hne_top : ∃ i : ι, f i ≠ ⊤ := by
            by_contra he; push Not at he
            have htop : ⨅ i, f i = ⊤ := iInf_eq_top.mpr he
            rw [hI] at htop; exact EReal.coe_ne_top b htop
          obtain ⟨i, hi⟩ := hne_top
          refine lt_of_lt_of_le ?_ (le_iSup (fun j => (c : EReal) - f j) i)
          cases hf : f i with
          | top => exact absurd hf hi
          | bot => simp
          | coe d => rw [← EReal.coe_sub]; exact EReal.bot_lt_coe _
        | top => rw [hs_c] at hs; exact absurd hs (not_lt_of_ge le_top)
        | coe a =>
          rw [hs_c] at hs
          have ha : a < r := by exact_mod_cast hs
          have hlt : ⨅ i, f i < ((c - a : ℝ) : EReal) := by
            rw [hI]; exact_mod_cast (show b < c - a by linarith)
          obtain ⟨i, hi⟩ := iInf_lt_iff.mp hlt
          refine lt_of_lt_of_le ?_ (le_iSup (fun j => (c : EReal) - f j) i)
          cases hf : f i with
          | bot => simp
          | top => rw [hf] at hi; exact absurd hi (not_lt_of_ge le_top)
          | coe d =>
            rw [hf] at hi
            have hd : d < c - a := by exact_mod_cast hi
            change (a : EReal) < ((c - d : ℝ) : EReal)
            exact_mod_cast (show a < c - d by linarith)
  · intro hr
    refine le_of_forall_lt fun s hs => ?_
    cases hs_c : s with
    | bot =>
      cases hI : ⨅ j, f j with
      | top =>
        have hall : ∀ j, f j = ⊤ := iInf_eq_top.mp hI
        simp [hall] at hr
      | bot => simp
      | coe b => rw [← EReal.coe_sub]; exact EReal.bot_lt_coe _
    | top => rw [hs_c] at hs; exact absurd hs (not_lt_of_ge le_top)
    | coe a =>
      rw [hs_c] at hs
      have hlt : (a : EReal) < ⨆ i, ((c : EReal) - f i) := lt_of_lt_of_le hs hr
      obtain ⟨i, hi⟩ := lt_iSup_iff.mp hlt
      have hle : (c : EReal) - f i ≤ (c : EReal) - ⨅ j, f j :=
        EReal.sub_le_sub le_rfl (iInf_le f i)
      exact lt_of_lt_of_le hi hle

private theorem fenchelConj_convex_lsc {n : ℕ} (f : Space n → EReal) :
    ConvexEReal (fenchelConj f) ∧ LowerSemicontinuous (fenchelConj f) := by
  constructor
  · intro v1 v2 a b t ht0 ht1 h1 h2
    refine iSup_le fun x => ?_
    have h1x : ((inner ℝ x v1 : ℝ) : EReal) - f x ≤ (a : EReal) :=
      le_trans (le_iSup (fun z => ((inner ℝ z v1 : ℝ) : EReal) - f z) x) h1
    have h2x : ((inner ℝ x v2 : ℝ) : EReal) - f x ≤ (b : EReal) :=
      le_trans (le_iSup (fun z => ((inner ℝ z v2 : ℝ) : EReal) - f z) x) h2
    cases hfx : f x with
    | bot =>
      rw [hfx] at h1x; simp at h1x
    | top => simp
    | coe c =>
      rw [hfx] at h1x h2x
      have h1r : inner ℝ x v1 - c ≤ a := by exact_mod_cast h1x
      have h2r : inner ℝ x v2 - c ≤ b := by exact_mod_cast h2x
      have hlin : inner ℝ x ((1 - t) • v1 + t • v2) =
          (1 - t) * inner ℝ x v1 + t * inner ℝ x v2 := by
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      change ((inner ℝ x ((1 - t) • v1 + t • v2) - c : ℝ) : EReal) ≤
        (((1 - t) * a + t * b : ℝ) : EReal)
      exact_mod_cast (by rw [hlin]; nlinarith : inner ℝ x ((1 - t) • v1 + t • v2) - c ≤ (1 - t) * a + t * b)
  · refine lowerSemicontinuous_iSup fun x => ?_
    cases hfx : f x with
    | bot =>
      have : (fun v : Space n => ((inner ℝ x v : ℝ) : EReal) - ⊥) = fun _ => ⊤ :=
        funext fun _ => by simp
      rw [this]; exact lowerSemicontinuous_const
    | top =>
      have : (fun v : Space n => ((inner ℝ x v : ℝ) : EReal) - ⊤) = fun _ => ⊥ :=
        funext fun _ => by simp
      rw [this]; exact lowerSemicontinuous_const
    | coe c =>
      have hcont : Continuous (fun v : Space n => ((inner ℝ x v - c : ℝ) : EReal)) :=
        EReal.continuous_coe_iff.mpr ((continuous_const.inner continuous_id).sub continuous_const)
      have heq_f : (fun v : Space n => ((inner ℝ x v : ℝ) : EReal) - (c : EReal)) =
          fun v => ((inner ℝ x v - c : ℝ) : EReal) := funext fun v => (EReal.coe_sub _ _).symm
      rw [heq_f]; exact hcont.lowerSemicontinuous

private theorem fenchelConj_ne_bot {n : ℕ} {f : Space n → EReal} (hf : ProperEReal f) (v : Space n) :
    fenchelConj f v ≠ ⊥ := by
  obtain ⟨x0, hx0⟩ := hf.2
  cases h : f x0 with
  | bot => exact absurd h (hf.1 x0)
  | top => exact absurd h hx0
  | coe a =>
    intro hbot
    have hle : ((inner ℝ x0 v - a : ℝ) : EReal) ≤ fenchelConj f v := by
      have := le_fenchelConj f x0 v
      simpa [h, ← EReal.coe_sub] using this
    rw [hbot] at hle
    exact not_le_of_gt (EReal.bot_lt_coe _) hle

private theorem fenchel_le_of_subgrad {n : ℕ} {f : Space n → EReal} {v : Space n} {c : ℝ}
    (h : ∀ x : Space n, ((inner ℝ x v - c : ℝ) : EReal) ≤ f x) :
    fenchelConj f v ≤ (c : EReal) := by
  refine iSup_le fun x => ?_
  have hx := h x
  cases hfx : f x with
  | bot => rw [hfx] at hx; exact absurd hx (not_le_of_gt (EReal.bot_lt_coe _))
  | top => simp
  | coe a =>
    rw [hfx] at hx
    have hxr : inner ℝ x v - c ≤ a := by exact_mod_cast hx
    change ((inner ℝ x v - a : ℝ) : EReal) ≤ (c : EReal)
    exact_mod_cast (show inner ℝ x v - a ≤ c by linarith)

private theorem split_dual {n : ℕ} (L : StrongDual ℝ (Space n × ℝ)) :
    ∃ (w : Space n) (α : ℝ), ∀ x t, L (x, t) = inner ℝ w x + α * t := by
  let L1 : StrongDual ℝ (Space n) := L.comp (ContinuousLinearMap.inl ℝ (Space n) ℝ)
  refine ⟨(InnerProductSpace.toDual ℝ (Space n)).symm L1, L (0, 1), fun x t => ?_⟩
  have hsplit : (x, t) = (x, (0 : ℝ)) + t • ((0 : Space n), (1 : ℝ)) := by
    ext <;> simp
  rw [hsplit, map_add, map_smul, smul_eq_mul, mul_comm]
  have hx : inner ℝ ((InnerProductSpace.toDual ℝ (Space n)).symm L1) x = L (x, 0) := by
    change (InnerProductSpace.toDual ℝ (Space n)) ((InnerProductSpace.toDual ℝ (Space n)).symm L1) x = _
    rw [LinearIsometryEquiv.apply_symm_apply]; rfl
  rw [hx]

private theorem exists_affine_minorant {n : ℕ} {f : Space n → EReal} (hf : Gamma0 f) :
    ∃ (w : Space n) (c : ℝ), fenchelConj f w ≤ (c : EReal) := by
  obtain ⟨hprop, hconv, hlsc⟩ := hf
  obtain ⟨x1, hx1⟩ := hprop.2
  cases hfx1 : f x1 with
  | bot => exact absurd hfx1 (hprop.1 x1)
  | top => exact absurd hfx1 hx1
  | coe t1 =>
    let epi : Set (Space n × ℝ) := {p | f p.1 ≤ (p.2 : EReal)}
    have hepi_conv : Convex ℝ epi := fun p hp q hq a b ha hb hab => by
      have ha' : a = 1 - b := by linarith
      rw [ha']
      have := hconv p.1 q.1 p.2 q.2 b hb (by linarith) hp hq
      simpa [epi] using this
    have hepi_closed : IsClosed epi := by
      have : IsClosed {p : Space n × ℝ | f p.1 ≤ (p.2 : EReal)} := by
        rw [← isOpen_compl_iff]
        rw [isOpen_iff_forall_mem_open]
        intro p hp
        have hlt : (p.2 : EReal) < f p.1 := not_le.mp hp
        obtain ⟨s, hps, hsf⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
        have hps' : p.2 < s := by exact_mod_cast hps
        refine ⟨(f ⁻¹' Set.Ioi (s : EReal)).prod (Set.Iio s), ?_, ?_, ?_⟩
        · rintro ⟨x, t⟩ ⟨hx, ht⟩
          change ¬ (f x ≤ (t : EReal))
          exact not_le_of_gt (lt_trans (EReal.coe_lt_coe_iff.mpr ht) hx)
        · exact (hlsc.isOpen_preimage (s : EReal)).prod isOpen_Iio
        · exact ⟨hsf, hps'⟩
      exact this
    have hnot : (x1, t1 - 1) ∉ epi := by
      change ¬ (f x1 ≤ ((t1 - 1 : ℝ) : EReal))
      rw [hfx1]
      exact not_le_of_gt (by exact_mod_cast (by linarith : t1 - 1 < t1))
    obtain ⟨L, u, hLlt, hLgt⟩ := geometric_hahn_banach_point_closed hepi_conv hepi_closed hnot
    obtain ⟨w, α, hL⟩ := split_dual L
    have hmem1 : (x1, t1) ∈ epi := by simp [epi, hfx1]
    have hlt1 := hLlt; rw [hL] at hlt1
    have hgt1 := hLgt (x1, t1) hmem1; rw [hL] at hgt1
    have hα : 0 < α := by linarith
    refine ⟨-(α⁻¹ • w), -(α⁻¹ * u), fenchel_le_of_subgrad fun x => ?_⟩
    cases hfx : f x with
    | bot => exact absurd hfx (hprop.1 x)
    | top => exact le_top
    | coe t =>
      have ht := hLgt (x, t) (by simp [epi, hfx])
      rw [hL] at ht
      change ((inner ℝ x (-(α⁻¹ • w)) - (-(α⁻¹ * u)) : ℝ) : EReal) ≤ (t : EReal)
      have hlin : inner ℝ x (-(α⁻¹ • w)) = -(α⁻¹ * inner ℝ w x) := by
        rw [inner_neg_right, real_inner_smul_right, real_inner_comm]
      have hαinv : 0 < α⁻¹ := inv_pos.mpr hα
      have hineq : inner ℝ x (-(α⁻¹ • w)) - (-(α⁻¹ * u)) ≤ t := by
        rw [hlin]
        have : α⁻¹ * u < α⁻¹ * (inner ℝ w x + α * t) := mul_lt_mul_of_pos_left ht hαinv
        have : α⁻¹ * (α * t) = t := inv_mul_cancel_left₀ hα.ne' t
        linarith
      exact_mod_cast hineq

private theorem fenchel_biconj_eq {n : ℕ} {f : Space n → EReal} (hf : Gamma0 f) :
    fenchelConj (fenchelConj f) = f := by
  obtain ⟨hprop, hconv, hlsc⟩ := hf
  funext x0
  refine le_antisymm ?_ ?_
  · refine iSup_le fun v => ?_
    have hv : ((inner ℝ x0 v : ℝ) : EReal) - f x0 ≤ fenchelConj f v :=
      le_iSup (fun x => ((inner ℝ x v : ℝ) : EReal) - f x) x0
    cases hfx : f x0 with
    | bot => exact absurd hfx (hprop.1 x0)
    | top => exact le_top
    | coe a =>
      cases hfv : fenchelConj f v with
      | bot => exact absurd hfv (fenchelConj_ne_bot hprop v)
      | top => simp
      | coe b =>
        rw [hfx, hfv] at hv
        have hr : inner ℝ x0 v - a ≤ b := by exact_mod_cast hv
        rw [← EReal.coe_sub, ← real_inner_comm v x0]
        exact_mod_cast (show inner ℝ x0 v - b ≤ a by linarith)
  · refine le_of_forall_lt fun r hr => ?_
    obtain ⟨s, hrs, hsf⟩ := EReal.lt_iff_exists_real_btwn.mp hr
    let epi : Set (Space n × ℝ) := {p | f p.1 ≤ (p.2 : EReal)}
    have hepi_conv : Convex ℝ epi := fun p hp q hq a b ha hb hab => by
      have ha' : a = 1 - b := by linarith
      rw [ha']
      exact hconv p.1 q.1 p.2 q.2 b hb (by linarith) hp hq
    have hepi_closed : IsClosed epi := by
      rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
      intro p hp
      obtain ⟨s', hps', hsf'⟩ := EReal.lt_iff_exists_real_btwn.mp (not_le.mp hp)
      have hps_r : p.2 < s' := by exact_mod_cast hps'
      refine ⟨(f ⁻¹' Set.Ioi (s' : EReal)).prod (Set.Iio s'), ?_,
        (hlsc.isOpen_preimage (s' : EReal)).prod isOpen_Iio,
        ⟨hsf', hps_r⟩⟩
      rintro ⟨x, t⟩ ⟨hx, ht⟩
      exact not_le_of_gt (lt_trans (EReal.coe_lt_coe_iff.mpr ht) hx)
    have hnot : (x0, s) ∉ epi := not_le_of_gt hsf
    obtain ⟨L, u, hLlt, hLgt⟩ := geometric_hahn_banach_point_closed hepi_conv hepi_closed hnot
    obtain ⟨w, α, hL⟩ := split_dual L
    obtain ⟨x1, hx1⟩ := hprop.2
    have hα_nn : 0 ≤ α := by
      cases hfx1 : f x1 with
      | bot => exact absurd hfx1 (hprop.1 x1)
      | top => exact absurd hfx1 hx1
      | coe t1 =>
        by_contra hneg; push Not at hneg
        let t : ℝ := max t1 ((u - inner ℝ w x1) / α + 1)
        have ht : u < inner ℝ w x1 + α * t := by
          have := hLgt (x1, t) (by simp [epi, hfx1]; exact_mod_cast le_max_left _ _)
          rwa [hL] at this
        have htge : (u - inner ℝ w x1) / α + 1 ≤ t := le_max_right _ _
        have : α * t ≤ u - inner ℝ w x1 + α := by
          have := mul_le_mul_of_nonpos_left htge hneg.le
          have hdiv : α * ((u - inner ℝ w x1) / α) = u - inner ℝ w x1 := mul_div_cancel₀ _ hneg.ne
          linarith
        linarith
    rcases eq_or_lt_of_le hα_nn with hα0 | hα_pos
    · -- Vertical separator: push an existing affine minorant along -w
      subst hα0
      obtain ⟨w0, c0, hw0⟩ := exists_affine_minorant ⟨hprop, hconv, hlsc⟩
      have hgap : 0 < u - inner ℝ w x0 := by
        have := hLlt; rw [hL] at this; linarith
      have hM_bound : ∀ (M : ℝ), 0 ≤ M →
          fenchelConj f (w0 - M • w) ≤ ((c0 - M * u : ℝ) : EReal) := fun M hM =>
        fenchel_le_of_subgrad fun x => by
          cases hfx : f x with
          | bot => exact absurd hfx (hprop.1 x)
          | top => exact le_top
          | coe t =>
            have h0 : ((inner ℝ x w0 : ℝ) : EReal) - (t : EReal) ≤ (c0 : EReal) :=
              le_trans (by simpa [hfx] using le_fenchelConj f x w0) hw0
            have h0r : inner ℝ x w0 - t ≤ c0 := by exact_mod_cast h0
            have hsep := hLgt (x, t) (by simp [epi, hfx])
            rw [hL] at hsep
            have hlin : inner ℝ x (w0 - M • w) = inner ℝ x w0 - M * inner ℝ w x := by
              rw [inner_sub_right, real_inner_smul_right, real_inner_comm x w]
            change ((inner ℝ x (w0 - M • w) - (c0 - M * u) : ℝ) : EReal) ≤ (t : EReal)
            exact_mod_cast (by rw [hlin]; nlinarith : inner ℝ x (w0 - M • w) - (c0 - M * u) ≤ t)
      let M : ℝ := max 0 ((s - (inner ℝ x0 w0 - c0)) / (u - inner ℝ w x0) + 1)
      have hM0 : 0 ≤ M := le_max_left _ _
      have hle_b : ((inner ℝ x0 (w0 - M • w) - (c0 - M * u) : ℝ) : EReal) ≤
          fenchelConj (fenchelConj f) x0 := by
        calc ((inner ℝ x0 (w0 - M • w) - (c0 - M * u) : ℝ) : EReal)
            = ((inner ℝ x0 (w0 - M • w) : ℝ) : EReal) - ((c0 - M * u : ℝ) : EReal) := EReal.coe_sub _ _
          _ ≤ ((inner ℝ x0 (w0 - M • w) : ℝ) : EReal) - fenchelConj f (w0 - M • w) :=
              EReal.sub_le_sub le_rfl (hM_bound M hM0)
          _ = ((inner ℝ (w0 - M • w) x0 : ℝ) : EReal) - fenchelConj f (w0 - M • w) := by
              rw [real_inner_comm (w0 - M • w) x0]
          _ ≤ fenchelConj (fenchelConj f) x0 := le_fenchelConj (fenchelConj f) (w0 - M • w) x0
      have hs_lt : s < inner ℝ x0 (w0 - M • w) - (c0 - M * u) := by
        have hlin : inner ℝ x0 (w0 - M • w) = inner ℝ x0 w0 - M * inner ℝ w x0 := by
          rw [inner_sub_right, real_inner_smul_right, real_inner_comm x0 w]
        rw [hlin]
        have hMg : (s - (inner ℝ x0 w0 - c0)) / (u - inner ℝ w x0) + 1 ≤ M := le_max_right _ _
        have := mul_le_mul_of_nonneg_right hMg hgap.le
        have hdiv : ((s - (inner ℝ x0 w0 - c0)) / (u - inner ℝ w x0)) * (u - inner ℝ w x0) =
            s - (inner ℝ x0 w0 - c0) := div_mul_cancel₀ _ hgap.ne'
        linarith
      exact lt_of_lt_of_le (lt_trans hrs (by exact_mod_cast hs_lt)) hle_b
    · let v : Space n := -(α⁻¹ • w)
      let c : ℝ := -(α⁻¹ * u)
      have hfv : fenchelConj f v ≤ (c : EReal) :=
        fenchel_le_of_subgrad fun x => by
          cases hfx : f x with
          | bot => exact absurd hfx (hprop.1 x)
          | top => exact le_top
          | coe t =>
            have ht := hLgt (x, t) (by simp [epi, hfx])
            rw [hL] at ht
            have hlin : inner ℝ x v = -(α⁻¹ * inner ℝ w x) := by
              simp [v, inner_neg_right, real_inner_smul_right, real_inner_comm]
            have := mul_lt_mul_of_pos_left ht (inv_pos.mpr hα_pos)
            have hcancel : α⁻¹ * (α * t) = t := inv_mul_cancel_left₀ hα_pos.ne' t
            change ((inner ℝ x v - c : ℝ) : EReal) ≤ (t : EReal)
            exact_mod_cast (by rw [hlin]; dsimp [c]; linarith : inner ℝ x v - c ≤ t)
      have hle_b : ((inner ℝ x0 v - c : ℝ) : EReal) ≤ fenchelConj (fenchelConj f) x0 := by
        calc ((inner ℝ x0 v - c : ℝ) : EReal)
            = ((inner ℝ x0 v : ℝ) : EReal) - (c : EReal) := EReal.coe_sub _ _
          _ ≤ ((inner ℝ x0 v : ℝ) : EReal) - fenchelConj f v := EReal.sub_le_sub le_rfl hfv
          _ = ((inner ℝ v x0 : ℝ) : EReal) - fenchelConj f v := by rw [real_inner_comm v x0]
          _ ≤ fenchelConj (fenchelConj f) x0 := le_fenchelConj (fenchelConj f) v x0
      have hs_lt : s < inner ℝ x0 v - c := by
        have hlt := hLlt; rw [hL] at hlt
        have hlin : inner ℝ x0 v = -(α⁻¹ * inner ℝ w x0) := by
          simp [v, inner_neg_right, real_inner_smul_right, real_inner_comm]
        have := mul_lt_mul_of_pos_left hlt (inv_pos.mpr hα_pos)
        have hcancel : α⁻¹ * (α * s) = s := inv_mul_cancel_left₀ hα_pos.ne' s
        rw [hlin]; dsimp [c]; linarith
      exact lt_of_lt_of_le (lt_trans hrs (by exact_mod_cast hs_lt)) hle_b

/-! ## Part 3: Hiriart-Urruty Identity (`thm:hiriart_urruty`) -/

private theorem hiriart_urruty {n : ℕ} (h : Space n → EReal) (g : Space n → ℝ)
    (hh : Gamma0 h) (hg : ∀ v, fenchelConj (fun u => (g u : EReal)) v ≠ ⊤) (x : Space n) :
    (⨆ y : Space n, h (x - y) - (g (-y) : EReal)) =
      fenchelConj (fun v => fenchelConj h v - fenchelConj (fun u => (g u : EReal)) v) x := by
  have hg_real : ∀ v, ∃ a : ℝ, fenchelConj (fun u => (g u : EReal)) v = (a : EReal) := fun v => by
    have hnb : fenchelConj (fun u => (g u : EReal)) v ≠ ⊥ :=
      fenchelConj_ne_bot ⟨fun _ => EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩ v
    cases hgv : fenchelConj (fun u => (g u : EReal)) v with
    | bot => exact absurd hgv hnb
    | top => exact absurd hgv (hg v)
    | coe a => exact ⟨a, rfl⟩
  have h1 : (⨆ y : Space n, h (x - y) - (g (-y) : EReal)) =
      ⨆ y : Space n, ⨆ v : Space n,
        (((inner ℝ (x - y) v : ℝ) : EReal) - fenchelConj h v) - (g (-y) : EReal) := by
    refine iSup_congr fun y => ?_
    conv_lhs => rw [← fenchel_biconj_eq hh]
    have hcomm : fenchelConj (fenchelConj h) (x - y) =
        ⨆ v : Space n, ((inner ℝ (x - y) v : ℝ) : EReal) - fenchelConj h v :=
      iSup_congr fun v => by rw [real_inner_comm (x - y) v]
    rw [hcomm]
    exact ereal_iSup_sub_coe (fun v => ((inner ℝ (x - y) v : ℝ) : EReal) - fenchelConj h v) (g (-y))
  rw [h1, iSup_comm]
  refine iSup_congr fun v => ?_
  obtain ⟨gv, hgv⟩ := hg_real v
  cases hhv : fenchelConj h v with
  | bot => exact absurd hhv (fenchelConj_ne_bot hh.1 v)
  | top => simp [hhv, hgv]
  | coe hv =>
    have hstep : ∀ y : Space n,
        (((inner ℝ (x - y) v : ℝ) : EReal) - (hv : EReal)) - (g (-y) : EReal) =
        ((inner ℝ x v - hv : ℝ) : EReal) + (((inner ℝ (-y) v : ℝ) : EReal) - (g (-y) : EReal)) := by
      intro y
      rw [← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add]
      congr 1; rw [inner_sub_left, inner_neg_left]; ring
    simp_rw [hstep, ← ereal_coe_add_iSup]
    have hreidx : (⨆ y : Space n, ((inner ℝ (-y) v : ℝ) : EReal) - (g (-y) : EReal)) =
        fenchelConj (fun u => (g u : EReal)) v :=
      (Equiv.neg (Space n)).iSup_comp (g := fun u => ((inner ℝ u v : ℝ) : EReal) - (g u : EReal))
    rw [hreidx, hgv, hhv]
    rw [← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_sub, real_inner_comm v x]
    congr 1; ring

/-! ## Part 4: Reference Function Properties -/

private theorem ref_cont_gφ {n : ℕ} {φ φStar : Space n → ℝ} {gφ gφStar : Space n → Space n}
    (href : IsRefFun φ φStar gφ gφStar) : Continuous gφ ∧ Continuous gφStar := by
  have hc : ∀ (ψ : Space n → ℝ) (g : Space n → Space n),
      ContDiff ℝ 1 ψ → (∀ x, HasGradientAt ψ (g x) x) → Continuous g := by
    intro ψ g hcd hg
    have hf : Continuous (fderiv ℝ ψ) := hcd.continuous_fderiv (by norm_num)
    have heq : g = fun x => (InnerProductSpace.toDual ℝ (Space n)).symm (fderiv ℝ ψ x) := by
      funext x
      have hfd := (hasGradientAt_iff_hasFDerivAt.mp (hg x)).fderiv
      rw [hfd, LinearIsometryEquiv.symm_apply_apply]
    rw [heq]
    exact (InnerProductSpace.toDual ℝ (Space n)).symm.continuous.comp hf
  exact ⟨hc φ gφ href.1 href.2.2.1, hc φStar gφStar href.2.1 href.2.2.2.1⟩

private theorem ref_convex {n : ℕ} {φ φStar : Space n → ℝ} {gφ gφStar : Space n → Space n}
    (href : IsRefFun φ φStar gφ gφStar) : ConvexOn ℝ Set.univ φ ∧ ConvexOn ℝ Set.univ φStar := by
  refine ⟨href.2.2.2.2.2.2.1.convexOn, ?_⟩
  refine ⟨convex_univ, fun y1 _ y2 _ a b ha hb hab => ?_⟩
  have h1 := href.2.2.2.2.2.2.2.1 y1
  have h2 := href.2.2.2.2.2.2.2.1 y2
  have h12 := href.2.2.2.2.2.2.2.1 ((1 - b) • y1 + b • y2)
  have hconv_star := (fenchelConj_convex_lsc (fun x => (φ x : EReal))).1
  have ha' : a = 1 - b := by linarith
  subst ha'
  have := hconv_star y1 y2 (φStar y1) (φStar y2) b hb (by linarith) (by rw [h1]) (by rw [h2])
  rw [← h12] at this
  simp only [smul_eq_mul]
  exact_mod_cast this

private theorem convex_grad_le {n : ℕ} {ψ : Space n → ℝ} {g : Space n → Space n}
    (hconv : ConvexOn ℝ Set.univ ψ) (hg : ∀ x, HasGradientAt ψ (g x) x) (x y : Space n) :
    ψ x + inner ℝ (g x) (y - x) ≤ ψ y := by
  let h : ℝ → ℝ := fun t => ψ (x + t • (y - x))
  have hh0 : HasDerivAt h (inner ℝ (g x) (y - x)) 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have hgx := hasGradientAt_iff_hasFDerivAt.mp (hg x)
    rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hgx
    have hsm : Asymptotics.IsLittleO (𝓝 (0 : ℝ))
        (fun t : ℝ => ψ (x + t • (y - x)) - ψ x - inner ℝ (g x) (t • (y - x)))
        (fun t : ℝ => t • (y - x)) :=
      hgx.comp_tendsto (by
        have hc : Continuous (fun t : ℝ => t • (y - x)) := continuous_id.smul continuous_const
        simpa using hc.tendsto 0)
    rw [Asymptotics.isLittleO_iff] at hsm ⊢
    intro c hc
    by_cases hyx : y - x = 0
    · filter_upwards with t
      simp only [h, hyx, smul_zero, add_zero, sub_self, inner_zero_right, norm_zero]
      positivity
    · have hnp : 0 < ‖y - x‖ := norm_pos_iff.mpr hyx
      filter_upwards [hsm (div_pos hc hnp)] with t ht
      have h1 : ‖ψ (x + t • (y - x)) - ψ x - t * inner ℝ (g x) (y - x)‖ ≤ c / ‖y - x‖ * ‖t • (y - x)‖ := by
        simpa [InnerProductSpace.toDual_apply_apply, real_inner_smul_right] using ht
      have h2 : c / ‖y - x‖ * ‖t • (y - x)‖ = c * ‖t‖ := by
        rw [norm_smul]; field_simp [hnp.ne']
      simpa [h, zero_add, zero_smul, add_zero, smul_eq_mul, h2] using h1
  have hsl : ∀ t : ℝ, 0 < t → t ≤ 1 → (h t - h 0) / t ≤ ψ y - ψ x := fun t ht0 ht1 => by
    have hcv := hconv.2 (Set.mem_univ x) (Set.mem_univ y) (by linarith : 0 ≤ 1 - t) ht0.le (by ring)
    have hpt : (1 - t) • x + t • y = x + t • (y - x) := by module
    rw [hpt] at hcv
    simp only [smul_eq_mul] at hcv
    rw [div_le_iff₀ ht0]
    simp only [h, zero_smul, add_zero]
    linarith
  have htend : Tendsto (fun t : ℝ => (h t - h 0) / t) (𝓝[>] 0) (𝓝 (inner ℝ (g x) (y - x))) := by
    have := hh0.hasDerivWithinAt (s := Set.Ioi (0 : ℝ))
    rw [hasDerivWithinAt_iff_tendsto_slope] at this
    have heq_f : Set.Ioi (0 : ℝ) \ {0} = Set.Ioi (0 : ℝ) :=
      Set.sdiff_singleton_eq_self (show (0 : ℝ) ∉ Set.Ioi 0 from by simp)
    rw [heq_f] at this
    refine this.congr fun t => ?_
    simp [slope_def_field]
  have hle : inner ℝ (g x) (y - x) ≤ ψ y - ψ x :=
    le_of_tendsto htend (by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
      exact hsl t ht.1 ht.2.le)
  linarith

private theorem ref_fenchel_young {n : ℕ} {φ φStar : Space n → ℝ} {gφ gφStar : Space n → Space n}
    (href : IsRefFun φ φStar gφ gφStar) :
    (∀ x y, inner ℝ x y ≤ φ x + φStar y) ∧
    (∀ x, φStar (gφ x) = inner ℝ x (gφ x) - φ x) ∧
    (∀ y, φ (gφStar y) = inner ℝ (gφStar y) y - φStar y) := by
  have hfy : ∀ x y, inner ℝ x y ≤ φ x + φStar y := fun x y => by
    have hle : ((inner ℝ x y - φ x : ℝ) : EReal) ≤ (φStar y : EReal) := by
      rw [href.2.2.2.2.2.2.2.1 y, EReal.coe_sub]
      exact le_fenchelConj (fun z => (φ z : EReal)) x y
    have hr : inner ℝ x y - φ x ≤ φStar y := by exact_mod_cast hle
    linarith
  have hconv := (ref_convex href).1
  have heq_x : ∀ x, φStar (gφ x) = inner ℝ x (gφ x) - φ x := fun x => by
    refine le_antisymm ?_ (by linarith [hfy x (gφ x)])
    have hle : fenchelConj (fun z => (φ z : EReal)) (gφ x) ≤ ((inner ℝ x (gφ x) - φ x : ℝ) : EReal) :=
      fenchel_le_of_subgrad fun z => by
        have hsub := convex_grad_le hconv href.2.2.1 x z
        have hlin : inner ℝ z (gφ x) - (inner ℝ x (gφ x) - φ x) = φ x + inner ℝ (gφ x) (z - x) := by
          rw [inner_sub_right, real_inner_comm (gφ x) z, real_inner_comm (gφ x) x]; ring
        exact_mod_cast (by rw [hlin]; exact hsub)
    rw [← href.2.2.2.2.2.2.2.1 (gφ x)] at hle
    exact_mod_cast hle
  have heq_y : ∀ y, φ (gφStar y) = inner ℝ (gφStar y) y - φStar y := fun y => by
    have h := heq_x (gφStar y)
    rw [href.2.2.2.2.2.1 y] at h
    linarith
  exact ⟨hfy, heq_x, heq_y⟩

private theorem ref_supercoercive_star {n : ℕ} {φ φStar : Space n → ℝ} {gφ gφStar : Space n → Space n}
    (href : IsRefFun φ φStar gφ gφStar) :
    Tendsto (fun y : Space n => φStar y / ‖y‖) (cocompact (Space n)) atTop := by
  have hfy := (ref_fenchel_young href).1
  rw [tendsto_atTop]
  intro M
  let R : ℝ := max M 0 + 1
  have hR_pos : 0 < R := by positivity
  have hbdd : ∃ C : ℝ, ∀ x ∈ Metric.closedBall (0 : Space n) R, φ x ≤ C := by
    have hcomp : IsCompact (Metric.closedBall (0 : Space n) R) := isCompact_closedBall 0 R
    have hne : (Metric.closedBall (0 : Space n) R).Nonempty := ⟨0, Metric.mem_closedBall_self hR_pos.le⟩
    obtain ⟨x0, _, hx0⟩ := hcomp.exists_isMaxOn hne href.1.continuous.continuousOn
    exact ⟨φ x0, fun x hx => hx0 hx⟩
  obtain ⟨C, hC⟩ := hbdd
  let K : ℝ := max 1 (max C 0)
  have hmem : (Metric.closedBall (0 : Space n) K)ᶜ ∈ cocompact (Space n) :=
    (isCompact_closedBall (0 : Space n) K).compl_mem_cocompact
  filter_upwards [hmem] with y hy
  have hny : K < ‖y‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
  have hny_pos : 0 < ‖y‖ := lt_of_lt_of_le (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_left _ _)) hny.le
  let x : Space n := (R / ‖y‖) • y
  have hnx : ‖x‖ = R := by
    simp [x, norm_smul, div_mul_cancel₀ _ hny_pos.ne', hR_pos.le]
  have hφx : φ x ≤ C := hC x (by simp [Metric.mem_closedBall, dist_zero_right, hnx])
  have hxy : inner ℝ x y = R * ‖y‖ := by
    rw [show x = (R / ‖y‖) • y from rfl, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp [hny_pos.ne']
  have hstar : R * ‖y‖ - C ≤ φStar y := by linarith [hfy x y]
  have hCK : C / ‖y‖ ≤ 1 := by
    rw [div_le_one hny_pos]
    exact le_trans (le_max_left C 0) (le_trans (le_max_right 1 _) hny.le)
  have : R - C / ‖y‖ ≤ φStar y / ‖y‖ := by
    have := div_le_div_of_nonneg_right hstar hny_pos.le
    calc R - C / ‖y‖ = (R * ‖y‖ - C) / ‖y‖ := by field_simp [hny_pos.ne']
      _ ≤ φStar y / ‖y‖ := this
  have hMR : M ≤ R - 1 := by dsimp [R]; linarith [le_max_left M 0]
  linarith

private theorem tendsto_ereal_coe_atTop {n : ℕ} {ψ : Space n → ℝ}
    (hcoer : Tendsto (fun x : Space n => ψ x / ‖x‖) (cocompact (Space n)) atTop)
    (v : Space n) (c : ℝ) (M : ℝ) :
    ∀ᶠ x in cocompact (Space n), (M : EReal) < ((ψ x - inner ℝ x v - c : ℝ) : EReal) := by
  have h1 := (tendsto_atTop.mp hcoer) (‖v‖ + max M 0 + max c 0 + 2)
  have h2 : (Metric.closedBall (0 : Space n) 1)ᶜ ∈ cocompact (Space n) :=
    (isCompact_closedBall (0 : Space n) 1).compl_mem_cocompact
  filter_upwards [h1, h2] with x hx1 hx2
  have hnx : 1 < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx2
  have hnx_pos : 0 < ‖x‖ := by linarith
  have hcs : inner ℝ x v ≤ ‖x‖ * ‖v‖ := real_inner_le_norm x v
  have hψ : (‖v‖ + max M 0 + max c 0 + 2) * ‖x‖ ≤ ψ x := (le_div_iff₀ hnx_pos).mp hx1
  have hM : M ≤ max M 0 := le_max_left _ _
  have hc : c ≤ max c 0 := le_max_left _ _
  have hM0 : 0 ≤ max M 0 := le_max_right _ _
  have hc0 : 0 ≤ max c 0 := le_max_right _ _
  exact_mod_cast (by nlinarith : M < ψ x - inner ℝ x v - c)

/-! Clean minimizer lemma with real lower bound instead of `EReal` `atTop` (handles `n = 0` too!). -/
private theorem exists_min_of_sublevel_compact {n : ℕ} {ψ : Space n → EReal}
    (hprop : ProperEReal ψ) (hlsc : LowerSemicontinuous ψ)
    (hcoer : ∀ M : ℝ, ∀ᶠ x in cocompact (Space n), (M : EReal) < ψ x) :
    ∃ x0 : Space n, ∀ x : Space n, ψ x0 ≤ ψ x := by
  obtain ⟨x1, hx1⟩ := hprop.2
  cases h1 : ψ x1 with
  | bot => exact absurd h1 (hprop.1 x1)
  | top => exact absurd h1 hx1
  | coe M =>
    obtain ⟨K, hKc, hKsub⟩ := mem_cocompact.mp (hcoer M)
    let S : Set (Space n) := K ∩ ψ ⁻¹' Set.Iic (M : EReal)
    have hSc : IsCompact S := hKc.inter_right (hlsc.isClosed_preimage (M : EReal))
    have hSne : S.Nonempty := ⟨x1, by
      by_contra hnot
      have := hKsub hnot
      change (M : EReal) < ψ x1 at this
      rw [h1] at this; exact lt_irrefl _ this, by simp [h1]⟩
    have hbdd_below : ∃ m : ℝ, ∀ x ∈ S, (m : EReal) ≤ ψ x := by
      by_contra hunb; push Not at hunb
      let U : ℕ → Set (Space n) := fun k => ψ ⁻¹' Set.Ioi (-(k : ℝ) : EReal)
      have hcov : S ⊆ ⋃ k : ℕ, U k := fun x _ => by
        cases hx : ψ x with
        | bot => exact absurd hx (hprop.1 x)
        | top => exact Set.mem_iUnion.mpr ⟨0, by simp [U, hx]⟩
        | coe r =>
          obtain ⟨k, hk⟩ := exists_nat_gt (-r)
          exact Set.mem_iUnion.mpr ⟨k, by
            change ((-(k : ℝ) : ℝ) : EReal) < ψ x
            rw [hx]; exact_mod_cast (by linarith : -(k : ℝ) < r)⟩
      obtain ⟨F, hF⟩ := hSc.elim_finite_subcover U (fun _ => hlsc.isOpen_preimage _) hcov
      let N : ℕ := F.sup id
      obtain ⟨x, hxS, hxlt⟩ := hunb (-(N : ℝ))
      obtain ⟨k, hkF, hxk⟩ := Set.mem_iUnion₂.mp (hF hxS)
      have hkN : k ≤ N := Finset.le_sup (f := id) hkF
      have hle_c : ((-(N : ℝ) : ℝ) : EReal) ≤ ((-(k : ℝ) : ℝ) : EReal) := by
        exact_mod_cast (show -(N : ℝ) ≤ -(k : ℝ) by exact_mod_cast Int.neg_le_neg (Int.ofNat_le.mpr hkN))
      exact not_lt_of_ge (le_trans hle_c hxk.le) hxlt
    obtain ⟨m0, hm0⟩ := hbdd_below
    set I : EReal := ⨅ x ∈ S, ψ x
    have hI_ge : (m0 : EReal) ≤ I := le_iInf₂ fun x hx => hm0 x hx
    have hI_le : I ≤ (M : EReal) := by obtain ⟨x, hx⟩ := hSne; exact le_trans (iInf₂_le x hx) hx.2
    cases hIv : I with
    | bot => rw [hIv] at hI_ge; exact absurd hI_ge (not_le_of_gt (EReal.bot_lt_coe _))
    | top => rw [hIv] at hI_le; exact absurd hI_le (not_le_of_gt (EReal.coe_lt_top _))
    | coe μ =>
      have hatt : ∃ x0 ∈ S, ψ x0 ≤ (μ : EReal) := by
        by_contra hnone; push Not at hnone
        let U : ℕ → Set (Space n) := fun k => ψ ⁻¹' Set.Ioi (((μ + ((k + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal))
        have hcov : S ⊆ ⋃ k : ℕ, U k := fun x hx => by
          obtain ⟨s, hμs, hsψ⟩ := EReal.lt_iff_exists_real_btwn.mp (hnone x hx)
          have hμs' : μ < s := by exact_mod_cast hμs
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hμs')
          refine Set.mem_iUnion.mpr ⟨k, lt_trans ?_ hsψ⟩
          exact_mod_cast (by
            have hk' : ((k + 1 : ℕ) : ℝ)⁻¹ < s - μ := by simpa [one_div] using hk
            linarith : μ + ((k + 1 : ℕ) : ℝ)⁻¹ < s)
        obtain ⟨F, hF⟩ := hSc.elim_finite_subcover U (fun _ => hlsc.isOpen_preimage _) hcov
        let N : ℕ := F.sup id
        have hltI : I < (((μ + ((N + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal)) := by
          rw [hIv]
          exact_mod_cast (show μ < μ + ((N + 1 : ℕ) : ℝ)⁻¹ by
            have : (0 : ℝ) < ((N + 1 : ℕ) : ℝ)⁻¹ := by positivity
            linarith)
        obtain ⟨x, hx'⟩ := iInf_lt_iff.mp hltI
        obtain ⟨hxS, hxl⟩ := iInf_lt_iff.mp hx'
        obtain ⟨k, hkF, hxk⟩ := Set.mem_iUnion₂.mp (hF hxS)
        have hkN : k ≤ N := Finset.le_sup (f := id) hkF
        have hinv_le : ((N + 1 : ℕ) : ℝ)⁻¹ ≤ ((k + 1 : ℕ) : ℝ)⁻¹ :=
          inv_anti₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hkN)
        have hle_c : (((μ + ((N + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal)) ≤
            (((μ + ((k + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal)) := by exact_mod_cast (by linarith)
        exact not_lt_of_ge (le_trans hle_c hxk.le) hxl
      obtain ⟨x0, hx0S, hx0⟩ := hatt
      refine ⟨x0, fun x => ?_⟩
      by_cases hxK : x ∈ K
      · by_cases hxM : ψ x ≤ (M : EReal)
        · exact le_trans hx0 (by rw [← hIv]; exact iInf₂_le x ⟨hxK, hxM⟩)
        · exact le_trans hx0S.2 (le_of_lt (not_le.mp hxM))
      · exact le_trans hx0S.2 (le_of_lt (hKsub hxK))

/-! ## Part 5: Infimal Convolution Duality `(h + φ*)* = h* □ φ` -/

private theorem fenchel_add_eq_infConv {n : ℕ} {φ φStar : Space n → ℝ} {gφ gφStar : Space n → Space n}
    (href : IsRefFun φ φStar gφ gφStar) {h : Space n → EReal} (hh : Gamma0 h) (x : Space n) :
    fenchelConj (fun v => h v + (φStar v : EReal)) x = infConv (fenchelConj h) φ x := by
  have hge : fenchelConj (fun v => h v + (φStar v : EReal)) x ≤ infConv (fenchelConj h) φ x := by
    refine le_iInf fun y => iSup_le fun v => ?_
    have hv_h : ((inner ℝ v y : ℝ) : EReal) - h v ≤ fenchelConj h y := le_fenchelConj h v y
    have hv_φ : inner ℝ (x - y) v ≤ φ (x - y) + φStar v := (ref_fenchel_young href).1 (x - y) v
    cases hhv : h v with
    | bot => exact absurd hhv (hh.1.1 v)
    | top => simp [hhv]
    | coe a =>
      cases hhy : fenchelConj h y with
      | bot => exact absurd hhy (fenchelConj_ne_bot hh.1 y)
      | top => simp
      | coe b =>
        rw [hhv, hhy, ← EReal.coe_sub] at hv_h
        have hbr : inner ℝ v y - a ≤ b := by exact_mod_cast hv_h
        have hlin : inner ℝ x v = inner ℝ v y + inner ℝ (x - y) v := by
          rw [inner_sub_left, real_inner_comm v y]; ring
        dsimp only
        rw [hhv, ← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_add, real_inner_comm x v]
        exact_mod_cast (by linarith : inner ℝ x v - (a + φStar v) ≤ b + φ (x - y))
  have hle : infConv (fenchelConj h) φ x ≤ fenchelConj (fun v => h v + (φStar v : EReal)) x := by
    let ψ : Space n → EReal := fun v => h v + ((φStar v - inner ℝ x v : ℝ) : EReal)
    obtain ⟨w0, c0, hw0⟩ := exists_affine_minorant hh
    have hψ_prop : ProperEReal ψ := by
      refine ⟨fun v => ?_, ?_⟩
      · cases hhv : h v with
        | bot => exact absurd hhv (hh.1.1 v)
        | top => dsimp only [ψ]; rw [hhv, EReal.top_add_coe]; simp
        | coe a => dsimp only [ψ]; rw [hhv, ← EReal.coe_add]; exact EReal.coe_ne_bot _
      · obtain ⟨v1, hv1⟩ := hh.1.2
        cases hhv : h v1 with
        | bot => exact absurd hhv (hh.1.1 v1)
        | top => exact absurd hhv hv1
        | coe a => exact ⟨v1, by dsimp only [ψ]; rw [hhv, ← EReal.coe_add]; exact EReal.coe_ne_top _⟩
    have hψ_lsc : LowerSemicontinuous ψ := by
      have hcont : Continuous (fun v : Space n => φStar v - inner ℝ x v) :=
        href.2.1.continuous.sub (continuous_const.inner continuous_id)
      intro v b hb
      cases hhv : h v with
      | bot => exact absurd hhv (hh.1.1 v)
      | top =>
        have htop : ψ v = ⊤ := by dsimp only [ψ]; rw [hhv, EReal.top_add_coe]
        cases b with
        | top => rw [htop] at hb; exact absurd hb (lt_irrefl _)
        | bot => exact Filter.Eventually.of_forall fun u => (by
            cases hhu : h u with
            | bot => exact absurd hhu (hh.1.1 u)
            | top => dsimp only [ψ]; rw [hhu, EReal.top_add_coe]; exact bot_lt_top
            | coe a => dsimp only [ψ]; rw [hhu, ← EReal.coe_add]; exact EReal.bot_lt_coe _)
        | coe r =>
          have h1 := hh.2.2.isOpen_preimage ((r - (φStar v - inner ℝ x v) + 1 : ℝ) : EReal)
          have hm1 : v ∈ h ⁻¹' Set.Ioi ((r - (φStar v - inner ℝ x v) + 1 : ℝ) : EReal) := by
            change _ < h v; rw [hhv]; exact EReal.coe_lt_top _
          have hm2 : ∀ᶠ u in 𝓝 v, φStar v - inner ℝ x v - 1 < φStar u - inner ℝ x u :=
            (hcont.tendsto v).eventually (Ioi_mem_nhds (by linarith))
          filter_upwards [h1.mem_nhds hm1, hm2] with u hu1 hu2
          cases hhu : h u with
          | bot => exact absurd hhu (hh.1.1 u)
          | top => dsimp only [ψ]; rw [hhu, EReal.top_add_coe]; exact EReal.coe_lt_top _
          | coe a =>
            have ha : r - (φStar v - inner ℝ x v) + 1 < a := by
              change ((r - (φStar v - inner ℝ x v) + 1 : ℝ) : EReal) < h u at hu1
              rw [hhu] at hu1; exact_mod_cast hu1
            simp only [ψ, hhu, ← EReal.coe_add]
            exact_mod_cast (by linarith : r < a + (φStar u - inner ℝ x u))
      | coe a =>
        have hψv : ψ v = ((a + (φStar v - inner ℝ x v) : ℝ) : EReal) := by
          dsimp only [ψ]; rw [hhv, ← EReal.coe_add]
        rw [hψv] at hb
        obtain ⟨s, hbs, hsr⟩ := EReal.lt_iff_exists_real_btwn.mp hb
        have hsr' : s < a + (φStar v - inner ℝ x v) := by exact_mod_cast hsr
        let ε : ℝ := (a + (φStar v - inner ℝ x v) - s) / 2
        have hε : 0 < ε := by dsimp [ε]; linarith
        have h1 := (hh.2.2.isOpen_preimage ((a - ε : ℝ) : EReal)).mem_nhds
          (show ((a - ε : ℝ) : EReal) < h v by rw [hhv]; exact_mod_cast (by linarith))
        have h2 : ∀ᶠ u in 𝓝 v, φStar v - inner ℝ x v - ε < φStar u - inner ℝ x u :=
          (hcont.tendsto v).eventually (Ioi_mem_nhds (by linarith))
        filter_upwards [h1, h2] with u hu1 hu2
        refine lt_trans hbs ?_
        cases hhu : h u with
        | bot => exact absurd hhu (hh.1.1 u)
        | top => dsimp only [ψ]; rw [hhu, EReal.top_add_coe]; exact EReal.coe_lt_top _
        | coe d =>
          have hd : a - ε < d := by
            change ((a - ε : ℝ) : EReal) < h u at hu1
            rw [hhu] at hu1; exact_mod_cast hu1
          simp only [ψ, hhu, ← EReal.coe_add]
          exact_mod_cast (by dsimp [ε] at hd hu2; linarith : s < d + (φStar u - inner ℝ x u))
    have hψ_coer : ∀ M : ℝ, ∀ᶠ v in cocompact (Space n), (M : EReal) < ψ v := fun M => by
      have hmin : ∀ v : Space n, ((inner ℝ w0 v - c0 : ℝ) : EReal) ≤ h v := fun v => by
        have hv := le_trans (le_fenchelConj h v w0) hw0
        cases hhv : h v with
        | bot => exact absurd hhv (hh.1.1 v)
        | top => exact le_top
        | coe a =>
          rw [hhv, ← EReal.coe_sub] at hv
          have hr : inner ℝ v w0 - a ≤ c0 := by exact_mod_cast hv
          have hcomm : inner ℝ v w0 = inner ℝ w0 v := real_inner_comm w0 v
          exact_mod_cast (show inner ℝ w0 v - c0 ≤ a by linarith)
      have hst := tendsto_ereal_coe_atTop (ref_supercoercive_star href) (x - w0) c0 M
      filter_upwards [hst] with v hv
      refine lt_of_lt_of_le hv ?_
      have hle1 : ((φStar v - inner ℝ v (x - w0) - c0 : ℝ) : EReal) =
          ((inner ℝ w0 v - c0 : ℝ) : EReal) + ((φStar v - inner ℝ x v : ℝ) : EReal) := by
        rw [← EReal.coe_add]; congr 1
        rw [inner_sub_right, real_inner_comm x v, real_inner_comm w0 v]; ring
      rw [hle1]
      exact ereal_add_le_right (hmin v)
    obtain ⟨vb, hvb⟩ := exists_min_of_sublevel_compact hψ_prop hψ_lsc hψ_coer
    cases hhb : h vb with
    | bot => exact absurd hhb (hh.1.1 vb)
    | top =>
      obtain ⟨v1, hv1⟩ := hh.1.2
      cases h1 : h v1 with
      | bot => exact absurd h1 (hh.1.1 v1)
      | top => exact absurd h1 hv1
      | coe a =>
        have := hvb v1
        dsimp only [ψ] at this
        rw [hhb, h1, EReal.top_add_coe, ← EReal.coe_add] at this
        exact absurd this (not_le_of_gt (EReal.coe_lt_top _))
    | coe tb =>
      let m : ℝ := tb + (φStar vb - inner ℝ x vb)
      have hm_le : ∀ v : Space n, (m : EReal) ≤ ψ v := fun v => by
        have := hvb v
        dsimp only [ψ, m] at this ⊢
        rw [hhb, ← EReal.coe_add] at this
        exact this
      let A : Set (Space n × ℝ) := {p | h p.1 ≤ (p.2 : EReal)}
      let B : Set (Space n × ℝ) := {p | p.2 < inner ℝ x p.1 - φStar p.1 + m}
      have hA_conv : Convex ℝ A := fun p hp q hq a b ha hb hab => by
        rw [show a = 1 - b by linarith]
        exact hh.2.1 p.1 q.1 p.2 q.2 b hb (by linarith) hp hq
      have hB_conv : Convex ℝ B := fun p hp q hq a b ha hb hab => by
        have hcv := (ref_convex href).2.2 (Set.mem_univ p.1) (Set.mem_univ q.1) ha hb hab
        change a * p.2 + b * q.2 < inner ℝ x (a • p.1 + b • q.1) - φStar (a • p.1 + b • q.1) + m
        have hlin : inner ℝ x (a • p.1 + b • q.1) = a * inner ℝ x p.1 + b * inner ℝ x q.1 := by
          rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
        rw [hlin]
        change p.2 < inner ℝ x p.1 - φStar p.1 + m at hp
        change q.2 < inner ℝ x q.1 - φStar q.1 + m at hq
        change φStar (a • p.1 + b • q.1) ≤ a * φStar p.1 + b * φStar q.1 at hcv
        rcases eq_or_lt_of_le ha with rfl | hap
        · have hb1 : b = 1 := by linarith
          subst hb1; simpa using hq
        · have h1 := mul_lt_mul_of_pos_left hp hap
          have h2 := mul_le_mul_of_nonneg_left hq.le hb
          have hm : a * m + b * m = m := by rw [← add_mul, hab, one_mul]
          linarith
      have hB_open : IsOpen B :=
        isOpen_lt continuous_snd (((continuous_const.inner continuous_fst).sub
          (href.2.1.continuous.comp continuous_fst)).add continuous_const)
      have hdisj : Disjoint B A := Set.disjoint_left.mpr fun p hpB hpA => by
        change h p.1 ≤ (p.2 : EReal) at hpA
        change p.2 < inner ℝ x p.1 - φStar p.1 + m at hpB
        have hle1 : ψ p.1 ≤ ((p.2 + (φStar p.1 - inner ℝ x p.1) : ℝ) : EReal) := by
          have := ereal_add_le_right (c := ((φStar p.1 - inner ℝ x p.1 : ℝ) : EReal)) hpA
          rwa [← EReal.coe_add] at this
        have hle2 : (m : EReal) ≤ ((p.2 + (φStar p.1 - inner ℝ x p.1) : ℝ) : EReal) :=
          le_trans (hm_le p.1) hle1
        have hr : m ≤ p.2 + (φStar p.1 - inner ℝ x p.1) := by exact_mod_cast hle2
        linarith
      obtain ⟨L, u, hLB, hLA⟩ := geometric_hahn_banach_open hB_conv hB_open hA_conv hdisj
      obtain ⟨w, α, hL⟩ := split_dual L
      have hu_eq : inner ℝ w vb + α * tb = u := by
        refine le_antisymm ?_ (by have := hLA (vb, tb) (by simp [A, hhb]); rwa [hL] at this)
        refine le_of_forall_pos_lt_add fun ε hε => ?_
        have hmemB : (vb, tb - ε) ∈ B := by change tb - ε < _; dsimp [m]; linarith
        have := hLB (vb, tb - ε) hmemB; rw [hL] at this
        have hα_nn : 0 ≤ α := by
          have hmemB2 : (vb, tb - 1) ∈ B := by change tb - 1 < _; dsimp [m]; linarith
          have h2 := hLB (vb, tb - 1) hmemB2; rw [hL] at h2
          have h1 := hLA (vb, tb) (by simp [A, hhb]); rw [hL] at h1
          linarith
        by_contra hbad; push Not at hbad
        have : ∀ δ : ℝ, 0 < δ → inner ℝ w vb + α * (tb - δ) < u := fun δ hδ => by
          have := hLB (vb, tb - δ) (by change tb - δ < _; dsimp [m]; linarith)
          rwa [hL] at this
        have hle_u : inner ℝ w vb + α * tb ≤ u := by
          by_cases hα0 : α = 0
          · have := this 1 (by norm_num); simp [hα0] at this hbad; linarith
          · have hαp : 0 < α := lt_of_le_of_ne hα_nn (Ne.symm hα0)
            have := this (ε / (2 * α)) (by positivity)
            have : α * (ε / (2 * α)) = ε / 2 := by field_simp [hαp.ne']
            linarith
        linarith
      have hα_pos : 0 < α := by
        have hα_nn : 0 ≤ α := by
          have h2 := hLB (vb, tb - 1) (by change tb - 1 < _; dsimp [m]; linarith); rw [hL] at h2
          have h1 := hLA (vb, tb) (by simp [A, hhb]); rw [hL] at h1
          linarith
        rcases eq_or_lt_of_le hα_nn with hα0 | hαp
        · exfalso
          have hsub0 : α = 0 := hα0.symm
          have hbound : ∀ v : Space n, inner ℝ w v < inner ℝ w vb := fun v => by
            have hmem : (v, inner ℝ x v - φStar v + m - 1) ∈ B := by
              simp only [B, Set.mem_ofPred_eq]; linarith
            have := hLB (v, inner ℝ x v - φStar v + m - 1) hmem
            rw [hL, hsub0, ← hu_eq, hsub0] at this; linarith
          have := hbound vb; exact lt_irrefl _ this
        · exact hαp
      let yb : Space n := -(α⁻¹ • w)
      have h_hstar : fenchelConj h yb ≤ ((inner ℝ yb vb - tb : ℝ) : EReal) :=
        fenchel_le_of_subgrad fun v => by
          cases hhv : h v with
          | bot => exact absurd hhv (hh.1.1 v)
          | top => exact le_top
          | coe t =>
            have ht := hLA (v, t) (by simp [A, hhv]); rw [hL] at ht
            have hlin : inner ℝ v yb = -(α⁻¹ * inner ℝ w v) := by
              simp [yb, inner_neg_right, real_inner_smul_right, real_inner_comm]
            have := mul_le_mul_of_nonneg_left (show inner ℝ w vb + α * tb ≤ inner ℝ w v + α * t by linarith)
              (inv_pos.mpr hα_pos).le
            have h1 : α⁻¹ * (α * tb) = tb := inv_mul_cancel_left₀ hα_pos.ne' tb
            have h2 : α⁻¹ * (α * t) = t := inv_mul_cancel_left₀ hα_pos.ne' t
            have hlin2 : inner ℝ yb vb = -(α⁻¹ * inner ℝ w vb) := by
              simp [yb, inner_neg_left, real_inner_smul_left]
            exact_mod_cast (by rw [hlin, hlin2]; linarith :
              inner ℝ v yb - (inner ℝ yb vb - tb) ≤ t)
      have h_phiStar_sub : ∀ v : Space n, φStar vb + inner ℝ (x - yb) (v - vb) ≤ φStar v := fun v => by
        have hle_t : ∀ ε : ℝ, 0 < ε →
            inner ℝ w v + α * (inner ℝ x v - φStar v + m - ε) < inner ℝ w vb + α * tb := fun ε hε => by
          have hmem : (v, inner ℝ x v - φStar v + m - ε) ∈ B := by
            simp only [B, Set.mem_ofPred_eq]; linarith
          have := hLB (v, inner ℝ x v - φStar v + m - ε) hmem
          rwa [hL, ← hu_eq] at this
        have hle_0 : inner ℝ w v + α * (inner ℝ x v - φStar v + m) ≤ inner ℝ w vb + α * tb :=
          le_of_forall_pos_le_add fun δ hδ => by
            have := hle_t (δ / α) (div_pos hδ hα_pos)
            have : α * (δ / α) = δ := mul_div_cancel₀ _ hα_pos.ne'
            linarith
        have := mul_le_mul_of_nonneg_left hle_0 (inv_pos.mpr hα_pos).le
        have hlinv : inner ℝ yb v = -(α⁻¹ * inner ℝ w v) := by
          simp [yb, inner_neg_left, real_inner_smul_left]
        have hlinvb : inner ℝ yb vb = -(α⁻¹ * inner ℝ w vb) := by
          simp [yb, inner_neg_left, real_inner_smul_left]
        have hsub : inner ℝ (x - yb) (v - vb) =
            (inner ℝ x v - inner ℝ x vb) - (inner ℝ yb v - inner ℝ yb vb) := by
          rw [inner_sub_left, inner_sub_right, inner_sub_right]
        have hm_eq : m = tb + φStar vb - inner ℝ x vb := by dsimp [m]; ring
        have hc1 : α⁻¹ * (α * (inner ℝ x v - φStar v + m)) = inner ℝ x v - φStar v + m :=
          inv_mul_cancel_left₀ hα_pos.ne' _
        have hc2 : α⁻¹ * (α * tb) = tb := inv_mul_cancel_left₀ hα_pos.ne' _
        rw [hsub, hlinv, hlinvb]; linarith
      have hgrad_eq : gφStar vb = x - yb := by
        have hzero : ∀ d : Space n, inner ℝ (gφStar vb - (x - yb)) d ≤ 0 := fun d => by
          have hsub_d : ∀ t : ℝ, 0 ≤ φStar (vb + t • d) - (φStar vb + t * inner ℝ (x - yb) d) := fun t => by
            have := h_phiStar_sub (vb + t • d)
            rw [add_sub_cancel_left, real_inner_smul_right] at this; linarith
          have hg_d := hasGradientAt_iff_hasFDerivAt.mp (href.2.2.2.1 vb)
          rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff] at hg_d
          by_contra hpos; push Not at hpos
          by_cases hd0 : d = 0
          · subst hd0; simp at hpos
          · have hdp : 0 < ‖d‖ := norm_pos_iff.mpr hd0
            let ε : ℝ := inner ℝ (gφStar vb - (x - yb)) d / (2 * ‖d‖)
            have hε : 0 < ε := div_pos hpos (by positivity)
            have hc : Tendsto (fun t : ℝ => t • d) (𝓝 0) (𝓝 0) := by
              have : Continuous (fun t : ℝ => t • d) := continuous_id.smul continuous_const
              simpa using this.tendsto 0
            have hev := hc.eventually (hg_d hε)
            obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff.mp hev
            let t : ℝ := -(δ / 2)
            have ht_mem : dist t 0 < δ := by
              rw [Real.dist_eq, sub_zero, abs_of_neg (by dsimp [t]; linarith)]; dsimp [t]; linarith
            have hb := hδb ht_mem
            have h1 : |φStar (vb + t • d) - φStar vb - t * inner ℝ (gφStar vb) d| ≤ ε * |t| * ‖d‖ := by
              have hb' : |φStar (vb + t • d) - φStar vb - t * inner ℝ (gφStar vb) d| ≤ ε * ‖t • d‖ := by
                simpa [Real.norm_eq_abs, InnerProductSpace.toDual_apply_apply, real_inner_smul_right] using hb
              rw [norm_smul, Real.norm_eq_abs, ← mul_assoc] at hb'
              exact hb'
            have h2 := hsub_d t
            rw [inner_sub_left] at hpos
            have ht_neg : t < 0 := by dsimp [t]; linarith
            have hε_eq : ε * |t| * ‖d‖ = (-t) * (inner ℝ (gφStar vb) d - inner ℝ (x - yb) d) / 2 := by
              rw [abs_of_neg ht_neg]; dsimp [ε]; rw [← inner_sub_left]; field_simp [hdp.ne']
            rw [hε_eq] at h1
            have hup := (abs_le.mp h1).2
            nlinarith
        have hself := hzero (gφStar vb - (x - yb))
        have hnorm : ‖gφStar vb - (x - yb)‖ ^ 2 ≤ 0 := by
          rwa [real_inner_self_eq_norm_sq] at hself
        exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (gφStar vb - (x - yb))]))
      have hφ_eq : φ (x - yb) = inner ℝ (x - yb) vb - φStar vb := by
        rw [← hgrad_eq]; exact (ref_fenchel_young href).2.2 vb
      have hsum : fenchelConj h yb + (φ (x - yb) : EReal) ≤
          ((inner ℝ x vb - (tb + φStar vb) : ℝ) : EReal) := by
        have := ereal_add_le_right (c := (φ (x - yb) : EReal)) h_hstar
        refine le_trans this ?_
        rw [← EReal.coe_add, hφ_eq, inner_sub_left]
        exact_mod_cast (show (inner ℝ yb vb - tb) + (inner ℝ x vb - inner ℝ yb vb - φStar vb) ≤
          inner ℝ x vb - (tb + φStar vb) by linarith)
      have hlb : ((inner ℝ x vb - (tb + φStar vb) : ℝ) : EReal) ≤
          fenchelConj (fun v => h v + (φStar v : EReal)) x := by
        have := le_fenchelConj (fun v => h v + (φStar v : EReal)) vb x
        rw [hhb, ← EReal.coe_add, ← EReal.coe_sub, real_inner_comm x vb] at this
        exact this
      exact le_trans (iInf_le (fun y => fenchelConj h y + (φ (x - y) : EReal)) yb) (le_trans hsum hlb)
  exact le_antisymm hge hle

/-! ## Part 6: `C¹` Smoothness of Infimal Convolution `g □ φ` -/

private theorem infConv_smooth {n : ℕ} {φ φStar : Space n → ℝ} {gφ gφStar : Space n → Space n}
    (href : IsRefFun φ φStar gφ gφStar) {g : Space n → EReal} (hg : Gamma0 g) :
    ∃ F : Space n → ℝ,
      (∀ x, infConv g φ x = (F x : EReal)) ∧
      ContDiff ℝ 1 F ∧
      (∀ x, ∃ y : Space n, g y = ((F x - φ (x - y) : ℝ) : EReal) ∧
        HasGradientAt F (gφ (x - y)) x ∧
        (∀ x' : Space n, F x' ≤ F x + φ (x' - y) - φ (x - y))) := by
  have hgφ_cont : Continuous gφ := (ref_cont_gφ href).1
  obtain ⟨w0, c0, hw0⟩ := exists_affine_minorant hg
  have hg_min : ∀ y : Space n, ((inner ℝ w0 y - c0 : ℝ) : EReal) ≤ g y := fun y => by
    cases hgy : g y with
    | bot => exact absurd hgy (hg.1.1 y)
    | top => exact le_top
    | coe a =>
      have hv' : ((inner ℝ y w0 - a : ℝ) : EReal) ≤ (c0 : EReal) := by
        simpa [hgy, ← EReal.coe_sub] using le_trans (le_fenchelConj g y w0) hw0
      have hr : inner ℝ y w0 - a ≤ c0 := by exact_mod_cast hv'
      exact_mod_cast (by rw [real_inner_comm]; linarith)
  have hcoer_shift : ∀ (x : Space n) (M : ℝ),
      ∀ᶠ y in cocompact (Space n), (M : EReal) < g y + (φ (x - y) : EReal) := fun x M => by
    let C : ℝ := c0 + |inner ℝ w0 x|
    have h1 := tendsto_ereal_coe_atTop href.2.2.2.2.2.2.2.2 w0 C M
    have hshift : Tendsto (fun y : Space n => x - y) (cocompact (Space n)) (cocompact (Space n)) :=
      (Homeomorph.subLeft x).isClosedEmbedding.tendsto_cocompact
    filter_upwards [hshift.eventually h1] with y hy
    refine lt_of_lt_of_le hy ?_
    have hlin : φ (x - y) - inner ℝ (x - y) w0 - C ≤ inner ℝ w0 y - c0 + φ (x - y) := by
      rw [inner_sub_left, real_inner_comm w0 x, real_inner_comm w0 y]
      dsimp [C]; linarith [neg_abs_le (inner ℝ w0 x)]
    calc ((φ (x - y) - inner ℝ (x - y) w0 - C : ℝ) : EReal)
        ≤ ((inner ℝ w0 y - c0 + φ (x - y) : ℝ) : EReal) := by exact_mod_cast hlin
      _ = ((inner ℝ w0 y - c0 : ℝ) : EReal) + (φ (x - y) : EReal) := EReal.coe_add _ _
      _ ≤ g y + (φ (x - y) : EReal) := ereal_add_le_right (hg_min y)
  have hcoer_ball : ∀ (x0 : Space n) (M : ℝ),
      ∃ R : ℝ, ∀ x ∈ Metric.closedBall x0 1, ∀ y : Space n, R < ‖y‖ →
        (M : EReal) < g y + (φ (x - y) : EReal) := fun x0 M => by
    let C : ℝ := c0 + ‖w0‖ * (‖x0‖ + 1)
    let L : ℝ := ‖w0‖ + max M 0 + max C 0 + 2
    have h1 := (tendsto_atTop.mp href.2.2.2.2.2.2.2.2) L
    have h2 : ∀ᶠ u in cocompact (Space n), L ≤ φ u / ‖u‖ ∧ 1 < ‖u‖ :=
      h1.and (Filter.mem_of_superset (isCompact_closedBall (0 : Space n) 1).compl_mem_cocompact
        fun u hu => by simpa [Metric.mem_closedBall, dist_zero_right] using hu)
    obtain ⟨K, hKc, hKsub⟩ := mem_cocompact.mp h2
    obtain ⟨S, hS⟩ := hKc.isBounded.subset_closedBall (0 : Space n)
    refine ⟨max S 0 + ‖x0‖ + 1, fun x hx y hy => ?_⟩
    have hnx : ‖x‖ ≤ ‖x0‖ + 1 := by
      have hd : ‖x - x0‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
      have := norm_add_le (x - x0) x0
      linarith [show ‖x - x0 + x0‖ = ‖x‖ by simp]
    have hnu : S < ‖x - y‖ := by
      have := norm_sub_norm_le y x
      have hsym : ‖y - x‖ = ‖x - y‖ := norm_sub_rev y x
      linarith [le_max_left S 0]
    have hnotK : x - y ∉ K := fun hm => by
      have : ‖x - y‖ ≤ S := by simpa [Metric.mem_closedBall, dist_zero_right] using hS hm
      linarith
    obtain ⟨hφu, hnu1⟩ := hKsub hnotK
    have hnu_pos : 0 < ‖x - y‖ := by linarith
    have hφlb : L * ‖x - y‖ ≤ φ (x - y) := (le_div_iff₀ hnu_pos).mp hφu
    have hcs1 : inner ℝ w0 (x - y) ≤ ‖w0‖ * ‖x - y‖ := real_inner_le_norm w0 (x - y)
    have hcs2 : -inner ℝ w0 x ≤ ‖w0‖ * ‖x‖ := by
      have := real_inner_le_norm (-w0) x; simpa [inner_neg_left, norm_neg] using this
    have hinner : inner ℝ w0 y = inner ℝ w0 x - inner ℝ w0 (x - y) := by
      rw [inner_sub_right]; ring
    have hM : M ≤ max M 0 := le_max_left _ _
    have hC0 : C ≤ max C 0 := le_max_left _ _
    have hM0 : 0 ≤ max M 0 := le_max_right _ _
    have hC0' : 0 ≤ max C 0 := le_max_right _ _
    have hC_ge : c0 - inner ℝ w0 x ≤ C := by dsimp [C]; nlinarith [norm_nonneg w0]
    have hbound : M < inner ℝ w0 y - c0 + φ (x - y) := by dsimp [L] at hφlb; nlinarith
    calc (M : EReal)
        < ((inner ℝ w0 y - c0 + φ (x - y) : ℝ) : EReal) := by exact_mod_cast hbound
      _ = ((inner ℝ w0 y - c0 : ℝ) : EReal) + (φ (x - y) : EReal) := EReal.coe_add _ _
      _ ≤ g y + (φ (x - y) : EReal) := ereal_add_le_right (hg_min y)
  have hobj_ex : ∀ x : Space n, ∃ y : Space n,
      (∀ z : Space n, g y + (φ (x - y) : EReal) ≤ g z + (φ (x - z) : EReal)) ∧
      (∃ a : ℝ, g y = (a : EReal)) := fun x => by
    let ψ : Space n → EReal := fun y => g y + (φ (x - y) : EReal)
    have hprop : ProperEReal ψ := by
      refine ⟨fun y => ?_, ?_⟩
      · cases h : g y with
        | bot => exact absurd h (hg.1.1 y)
        | top => dsimp only [ψ]; rw [h, EReal.top_add_coe]; simp
        | coe a => dsimp only [ψ]; rw [h, ← EReal.coe_add]; exact EReal.coe_ne_bot _
      · obtain ⟨y1, hy1⟩ := hg.1.2
        cases h : g y1 with
        | bot => exact absurd h (hg.1.1 y1)
        | top => exact absurd h hy1
        | coe a => exact ⟨y1, by dsimp only [ψ]; rw [h, ← EReal.coe_add]; exact EReal.coe_ne_top _⟩
    have hlsc : LowerSemicontinuous ψ := by
      intro y b hb
      cases hgy : g y with
      | bot => exact absurd hgy (hg.1.1 y)
      | top =>
        cases b with
        | top => dsimp only [ψ] at hb; rw [hgy, EReal.top_add_coe] at hb; exact absurd hb (lt_irrefl _)
        | bot => exact Filter.Eventually.of_forall fun u => (by
            cases h : g u with
            | bot => exact absurd h (hg.1.1 u)
            | top => dsimp only [ψ]; rw [h, EReal.top_add_coe]; exact bot_lt_top
            | coe a => dsimp only [ψ]; rw [h, ← EReal.coe_add]; exact EReal.bot_lt_coe _)
        | coe r =>
          have h1 := (hg.2.2.isOpen_preimage ((r - φ (x - y) + 1 : ℝ) : EReal)).mem_nhds
            (show ((r - φ (x - y) + 1 : ℝ) : EReal) < g y by rw [hgy]; exact EReal.coe_lt_top _)
          have h2 : ∀ᶠ u in 𝓝 y, φ (x - y) - 1 < φ (x - u) :=
            ((href.1.continuous.comp (continuous_const.sub continuous_id)).tendsto y).eventually
              (Ioi_mem_nhds (show φ (x - y) - 1 < φ (x - y) by linarith))
          filter_upwards [h1, h2] with u hu1 hu2
          cases hgu : g u with
          | bot => exact absurd hgu (hg.1.1 u)
          | top => dsimp only [ψ]; rw [hgu, EReal.top_add_coe]; exact EReal.coe_lt_top _
          | coe a =>
            have ha : r - φ (x - y) + 1 < a := by
              change ((r - φ (x - y) + 1 : ℝ) : EReal) < g u at hu1
              rw [hgu] at hu1; exact_mod_cast hu1
            simp only [ψ, hgu, ← EReal.coe_add]
            exact_mod_cast (by linarith : r < a + φ (x - u))
      | coe a =>
        have hψy : ψ y = ((a + φ (x - y) : ℝ) : EReal) := by dsimp only [ψ]; rw [hgy, ← EReal.coe_add]
        rw [hψy] at hb
        obtain ⟨s, hbs, hsr⟩ := EReal.lt_iff_exists_real_btwn.mp hb
        have hsr' : s < a + φ (x - y) := by exact_mod_cast hsr
        let ε : ℝ := (a + φ (x - y) - s) / 2
        have hε : 0 < ε := by dsimp [ε]; linarith
        have h1 := (hg.2.2.isOpen_preimage ((a - ε : ℝ) : EReal)).mem_nhds
          (show ((a - ε : ℝ) : EReal) < g y by rw [hgy]; exact_mod_cast (by linarith))
        have h2 : ∀ᶠ u in 𝓝 y, φ (x - y) - ε < φ (x - u) :=
          ((href.1.continuous.comp (continuous_const.sub continuous_id)).tendsto y).eventually
            (Ioi_mem_nhds (show φ (x - y) - ε < φ (x - y) by linarith))
        filter_upwards [h1, h2] with u hu1 hu2
        refine lt_trans hbs ?_
        cases hgu : g u with
        | bot => exact absurd hgu (hg.1.1 u)
        | top => dsimp only [ψ]; rw [hgu, EReal.top_add_coe]; exact EReal.coe_lt_top _
        | coe d =>
          have hd : a - ε < d := by
            change ((a - ε : ℝ) : EReal) < g u at hu1
            rw [hgu] at hu1; exact_mod_cast hu1
          simp only [ψ, hgu, ← EReal.coe_add]
          exact_mod_cast (by dsimp [ε] at hd hu2; linarith : s < d + φ (x - u))
    obtain ⟨y0, hy0⟩ := exists_min_of_sublevel_compact hprop hlsc (hcoer_shift x)
    cases hgy0 : g y0 with
    | bot => exact absurd hgy0 (hg.1.1 y0)
    | top =>
      obtain ⟨y1, hy1⟩ := hg.1.2
      cases h : g y1 with
      | bot => exact absurd h (hg.1.1 y1)
      | top => exact absurd h hy1
      | coe a =>
        have := hy0 y1
        dsimp only [ψ] at this
        rw [hgy0, h, EReal.top_add_coe, ← EReal.coe_add] at this
        exact absurd this (not_le_of_gt (EReal.coe_lt_top _))
    | coe a => exact ⟨y0, hy0, a, hgy0⟩
  have hobj_uniq : ∀ (x y1 y2 : Space n),
      (∀ z, g y1 + (φ (x - y1) : EReal) ≤ g z + (φ (x - z) : EReal)) →
      (∀ z, g y2 + (φ (x - y2) : EReal) ≤ g z + (φ (x - z) : EReal)) →
      y1 = y2 := fun x y1 y2 h1 h2 => by
    by_contra hne
    obtain ⟨y0, hy0⟩ := hg.1.2
    have hfin : ∀ y, (∀ z, g y + (φ (x - y) : EReal) ≤ g z + (φ (x - z) : EReal)) →
        ∃ a : ℝ, g y = (a : EReal) := fun y hy => by
      cases h : g y with
      | bot => exact absurd h (hg.1.1 y)
      | top =>
        cases h0 : g y0 with
        | bot => exact absurd h0 (hg.1.1 y0)
        | top => exact absurd h0 hy0
        | coe a0 => exact absurd (hy y0) (by simp [h, h0, ← EReal.coe_add])
      | coe a => exact ⟨a, rfl⟩
    obtain ⟨a1, ha1⟩ := hfin y1 h1
    obtain ⟨a2, ha2⟩ := hfin y2 h2
    have heq : a1 + φ (x - y1) = a2 + φ (x - y2) := by
      have l1 := h1 y2; have l2 := h2 y1
      rw [ha1, ha2, ← EReal.coe_add, ← EReal.coe_add] at l1 l2
      have r1 : a1 + φ (x - y1) ≤ a2 + φ (x - y2) := by exact_mod_cast l1
      have r2 : a2 + φ (x - y2) ≤ a1 + φ (x - y1) := by exact_mod_cast l2
      linarith
    let ym : Space n := (1 / 2 : ℝ) • y1 + (1 / 2 : ℝ) • y2
    have hgm : g ym ≤ (((1 / 2) * a1 + (1 / 2) * a2 : ℝ) : EReal) := by
      have h0 := hg.2.1 y1 y2 a1 a2 (1 / 2) (by norm_num) (by norm_num) (by rw [ha1]) (by rw [ha2])
      have hpt : (1 - (1 / 2 : ℝ)) • y1 + (1 / 2 : ℝ) • y2 = ym := by dsimp [ym]; norm_num
      have hval : (1 - (1 / 2 : ℝ)) * a1 + (1 / 2 : ℝ) * a2 = (1 / 2) * a1 + (1 / 2) * a2 := by ring
      rwa [hpt, hval] at h0
    have hsub_eq : x - ym = (1 / 2 : ℝ) • (x - y1) + (1 / 2 : ℝ) • (x - y2) := by
      dsimp [ym]; module
    have hne' : x - y1 ≠ x - y2 := fun h => hne (by
      have := congrArg (fun u => x - u) h; simpa using this)
    have hφm : φ (x - ym) < (1 / 2 : ℝ) * φ (x - y1) + (1 / 2 : ℝ) * φ (x - y2) := by
      rw [hsub_eq]
      exact href.2.2.2.2.2.2.1.2 (Set.mem_univ _) (Set.mem_univ _) hne'
        (by norm_num) (by norm_num) (by norm_num)
    have hlt_obj : g ym + (φ (x - ym) : EReal) < ((a1 + φ (x - y1) : ℝ) : EReal) := by
      have h1' := ereal_add_le_right (c := (φ (x - ym) : EReal)) hgm
      rw [← EReal.coe_add] at h1'
      refine lt_of_le_of_lt h1' ?_
      exact_mod_cast (by linarith : (1 / 2) * a1 + (1 / 2) * a2 + φ (x - ym) < a1 + φ (x - y1))
    have hge_obj := h1 ym
    rw [ha1, ← EReal.coe_add] at hge_obj
    exact not_lt_of_ge hge_obj hlt_obj
  obtain ⟨yOpt, hyOpt_min, hyOpt_fin⟩ : ∃ yOpt : Space n → Space n,
      (∀ x z, g (yOpt x) + (φ (x - yOpt x) : EReal) ≤ g z + (φ (x - z) : EReal)) ∧
      (∀ x, ∃ a : ℝ, g (yOpt x) = (a : EReal)) :=
    ⟨fun x => Classical.choose (hobj_ex x),
     fun x => (Classical.choose_spec (hobj_ex x)).1,
     fun x => (Classical.choose_spec (hobj_ex x)).2⟩
  obtain ⟨aOpt, haOpt⟩ : ∃ aOpt : Space n → ℝ, ∀ x, g (yOpt x) = (aOpt x : EReal) :=
    ⟨fun x => Classical.choose (hyOpt_fin x), fun x => Classical.choose_spec (hyOpt_fin x)⟩
  let F : Space n → ℝ := fun x => aOpt x + φ (x - yOpt x)
  have hF_eq : ∀ x, infConv g φ x = (F x : EReal) := fun x => by
    refine le_antisymm ?_ ?_
    · exact le_trans (iInf_le _ (yOpt x)) (by simp [haOpt x, F, ← EReal.coe_add])
    · refine le_iInf fun z => ?_
      have := hyOpt_min x z
      simpa [haOpt x, F, ← EReal.coe_add] using this
  have hF_upper : ∀ x x', F x' ≤ F x + φ (x' - yOpt x) - φ (x - yOpt x) := fun x x' => by
    have hle := hyOpt_min x' (yOpt x)
    rw [haOpt x', haOpt x, ← EReal.coe_add, ← EReal.coe_add] at hle
    have hr : F x' ≤ aOpt x + φ (x' - yOpt x) := by exact_mod_cast hle
    dsimp [F]; linarith
  have hF_lower : ∀ x x', F x' - F x ≥ φ (x' - yOpt x') - φ (x - yOpt x') := fun x x' => by
    have := hF_upper x' x; linarith
  have hyOpt_cont : Continuous yOpt := by
    rw [continuous_iff_seqContinuous]
    intro xs x0 hxs
    let M : ℝ := F x0 + 1
    have hFx_bdd : ∀ᶠ k in atTop, F (xs k) ≤ M := by
      have hup : Tendsto (fun k => F x0 + φ (xs k - yOpt x0) - φ (x0 - yOpt x0)) atTop (𝓝 (F x0)) := by
        have hc : Continuous (fun z : Space n => φ (z - yOpt x0)) :=
          href.1.continuous.comp (continuous_id.sub continuous_const)
        simpa using ((hc.tendsto x0).comp hxs).const_add (F x0) |>.sub_const (φ (x0 - yOpt x0))
      filter_upwards [hup.eventually (Iio_mem_nhds (show F x0 < M by change F x0 < F x0 + 1; linarith))] with k hk
      exact le_trans (hF_upper x0 (xs k)) (le_of_lt hk)
    obtain ⟨R, hR⟩ := hcoer_ball x0 M
    have hmem_ball : ∀ᶠ k in atTop, yOpt (xs k) ∈ Metric.closedBall (0 : Space n) R := by
      filter_upwards [hxs.eventually (Metric.closedBall_mem_nhds x0 (by norm_num : (0 : ℝ) < 1)),
        hFx_bdd] with k hk1 hk2
      by_contra hnot
      have hgt : R < ‖yOpt (xs k)‖ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hnot
      have hlt := hR (xs k) hk1 (yOpt (xs k)) hgt
      have : g (yOpt (xs k)) + (φ (xs k - yOpt (xs k)) : EReal) = (F (xs k) : EReal) := by
        simp [haOpt, F, ← EReal.coe_add]
      rw [this] at hlt
      exact not_lt_of_ge (by exact_mod_cast hk2 : (F (xs k) : EReal) ≤ (M : EReal)) hlt
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    have hns_ball : ∀ᶠ k in atTop, yOpt (xs (ns k)) ∈ Metric.closedBall (0 : Space n) R :=
      hns.eventually hmem_ball
    obtain ⟨k0, hk0⟩ := hns_ball.exists_forall_of_atTop
    let tail : ℕ → Space n := fun k => yOpt (xs (ns (k + k0)))
    have htail_mem : ∀ k, tail k ∈ Metric.closedBall (0 : Space n) R := fun k =>
      hk0 (k + k0) (Nat.le_add_left k0 k)
    obtain ⟨ystar, _, φs, hφs, hconv⟩ := (isCompact_closedBall (0 : Space n) R).tendsto_subseq htail_mem
    have hxs_sub : Tendsto (fun k => xs (ns (φs k + k0))) atTop (𝓝 x0) :=
      hxs.comp (hns.comp ((tendsto_add_atTop_nat k0).comp hφs.tendsto_atTop))
    have hmin_star : ∀ z : Space n,
        g ystar + (φ (x0 - ystar) : EReal) ≤ g z + (φ (x0 - z) : EReal) := fun z => by
      have hup_z : ∀ k, g (tail (φs k)) + (φ (xs (ns (φs k + k0)) - tail (φs k)) : EReal) ≤
          g z + (φ (xs (ns (φs k + k0)) - z) : EReal) := fun k => hyOpt_min _ z
      cases hgz : g z with
      | bot => exact absurd hgz (hg.1.1 z)
      | top => simp
      | coe az =>
        have hrhs : Tendsto (fun k => az + φ (xs (ns (φs k + k0)) - z)) atTop
            (𝓝 (az + φ (x0 - z))) :=
          ((href.1.continuous.comp (continuous_id.sub continuous_const)).tendsto x0).comp hxs_sub
            |>.const_add az
        have hle_star : g ystar + (φ (x0 - ystar) : EReal) ≤ ((az + φ (x0 - z) : ℝ) : EReal) := by
          by_contra hgt; push Not at hgt
          obtain ⟨s, hs1, hs2⟩ := EReal.lt_iff_exists_real_btwn.mp hgt
          have hs1' : az + φ (x0 - z) < s := by exact_mod_cast hs1
          let ε : ℝ := (s - (az + φ (x0 - z))) / 2
          have hε : 0 < ε := by dsimp [ε]; linarith
          have hg_ev : ∀ᶠ k in atTop, ((s - φ (x0 - ystar) - ε / 4 : ℝ) : EReal) < g (tail (φs k)) := by
            have hlt_y : ((s - φ (x0 - ystar) - ε / 4 : ℝ) : EReal) < g ystar := by
              cases hgs : g ystar with
              | bot => exact absurd hgs (hg.1.1 ystar)
              | top => exact EReal.coe_lt_top _
              | coe as =>
                rw [hgs, ← EReal.coe_add] at hs2
                have hs2' : s < as + φ (x0 - ystar) := by exact_mod_cast hs2
                exact_mod_cast (by linarith)
            exact hconv.eventually ((hg.2.2.isOpen_preimage _).mem_nhds hlt_y)
          have hφ_ev : ∀ᶠ k in atTop, φ (x0 - ystar) - ε / 4 < φ (xs (ns (φs k + k0)) - tail (φs k)) :=
            ((href.1.continuous.tendsto (x0 - ystar)).comp (hxs_sub.sub hconv)).eventually
              (Ioi_mem_nhds (by linarith))
          have hr_ev : ∀ᶠ k in atTop, az + φ (xs (ns (φs k + k0)) - z) < az + φ (x0 - z) + ε / 2 :=
            hrhs.eventually (Iio_mem_nhds (by linarith))
          obtain ⟨k, hk1, hk2, hk3⟩ := (hg_ev.and (hφ_ev.and hr_ev)).exists
          have hlb_k : ((s - ε / 2 : ℝ) : EReal) <
              g (tail (φs k)) + (φ (xs (ns (φs k + k0)) - tail (φs k)) : EReal) := by
            cases hgt_k : g (tail (φs k)) with
            | bot => exact absurd hgt_k (hg.1.1 _)
            | top => rw [EReal.top_add_coe]; exact EReal.coe_lt_top _
            | coe ak =>
              rw [hgt_k] at hk1
              have hak : s - φ (x0 - ystar) - ε / 4 < ak := by exact_mod_cast hk1
              rw [← EReal.coe_add]
              exact_mod_cast (by linarith : s - ε / 2 < ak + φ (xs (ns (φs k + k0)) - tail (φs k)))
          have hup_k : g (tail (φs k)) + (φ (xs (ns (φs k + k0)) - tail (φs k)) : EReal) ≤
              ((az + φ (xs (ns (φs k + k0)) - z) : ℝ) : EReal) := by
            simpa [hgz, ← EReal.coe_add] using hup_z k
          have hbad : s - ε / 2 < az + φ (xs (ns (φs k + k0)) - z) := by
            exact_mod_cast lt_of_lt_of_le hlb_k hup_k
          dsimp [ε] at hbad hk3; linarith
        simpa [hgz, ← EReal.coe_add] using hle_star
    have hystar_eq : ystar = yOpt x0 := hobj_uniq x0 ystar (yOpt x0) hmin_star (hyOpt_min x0)
    rw [hystar_eq] at hconv
    exact ⟨fun k => φs k + k0, hconv⟩
  have hF_grad : ∀ x : Space n, HasGradientAt F (gφ (x - yOpt x)) x := fun x => by
    rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    have hg_d := hasGradientAt_iff_hasFDerivAt.mp (href.2.2.1 (x - yOpt x))
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff] at hg_d
    have hup_ev : ∀ᶠ h in 𝓝 (0 : Space n),
        F (x + h) - F x - inner ℝ (gφ (x - yOpt x)) h ≤ ε * ‖h‖ := by
      filter_upwards [hg_d hε] with h hh
      have h1 : F (x + h) - F x ≤ φ (x + h - yOpt x) - φ (x - yOpt x) := by
        have := hF_upper x (x + h); linarith
      have hpt : x + h - yOpt x = (x - yOpt x) + h := by abel
      rw [hpt] at h1
      have h2 : |φ ((x - yOpt x) + h) - φ (x - yOpt x) - inner ℝ (gφ (x - yOpt x)) h| ≤ ε * ‖h‖ := by
        simpa [Real.norm_eq_abs, InnerProductSpace.toDual_apply_apply] using hh
      linarith [(abs_le.mp h2).2]
    have hlo_ev : ∀ᶠ h in 𝓝 (0 : Space n),
        -(ε * ‖h‖) ≤ F (x + h) - F x - inner ℝ (gφ (x - yOpt x)) h := by
      have hball : ∀ᶠ h in 𝓝 (0 : Space n),
          ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖gφ (x + t • h - yOpt (x + h)) - gφ (x - yOpt x)‖ ≤ ε := by
        let G : Space n × ℝ → Space n := fun q => gφ (x + q.2 • q.1 - yOpt (x + q.1))
        have hG_cont : Continuous G :=
          hgφ_cont.comp ((continuous_const.add (continuous_snd.smul continuous_fst)).sub
            (hyOpt_cont.comp (continuous_const.add continuous_fst)))
        have hK : IsCompact (Metric.closedBall (0 : Space n) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
          (isCompact_closedBall (0 : Space n) 1).prod isCompact_Icc
        have huc := hK.uniformContinuousOn_of_continuous hG_cont.continuousOn
        obtain ⟨δ, hδ, hδb⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
        filter_upwards [Metric.ball_mem_nhds (0 : Space n) (lt_min hδ (by norm_num : (0 : ℝ) < 1))] with h hh t ht
        have hnh : ‖h‖ < min δ 1 := by simpa [Metric.mem_ball, dist_zero_right] using hh
        have hm1 : (h, t) ∈ Metric.closedBall (0 : Space n) 1 ×ˢ Set.Icc (0 : ℝ) 1 :=
          ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact (lt_of_lt_of_le hnh (min_le_right _ _)).le, ht⟩
        have hm0 : ((0 : Space n), t) ∈ Metric.closedBall (0 : Space n) 1 ×ˢ Set.Icc (0 : ℝ) 1 :=
          ⟨Metric.mem_closedBall_self (by norm_num), ht⟩
        have hdist : dist (h, t) ((0 : Space n), t) < δ := by
          rw [Prod.dist_eq, dist_zero_right, dist_self, max_eq_left (norm_nonneg h)]
          exact lt_of_lt_of_le hnh (min_le_left _ _)
        have hres := hδb (h, t) hm1 ((0 : Space n), t) hm0 hdist
        rw [dist_eq_norm] at hres
        simpa [G] using hres.le
      filter_upwards [hball] with h hh
      have hlow : φ (x + h - yOpt (x + h)) - φ (x - yOpt (x + h)) ≤ F (x + h) - F x := by
        have := hF_lower x (x + h); linarith
      let γ : ℝ → ℝ := fun t => φ (x + t • h - yOpt (x + h))
      have hγ : ∀ t : ℝ, HasDerivAt γ (inner ℝ (gφ (x + t • h - yOpt (x + h))) h) t := fun t => by
        rw [hasDerivAt_iff_isLittleO_nhds_zero]
        have hgx := hasGradientAt_iff_hasFDerivAt.mp (href.2.2.1 (x + t • h - yOpt (x + h)))
        rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hgx
        have hsm : Asymptotics.IsLittleO (𝓝 (0 : ℝ))
            (fun u : ℝ => φ ((x + t • h - yOpt (x + h)) + u • h) -
              φ (x + t • h - yOpt (x + h)) - inner ℝ (gφ (x + t • h - yOpt (x + h))) (u • h))
            (fun u : ℝ => u • h) :=
          hgx.comp_tendsto (by
            have hc : Continuous (fun u : ℝ => u • h) := continuous_id.smul continuous_const
            simpa using hc.tendsto 0)
        rw [Asymptotics.isLittleO_iff] at hsm ⊢
        intro c hc
        by_cases hh0 : h = 0
        · filter_upwards with u
          simp only [γ, hh0, smul_zero, add_zero, sub_self, inner_zero_right, norm_zero]
          positivity
        · have hnp : 0 < ‖h‖ := norm_pos_iff.mpr hh0
          filter_upwards [hsm (div_pos hc hnp)] with u hu
          have h1 : ‖φ ((x + t • h - yOpt (x + h)) + u • h) - φ (x + t • h - yOpt (x + h)) -
              u * inner ℝ (gφ (x + t • h - yOpt (x + h))) h‖ ≤ c / ‖h‖ * ‖u • h‖ := by
            simpa [InnerProductSpace.toDual_apply_apply, real_inner_smul_right] using hu
          have h2 : c / ‖h‖ * ‖u • h‖ = c * ‖u‖ := by rw [norm_smul]; field_simp [hnp.ne']
          have hpt : (x + t • h - yOpt (x + h)) + u • h = x + (t + u) • h - yOpt (x + h) := by module
          rw [hpt, h2] at h1
          simpa [γ, smul_eq_mul] using h1
      obtain ⟨t, ht, hmv⟩ := exists_hasDerivAt_eq_slope γ
        (fun s => inner ℝ (gφ (x + s • h - yOpt (x + h))) h)
        (by norm_num : (0 : ℝ) < 1)
        (fun s _ => (hγ s).continuousAt.continuousWithinAt)
        (fun s _ => hγ s)
      have hdiff : φ (x + h - yOpt (x + h)) - φ (x - yOpt (x + h)) =
          inner ℝ (gφ (x + t • h - yOpt (x + h))) h := by
        simpa [γ] using hmv.symm
      have hcs : -(ε * ‖h‖) ≤
          inner ℝ (gφ (x + t • h - yOpt (x + h)) - gφ (x - yOpt x)) h := by
        have h1 := abs_real_inner_le_norm (gφ (x + t • h - yOpt (x + h)) - gφ (x - yOpt x)) h
        have h2 := hh t ⟨ht.1.le, ht.2.le⟩
        have h3 : ‖gφ (x + t • h - yOpt (x + h)) - gφ (x - yOpt x)‖ * ‖h‖ ≤ ε * ‖h‖ :=
          mul_le_mul_of_nonneg_right h2 (norm_nonneg h)
        linarith [(abs_le.mp h1).1]
      rw [inner_sub_left] at hcs
      linarith
    filter_upwards [hup_ev, hlo_ev] with h hup hlo
    simpa [Real.norm_eq_abs, InnerProductSpace.toDual_apply_apply] using abs_le.mpr ⟨hlo, hup⟩
  have hF_cd : ContDiff ℝ 1 F := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun x => (hasGradientAt_iff_hasFDerivAt.mp (hF_grad x)).differentiableAt, ?_⟩
    have hf_eq : fderiv ℝ F = fun x => InnerProductSpace.toDual ℝ (Space n) (gφ (x - yOpt x)) := by
      funext x; exact (hasGradientAt_iff_hasFDerivAt.mp (hF_grad x)).fderiv
    rw [hf_eq]
    exact (InnerProductSpace.toDual ℝ (Space n)).continuous.comp
      (hgφ_cont.comp (continuous_id.sub hyOpt_cont))
  refine ⟨F, hF_eq, hF_cd, fun x => ⟨yOpt x, ?_, hF_grad x, hF_upper x⟩⟩
  rw [haOpt x]; dsimp [F]; congr 1; ring

/-! ## Part 7: Main Duality Theorem (`thm:anisotropic_smoothness`) -/

private theorem hasGradientAt_neg {n : ℕ} {F : Space n → ℝ} {g x : Space n}
    (h : HasGradientAt F g x) : HasGradientAt (fun z => -F z) (-g) x := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero] at h ⊢
  refine h.neg_left.congr_left fun u => ?_
  rw [map_neg, neg_apply, InnerProductSpace.toDual_apply_apply]
  ring

private theorem thm_aniso_smoothness {n : ℕ}
    (φ φStar : Space n → ℝ) (gφ gφStar : Space n → Space n)
    (href : IsRefFun φ φStar gφ gφStar) (f : Space n → EReal) (hf : Gamma0 f) :
    let Φ : Space n → Space n → ℝ := fun x y => - φ (x - y)
    (AnisoSmooth f φ gφStar ↔ leftConvex Φ (fun x => - f x)) ∧
    (leftConvex Φ (fun x => - f x) ↔ BregmanStrong (fenchelConj f) φStar) ∧
    (BregmanStrong (fenchelConj f) φStar ↔ ∃ g : Space n → EReal, Gamma0 g ∧ f = infConv g φ) := by
  intro Φ
  have hφ_conv : ConvexOn ℝ Set.univ φ := (ref_convex href).1
  have hφ_star_fin : ∀ v, fenchelConj (fun u => (φ u : EReal)) v ≠ ⊤ := fun v => by
    rw [← href.2.2.2.2.2.2.2.1 v]; exact EReal.coe_ne_top _
  have h_env_eq : ∀ g : Space n → EReal,
      rightConj Φ g = fun x => - infConv g φ x := fun g => by
    funext x
    change (⨆ y, ((-φ (x - y) : ℝ) : EReal) - g y) = - ⨅ y, g y + (φ (x - y) : EReal)
    rw [show - ⨅ y, g y + (φ (x - y) : EReal) = ((0 : ℝ) : EReal) - ⨅ y, g y + (φ (x - y) : EReal) by
      simp]
    rw [ereal_coe_sub_iInf]
    refine iSup_congr fun y => ?_
    cases hgy : g y with
    | bot => simp
    | top => simp
    | coe a =>
      rw [← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_sub]
      congr 1; ring
  have h_ab : AnisoSmooth f φ gφStar → leftConvex Φ (fun x => - f x) := by
    rintro ⟨F, hFeq, hFcd, _, hFweak_neg⟩
    refine ((lemma_2_5 Φ (fun x => - f x)).1.mpr ?_)
    funext x
    let gx : Space n := (InnerProductSpace.toDual ℝ (Space n)).symm (fderiv ℝ F x)
    have hgrad_x : HasGradientAt F gx x := by
      rw [hasGradientAt_iff_hasFDerivAt, LinearIsometryEquiv.apply_symm_apply]
      exact (hFcd.differentiable (by norm_num) x).hasFDerivAt
    let yx : Space n := x - gφStar gx
    have hneg_grad : HasGradientAt (fun z => -F z) (-gx) x := hasGradientAt_neg hgrad_x
    have hsub : ∀ z : Space n, F z ≤ F x + φ (z - yx) - φ (x - yx) := fun z => by
      have := hFweak_neg z x (-gx) hneg_grad
      simp only [neg_neg] at this
      have h1 : z - x + gφStar gx = z - yx := by dsimp [yx]; abel
      have h2 : gφStar gx = x - yx := by dsimp [yx]; abel
      rw [h1, h2] at this; linarith
    have hle_b : rightConj Φ (leftConj Φ (fun z => - f z)) x ≤ - f x := by
      refine iSup_le fun y => ?_
      have hy : (Φ x y : EReal) - (- f x) ≤ leftConj Φ (fun z => - f z) y :=
        le_iSup (fun z => (Φ z y : EReal) - (- f z)) x
      dsimp only [Φ] at hy ⊢
      rw [hFeq x] at hy ⊢
      cases hl : leftConj Φ (fun z => - f z) y with
      | bot => rw [hl] at hy; simp [← EReal.coe_neg, ← EReal.coe_sub] at hy
      | top => simp
      | coe b =>
        rw [hl] at hy
        rw [← EReal.coe_neg, ← EReal.coe_sub] at hy
        have hr : -φ (x - y) - (-F x) ≤ b := by exact_mod_cast hy
        rw [← EReal.coe_neg, ← EReal.coe_sub]
        exact_mod_cast (by linarith : -φ (x - y) - b ≤ -F x)
    have hleft_yx : leftConj Φ (fun z => - f z) yx ≤ ((-φ (x - yx) + F x : ℝ) : EReal) := by
      refine iSup_le fun z => ?_
      dsimp only [Φ]
      rw [hFeq z, ← EReal.coe_neg, ← EReal.coe_sub]
      have hz := hsub z
      exact_mod_cast (by linarith : -φ (z - yx) - (-F z) ≤ -φ (x - yx) + F x)
    have hge_b : - f x ≤ rightConj Φ (leftConj Φ (fun z => - f z)) x := by
      refine le_trans ?_ (le_iSup (fun y => (Φ x y : EReal) - leftConj Φ (fun z => - f z) y) yx)
      refine le_trans ?_ (EReal.sub_le_sub le_rfl hleft_yx)
      dsimp only [Φ]
      rw [hFeq x, ← EReal.coe_neg, ← EReal.coe_sub]
      exact_mod_cast (by linarith : -F x ≤ -φ (x - yx) - (-φ (x - yx) + F x))
    exact le_antisymm hle_b hge_b
  have h_bd : leftConvex Φ (fun x => - f x) → ∃ g : Space n → EReal, Gamma0 g ∧ f = infConv g φ := by
    intro hlc
    have hbiconj := (lemma_2_5 Φ (fun x => - f x)).1.mp hlc
    let g : Space n → EReal := leftConj Φ (fun x => - f x)
    have hfeq : f = infConv g φ := by
      have := congrArg (fun k : Space n → EReal => fun x => - k x) hbiconj
      have hrw := h_env_eq g
      funext x
      have hx := congrFun this x
      rw [hrw] at hx
      simpa [g] using hx.symm
    have hg_eq : g = fenchelConj (fun v => fenchelConj f v - (φStar v : EReal)) := by
      funext y
      have hhu := hiriart_urruty f φ hf hφ_star_fin y
      have hstar : (fun v => fenchelConj f v - fenchelConj (fun u => (φ u : EReal)) v) =
          (fun v => fenchelConj f v - (φStar v : EReal)) := by
        funext v; rw [href.2.2.2.2.2.2.2.1 v]
      rw [hstar] at hhu
      rw [← hhu]
      change (⨆ x, ((-φ (x - y) : ℝ) : EReal) - (- f x)) = ⨆ z, f (y - z) - (φ (-z) : EReal)
      refine Eq.trans ?_ (Equiv.iSup_comp (Equiv.subLeft y) (g := fun z => f (y - z) - (φ (-z) : EReal)))
      refine iSup_congr fun x => ?_
      have h1 : y - (Equiv.subLeft y) x = x := by change y - (y - x) = x; abel
      have h2 : -(Equiv.subLeft y) x = x - y := by change -(y - x) = x - y; abel
      rw [h1, h2]
      cases hfx : f x with
      | bot => simp
      | top => simp
      | coe a =>
        rw [← EReal.coe_neg, ← EReal.coe_sub, ← EReal.coe_sub]
        congr 1; ring
    have hg_prop : ProperEReal g := by
      refine ⟨fun y => ?_, ?_⟩
      · obtain ⟨x0, hx0⟩ := hf.1.2
        cases hfx : f x0 with
        | bot => exact absurd hfx (hf.1.1 x0)
        | top => exact absurd hfx hx0
        | coe a =>
          intro hbot
          have hle : ((-φ (x0 - y) + a : ℝ) : EReal) ≤ g y := by
            have := le_iSup (fun x => ((-φ (x - y) : ℝ) : EReal) - (- f x)) x0
            have hval : ((-φ (x0 - y) : ℝ) : EReal) - (- f x0) = ((-φ (x0 - y) + a : ℝ) : EReal) := by
              rw [hfx, ← EReal.coe_neg, ← EReal.coe_sub]; congr 1; ring
            rw [hval] at this
            exact this
          rw [hbot] at hle; exact not_le_of_gt (EReal.bot_lt_coe _) hle
      · obtain ⟨x0, hx0⟩ := hf.1.2
        cases hfx : f x0 with
        | bot => exact absurd hfx (hf.1.1 x0)
        | top => exact absurd hfx hx0
        | coe a =>
          have hlt : infConv g φ x0 < ((a + 1 : ℝ) : EReal) := by
            rw [← hfeq, hfx]; exact_mod_cast (by linarith : a < a + 1)
          unfold infConv at hlt
          obtain ⟨y0, hy0⟩ := iInf_lt_iff.mp hlt
          exact ⟨y0, fun htop => by simp [htop] at hy0⟩
    have hg_cl := fenchelConj_convex_lsc (fun v => fenchelConj f v - (φStar v : EReal))
    rw [← hg_eq] at hg_cl
    exact ⟨g, ⟨hg_prop, hg_cl.1, hg_cl.2⟩, hfeq⟩
  have h_dc : (∃ g : Space n → EReal, Gamma0 g ∧ f = infConv g φ) →
      BregmanStrong (fenchelConj f) φStar := by
    rintro ⟨g, hg, rfl⟩
    have hconj : ∀ v : Space n, fenchelConj (infConv g φ) v = fenchelConj g v + (φStar v : EReal) := by
      intro v
      refine le_antisymm ?_ ?_
      · refine iSup_le fun x => ?_
        rw [show ((inner ℝ x v : ℝ) : EReal) - infConv g φ x =
            ⨆ y, ((inner ℝ x v : ℝ) : EReal) - (g y + (φ (x - y) : EReal)) from
          ereal_coe_sub_iInf _ _]
        refine iSup_le fun y => ?_
        cases hgy : g y with
        | bot => exact absurd hgy (hg.1.1 y)
        | top => simp
        | coe a =>
          have h1 : ((inner ℝ y v - a : ℝ) : EReal) ≤ fenchelConj g v := by
            have := le_fenchelConj g y v
            rwa [hgy, ← EReal.coe_sub] at this
          have h2 : inner ℝ (x - y) v - φ (x - y) ≤ φStar v := by
            linarith [(ref_fenchel_young href).1 (x - y) v]
          have hlin : inner ℝ x v - (a + φ (x - y)) =
              (inner ℝ y v - a) + (inner ℝ (x - y) v - φ (x - y)) := by
            rw [inner_sub_left]; ring
          calc ((inner ℝ x v : ℝ) : EReal) - ((a : EReal) + (φ (x - y) : EReal))
              = ((inner ℝ y v - a : ℝ) : EReal) + ((inner ℝ (x - y) v - φ (x - y) : ℝ) : EReal) := by
                rw [← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_add, hlin]
            _ ≤ fenchelConj g v + (φStar v : EReal) :=
                add_le_add h1 (by exact_mod_cast h2)
      · have hle_sub : ∀ y z : Space n,
            (((inner ℝ y v : ℝ) : EReal) - g y) + ((inner ℝ z v - φ z : ℝ) : EReal) ≤
            fenchelConj (infConv g φ) v := fun y z => by
          cases hgy : g y with
          | bot => exact absurd hgy (hg.1.1 y)
          | top => simp
          | coe a =>
            have hx := le_fenchelConj (infConv g φ) (y + z) v
            have hi := iInf_le (fun y' => g y' + (φ (y + z - y') : EReal)) y
            have hs := EReal.sub_le_sub (le_refl ((inner ℝ (y + z) v : ℝ) : EReal)) hi
            have hlin : inner ℝ (y + z) v - (a + φ z) = (inner ℝ y v - a) + (inner ℝ z v - φ z) := by
              rw [inner_add_left]; ring
            refine le_trans ?_ (le_trans hs hx)
            simp [hgy, ← EReal.coe_add, ← EReal.coe_sub, hlin]
        have hB : (⨆ z : Space n, ((inner ℝ z v - φ z : ℝ) : EReal)) = (φStar v : EReal) := by
          rw [href.2.2.2.2.2.2.2.1 v]
          exact iSup_congr fun z => by rw [EReal.coe_sub]
        have h_sup_add : fenchelConj g v + (φStar v : EReal) ≤
            ⨆ y : Space n, ⨆ z : Space n,
              (((inner ℝ y v : ℝ) : EReal) - g y) + ((inner ℝ z v - φ z : ℝ) : EReal) := by
          rw [← hB]
          refine le_of_forall_lt fun r hr => ?_
          cases hA : fenchelConj g v with
          | bot => exact absurd hA (fenchelConj_ne_bot hg.1 v)
          | top =>
            rw [hA, hB] at hr
            cases hr_c : r with
            | top => rw [hr_c] at hr; exact absurd hr (not_lt_of_ge le_top)
            | bot =>
              obtain ⟨y0, hy0⟩ := hg.1.2
              cases hgy0 : g y0 with
              | bot => exact absurd hgy0 (hg.1.1 y0)
              | top => exact absurd hgy0 hy0
              | coe a0 =>
                refine lt_of_lt_of_le (EReal.bot_lt_coe (inner ℝ y0 v - a0 + (inner ℝ 0 v - φ 0))) ?_
                have hle0 : (((inner ℝ y0 v : ℝ) : EReal) - g y0) + ((inner ℝ 0 v - φ 0 : ℝ) : EReal) ≤
                    ⨆ y : Space n, ⨆ z : Space n,
                      (((inner ℝ y v : ℝ) : EReal) - g y) + ((inner ℝ z v - φ z : ℝ) : EReal) :=
                  le_trans (le_iSup (fun z : Space n =>
                    (((inner ℝ y0 v : ℝ) : EReal) - g y0) + ((inner ℝ z v - φ z : ℝ) : EReal)) 0)
                    (le_iSup (fun y : Space n => ⨆ z : Space n,
                      (((inner ℝ y v : ℝ) : EReal) - g y) + ((inner ℝ z v - φ z : ℝ) : EReal)) y0)
                rwa [hgy0, ← EReal.coe_sub, ← EReal.coe_add] at hle0
            | coe a =>
              have hlt : ((a - (inner ℝ 0 v - φ 0) : ℝ) : EReal) <
                  ⨆ y, ((inner ℝ y v : ℝ) : EReal) - g y := by
                change ((a - (inner ℝ 0 v - φ 0) : ℝ) : EReal) < fenchelConj g v
                rw [hA]; exact EReal.coe_lt_top _
              obtain ⟨y0, hy0⟩ := lt_iSup_iff.mp hlt
              refine lt_of_lt_of_le ?_ (le_trans (le_iSup (fun z : Space n =>
                (((inner ℝ y0 v : ℝ) : EReal) - g y0) + ((inner ℝ z v - φ z : ℝ) : EReal)) 0)
                (le_iSup (fun y : Space n => ⨆ z : Space n,
                  (((inner ℝ y v : ℝ) : EReal) - g y) + ((inner ℝ z v - φ z : ℝ) : EReal)) y0))
              cases hgy0 : g y0 with
              | bot => exact absurd hgy0 (hg.1.1 y0)
              | top => rw [hgy0] at hy0; simp at hy0
              | coe b0 =>
                rw [hgy0, ← EReal.coe_sub] at hy0
                have hb : a - (inner ℝ 0 v - φ 0) < inner ℝ y0 v - b0 := by exact_mod_cast hy0
                rw [← EReal.coe_sub, ← EReal.coe_add]
                exact_mod_cast (by linarith : a < (inner ℝ y0 v - b0) + (inner ℝ 0 v - φ 0))
          | coe a =>
            rw [hA, hB, ← EReal.coe_add] at hr
            cases hr_c : r with
            | top => rw [hr_c] at hr; exact absurd hr (not_lt_of_ge le_top)
            | bot =>
              obtain ⟨y0, hy0⟩ := hg.1.2
              cases hgy0 : g y0 with
              | bot => exact absurd hgy0 (hg.1.1 y0)
              | top => exact absurd hgy0 hy0
              | coe a0 =>
                refine lt_of_lt_of_le (EReal.bot_lt_coe (inner ℝ y0 v - a0 + (inner ℝ 0 v - φ 0))) ?_
                have hle0 : (((inner ℝ y0 v : ℝ) : EReal) - g y0) + ((inner ℝ 0 v - φ 0 : ℝ) : EReal) ≤
                    ⨆ y : Space n, ⨆ z : Space n,
                      (((inner ℝ y v : ℝ) : EReal) - g y) + ((inner ℝ z v - φ z : ℝ) : EReal) :=
                  le_trans (le_iSup (fun z : Space n =>
                    (((inner ℝ y0 v : ℝ) : EReal) - g y0) + ((inner ℝ z v - φ z : ℝ) : EReal)) 0)
                    (le_iSup (fun y : Space n => ⨆ z : Space n,
                      (((inner ℝ y v : ℝ) : EReal) - g y) + ((inner ℝ z v - φ z : ℝ) : EReal)) y0)
                rwa [hgy0, ← EReal.coe_sub, ← EReal.coe_add] at hle0
            | coe s =>
              rw [hr_c] at hr
              have hs : s < a + φStar v := by exact_mod_cast hr
              let ε : ℝ := (a + φStar v - s) / 3
              have hε : 0 < ε := by dsimp [ε]; linarith
              obtain ⟨y0, hy0⟩ := lt_iSup_iff.mp (show ((a - ε : ℝ) : EReal) <
                  ⨆ y, ((inner ℝ y v : ℝ) : EReal) - g y by
                change ((a - ε : ℝ) : EReal) < fenchelConj g v
                rw [hA]; exact_mod_cast (by linarith))
              obtain ⟨z0, hz0⟩ := lt_iSup_iff.mp (show ((φStar v - ε : ℝ) : EReal) <
                  ⨆ z, ((inner ℝ z v - φ z : ℝ) : EReal) by rw [hB]; exact_mod_cast (by linarith))
              refine lt_of_lt_of_le ?_ (le_iSup_of_le y0 (le_iSup_of_le z0 le_rfl))
              have hadd_lt := EReal.add_lt_add hy0 hz0
              exact lt_of_le_of_lt (by rw [← EReal.coe_add]; exact_mod_cast (by dsimp [ε]; linarith :
                s ≤ (a - ε) + (φStar v - ε))) hadd_lt
        exact le_trans h_sup_add (iSup_le fun y => iSup_le fun z => hle_sub y z)
    have hdiff : (fun v => fenchelConj (infConv g φ) v - (φStar v : EReal)) = fenchelConj g := by
      funext v; rw [hconj v, ereal_add_coe_sub_coe]
    change ConvexEReal (fun v => fenchelConj (infConv g φ) v - (φStar v : EReal))
    rw [hdiff]; exact (fenchelConj_convex_lsc g).1
  have h_cd : BregmanStrong (fenchelConj f) φStar →
      ∃ g : Space n → EReal, Gamma0 g ∧ f = infConv g φ := by
    intro hconv
    let h : Space n → EReal := fun v => fenchelConj f v - (φStar v : EReal)
    have hh_prop : ProperEReal h := by
      refine ⟨fun v => by
        cases hfv : fenchelConj f v with
        | bot => exact absurd hfv (fenchelConj_ne_bot hf.1 v)
        | top => simp [h, hfv]
        | coe a => simp [h, hfv, ← EReal.coe_sub], ?_⟩
      obtain ⟨w0, c0, hw0⟩ := exists_affine_minorant hf
      cases hfw : fenchelConj f w0 with
      | bot => exact absurd hfw (fenchelConj_ne_bot hf.1 w0)
      | top => rw [hfw] at hw0; exact absurd hw0 (not_le_of_gt (EReal.coe_lt_top _))
      | coe a => exact ⟨w0, by simp [h, hfw, ← EReal.coe_sub]⟩
    have hh_lsc : LowerSemicontinuous h := by
      have hcont := href.2.1.continuous
      have hlsc_f := (fenchelConj_convex_lsc f).2
      intro v b hb
      cases hfv : fenchelConj f v with
      | bot => exact absurd hfv (fenchelConj_ne_bot hf.1 v)
      | top =>
        cases b with
        | top => simp [h, hfv] at hb
        | bot => exact Filter.Eventually.of_forall fun u => (by
            cases hf' : fenchelConj f u with
            | bot => exact absurd hf' (fenchelConj_ne_bot hf.1 u)
            | top => dsimp only [h]; rw [hf', EReal.top_sub_coe]; exact bot_lt_top
            | coe a => dsimp only [h]; rw [hf', ← EReal.coe_sub]; exact EReal.bot_lt_coe _)
        | coe r =>
          have h1 := (hlsc_f.isOpen_preimage ((r + φStar v + 1 : ℝ) : EReal)).mem_nhds
            (show ((r + φStar v + 1 : ℝ) : EReal) < fenchelConj f v by rw [hfv]; exact EReal.coe_lt_top _)
          have h2 : ∀ᶠ u in 𝓝 v, φStar u < φStar v + 1 :=
            (hcont.tendsto v).eventually (Iio_mem_nhds (by linarith))
          filter_upwards [h1, h2] with u hu1 hu2
          cases hf' : fenchelConj f u with
          | bot => exact absurd hf' (fenchelConj_ne_bot hf.1 u)
          | top => dsimp only [h]; rw [hf', EReal.top_sub_coe]; exact EReal.coe_lt_top _
          | coe a =>
            have ha : r + φStar v + 1 < a := by
              change ((r + φStar v + 1 : ℝ) : EReal) < fenchelConj f u at hu1
              rw [hf'] at hu1; exact_mod_cast hu1
            simp only [h, hf', ← EReal.coe_sub]
            exact_mod_cast (by linarith : r < a - φStar u)
      | coe a =>
        have hhv : h v = ((a - φStar v : ℝ) : EReal) := by dsimp only [h]; rw [hfv, ← EReal.coe_sub]
        rw [hhv] at hb
        obtain ⟨s, hbs, hsr⟩ := EReal.lt_iff_exists_real_btwn.mp hb
        have hsr' : s < a - φStar v := by exact_mod_cast hsr
        let ε : ℝ := (a - φStar v - s) / 2
        have hε : 0 < ε := by dsimp [ε]; linarith
        have h1 := (hlsc_f.isOpen_preimage ((a - ε : ℝ) : EReal)).mem_nhds
          (show ((a - ε : ℝ) : EReal) < fenchelConj f v by rw [hfv]; exact_mod_cast (by linarith))
        have h2 : ∀ᶠ u in 𝓝 v, φStar u < φStar v + ε :=
          (hcont.tendsto v).eventually (Iio_mem_nhds (by linarith))
        filter_upwards [h1, h2] with u hu1 hu2
        refine lt_trans hbs ?_
        cases hf' : fenchelConj f u with
        | bot => exact absurd hf' (fenchelConj_ne_bot hf.1 u)
        | top => dsimp only [h]; rw [hf', EReal.top_sub_coe]; exact EReal.coe_lt_top _
        | coe d =>
          have hd : a - ε < d := by
            change ((a - ε : ℝ) : EReal) < fenchelConj f u at hu1
            rw [hf'] at hu1; exact_mod_cast hu1
          simp only [h, hf', ← EReal.coe_sub]
          exact_mod_cast (by dsimp [ε] at hd hu2; linarith : s < d - φStar u)
    have hh_g0 : Gamma0 h := ⟨hh_prop, hconv, hh_lsc⟩
    have hadd : (fun v => h v + (φStar v : EReal)) = fenchelConj f := by
      funext v; exact ereal_sub_coe_add_coe (fenchelConj f v) (φStar v)
    have hg_prop : ProperEReal (fenchelConj h) := by
      refine ⟨fenchelConj_ne_bot hh_prop, ?_⟩
      obtain ⟨x0, hx0⟩ := hf.1.2
      cases hfx : f x0 with
      | bot => exact absurd hfx (hf.1.1 x0)
      | top => exact absurd hfx hx0
      | coe a =>
        have hlt : infConv (fenchelConj h) φ x0 < ((a + 1 : ℝ) : EReal) := by
          rw [← fenchel_add_eq_infConv href hh_g0 x0, hadd, fenchel_biconj_eq hf, hfx]
          exact_mod_cast (by linarith : a < a + 1)
        unfold infConv at hlt
        obtain ⟨y0, hy0⟩ := iInf_lt_iff.mp hlt
        exact ⟨y0, fun htop => by simp [htop] at hy0⟩
    have hg_cl := fenchelConj_convex_lsc h
    refine ⟨fenchelConj h, ⟨hg_prop, hg_cl.1, hg_cl.2⟩, ?_⟩
    funext x
    rw [← fenchel_add_eq_infConv href hh_g0 x, hadd, fenchel_biconj_eq hf]
  have h_da : (∃ g : Space n → EReal, Gamma0 g ∧ f = infConv g φ) → AnisoSmooth f φ gφStar := by
    rintro ⟨g, hg, rfl⟩
    obtain ⟨F, hFeq, hFcd, hFopt⟩ := infConv_smooth href hg
    refine ⟨F, hFeq, hFcd, ?_, ?_⟩
    · intro x xb gxb hgrad
      have hF_conv : ConvexOn ℝ Set.univ F := ⟨convex_univ, fun x1 _ x2 _ a b ha hb hab => by
        rw [show a = 1 - b by linarith]
        have hconv_inf : ConvexEReal (infConv g φ) := by
          intro u1 u2 a1 a2 t ht0 ht1 hu1 hu2
          refine le_of_forall_gt fun r hr => ?_
          obtain ⟨s, hrs, hsr⟩ := EReal.lt_iff_exists_real_btwn.mp hr
          have hrs' : (1 - t) * a1 + t * a2 < s := by exact_mod_cast hrs
          let ε : ℝ := (s - ((1 - t) * a1 + t * a2)) / 2
          have hε : 0 < ε := by dsimp [ε]; linarith
          have hlt1 : infConv g φ u1 < ((a1 + ε : ℝ) : EReal) :=
            lt_of_le_of_lt hu1 (by exact_mod_cast (by linarith : a1 < a1 + ε))
          unfold infConv at hlt1
          obtain ⟨y1, hy1⟩ := iInf_lt_iff.mp hlt1
          have hlt2 : infConv g φ u2 < ((a2 + ε : ℝ) : EReal) :=
            lt_of_le_of_lt hu2 (by exact_mod_cast (by linarith : a2 < a2 + ε))
          unfold infConv at hlt2
          obtain ⟨y2, hy2⟩ := iInf_lt_iff.mp hlt2
          cases h1 : g y1 with
          | bot => exact absurd h1 (hg.1.1 y1)
          | top => rw [h1, EReal.top_add_coe] at hy1; exact absurd hy1 (not_lt_of_ge le_top)
          | coe c1 =>
            cases h2 : g y2 with
            | bot => exact absurd h2 (hg.1.1 y2)
            | top => rw [h2, EReal.top_add_coe] at hy2; exact absurd hy2 (not_lt_of_ge le_top)
            | coe c2 =>
              have hc1 : c1 + φ (u1 - y1) < a1 + ε := by rw [h1, ← EReal.coe_add] at hy1; exact_mod_cast hy1
              have hc2 : c2 + φ (u2 - y2) < a2 + ε := by rw [h2, ← EReal.coe_add] at hy2; exact_mod_cast hy2
              have hgm := hg.2.1 y1 y2 c1 c2 t ht0 ht1 (by rw [h1]) (by rw [h2])
              have hφm := hφ_conv.2 (Set.mem_univ (u1 - y1)) (Set.mem_univ (u2 - y2))
                (by linarith : 0 ≤ 1 - t) ht0 (by ring)
              have hpt : ((1 - t) • u1 + t • u2) - ((1 - t) • y1 + t • y2) =
                  (1 - t) • (u1 - y1) + t • (u2 - y2) := by module
              have hle_i : infConv g φ ((1 - t) • u1 + t • u2) ≤
                  (((1 - t) * c1 + t * c2 + φ ((1 - t) • (u1 - y1) + t • (u2 - y2)) : ℝ) : EReal) := by
                refine le_trans (iInf_le _ ((1 - t) • y1 + t • y2)) ?_
                rw [hpt, EReal.coe_add]
                exact ereal_add_le_right hgm
              refine lt_of_le_of_lt hle_i (lt_trans ?_ hsr)
              exact_mod_cast (by
                change φ ((1 - t) • (u1 - y1) + t • (u2 - y2)) ≤ (1 - t) * φ (u1 - y1) + t * φ (u2 - y2) at hφm
                have hcb : (1 - t) * (c1 + φ (u1 - y1)) + t * (c2 + φ (u2 - y2)) ≤
                    (1 - t) * (a1 + ε) + t * (a2 + ε) := by
                  nlinarith
                dsimp [ε] at hcb; linarith :
                (1 - t) * c1 + t * c2 + φ ((1 - t) • (u1 - y1) + t • (u2 - y2)) < s)
        have hcv := hconv_inf x1 x2 (F x1) (F x2) b hb (by linarith)
          (by rw [hFeq x1]) (by rw [hFeq x2])
        rw [hFeq _] at hcv
        exact_mod_cast hcv⟩
      have hsubF : F xb + inner ℝ gxb (x - xb) ≤ F x := by
        have hg_all : ∀ z, HasGradientAt F ((InnerProductSpace.toDual ℝ (Space n)).symm (fderiv ℝ F z)) z := fun z => by
          rw [hasGradientAt_iff_hasFDerivAt, LinearIsometryEquiv.apply_symm_apply]
          exact (hFcd.differentiable (by norm_num) z).hasFDerivAt
        have heq_g : (InnerProductSpace.toDual ℝ (Space n)).symm (fderiv ℝ F xb) = gxb := by
          rw [(hasGradientAt_iff_hasFDerivAt.mp hgrad).fderiv, LinearIsometryEquiv.symm_apply_apply]
        have := convex_grad_le hF_conv hg_all xb x
        rwa [heq_g] at this
      have hsubφ := convex_grad_le hφ_conv href.2.2.1 (gφStar (-gxb)) (x - xb + gφStar (-gxb))
      rw [href.2.2.2.2.2.1 (-gxb), add_sub_cancel_right, inner_neg_left] at hsubφ
      linarith
    · intro x xb gxb hgrad
      obtain ⟨yb, _, hgyb, hup⟩ := hFopt xb
      have hgeq : gφ (xb - yb) = -gxb := by
        have h1 := hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_neg hgyb)
        have h2 := hasGradientAt_iff_hasFDerivAt.mp hgrad
        have hf' := h1.unique h2
        have := congrArg (InnerProductSpace.toDual ℝ (Space n)).symm hf'
        exact neg_eq_iff_eq_neg.mp (by simpa using this)
      have hxy : xb - yb = gφStar (-gxb) := by
        rw [← hgeq, href.2.2.2.2.1]
      have h1 : x - yb = x - xb + gφStar (-gxb) := by rw [← hxy]; abel
      have := hup x
      rw [h1, hxy] at this
      linarith
  exact ⟨⟨h_ab, fun h => h_da (h_cd (h_dc (h_bd h)))⟩,
    ⟨fun h => h_dc (h_bd h), fun h => h_ab (h_da (h_cd h))⟩,
    ⟨h_cd, h_dc⟩⟩

/-! ## Part 8: Counterexample to Naive Bregman Duality (`ex:counter_duality_bregman`) -/

private theorem abs_cube_deriv (t : ℝ) : HasDerivAt (fun s : ℝ => |s| ^ 3 / 3) (t * |t|) t := by
  by_cases ht0 : t = 0
  · subst ht0
    rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [abs_zero, zero_pow (by norm_num : 3 ≠ 0), zero_div, sub_zero, zero_mul, smul_eq_mul]
    have hbd : ∀ s : ℝ, |s⁻¹ * (|s| ^ 3 / 3)| = |s| ^ 2 / 3 := fun s => by
      by_cases hs : s = 0
      · simp [hs]
      · rw [abs_mul, abs_inv, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ |s| ^ 3),
          abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        have : |s| ≠ 0 := abs_ne_zero.mpr hs
        field_simp [this]
    have htend : Tendsto (fun s : ℝ => |s| ^ 2 / 3) (𝓝[≠] 0) (𝓝 0) := by
      have : Tendsto (fun s : ℝ => |s| ^ 2 / 3) (𝓝 0) (𝓝 (|0| ^ 2 / 3)) :=
        (show Continuous (fun s : ℝ => |s| ^ 2 / 3) by fun_prop).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    exact squeeze_zero_norm (fun s => by rw [zero_add, Real.norm_eq_abs]; exact (hbd s).le) htend
  · rcases lt_or_gt_of_ne ht0 with hlt | hgt
    · have hev : (fun s : ℝ => |s| ^ 3 / 3) =ᶠ[𝓝 t] fun s => -(s ^ 3 / 3) := by
        filter_upwards [Iio_mem_nhds hlt] with s hs
        rw [abs_of_neg hs]; ring
      have hd : HasDerivAt (fun s : ℝ => -(s ^ 3 / 3)) (-(t ^ 2)) t :=
        (((hasDerivAt_pow 3 t).div_const 3).neg).congr_deriv (by ring)
      exact (hd.congr_of_eventuallyEq hev).congr_deriv (by rw [abs_of_neg hlt]; ring)
    · have hev : (fun s : ℝ => |s| ^ 3 / 3) =ᶠ[𝓝 t] fun s => s ^ 3 / 3 := by
        filter_upwards [Ioi_mem_nhds hgt] with s hs
        rw [abs_of_pos hs]
      have hd : HasDerivAt (fun s : ℝ => s ^ 3 / 3) (t ^ 2) t :=
        ((hasDerivAt_pow 3 t).div_const 3).congr_deriv (by ring)
      exact (hd.congr_of_eventuallyEq hev).congr_deriv (by rw [abs_of_pos hgt]; ring)

private theorem abs_rpow32_deriv (t : ℝ) :
    HasDerivAt (fun s : ℝ => 2 * |s| ^ ((3 : ℝ) / 2) / 3)
      (if 0 ≤ t then Real.sqrt t else - Real.sqrt (- t)) t := by
  by_cases ht0 : t = 0
  · subst ht0
    simp only [le_refl, ite_true, Real.sqrt_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [abs_zero, Real.zero_rpow (by norm_num : ((3 : ℝ) / 2) ≠ 0), mul_zero, zero_div,
      sub_zero, smul_eq_mul]
    have hbd : ∀ s : ℝ, |s⁻¹ * (2 * |s| ^ ((3 : ℝ) / 2) / 3)| ≤ 2 * Real.sqrt |s| / 3 := fun s => by
      by_cases hs : s = 0
      · simp [hs]
      · rw [abs_mul, abs_inv, abs_div,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * |s| ^ ((3 : ℝ) / 2)),
          abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        have hp : 0 < |s| := abs_pos.mpr hs
        have hpow : |s| ^ ((3 : ℝ) / 2) = |s| * Real.sqrt |s| := by
          rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hp, Real.rpow_one, Real.sqrt_eq_rpow]
        exact le_of_eq (by rw [hpow]; field_simp [hp.ne'])
    have htend : Tendsto (fun s : ℝ => 2 * Real.sqrt |s| / 3) (𝓝[≠] 0) (𝓝 0) := by
      have : Tendsto (fun s : ℝ => 2 * Real.sqrt |s| / 3) (𝓝 0) (𝓝 (2 * Real.sqrt |0| / 3)) :=
        (show Continuous (fun s : ℝ => 2 * Real.sqrt |s| / 3) by fun_prop).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    exact squeeze_zero_norm (fun s => by rw [zero_add, Real.norm_eq_abs]; exact hbd s) htend
  · rcases lt_or_gt_of_ne ht0 with hlt | hgt
    · rw [if_neg (not_le_of_gt hlt)]
      have hev : (fun s : ℝ => 2 * |s| ^ ((3 : ℝ) / 2) / 3) =ᶠ[𝓝 t]
          fun s => 2 * (-s) ^ ((3 : ℝ) / 2) / 3 := by
        filter_upwards [Iio_mem_nhds hlt] with s hs
        rw [abs_of_neg hs]
      have hd : HasDerivAt (fun s : ℝ => 2 * (-s) ^ ((3 : ℝ) / 2) / 3) (-Real.sqrt (-t)) t := by
        have hneg : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id t).neg
        have hr := (Real.hasDerivAt_rpow_const (Or.inl (neg_ne_zero.mpr ht0)) (p := (3 : ℝ) / 2)).comp t hneg
        exact ((hr.const_mul 2).div_const 3).congr_deriv (by
          rw [show (3 : ℝ) / 2 - 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]; ring)
      exact hd.congr_of_eventuallyEq hev
    · rw [if_pos hgt.le]
      have hev : (fun s : ℝ => 2 * |s| ^ ((3 : ℝ) / 2) / 3) =ᶠ[𝓝 t]
          fun s => 2 * s ^ ((3 : ℝ) / 2) / 3 := by
        filter_upwards [Ioi_mem_nhds hgt] with s hs
        rw [abs_of_pos hs]
      have hd : HasDerivAt (fun s : ℝ => 2 * s ^ ((3 : ℝ) / 2) / 3) (Real.sqrt t) t := by
        have hr := Real.hasDerivAt_rpow_const (Or.inl ht0) (p := (3 : ℝ) / 2)
        exact ((hr.const_mul 2).div_const 3).congr_deriv (by
          rw [show (3 : ℝ) / 2 - 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]; ring)
      exact hd.congr_of_eventuallyEq hev

private theorem counter_bregman :
    let φ : Space 1 → ℝ := fun x => |x 0| ^ 3 / 3
    let φStar : Space 1 → ℝ := fun y => 2 * |y 0| ^ ((3 : ℝ) / 2) / 3
    let gφ : Space 1 → Space 1 := fun x => (x 0 * |x 0|) • EuclideanSpace.single 0 1
    let gφStar : Space 1 → Space 1 := fun y =>
      (if 0 ≤ y 0 then Real.sqrt (y 0) else - Real.sqrt (- y 0)) • EuclideanSpace.single 0 1
    let f : Space 1 → EReal := fun x => ((φ x + x 0 : ℝ) : EReal)
    IsRefFun φ φStar gφ gφStar ∧
    Gamma0 f ∧
    BregmanStrong f φ ∧
    BregmanSmooth f φ ∧
    ¬ BregmanStrong (fenchelConj f) φStar ∧
    ¬ BregmanSmooth (fenchelConj f) φStar := by
  intro φ φStar gφ gφStar f
  let e0 : Space 1 := EuclideanSpace.single 0 1
  have hinner1 : ∀ (x y : Space 1), inner ℝ x y = x 0 * y 0 := fun x y => by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  have hnorm1 : ∀ (x : Space 1), ‖x‖ = |x 0| := fun x => by
    rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
  have hgrad_coord : ∀ (ψ : ℝ → ℝ) (ψ' : ℝ → ℝ), (∀ t, HasDerivAt ψ (ψ' t) t) →
      ∀ x : Space 1, HasGradientAt (fun z : Space 1 => ψ (z 0)) (ψ' (x 0) • e0) x := fun ψ ψ' h x => by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hc : HasFDerivAt (fun z : Space 1 => z 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
    have hcomp := (h (x 0)).comp_hasFDerivAt x hc
    refine hcomp.congr_fderiv ?_
    ext z
    simp [InnerProductSpace.toDual_apply_apply, hinner1, e0]
  have hgφ : ∀ x, HasGradientAt φ (gφ x) x := hgrad_coord _ _ abs_cube_deriv
  have hgφS : ∀ y, HasGradientAt φStar (gφStar y) y := hgrad_coord _ _ abs_rpow32_deriv
  have hcont_gφ : Continuous gφ :=
    (Continuous.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
      (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous)).smul
      continuous_const
  have hcont_gφS : Continuous gφStar := by
    have h1d : Continuous (fun t : ℝ => if 0 ≤ t then Real.sqrt t else -Real.sqrt (-t)) := by
      refine Continuous.if_le Real.continuous_sqrt (Real.continuous_sqrt.comp continuous_neg).neg
        continuous_const continuous_id fun t ht => ?_
      have : t = 0 := ht.symm; simp [this]
    exact (h1d.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous).smul continuous_const
  have hcd_φ : ContDiff ℝ 1 φ := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun x => (hasGradientAt_iff_hasFDerivAt.mp (hgφ x)).differentiableAt, ?_⟩
    have : fderiv ℝ φ = fun x => InnerProductSpace.toDual ℝ (Space 1) (gφ x) := by
      funext x; exact (hasGradientAt_iff_hasFDerivAt.mp (hgφ x)).fderiv
    rw [this]; exact (InnerProductSpace.toDual ℝ (Space 1)).continuous.comp hcont_gφ
  have hcd_φS : ContDiff ℝ 1 φStar := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun y => (hasGradientAt_iff_hasFDerivAt.mp (hgφS y)).differentiableAt, ?_⟩
    have : fderiv ℝ φStar = fun y => InnerProductSpace.toDual ℝ (Space 1) (gφStar y) := by
      funext y; exact (hasGradientAt_iff_hasFDerivAt.mp (hgφS y)).fderiv
    rw [this]; exact (InnerProductSpace.toDual ℝ (Space 1)).continuous.comp hcont_gφS
  have hinv1 : ∀ x : Space 1, gφStar (gφ x) = x := fun x => by
    ext i; fin_cases i
    simp only [gφStar, gφ, Fin.zero_eta, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
      Fin.isValue, ↓reduceIte, mul_one]
    by_cases hx : 0 ≤ x 0
    · rw [abs_of_nonneg hx, if_pos (mul_nonneg hx hx), ← sq, Real.sqrt_sq hx]
    · push Not at hx
      rw [abs_of_neg hx, if_neg (by nlinarith : ¬ 0 ≤ x 0 * -x 0)]
      have : -(x 0 * -x 0) = (-x 0) ^ 2 := by ring
      rw [this, Real.sqrt_sq (by linarith)]; ring
  have hinv2 : ∀ y : Space 1, gφ (gφStar y) = y := fun y => by
    ext i; fin_cases i
    simp only [gφStar, gφ, Fin.zero_eta, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
      Fin.isValue, ↓reduceIte, mul_one]
    by_cases hy : 0 ≤ y 0
    · rw [if_pos hy, abs_of_nonneg (Real.sqrt_nonneg _), Real.mul_self_sqrt hy]
    · push Not at hy
      rw [if_neg (not_le_of_gt hy), abs_of_nonpos (by linarith [Real.sqrt_nonneg (-y 0)])]
      have := Real.mul_self_sqrt (by linarith : 0 ≤ -y 0)
      nlinarith
  have hstrict : StrictConvexOn ℝ Set.univ φ := by
    have h1d : StrictConvexOn ℝ Set.univ (fun t : ℝ => |t| ^ 3 / 3) := by
      have hmono : StrictMonoOn (deriv (fun t : ℝ => |t| ^ 3 / 3)) (interior Set.univ) := by
        intro a _ b _ hab
        rw [(abs_cube_deriv a).deriv, (abs_cube_deriv b).deriv]
        by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
        · rw [abs_of_nonneg ha, abs_of_nonneg hb]; nlinarith
        · linarith
        · rw [abs_of_neg (not_le.mp ha), abs_of_nonneg hb]; nlinarith
        · rw [abs_of_neg (not_le.mp ha), abs_of_neg (not_le.mp hb)]; nlinarith
      exact hmono.strictConvexOn_of_deriv convex_univ
        ((continuous_abs.pow 3).div_const 3 |>.continuousOn)
    refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
    have hne : x 0 ≠ y 0 := fun h => hxy (by ext i; fin_cases i; exact h)
    exact h1d.2 (Set.mem_univ (x 0)) (Set.mem_univ (y 0)) hne ha hb hab
  have hval_conj : ∀ y : Space 1, inner ℝ (gφStar y) y - φ (gφStar y) = φStar y := fun y => by
    rw [hinner1]
    change (if 0 ≤ y 0 then Real.sqrt (y 0) else -Real.sqrt (-y 0)) * 1 * y 0 -
      |(if 0 ≤ y 0 then Real.sqrt (y 0) else -Real.sqrt (-y 0)) * 1| ^ 3 / 3 =
      2 * |y 0| ^ ((3 : ℝ) / 2) / 3
    rw [mul_one]
    by_cases hy : 0 ≤ y 0
    · rw [if_pos hy, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hy]
      have hpow : (y 0) ^ ((3 : ℝ) / 2) = y 0 * Real.sqrt (y 0) := by
        by_cases hy0 : y 0 = 0
        · simp [hy0]
        · have hp : 0 < y 0 := lt_of_le_of_ne hy (Ne.symm hy0)
          rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hp, Real.rpow_one, Real.sqrt_eq_rpow]
      rw [hpow]; have hsq := Real.mul_self_sqrt hy
      have hcb : Real.sqrt (y 0) ^ 3 = y 0 * Real.sqrt (y 0) := by
        rw [pow_succ, sq, hsq]
      rw [hcb]; ring
    · push Not at hy
      rw [if_neg (not_le_of_gt hy), abs_of_nonpos (by linarith [Real.sqrt_nonneg (-y 0)]),
        abs_of_neg hy]
      have hpow : (-y 0) ^ ((3 : ℝ) / 2) = (-y 0) * Real.sqrt (-y 0) := by
        have hp : 0 < -y 0 := by linarith
        rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hp, Real.rpow_one, Real.sqrt_eq_rpow]
      rw [hpow]; have hsq := Real.mul_self_sqrt (by linarith : 0 ≤ -y 0)
      have hcb : (- -Real.sqrt (-y 0)) ^ 3 = (-y 0) * Real.sqrt (-y 0) := by
        rw [neg_neg, pow_succ, sq, hsq]
      rw [hcb]; ring
  have hconj_φ : ∀ y : Space 1, (φStar y : EReal) = fenchelConj (fun x => (φ x : EReal)) y := fun y => by
    have hfy_le : ∀ x : Space 1, inner ℝ x y - φ x ≤ φStar y := fun x => by
      have hsub := convex_grad_le hstrict.convexOn hgφ (gφStar y) x
      rw [hinv2 y] at hsub
      have : inner ℝ y (x - gφStar y) = inner ℝ x y - inner ℝ (gφStar y) y := by
        rw [inner_sub_right, real_inner_comm y x, real_inner_comm y (gφStar y)]
      rw [this] at hsub
      linarith [hval_conj y]
    refine le_antisymm ?_ ?_
    · refine le_trans ?_ (le_fenchelConj (fun x => (φ x : EReal)) (gφStar y) y)
      rw [← EReal.coe_sub, hval_conj y]
    · exact iSup_le fun x => by rw [← EReal.coe_sub]; exact_mod_cast hfy_le x
  have hcoer_φ : Tendsto (fun x : Space 1 => φ x / ‖x‖) (cocompact (Space 1)) atTop := by
    rw [tendsto_atTop]; intro M
    let R : ℝ := max 1 (Real.sqrt (max (3 * M) 0) + 1)
    filter_upwards [(isCompact_closedBall (0 : Space 1) R).compl_mem_cocompact] with x hx
    have hnx : R < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have ha : R < |x 0| := by rwa [← hnorm1 x]
    have ha_pos : 0 < |x 0| := lt_trans (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_left _ _)) ha
    have hdiv : φ x / ‖x‖ = |x 0| ^ 2 / 3 := by
      dsimp [φ]; rw [hnorm1 x]; field_simp [ha_pos.ne']
    rw [hdiv]
    have hsq : Real.sqrt (max (3 * M) 0) < |x 0| := by linarith [le_max_right 1 (Real.sqrt (max (3 * M) 0) + 1)]
    have hsq2 : max (3 * M) 0 ≤ |x 0| ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq.le 2
      rwa [Real.sq_sqrt (le_max_right _ _)] at this
    linarith [le_max_left (3 * M) 0]
  have href : IsRefFun φ φStar gφ gφStar :=
    ⟨hcd_φ, hcd_φS, hgφ, hgφS, hinv1, hinv2, hstrict, hconj_φ, hcoer_φ⟩
  have hf_conj : ∀ y : Space 1, fenchelConj f y = (φStar (y - e0) : EReal) := fun y => by
    have heq : fenchelConj f y = fenchelConj (fun x => (φ x : EReal)) (y - e0) :=
      iSup_congr fun x => by
        dsimp only [f]
        rw [← EReal.coe_sub, ← EReal.coe_sub]
        congr 1
        simp only [hinner1, e0, PiLp.sub_apply, PiLp.single_apply, Fin.isValue, ↓reduceIte]
        ring
    rw [heq, ← hconj_φ]
  have hreal_conv_to_ereal : ∀ (ψ : Space 1 → ℝ), ConvexOn ℝ Set.univ ψ →
      ConvexEReal (fun x => (ψ x : EReal)) := fun ψ hψ x y a b t ht0 ht1 ha hb => by
    dsimp only at ha hb ⊢
    have ha' : ψ x ≤ a := by exact_mod_cast ha
    have hb' : ψ y ≤ b := by exact_mod_cast hb
    have hcv := hψ.2 (Set.mem_univ x) (Set.mem_univ y) (by linarith : 0 ≤ 1 - t) ht0 (by ring)
    exact_mod_cast (by
      change ψ ((1 - t) • x + t • y) ≤ (1 - t) * ψ x + t * ψ y at hcv
      nlinarith : ψ ((1 - t) • x + t • y) ≤ (1 - t) * a + t * b)
  have hf_g0 : Gamma0 f := by
    refine ⟨⟨fun _ => EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩, ?_, ?_⟩
    · exact hreal_conv_to_ereal (fun x => φ x + x 0)
        (hstrict.convexOn.add ⟨convex_univ, fun x _ y _ a b _ _ _ => by simp⟩)
    · exact (EReal.continuous_coe_iff.mpr (hcd_φ.continuous.add (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous)).lowerSemicontinuous
  have hf_bstr : BregmanStrong f φ := by
    change ConvexEReal (fun x => f x - (φ x : EReal))
    have : (fun x => f x - (φ x : EReal)) = fun x => ((x 0 : ℝ) : EReal) := by
      funext x; dsimp only [f]; rw [← EReal.coe_sub]; congr 1; ring
    rw [this]
    exact hreal_conv_to_ereal (fun x => x 0) ⟨convex_univ, fun x _ y _ a b _ _ _ => by simp⟩
  have hf_bsm : BregmanSmooth f φ := by
    refine ⟨⟨fun _ => EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩,
      ⟨fun _ => by dsimp only [f]; rw [← EReal.coe_neg]; exact EReal.coe_ne_bot _,
       ⟨0, by dsimp only [f]; rw [← EReal.coe_neg]; exact EReal.coe_ne_top _⟩⟩, ?_, ?_⟩
    · change ConvexEReal (fun x => f x + (φ x : EReal))
      have : (fun x => f x + (φ x : EReal)) = fun x => ((2 * φ x + x 0 : ℝ) : EReal) := by
        funext x; dsimp only [f]; rw [← EReal.coe_add]; congr 1; ring
      rw [this]
      exact hreal_conv_to_ereal (fun x => 2 * φ x + x 0)
        ((hstrict.convexOn.smul (by norm_num : (0 : ℝ) ≤ 2)).add
          ⟨convex_univ, fun x _ y _ a b _ _ _ => by simp⟩)
    · change ConvexEReal (fun x => - f x + (φ x : EReal))
      have : (fun x => - f x + (φ x : EReal)) = fun x => ((- x 0 : ℝ) : EReal) := by
        funext x; dsimp only [f]; rw [← EReal.coe_neg, ← EReal.coe_add]; congr 1; ring
      rw [this]
      exact hreal_conv_to_ereal (fun x => - x 0) ⟨convex_univ, fun x _ y _ a b _ _ _ => by simp⟩
  have hnum : (2 * ((3 : ℝ) / 4) ^ ((3 : ℝ) / 2) / 3 - 2 * ((1 : ℝ) / 4) ^ ((3 : ℝ) / 2) / 3) +
      (2 * ((5 : ℝ) / 4) ^ ((3 : ℝ) / 2) / 3 - 2 * ((1 : ℝ) / 4) ^ ((3 : ℝ) / 2) / 3) <
      2 * (2 * (1 : ℝ) ^ ((3 : ℝ) / 2) / 3) := by
    have hpow : ∀ q : ℝ, 0 < q → q ^ ((3 : ℝ) / 2) = q * Real.sqrt q := fun q hq => by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hq, Real.rpow_one, Real.sqrt_eq_rpow]
    rw [hpow _ (by norm_num), hpow _ (by norm_num), hpow _ (by norm_num), hpow _ (by norm_num)]
    have hsq14 : Real.sqrt ((1 : ℝ) / 4) = 1 / 2 := by
      rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]; norm_num
    have hsq34 : Real.sqrt ((3 : ℝ) / 4) = Real.sqrt 3 / 2 := by
      rw [Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by
        rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]; norm_num]
    have hsq54 : Real.sqrt ((5 : ℝ) / 4) = Real.sqrt 5 / 2 := by
      rw [Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by
        rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]; norm_num]
    have hs3 : Real.sqrt 3 < 7 / 4 := by
      by_contra h; push Not at h
      have := pow_le_pow_left₀ (by norm_num) h 2
      rw [Real.sq_sqrt (by norm_num)] at this; norm_num at this
    have hs5 : Real.sqrt 5 < 9 / 4 := by
      by_contra h; push Not at h
      have := pow_le_pow_left₀ (by norm_num) h 2
      rw [Real.sq_sqrt (by norm_num)] at this; norm_num at this
    rw [hsq14, hsq34, hsq54, Real.sqrt_one]
    linarith
  have hnot_bstr : ¬ BregmanStrong (fenchelConj f) φStar := fun hconv => by
    have h := hconv ((-(1 / 4 : ℝ)) • e0) ((1 / 4 : ℝ) • e0)
      (φStar ((-(1 / 4 : ℝ)) • e0 - e0) - φStar ((-(1 / 4 : ℝ)) • e0))
      (φStar ((1 / 4 : ℝ) • e0 - e0) - φStar ((1 / 4 : ℝ) • e0))
      (1 / 2) (by norm_num) (by norm_num)
      (by dsimp only; rw [hf_conj, ← EReal.coe_sub])
      (by dsimp only; rw [hf_conj, ← EReal.coe_sub])
    have hmid : (1 - (1 / 2 : ℝ)) • ((-(1 / 4 : ℝ)) • e0) + (1 / 2 : ℝ) • ((1 / 4 : ℝ) • e0) = 0 := by
      ext i; fin_cases i; simp [e0]; norm_num
    dsimp only at h
    rw [hmid, hf_conj, ← EReal.coe_sub] at h
    have hr : φStar (0 - e0) - φStar 0 ≤
        (1 - 1 / 2) * (φStar ((-(1 / 4 : ℝ)) • e0 - e0) - φStar ((-(1 / 4 : ℝ)) • e0)) +
        (1 / 2) * (φStar ((1 / 4 : ℝ) • e0 - e0) - φStar ((1 / 4 : ℝ) • e0)) := by
      exact_mod_cast h
    have hv1 : φStar (0 - e0) = 2 * (1 : ℝ) ^ ((3 : ℝ) / 2) / 3 := by simp [φStar, e0]
    have hv2 : φStar 0 = 0 := by simp [φStar]
    have hv3 : φStar ((-(1 / 4 : ℝ)) • e0 - e0) = 2 * ((5 : ℝ) / 4) ^ ((3 : ℝ) / 2) / 3 := by
      simp [φStar, e0]; norm_num
    have hv4 : φStar ((-(1 / 4 : ℝ)) • e0) = 2 * ((1 : ℝ) / 4) ^ ((3 : ℝ) / 2) / 3 := by
      simp [φStar, e0]
    have hv5 : φStar ((1 / 4 : ℝ) • e0 - e0) = 2 * ((3 : ℝ) / 4) ^ ((3 : ℝ) / 2) / 3 := by
      simp [φStar, e0]; norm_num
    have hv6 : φStar ((1 / 4 : ℝ) • e0) = 2 * ((1 : ℝ) / 4) ^ ((3 : ℝ) / 2) / 3 := by
      simp [φStar, e0]
    rw [hv1, hv2, hv3, hv4, hv5, hv6] at hr; linarith
  have hnot_bsm : ¬ BregmanSmooth (fenchelConj f) φStar := fun hsm => by
    have hconv := hsm.2.2.2
    have h := hconv ((3 / 4 : ℝ) • e0) ((5 / 4 : ℝ) • e0)
      (φStar ((3 / 4 : ℝ) • e0) - φStar ((3 / 4 : ℝ) • e0 - e0))
      (φStar ((5 / 4 : ℝ) • e0) - φStar ((5 / 4 : ℝ) • e0 - e0))
      (1 / 2) (by norm_num) (by norm_num)
      (by dsimp only; rw [hf_conj, ← EReal.coe_neg, ← EReal.coe_add]; exact_mod_cast (by ring_nf; rfl))
      (by dsimp only; rw [hf_conj, ← EReal.coe_neg, ← EReal.coe_add]; exact_mod_cast (by ring_nf; rfl))
    have hmid : (1 - (1 / 2 : ℝ)) • ((3 / 4 : ℝ) • e0) + (1 / 2 : ℝ) • ((5 / 4 : ℝ) • e0) = e0 := by
      ext i; fin_cases i; simp [e0]; norm_num
    dsimp only at h
    rw [hmid, hf_conj, ← EReal.coe_neg, ← EReal.coe_add] at h
    have hr : -φStar (e0 - e0) + φStar e0 ≤
        (1 - 1 / 2) * (φStar ((3 / 4 : ℝ) • e0) - φStar ((3 / 4 : ℝ) • e0 - e0)) +
        (1 / 2) * (φStar ((5 / 4 : ℝ) • e0) - φStar ((5 / 4 : ℝ) • e0 - e0)) := by
      exact_mod_cast h
    have hv1 : φStar (e0 - e0) = 0 := by simp [φStar]
    have hv2 : φStar e0 = 2 * (1 : ℝ) ^ ((3 : ℝ) / 2) / 3 := by simp [φStar, e0]
    have hv3 : φStar ((3 / 4 : ℝ) • e0) = 2 * ((3 : ℝ) / 4) ^ ((3 : ℝ) / 2) / 3 := by
      simp [φStar, e0]; norm_num
    have hv4 : φStar ((3 / 4 : ℝ) • e0 - e0) = 2 * ((1 : ℝ) / 4) ^ ((3 : ℝ) / 2) / 3 := by
      simp [φStar, e0]; norm_num
    have hv5 : φStar ((5 / 4 : ℝ) • e0) = 2 * ((5 : ℝ) / 4) ^ ((3 : ℝ) / 2) / 3 := by
      simp [φStar, e0]; norm_num
    have hv6 : φStar ((5 / 4 : ℝ) • e0 - e0) = 2 * ((1 : ℝ) / 4) ^ ((3 : ℝ) / 2) / 3 := by
      simp [φStar, e0]; norm_num
    rw [hv1, hv2, hv3, hv4, hv5, hv6] at hr; linarith
  exact ⟨href, hf_g0, hf_bstr, hf_bsm, hnot_bstr, hnot_bsm⟩

end Arxiv2112Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_08886_c2.main :=
  ⟨fun Φ f => Arxiv2112Proof.lemma_2_5 Φ f,
   fun _ h g hh hg x => Arxiv2112Proof.hiriart_urruty h g hh hg x,
   fun _ φ φStar gφ gφStar href f hf =>
     Arxiv2112Proof.thm_aniso_smoothness φ φStar gφ gφStar href f hf,
   Arxiv2112Proof.counter_bregman⟩
