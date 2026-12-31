import OMAStatements.S_arxiv_2405_04703_c2

/-!
Self-contained Lean 4 proof of `arxiv-2405.04703-c2`:
- Diameter-2 classification of Ollivier-Ricci (Lin-Lu-Yau) Bonnet-Myers sharp graphs
  (direct 1-Lipschitz dual witness bounds, avoiding LP duality and idleness concavity).
- Exact diameter and Lin-Lu-Yau curvature formulas for finite antitrees `AT(a)` via
  explicit monotone transport couplings matching clamped layer-distance 1-Lipschitz duals.
- Complete characterization of Bonnet-Myers sharp symmetrical antitrees with `|V_1| = 1`
  for diameters 3, 4, 5, and 6.

Credit: @yhay81
-/

namespace Arxiv240504703Proof

open Filter SimpleGraph
open scoped BigOperators Topology

open OMA.S_arxiv_2405_04703_c2

section GeneralTransport

variable {V : Type*} [Fintype V] [DecidableEq V]

private noncomputable def deg (G : SimpleGraph V) (x : V) : ℕ :=
  letI := Classical.decRel G.Adj
  (Finset.univ.filter (G.Adj x)).card

private lemma deg_eq (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    (Finset.univ.filter (G.Adj x)).card = deg G x := by
  dsimp [deg]; congr 1; ext z; simp

private lemma deg_pos_of_adj {G : SimpleGraph V} {x y : V} (hxy : G.Adj x y) :
    0 < deg G x := by
  classical
  dsimp [deg]
  exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hxy⟩⟩

private lemma lazyMass_nonneg (G : SimpleGraph V) (x : V) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (z : V) : 0 ≤ lazyMass G x p z := by
  classical
  dsimp [lazyMass]
  split_ifs with h1 h2
  · exact hp0
  · exact div_nonneg (sub_nonneg.mpr hp1) (Nat.cast_nonneg _)
  · exact le_rfl

private lemma sum_lazyMass {G : SimpleGraph V} {x : V} (hd : 0 < deg G x) (p : ℝ) :
    ∑ z : V, lazyMass G x p z = 1 := by
  classical
  have h1 : ∀ z : V, lazyMass G x p z =
      (if z = x then p else 0) +
      (if G.Adj x z then (1 - p) / (deg G x : ℝ) else 0) := by
    intro z
    dsimp [lazyMass]
    split_ifs with hzx hax
    · subst hzx; exact absurd hax (G.loopless.irrefl z)
    · simp
    · simp [show (Finset.univ.filter (G.Adj x)).card = deg G x by congr 1]
    · simp
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter (G.Adj x)).card = deg G x := by congr 1
  rw [hcard]
  have hne : (deg G x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  field_simp [hne]; ring

private lemma sum_mul_lazyMass {G : SimpleGraph V} (x : V) (p : ℝ) (φ : V → ℝ) :
    ∑ z : V, φ z * lazyMass G x p z =
      p * φ x + (1 - p) / (deg G x : ℝ) * ∑ z ∈ (by classical exact Finset.univ.filter (G.Adj x)), φ z := by
  classical
  have h1 : ∀ z : V, φ z * lazyMass G x p z =
      (if z = x then p * φ z else 0) +
      (if G.Adj x z then (1 - p) / (deg G x : ℝ) * φ z else 0) := by
    intro z
    dsimp [lazyMass]
    split_ifs with hzx hax
    · subst hzx; exact absurd hax (G.loopless.irrefl z)
    · ring
    · rw [show (Finset.univ.filter (G.Adj x)).card = deg G x by congr 1]; ring
    · ring
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.mul_sum]

private lemma sum_mul_lazyMass_sub {G : SimpleGraph V} {x y : V}
    (hx : 0 < deg G x) (hy : 0 < deg G y) (p : ℝ) (φ : V → ℝ) :
    ∑ z : V, φ z * (lazyMass G x p z - lazyMass G y p z) =
      p * (φ x - φ y) + (1 - p) *
        ((∑ z ∈ (by classical exact Finset.univ.filter (G.Adj x)), (φ z - φ y)) / (deg G x : ℝ) -
         (∑ z ∈ (by classical exact Finset.univ.filter (G.Adj y)), (φ z - φ y)) / (deg G y : ℝ)) := by
  classical
  have hsub : ∑ z : V, φ z * (lazyMass G x p z - lazyMass G y p z) =
      ∑ z : V, (φ z - φ y) * lazyMass G x p z - ∑ z : V, (φ z - φ y) * lazyMass G y p z := by
    have h0 : ∑ z : V, φ y * (lazyMass G x p z - lazyMass G y p z) = 0 := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, sum_lazyMass hx, sum_lazyMass hy, sub_self, mul_zero]
    calc ∑ z : V, φ z * (lazyMass G x p z - lazyMass G y p z)
        = ∑ z : V, (φ z - φ y) * (lazyMass G x p z - lazyMass G y p z) +
          ∑ z : V, φ y * (lazyMass G x p z - lazyMass G y p z) := by
          rw [← Finset.sum_add_distrib]; congr 1; ext z; ring
      _ = ∑ z : V, (φ z - φ y) * (lazyMass G x p z - lazyMass G y p z) := by rw [h0, add_zero]
      _ = ∑ z : V, (φ z - φ y) * lazyMass G x p z - ∑ z : V, (φ z - φ y) * lazyMass G y p z := by
          rw [← Finset.sum_sub_distrib]; congr 1; ext z; ring
  rw [hsub, sum_mul_lazyMass x p (fun z => φ z - φ y), sum_mul_lazyMass y p (fun z => φ z - φ y)]
  simp only [sub_self, mul_zero, zero_add]
  ring

private lemma transport_set_bddBelow (G : SimpleGraph V) (μ ν : V → ℝ) :
    BddBelow {cost : ℝ | ∃ plan : V → V → ℝ,
      (∀ a b, 0 ≤ plan a b) ∧
      (∀ a, (∑ b, plan a b) = μ a) ∧
      (∀ b, (∑ a, plan a b) = ν b) ∧
      cost = ∑ a, ∑ b, (G.dist a b : ℝ) * plan a b} := by
  refine ⟨0, ?_⟩
  rintro _ ⟨plan, hp, _, _, rfl⟩
  exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    mul_nonneg (Nat.cast_nonneg _) (hp a b)

private lemma transport_set_nonempty (G : SimpleGraph V) {μ ν : V → ℝ}
    (hμ0 : ∀ a, 0 ≤ μ a) (hν0 : ∀ b, 0 ≤ ν b) (hμ1 : ∑ a, μ a = 1) (hν1 : ∑ b, ν b = 1) :
    {cost : ℝ | ∃ plan : V → V → ℝ,
      (∀ a b, 0 ≤ plan a b) ∧
      (∀ a, (∑ b, plan a b) = μ a) ∧
      (∀ b, (∑ a, plan a b) = ν b) ∧
      cost = ∑ a, ∑ b, (G.dist a b : ℝ) * plan a b}.Nonempty := by
  refine ⟨∑ a, ∑ b, (G.dist a b : ℝ) * (μ a * ν b), fun a b => μ a * ν b,
    fun a b => mul_nonneg (hμ0 a) (hν0 b),
    fun a => by rw [← Finset.mul_sum, hν1, mul_one],
    fun b => by rw [← Finset.sum_mul, hμ1, one_mul], rfl⟩

private lemma transportDistance_le_of_plan {G : SimpleGraph V} {μ ν : V → ℝ}
    (plan : V → V → ℝ)
    (hp : ∀ a b, 0 ≤ plan a b)
    (hr : ∀ a, (∑ b, plan a b) = μ a)
    (hc : ∀ b, (∑ a, plan a b) = ν b) :
    transportDistance G μ ν ≤ ∑ a, ∑ b, (G.dist a b : ℝ) * plan a b :=
  csInf_le (transport_set_bddBelow G μ ν) ⟨plan, hp, hr, hc, rfl⟩

private lemma abs_sub_le_walk_length {G : SimpleGraph V} {φ : V → ℝ}
    (hφ : ∀ u v, G.Adj u v → |φ u - φ v| ≤ 1) :
    ∀ {u v : V} (w : G.Walk u v), |φ u - φ v| ≤ (w.length : ℝ)
  | _, _, .nil => by simp
  | u, v, .cons (v := m) h w => by
    have ih := abs_sub_le_walk_length hφ w
    have h1 := hφ u m h
    calc |φ u - φ v| = |(φ u - φ m) + (φ m - φ v)| := by ring_nf
      _ ≤ |φ u - φ m| + |φ m - φ v| := abs_add_le _ _
      _ ≤ 1 + (w.length : ℝ) := add_le_add h1 ih
      _ = ((w.length + 1 : ℕ) : ℝ) := by push_cast; ring

private lemma sub_le_dist_of_adj_lip {G : SimpleGraph V} (hconn : G.Connected) {φ : V → ℝ}
    (hφ : ∀ u v, G.Adj u v → |φ u - φ v| ≤ 1) (u v : V) :
    φ u - φ v ≤ (G.dist u v : ℝ) := by
  obtain ⟨w, hw⟩ := (hconn u v).exists_walk_length_eq_dist
  exact le_trans (le_abs_self _) (hw ▸ abs_sub_le_walk_length hφ w)

private lemma lip_le_transportDistance {G : SimpleGraph V} (hconn : G.Connected)
    {μ ν : V → ℝ} (hμ0 : ∀ a, 0 ≤ μ a) (hν0 : ∀ b, 0 ≤ ν b)
    (hμ1 : ∑ a, μ a = 1) (hν1 : ∑ b, ν b = 1)
    {φ : V → ℝ} (hφ : ∀ u v, G.Adj u v → |φ u - φ v| ≤ 1) :
    ∑ z : V, φ z * (μ z - ν z) ≤ transportDistance G μ ν := by
  refine le_csInf (transport_set_nonempty G hμ0 hν0 hμ1 hν1) ?_
  rintro _ ⟨plan, hp, hr, hc, rfl⟩
  have h1 : ∑ a, ∑ b, (φ a - φ b) * plan a b = ∑ z : V, φ z * (μ z - ν z) := by
    calc ∑ a, ∑ b, (φ a - φ b) * plan a b
        = ∑ a, ∑ b, φ a * plan a b - ∑ a, ∑ b, φ b * plan a b := by
          simp_rw [sub_mul, Finset.sum_sub_distrib]
      _ = ∑ a, φ a * (∑ b, plan a b) - ∑ b, φ b * (∑ a, plan a b) := by
          congr 1
          · congr 1; ext a; rw [← Finset.mul_sum]
          · rw [Finset.sum_comm]; congr 1; ext b; rw [← Finset.mul_sum]
      _ = ∑ a, φ a * μ a - ∑ b, φ b * ν b := by simp_rw [hr, hc]
      _ = ∑ z : V, φ z * (μ z - ν z) := by rw [← Finset.sum_sub_distrib]; congr 1; ext z; ring
  rw [← h1]
  exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_right (sub_le_dist_of_adj_lip hconn hφ a b) (hp a b)

private lemma curvature_le_of_lip {G : SimpleGraph V} (hconn : G.Connected)
    {x y : V} (hxy : G.Adj x y) {k : ℝ} (hk : HasEdgeCurvature G x y k)
    {φ : V → ℝ} (hφ : ∀ u v, G.Adj u v → |φ u - φ v| ≤ 1) (hφxy : φ x - φ y = 1) :
    k ≤ 1 - (∑ z ∈ (by classical exact Finset.univ.filter (G.Adj x)), (φ z - φ y)) / (deg G x : ℝ) +
      (∑ z ∈ (by classical exact Finset.univ.filter (G.Adj y)), (φ z - φ y)) / (deg G y : ℝ) := by
  classical
  have hdx := deg_pos_of_adj hxy
  have hdy := deg_pos_of_adj hxy.symm
  set C := 1 - (∑ z ∈ Finset.univ.filter (G.Adj x), (φ z - φ y)) / (deg G x : ℝ) +
    (∑ z ∈ Finset.univ.filter (G.Adj y), (φ z - φ y)) / (deg G y : ℝ)
  have hnebot : (𝓝[Set.Ico (0 : ℝ) 1] (1 : ℝ)).NeBot :=
    right_nhdsWithin_Ico_neBot (by norm_num)
  have hev : ∀ᶠ p in 𝓝[Set.Ico (0 : ℝ) 1] (1 : ℝ),
      (1 - transportDistance G (lazyMass G x p) (lazyMass G y p)) / (1 - p) ≤ C := by
    filter_upwards [self_mem_nhdsWithin] with p hp
    have h1p : 0 < 1 - p := sub_pos.mpr hp.2
    have hlb := lip_le_transportDistance hconn
      (lazyMass_nonneg G x hp.1 hp.2.le) (lazyMass_nonneg G y hp.1 hp.2.le)
      (sum_lazyMass hdx p) (sum_lazyMass hdy p) hφ
    have hval := sum_mul_lazyMass_sub hdx hdy p φ
    rw [hφxy, mul_one] at hval
    have hnum : 1 - transportDistance G (lazyMass G x p) (lazyMass G y p) ≤ (1 - p) * C := by
      dsimp [C]; linarith
    exact (div_le_iff₀ h1p).mpr (by linarith)
  exact le_of_tendsto hk hev

private lemma curvature_eq_of_plan_lip {G : SimpleGraph V} (hconn : G.Connected)
    {x y : V} (hxy : G.Adj x y)
    {φ : V → ℝ} (hφ : ∀ u v, G.Adj u v → |φ u - φ v| ≤ 1)
    {p0 : ℝ} (hp0 : p0 < 1)
    (hplan : ∀ p : ℝ, p0 ≤ p → p < 1 →
      ∃ plan : V → V → ℝ,
        (∀ a b, 0 ≤ plan a b) ∧
        (∀ a, (∑ b, plan a b) = lazyMass G x p a) ∧
        (∀ b, (∑ a, plan a b) = lazyMass G y p b) ∧
        (∀ a b, 0 < plan a b → (G.dist a b : ℝ) = φ a - φ b))
    (hφxy : φ x - φ y = 1) :
    HasEdgeCurvature G x y
      (1 - (∑ z ∈ (by classical exact Finset.univ.filter (G.Adj x)), (φ z - φ y)) / (deg G x : ℝ) +
        (∑ z ∈ (by classical exact Finset.univ.filter (G.Adj y)), (φ z - φ y)) / (deg G y : ℝ)) := by
  classical
  have hdx := deg_pos_of_adj hxy
  have hdy := deg_pos_of_adj hxy.symm
  set C := 1 - (∑ z ∈ Finset.univ.filter (G.Adj x), (φ z - φ y)) / (deg G x : ℝ) +
    (∑ z ∈ Finset.univ.filter (G.Adj y), (φ z - φ y)) / (deg G y : ℝ)
  have heq : ∀ᶠ p in 𝓝[Set.Ico (0 : ℝ) 1] (1 : ℝ),
      (1 - transportDistance G (lazyMass G x p) (lazyMass G y p)) / (1 - p) = C := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hp0)] with p hp hpgt
    have h1p : 0 < 1 - p := sub_pos.mpr hp.2
    obtain ⟨plan, hnn, hrow, hcol, htight⟩ := hplan p hpgt.le hp.2
    have hlb := lip_le_transportDistance hconn
      (lazyMass_nonneg G x hp.1 hp.2.le) (lazyMass_nonneg G y hp.1 hp.2.le)
      (sum_lazyMass hdx p) (sum_lazyMass hdy p) hφ
    have hub := transportDistance_le_of_plan (G := G) plan hnn hrow hcol
    have hcost : ∑ a, ∑ b, (G.dist a b : ℝ) * plan a b =
        ∑ z : V, φ z * (lazyMass G x p z - lazyMass G y p z) := by
      have hpt : ∀ a b, (G.dist a b : ℝ) * plan a b = (φ a - φ b) * plan a b := by
        intro a b
        rcases eq_or_lt_of_le (hnn a b) with h0 | hpos
        · simp [← h0]
        · rw [htight a b hpos]
      simp_rw [hpt]
      calc ∑ a, ∑ b, (φ a - φ b) * plan a b
          = ∑ a, ∑ b, φ a * plan a b - ∑ a, ∑ b, φ b * plan a b := by
            simp_rw [sub_mul, Finset.sum_sub_distrib]
        _ = ∑ a, φ a * (∑ b, plan a b) - ∑ b, φ b * (∑ a, plan a b) := by
            congr 1
            · congr 1; ext a; rw [← Finset.mul_sum]
            · rw [Finset.sum_comm]; congr 1; ext b; rw [← Finset.mul_sum]
        _ = ∑ z : V, φ z * (lazyMass G x p z - lazyMass G y p z) := by
            simp_rw [hrow, hcol, ← Finset.sum_sub_distrib]; congr 1; ext z; ring
    have hw : transportDistance G (lazyMass G x p) (lazyMass G y p) =
        ∑ z : V, φ z * (lazyMass G x p z - lazyMass G y p z) :=
      le_antisymm (hub.trans_eq hcost) hlb
    have hval := sum_mul_lazyMass_sub hdx hdy p φ
    rw [hφxy, mul_one] at hval
    rw [hw, hval]
    dsimp [C]; field_simp [h1p.ne']; ring
  exact tendsto_const_nhds.congr' (by filter_upwards [heq] with p hp; exact hp.symm)

private lemma curvature_eq_of_eq_deg_shared {G : SimpleGraph V} (hconn : G.Connected)
    {x y : V} (hxy : G.Adj x y)
    (hsh : ∀ z : V, z ≠ x → z ≠ y → (G.Adj x z ↔ G.Adj y z)) :
    HasEdgeCurvature G x y (((deg G x : ℝ) + 1) / (deg G x : ℝ)) := by
  classical
  have hdx := deg_pos_of_adj hxy
  have hdeq : deg G y = deg G x := by
    have heq : Finset.univ.filter (G.Adj y) = insert x ((Finset.univ.filter (G.Adj x)).erase y) := by
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase]
      by_cases hzx : z = x
      · subst hzx; exact ⟨fun _ => Or.inl rfl, fun _ => hxy.symm⟩
      · by_cases hzy : z = y
        · subst hzy; simp [G.loopless.irrefl, hzx]
        · simp [hzx, hzy, (hsh z hzx hzy).symm]
    rw [← deg_eq G y, ← deg_eq G x, heq,
      Finset.card_insert_of_notMem (by simp [G.loopless.irrefl]),
      Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩),
      Nat.sub_add_cancel (by rw [deg_eq G x]; exact hdx)]
  have hne_d : (deg G x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdx.ne'
  set d := (deg G x : ℝ)
  have hpos_d : 0 < d := Nat.cast_pos.mpr hdx
  have hp0 : 1 / (d + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have heq : ∀ᶠ p in 𝓝[Set.Ico (0 : ℝ) 1] (1 : ℝ),
      (1 - transportDistance G (lazyMass G x p) (lazyMass G y p)) / (1 - p) = (d + 1) / d := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hp0)] with p hp hpgt
    have h1p : 0 < 1 - p := sub_pos.mpr hp.2
    have hδ : 0 ≤ p - (1 - p) / d := by
      have : (1 - p) / d ≤ p := (div_le_iff₀ hpos_d).mpr (by
        have := (div_lt_iff₀ (by linarith : 0 < d + 1)).mp hpgt; linarith)
      linarith
    have hμ_eq : ∀ z : V, z ≠ x → z ≠ y → lazyMass G x p z = lazyMass G y p z := by
      intro z hzx hzy; dsimp [lazyMass]
      rw [if_neg hzx, if_neg hzy]
      have hiff := hsh z hzx hzy
      by_cases ha : G.Adj x z
      · rw [if_pos ha, if_pos (hiff.mp ha), deg_eq G x, deg_eq G y, hdeq]
      · rw [if_neg ha, if_neg (fun h => ha (hiff.mpr h))]
    let plan : V → V → ℝ := fun a b =>
      if a = x ∧ b = y then p - (1 - p) / d
      else if a = b then min (lazyMass G x p a) (lazyMass G y p a)
      else 0
    have hnn : ∀ a b, 0 ≤ plan a b := fun a b => by
      dsimp [plan]; split_ifs
      · exact hδ
      · exact le_min (lazyMass_nonneg G x hp.1 hp.2.le a) (lazyMass_nonneg G y hp.1 hp.2.le a)
      · exact le_rfl
    have hmx_x : lazyMass G x p x = p := by simp [lazyMass]
    have hmy_x : lazyMass G y p x = (1 - p) / d := by
      dsimp [lazyMass]; rw [if_neg hxy.ne, if_pos hxy.symm, deg_eq G y, hdeq]
    have hmx_y : lazyMass G x p y = (1 - p) / d := by
      dsimp [lazyMass]; rw [if_neg hxy.ne.symm, if_pos hxy, deg_eq G x]
    have hmy_y : lazyMass G y p y = p := by simp [lazyMass]
    have hrow : ∀ a, ∑ b, plan a b = lazyMass G x p a := fun a => by
      by_cases hax : a = x
      · subst hax
        calc ∑ b, plan a b
            = (∑ b, if b = y then p - (1 - p) / d else 0) +
              (∑ b, if b = a then min (lazyMass G a p a) (lazyMass G y p a) else 0) := by
              rw [← Finset.sum_add_distrib]; congr 1; ext b; dsimp [plan]
              by_cases hby : b = y
              · subst hby; simp [hxy.ne.symm]
              · by_cases hba : b = a
                · subst hba; simp [hby]
                · simp [hby, hba, Ne.symm hba]
          _ = (p - (1 - p) / d) + min p ((1 - p) / d) := by
              simp [hmx_x, hmy_x]
          _ = p := by rw [min_eq_right (by linarith)]; ring
          _ = lazyMass G a p a := hmx_x.symm
      · have hsimp : ∀ b, plan a b = if b = a then min (lazyMass G x p a) (lazyMass G y p a) else 0 := by
          intro b; dsimp [plan]
          by_cases hba : b = a
          · subst hba; simp [hax]
          · simp [hax, hba, Ne.symm hba]
        simp_rw [hsimp, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        by_cases hay : a = y
        · subst hay; rw [hmx_y, hmy_y, min_eq_left (by linarith)]
        · rw [hμ_eq a hax hay, min_self]
    have hcol : ∀ b, ∑ a, plan a b = lazyMass G y p b := fun b => by
      by_cases hby : b = y
      · subst hby
        calc ∑ a, plan a b
            = (∑ a, if a = x then p - (1 - p) / d else 0) +
              (∑ a, if a = b then min (lazyMass G x p b) (lazyMass G b p b) else 0) := by
              rw [← Finset.sum_add_distrib]; congr 1; ext a; dsimp [plan]
              by_cases hax : a = x
              · subst hax; simp [hxy.ne]
              · by_cases hab : a = b
                · subst hab; simp [hax]
                · simp [hax, hab]
          _ = (p - (1 - p) / d) + min ((1 - p) / d) p := by
              simp [hmx_y, hmy_y]
          _ = p := by rw [min_eq_left (by linarith)]; ring
          _ = lazyMass G b p b := hmy_y.symm
      · have hsimp : ∀ a, plan a b = if a = b then min (lazyMass G x p b) (lazyMass G y p b) else 0 := by
          intro a; dsimp [plan]
          by_cases hab : a = b
          · subst hab; simp [hby]
          · simp [hby, hab]
        simp_rw [hsimp, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        by_cases hbx : b = x
        · subst hbx; rw [hmx_x, hmy_x, min_eq_right (by linarith)]
        · rw [hμ_eq b hbx hby, min_self]
    have hcost : ∑ a, ∑ b, (G.dist a b : ℝ) * plan a b = p - (1 - p) / d := by
      have hterm : ∀ a b, (G.dist a b : ℝ) * plan a b =
          if a = x ∧ b = y then p - (1 - p) / d else 0 := fun a b => by
        dsimp [plan]; split_ifs with h1 h2
        · rw [h1.1, h1.2, (SimpleGraph.dist_eq_one_iff_adj.mpr hxy)]; simp
        · rw [h2, G.dist_self]; simp
        · simp
      simp_rw [hterm]
      rw [Finset.sum_eq_single x]
      · simp
      · intro a _ hax; apply Finset.sum_eq_zero; intro b _; simp [hax]
      · intro h; exact absurd (Finset.mem_univ x) h
    let φ : V → ℝ := fun z => if z = x then 1 else 0
    have hφ : ∀ u v, G.Adj u v → |φ u - φ v| ≤ 1 := fun u v _ => by
      dsimp [φ]; split_ifs <;> norm_num
    have hdual : ∑ z : V, φ z * (lazyMass G x p z - lazyMass G y p z) = p - (1 - p) / d := by
      have : ∀ z : V, φ z * (lazyMass G x p z - lazyMass G y p z) =
          if z = x then p - (1 - p) / d else 0 := fun z => by
        dsimp [φ]; split_ifs with h
        · subst h; rw [hmx_x, hmy_x]; ring
        · ring
      simp_rw [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hlb := lip_le_transportDistance hconn
      (lazyMass_nonneg G x hp.1 hp.2.le) (lazyMass_nonneg G y hp.1 hp.2.le)
      (sum_lazyMass hdx p) (sum_lazyMass (hdeq ▸ hdx) p) hφ
    have hub := transportDistance_le_of_plan (G := G) plan hnn hrow hcol
    have hw : transportDistance G (lazyMass G x p) (lazyMass G y p) = p - (1 - p) / d :=
      le_antisymm (hub.trans_eq hcost) (hdual ▸ hlb)
    rw [hw]; field_simp [h1p.ne', hne_d]; ring
  exact tendsto_const_nhds.congr' (by filter_upwards [heq] with p hp; exact hp.symm)

private lemma hasEdgeCurvature_symm {G : SimpleGraph V} {x y : V} {k : ℝ}
    (hk : HasEdgeCurvature G x y k) : HasEdgeCurvature G y x k := by
  have htd : ∀ μ ν : V → ℝ, transportDistance G μ ν = transportDistance G ν μ := fun μ ν => by
    dsimp [transportDistance]; congr 1; ext cost; constructor
    · rintro ⟨plan, hp, hr, hc, rfl⟩
      refine ⟨fun a b => plan b a, fun a b => hp b a, hc, hr, ?_⟩
      rw [Finset.sum_comm]; congr 1; ext a; congr 1; ext b; rw [G.dist_comm]
    · rintro ⟨plan, hp, hr, hc, rfl⟩
      refine ⟨fun a b => plan b a, fun a b => hp b a, hc, hr, ?_⟩
      rw [Finset.sum_comm]; congr 1; ext a; congr 1; ext b; rw [G.dist_comm]
  dsimp [HasEdgeCurvature] at hk ⊢
  simpa only [htd] using hk

private lemma hasEdgeCurvature_unique {G : SimpleGraph V} {x y : V} {k1 k2 : ℝ}
    (h1 : HasEdgeCurvature G x y k1) (h2 : HasEdgeCurvature G x y k2) : k1 = k2 := by
  haveI : (𝓝[Set.Ico (0 : ℝ) 1] (1 : ℝ)).NeBot := right_nhdsWithin_Ico_neBot (by norm_num)
  exact tendsto_nhds_unique h1 h2

end GeneralTransport

section DiameterTwo

private lemma diam_two_dist_two {n : ℕ} {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    {x y : Fin n} (hne : x ≠ y) (hnadj : ¬G.Adj x y) : G.dist x y = 2 → True := fun _ => trivial

private lemma diam_two_adj_eq_two {n : ℕ} {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    (hdiam : G.diam = 2) {x y : Fin n} (hne : x ≠ y) (hnadj : ¬G.Adj x y) :
    G.dist x y = 2 := by
  haveI : Nonempty (Fin n) := hconn.nonempty
  have hle : G.dist x y ≤ 2 := by
    rw [← hdiam]; exact SimpleGraph.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.mp hconn)
  have hpos : 0 < G.dist x y := hconn.pos_dist_of_ne hne
  have hne1 : G.dist x y ≠ 1 := fun h => hnadj (SimpleGraph.dist_eq_one_iff_adj.mp h)
  omega

private lemma diam_two_partner_card {n : ℕ} {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    (hdiam : G.diam = 2)
    (hmatch : ∀ x y z : Fin n, x ≠ y → x ≠ z → ¬G.Adj x y → ¬G.Adj x z → y = z)
    (x : Fin n) :
    deg G x = n - 1 ∨ (deg G x = n - 2 ∧ ∃ x' : Fin n, x' ≠ x ∧ ¬G.Adj x x' ∧ ∀ w, w ≠ x → w ≠ x' → G.Adj x w) := by
  classical
  have hsub : Finset.univ.filter (G.Adj x) ⊆ Finset.univ.erase x := fun w hw =>
    Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hw).2.ne.symm, Finset.mem_univ w⟩
  by_cases hex : ∃ x' : Fin n, x' ≠ x ∧ ¬G.Adj x x'
  · obtain ⟨x', hx'ne, hx'n⟩ := hex
    right
    have heq : Finset.univ.filter (G.Adj x) = (Finset.univ.erase x).erase x' := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · intro h; exact ⟨fun hw => hx'n (hw ▸ h), h.ne.symm, trivial⟩
      · rintro ⟨hw1, hw2, _⟩
        by_contra hna
        exact hw1 (hmatch x w x' hw2.symm hx'ne.symm hna hx'n)
    refine ⟨?_, x', hx'ne, hx'n, fun w h1 h2 => by
      by_contra hna; exact h2 (hmatch x w x' h1.symm hx'ne.symm hna hx'n)⟩
    rw [← deg_eq G x, heq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hx'ne, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  · push Not at hex
    left
    have heq : Finset.univ.filter (G.Adj x) = Finset.univ.erase x := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      exact ⟨fun h => h.ne.symm, fun h => hex w h⟩
    rw [← deg_eq G x, heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

private lemma diam_two_bwd {n : ℕ} {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    (hdiam : G.diam = 2)
    (hmatch : ∀ x y z : Fin n, x ≠ y → x ≠ z → ¬G.Adj x y → ¬G.Adj x z → y = z) :
    BonnetMyersSharpDiameterTwo G := by
  classical
  have hn3 : 3 ≤ n := by
    by_contra h; have hn : n ≤ 2 := by omega
    have hsub : ∀ u v : Fin n, G.dist u v ≤ 1 := fun u v => by
      by_cases huv : u = v
      · subst huv; simp
      · obtain ⟨w, hw⟩ := (hconn u v).exists_walk_length_eq_dist
        have hp_le : G.dist u v ≤ w.toPath.val.length := SimpleGraph.dist_le w.toPath.val
        have hlen_s : w.toPath.val.support.length = w.toPath.val.length + 1 := w.toPath.val.length_support
        have hnodup : w.toPath.val.support.length ≤ n := by
          calc w.toPath.val.support.length ≤ Fintype.card (Fin n) :=
                w.toPath.prop.support_nodup.length_le_card
            _ = n := Fintype.card_fin n
        omega
    haveI : Nonempty (Fin n) := hconn.nonempty
    obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
    have := hsub u v; omega
  have hcurv_pp : ∀ x y x' y' : Fin n, G.Adj x y → x' ≠ x → ¬G.Adj x x' →
      y' ≠ y → ¬G.Adj y y' → HasEdgeCurvature G x y 1 := by
    intro x y x' y' hxy hx'ne hx'n hy'ne hy'n
    have hx'y : x' ≠ y := fun h => hx'n (h ▸ hxy)
    have hy'x : y' ≠ x := fun h => hy'n (h ▸ hxy.symm)
    have hx'y' : x' ≠ y' := fun h => hxy.ne (hmatch x' x y hx'ne hx'y (fun a => hx'n a.symm) (fun a => hy'n (h ▸ a.symm)))
    have hadj_x'y' : G.Adj x' y' := by
      by_contra hna
      have := hmatch x' x y' hx'ne hx'y' (fun a => hx'n a.symm) hna
      exact hy'x this.symm
    have hdx_eq : deg G x = n - 2 := by
      rcases diam_two_partner_card hconn hdiam hmatch x with h | ⟨h, _⟩
      · have hsub : Finset.univ.filter (G.Adj x) ⊆ (Finset.univ.erase x).erase x' := fun w hw =>
          Finset.mem_erase.mpr ⟨fun he => hx'n (he ▸ (Finset.mem_filter.mp hw).2),
            Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hw).2.ne.symm, Finset.mem_univ _⟩⟩
        have hc := Finset.card_le_card hsub
        rw [deg_eq G x, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hx'ne, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hc
        omega
      · exact h
    have hdy_eq : deg G y = n - 2 := by
      rcases diam_two_partner_card hconn hdiam hmatch y with h | ⟨h, _⟩
      · have hsub : Finset.univ.filter (G.Adj y) ⊆ (Finset.univ.erase y).erase y' := fun w hw =>
          Finset.mem_erase.mpr ⟨fun he => hy'n (he ▸ (Finset.mem_filter.mp hw).2),
            Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hw).2.ne.symm, Finset.mem_univ _⟩⟩
        have hc := Finset.card_le_card hsub
        rw [deg_eq G y, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hy'ne, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hc
        omega
      · exact h
    have hadj_x_all : ∀ w, w ≠ x → w ≠ x' → G.Adj x w := fun w h1 h2 => by
      by_contra hna; exact h2 (hmatch x w x' h1.symm hx'ne.symm hna hx'n)
    have hadj_y_all : ∀ w, w ≠ y → w ≠ y' → G.Adj y w := fun w h1 h2 => by
      by_contra hna; exact h2 (hmatch y w y' h1.symm hy'ne.symm hna hy'n)
    let φ : Fin n → ℝ := fun z => if z = x ∨ z = y' then 1 else 0
    have hφ : ∀ u v, G.Adj u v → |φ u - φ v| ≤ 1 := fun u v _ => by
      dsimp [φ]; split_ifs <;> norm_num
    have hφxy : φ x - φ y = 1 := by
      dsimp [φ]; rw [if_pos (Or.inl rfl), if_neg (by push Not; exact ⟨hxy.ne.symm, hy'ne.symm⟩)]; ring
    have hd_pos : (0 : ℝ) < (n - 2 : ℕ) := Nat.cast_pos.mpr (by omega)
    have hp0 : 1 / ((n - 2 : ℕ) + 1 : ℝ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hcurv := curvature_eq_of_plan_lip hconn hxy hφ hp0 (fun p hp_lo hp_hi => by
      set d := ((n - 2 : ℕ) : ℝ)
      have hδ : 0 ≤ p - (1 - p) / d := by
        have hm := (div_le_iff₀ (by linarith : 0 < d + 1)).mp hp_lo
        exact sub_nonneg.mpr ((div_le_iff₀ hd_pos).mpr (by linarith))
      have hε : 0 ≤ (1 - p) / d := div_nonneg (sub_nonneg.mpr hp_hi.le) hd_pos.le
      have hmx : ∀ z, lazyMass G x p z =
          if z = x then p else if z = x' then 0 else (1 - p) / d := fun z => by
        dsimp [lazyMass]; rw [deg_eq G x, hdx_eq]
        by_cases hzx : z = x
        · simp [hzx]
        · rw [if_neg hzx, if_neg hzx]
          by_cases hzx' : z = x'
          · simp [hzx', hx'n]
          · rw [if_neg hzx', if_pos (hadj_x_all z hzx hzx')]
      have hmy : ∀ z, lazyMass G y p z =
          if z = y then p else if z = y' then 0 else (1 - p) / d := fun z => by
        dsimp [lazyMass]; rw [deg_eq G y, hdy_eq]
        by_cases hzy : z = y
        · simp [hzy]
        · rw [if_neg hzy, if_neg hzy]
          by_cases hzy' : z = y'
          · simp [hzy', hy'n]
          · rw [if_neg hzy', if_pos (hadj_y_all z hzy hzy')]
      let plan : Fin n → Fin n → ℝ := fun a b =>
        if a = x ∧ b = y then p - (1 - p) / d
        else if a = y' ∧ b = x' then (1 - p) / d
        else if a = b then
          if a = x ∨ a = y then (1 - p) / d
          else if a = x' ∨ a = y' then 0
          else (1 - p) / d
        else 0
      refine ⟨plan, fun a b => by dsimp [plan]; split_ifs <;> linarith,
        fun a => ?_, fun b => ?_, fun a b hpos => ?_⟩
      · rw [hmx a]
        by_cases hax : a = x
        · subst hax
          have : ∀ b, plan a b = (if b = y then p - (1 - p) / d else 0) + (if b = a then (1 - p) / d else 0) := fun b => by
            dsimp [plan]; by_cases hby : b = y
            · subst hby; rw [if_pos ⟨rfl, rfl⟩, if_pos rfl, if_neg hxy.ne.symm]; ring
            · by_cases hba : b = a
              · subst hba; rw [if_neg (by simp [hby]), if_neg (by simp [hy'x.symm]), if_pos rfl, if_pos (Or.inl rfl), if_neg hby, if_pos rfl]; ring
              · rw [if_neg (by simp [hby]), if_neg (by simp [hy'x.symm]), if_neg (Ne.symm hba), if_neg hby, if_neg hba]; ring
          simp_rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring
        · by_cases hay' : a = y'
          · subst hay'
            have : ∀ b, plan a b = if b = x' then (1 - p) / d else 0 := fun b => by
              dsimp [plan]
              rw [if_neg (by rintro ⟨h, _⟩; exact hy'x h)]
              by_cases hbx' : b = x'
              · rw [if_pos ⟨rfl, hbx'⟩, if_pos hbx']
              · rw [if_neg (by rintro ⟨_, h⟩; exact hbx' h), if_neg hbx']
                by_cases hab : a = b
                · rw [if_pos hab, if_neg (by rintro (h | h); exact hy'x h; exact hy'ne h), if_pos (Or.inr rfl)]
                · rw [if_neg hab]
            simp_rw [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
            rw [if_neg hy'x, if_neg hx'y'.symm]
          · by_cases hax' : a = x'
            · subst hax'
              have : ∀ b, plan a b = 0 := fun b => by
                dsimp [plan]
                rw [if_neg (by rintro ⟨h, _⟩; exact hx'ne h),
                    if_neg (by rintro ⟨h, _⟩; exact hx'y' h)]
                by_cases hab : a = b
                · rw [if_pos hab, if_neg (by rintro (h | h); exact hx'ne h; exact hx'y h), if_pos (Or.inl rfl)]
                · rw [if_neg hab]
              simp [this, hx'ne]
            · by_cases hay : a = y
              · subst hay
                have : ∀ b, plan a b = if b = a then (1 - p) / d else 0 := fun b => by
                  dsimp [plan]
                  rw [if_neg (by rintro ⟨h, _⟩; exact hxy.ne.symm h),
                      if_neg (by rintro ⟨h, _⟩; exact hy'ne.symm h)]
                  by_cases hba : b = a
                  · rw [if_pos hba.symm, if_pos (Or.inr rfl), if_pos hba]
                  · rw [if_neg (fun h => hba h.symm), if_neg hba]
                simp_rw [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
                rw [if_neg hxy.ne.symm, if_neg hx'y.symm]
              · have : ∀ b, plan a b = if b = a then (1 - p) / d else 0 := fun b => by
                  dsimp [plan]
                  rw [if_neg (by rintro ⟨h, _⟩; exact hax h),
                      if_neg (by rintro ⟨h, _⟩; exact hay' h)]
                  by_cases hba : b = a
                  · rw [if_pos hba.symm, if_neg (by rintro (h | h); exact hax h; exact hay h),
                        if_neg (by rintro (h | h); exact hax' h; exact hay' h), if_pos hba]
                  · rw [if_neg (fun h => hba h.symm), if_neg hba]
                simp_rw [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
                rw [if_neg hax, if_neg hax']
      · rw [hmy b]
        by_cases hby : b = y
        · subst hby
          have : ∀ a, plan a b = (if a = x then p - (1 - p) / d else 0) + (if a = b then (1 - p) / d else 0) := fun a => by
            dsimp [plan]
            by_cases hax : a = x
            · rw [if_pos ⟨hax, rfl⟩, if_pos hax, if_neg (hax ▸ hxy.ne)]; ring
            · rw [if_neg (by rintro ⟨h, _⟩; exact hax h),
                  if_neg (by rintro ⟨_, h⟩; exact hx'y.symm h), if_neg hax]
              by_cases hab : a = b
              · rw [if_pos hab, if_pos (Or.inr hab), if_pos hab]; ring
              · rw [if_neg hab, if_neg hab]; ring
          simp_rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring
        · by_cases hbx' : b = x'
          · subst hbx'
            have : ∀ a, plan a b = if a = y' then (1 - p) / d else 0 := fun a => by
              dsimp [plan]
              rw [if_neg (by rintro ⟨_, h⟩; exact hx'y h)]
              by_cases hay' : a = y'
              · rw [if_pos ⟨hay', rfl⟩, if_pos hay']
              · rw [if_neg (by rintro ⟨h, _⟩; exact hay' h), if_neg hay']
                by_cases hab : a = b
                · rw [if_pos hab, if_neg (by rintro (h | h); exact hx'ne (hab ▸ h); exact hx'y (hab ▸ h)), if_pos (Or.inl hab)]
                · rw [if_neg hab]
            simp_rw [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
            rw [if_neg hx'y, if_neg hx'y']
          · by_cases hby' : b = y'
            · subst hby'
              have : ∀ a, plan a b = 0 := fun a => by
                dsimp [plan]
                rw [if_neg (by rintro ⟨_, h⟩; exact hy'ne h),
                    if_neg (by rintro ⟨_, h⟩; exact hx'y'.symm h)]
                by_cases hab : a = b
                · rw [if_pos hab, if_neg (by rintro (h | h); exact hy'x (hab ▸ h); exact hy'ne (hab ▸ h)), if_pos (Or.inr hab)]
                · rw [if_neg hab]
              simp [this, hy'ne]
            · by_cases hbx : b = x
              · subst hbx
                have : ∀ a, plan a b = if a = b then (1 - p) / d else 0 := fun a => by
                  dsimp [plan]
                  by_cases hab : a = b
                  · rw [if_neg (by rintro ⟨_, h⟩; exact hxy.ne h),
                        if_neg (by rintro ⟨_, h⟩; exact hx'ne h.symm),
                        if_pos hab, if_pos (Or.inl hab), if_pos hab]
                  · rw [if_neg (by rintro ⟨_, h⟩; exact hxy.ne h),
                        if_neg (by rintro ⟨_, h⟩; exact hx'ne h.symm),
                        if_neg hab, if_neg hab]
                simp_rw [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
                rw [if_neg hxy.ne, if_neg hy'x.symm]
              · have : ∀ a, plan a b = if a = b then (1 - p) / d else 0 := fun a => by
                  dsimp [plan]
                  rw [if_neg (by rintro ⟨_, h⟩; exact hby h),
                      if_neg (by rintro ⟨_, h⟩; exact hbx' h)]
                  by_cases hab : a = b
                  · rw [if_pos hab, if_neg (by rintro (h | h); exact hbx (hab ▸ h); exact hby (hab ▸ h)),
                        if_neg (by rintro (h | h); exact hbx' (hab ▸ h); exact hby' (hab ▸ h)), if_pos hab]
                  · rw [if_neg hab, if_neg hab]
                simp_rw [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
                rw [if_neg hby, if_neg hby']
      · dsimp [plan] at hpos
        by_cases h1 : a = x ∧ b = y
        · rw [h1.1, h1.2, SimpleGraph.dist_eq_one_iff_adj.mpr hxy]; dsimp [φ]
          rw [if_pos (Or.inl rfl), if_neg (by rintro (h | h); exact hxy.ne.symm h; exact hy'ne.symm h)]; norm_num
        · rw [if_neg h1] at hpos
          by_cases h2 : a = y' ∧ b = x'
          · rw [h2.1, h2.2, SimpleGraph.dist_eq_one_iff_adj.mpr hadj_x'y'.symm]; dsimp [φ]
            rw [if_pos (Or.inr rfl), if_neg (by rintro (h | h); exact hx'ne h; exact hx'y' h)]; norm_num
          · rw [if_neg h2] at hpos
            by_cases h3 : a = b
            · rw [h3, G.dist_self]; simp
            · rw [if_neg h3] at hpos; linarith) hφxy
    have hφy0 : φ y = 0 := by
      dsimp [φ]; rw [if_neg (by rintro (h | h); exact hxy.ne.symm h; exact hy'ne.symm h)]
    have hsum_x : ∑ z ∈ Finset.univ.filter (G.Adj x), (φ z - φ y) = 1 := by
      have : ∀ z ∈ Finset.univ.filter (G.Adj x), φ z - φ y = if z = y' then 1 else 0 := fun z hz => by
        have hzx : z ≠ x := (Finset.mem_filter.mp hz).2.ne.symm
        rw [hφy0, sub_zero]; dsimp [φ]
        by_cases hzy' : z = y'
        · rw [if_pos (Or.inr hzy'), if_pos hzy']
        · rw [if_neg (by rintro (h | h); exact hzx h; exact hzy' h), if_neg hzy']
      rw [Finset.sum_congr rfl this, Finset.sum_ite_eq', if_pos (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj_x_all y' hy'x hx'y'.symm⟩)]
    have hsum_y : ∑ z ∈ Finset.univ.filter (G.Adj y), (φ z - φ y) = 1 := by
      have : ∀ z ∈ Finset.univ.filter (G.Adj y), φ z - φ y = if z = x then 1 else 0 := fun z hz => by
        have hzy' : z ≠ y' := fun h => hy'n (h ▸ (Finset.mem_filter.mp hz).2)
        rw [hφy0, sub_zero]; dsimp [φ]
        by_cases hzx : z = x
        · rw [if_pos (Or.inl hzx), if_pos hzx]
        · rw [if_neg (by rintro (h | h); exact hzx h; exact hzy' h), if_neg hzx]
      rw [Finset.sum_congr rfl this, Finset.sum_ite_eq', if_pos (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy.symm⟩)]
    rw [hsum_x, hsum_y, hdx_eq, hdy_eq] at hcurv
    convert hcurv using 1; ring
  have hcurv_pf : ∀ x y x' : Fin n, G.Adj x y → x' ≠ x → ¬G.Adj x x' →
      deg G y = n - 1 → HasEdgeCurvature G x y 1 := by
    intro x y x' hxy hx'ne hx'n hdy_eq
    have hx'y : x' ≠ y := fun h => hx'n (h ▸ hxy)
    have hdx_eq : deg G x = n - 2 := by
      rcases diam_two_partner_card hconn hdiam hmatch x with h | ⟨h, _⟩
      · have hsub : Finset.univ.filter (G.Adj x) ⊆ (Finset.univ.erase x).erase x' := fun w hw =>
          Finset.mem_erase.mpr ⟨fun he => hx'n (he ▸ (Finset.mem_filter.mp hw).2),
            Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hw).2.ne.symm, Finset.mem_univ _⟩⟩
        have hc := Finset.card_le_card hsub
        rw [deg_eq G x, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hx'ne, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hc
        omega
      · exact h
    have hadj_x_all : ∀ w, w ≠ x → w ≠ x' → G.Adj x w := fun w h1 h2 => by
      by_contra hna; exact h2 (hmatch x w x' h1.symm hx'ne.symm hna hx'n)
    have hadj_y_all : ∀ w, w ≠ y → G.Adj y w := fun w hw => by
      by_contra hna
      have hsub : Finset.univ.filter (G.Adj y) ⊆ (Finset.univ.erase y).erase w := fun z hz =>
        Finset.mem_erase.mpr ⟨fun he => hna (he ▸ (Finset.mem_filter.mp hz).2),
          Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hz).2.ne.symm, Finset.mem_univ _⟩⟩
      have hc := Finset.card_le_card hsub
      rw [deg_eq G y, hdy_eq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hw, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hc
      omega
    let φ : Fin n → ℝ := fun z => if z = x then 1 else if z = x' then -1 else 0
    have hφ : ∀ u v, G.Adj u v → |φ u - φ v| ≤ 1 := fun u v huv => by
      dsimp [φ]
      by_cases hu1 : u = x
      · have hvnx : v ≠ x := fun h => G.loopless.irrefl x (by rw [hu1, h] at huv; exact huv)
        have hvnx' : v ≠ x' := fun h => hx'n (by rw [hu1, h] at huv; exact huv)
        rw [if_pos hu1, if_neg hvnx, if_neg hvnx']; norm_num
      · by_cases hu2 : u = x'
        · have hvnx : v ≠ x := fun h => hx'n (by rw [hu2, h] at huv; exact huv.symm)
          have hvnx' : v ≠ x' := fun h => G.loopless.irrefl x' (by rw [hu2, h] at huv; exact huv)
          rw [if_neg hu1, if_pos hu2, if_neg hvnx, if_neg hvnx']; norm_num
        · rw [if_neg hu1, if_neg hu2]
          by_cases hv1 : v = x
          · rw [if_pos hv1]; norm_num
          · rw [if_neg hv1]
            by_cases hv2 : v = x'
            · rw [if_pos hv2]; norm_num
            · rw [if_neg hv2]; norm_num
    have hφxy : φ x - φ y = 1 := by
      dsimp [φ]; rw [if_pos rfl, if_neg hxy.ne.symm, if_neg hx'y.symm]; ring
    have hd1 : (0 : ℝ) < (n - 2 : ℕ) := Nat.cast_pos.mpr (by omega)
    have hd2 : (0 : ℝ) < (n - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
    have hp0 : 1 / ((n - 2 : ℕ) + 1 : ℝ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hcurv := curvature_eq_of_plan_lip hconn hxy hφ hp0 (fun p hp_lo hp_hi => by
      set d1 := ((n - 2 : ℕ) : ℝ)
      set d2 := ((n - 1 : ℕ) : ℝ)
      have hd_diff : d2 = d1 + 1 := by dsimp [d1, d2]; exact_mod_cast (by omega : n - 1 = (n - 2) + 1)
      have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp_hi.le
      have hpx : 0 ≤ p - (1 - p) / d1 := by
        have hm := (div_le_iff₀ (by linarith : 0 < d1 + 1)).mp hp_lo
        exact sub_nonneg.mpr ((div_le_iff₀ hd1).mpr (by linarith))
      have hmx : ∀ z, lazyMass G x p z =
          if z = x then p else if z = x' then 0 else (1 - p) / d1 := fun z => by
        dsimp [lazyMass]; rw [deg_eq G x, hdx_eq]
        by_cases hzx : z = x
        · simp [hzx]
        · rw [if_neg hzx, if_neg hzx]
          by_cases hzx' : z = x'
          · simp [hzx', hx'n]
          · rw [if_neg hzx', if_pos (hadj_x_all z hzx hzx')]
      have hmy : ∀ z, lazyMass G y p z =
          if z = y then p else (1 - p) / d2 := fun z => by
        dsimp [lazyMass]; rw [deg_eq G y, hdy_eq]
        by_cases hzy : z = y
        · simp [hzy]
        · rw [if_neg hzy, if_neg hzy, if_pos (hadj_y_all z hzy)]
      let plan : Fin n → Fin n → ℝ := fun a b =>
        if a = x ∧ b = y then p - (1 - p) / d1
        else if a = x ∧ b = x' then (1 - p) / (d1 * d2)
        else if a ≠ x ∧ a ≠ y ∧ a ≠ x' ∧ b = x' then (1 - p) / (d1 * d2)
        else if a = b then
          if a = x then (1 - p) / d2
          else if a = y then (1 - p) / d1
          else if a = x' then 0
          else (1 - p) / d2
        else 0
      have hε2 : 0 ≤ (1 - p) / d2 := div_nonneg h1p hd2.le
      have hε1 : 0 ≤ (1 - p) / d1 := div_nonneg h1p hd1.le
      have hε12 : 0 ≤ (1 - p) / (d1 * d2) := div_nonneg h1p (mul_nonneg hd1.le hd2.le)
      have hsum_step : (1 - p) / (d1 * d2) + (1 - p) / d2 = (1 - p) / d1 := by
        field_simp [hd1.ne', hd2.ne']; rw [hd_diff]; ring
      refine ⟨plan, fun a b => by dsimp [plan]; split_ifs <;> linarith,
        fun a => ?_, fun b => ?_, fun a b hpos => ?_⟩
      · rw [hmx a]
        by_cases hax : a = x
        · subst hax
          have hpt : ∀ b, plan a b = (if b = y then p - (1 - p) / d1 else 0) +
              (if b = x' then (1 - p) / (d1 * d2) else 0) +
              (if b = a then (1 - p) / d2 else 0) := fun b => by
            dsimp [plan]
            by_cases hby : b = y
            · rw [if_pos ⟨rfl, hby⟩, if_pos hby, if_neg (by rw [hby]; exact hx'y.symm), if_neg (by rw [hby]; exact hxy.ne.symm)]; ring
            · rw [if_neg (by rintro ⟨_, h⟩; exact hby h), if_neg hby]
              by_cases hbx' : b = x'
              · rw [if_pos ⟨rfl, hbx'⟩, if_pos hbx', if_neg (by rw [hbx']; exact hx'ne)]; ring
              · rw [if_neg (by rintro ⟨_, h⟩; exact hbx' h),
                    if_neg (by rintro ⟨h, _⟩; exact h rfl), if_neg hbx']
                by_cases hba : b = a
                · rw [if_pos hba.symm, if_pos rfl, if_pos hba]; ring
                · rw [if_neg (fun h => hba h.symm), if_neg hba]; ring
          simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          linarith
        · by_cases hay : a = y
          · subst hay
            have hpt : ∀ b, plan a b = if b = a then (1 - p) / d1 else 0 := fun b => by
              dsimp [plan]
              rw [if_neg (by rintro ⟨h, _⟩; exact hxy.ne.symm h),
                  if_neg (by rintro ⟨h, _⟩; exact hxy.ne.symm h),
                  if_neg (by rintro ⟨_, h, _⟩; exact h rfl)]
              by_cases hba : b = a
              · rw [if_pos hba.symm, if_neg hxy.ne.symm, if_pos rfl, if_pos hba]
              · rw [if_neg (fun h => hba h.symm), if_neg hba]
            simp_rw [hpt, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
            rw [if_neg hxy.ne.symm, if_neg hx'y.symm]
          · by_cases hax' : a = x'
            · subst hax'
              have hpt : ∀ b, plan a b = 0 := fun b => by dsimp [plan]; simp [hx'ne, hx'y]
              simp [hpt, hx'ne]
            · have hpt : ∀ b, plan a b = (if b = x' then (1 - p) / (d1 * d2) else 0) +
                  (if b = a then (1 - p) / d2 else 0) := fun b => by
                dsimp [plan]
                rw [if_neg (by rintro ⟨h, _⟩; exact hax h),
                    if_neg (by rintro ⟨h, _⟩; exact hax h)]
                by_cases hbx' : b = x'
                · rw [if_pos ⟨hax, hay, hax', hbx'⟩, if_pos hbx', if_neg (by rw [hbx']; exact Ne.symm hax')]; ring
                · rw [if_neg (by rintro ⟨_, _, _, h⟩; exact hbx' h), if_neg hbx']
                  by_cases hba : b = a
                  · rw [if_pos hba.symm, if_neg hax, if_neg hay, if_neg hax', if_pos hba]; ring
                  · rw [if_neg (fun h => hba h.symm), if_neg hba]; ring
              simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
              rw [if_neg hax, if_neg hax']; exact hsum_step
      · rw [hmy b]
        by_cases hby : b = y
        · subst hby
          have hpt : ∀ a, plan a b = (if a = x then p - (1 - p) / d1 else 0) +
              (if a = b then (1 - p) / d1 else 0) := fun a => by
            dsimp [plan]
            by_cases hax : a = x
            · rw [if_pos ⟨hax, rfl⟩, if_pos hax, if_neg (by rw [hax]; exact hxy.ne)]; ring
            · rw [if_neg (by rintro ⟨h, _⟩; exact hax h),
                  if_neg (by rintro ⟨_, h⟩; exact hx'y.symm h),
                  if_neg (by rintro ⟨_, _, _, h⟩; exact hx'y.symm h), if_neg hax]
              by_cases hab : a = b
              · subst hab; simp [hax, hx'y.symm]
              · simp [hax, hab, hx'y.symm]
          simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring
        · by_cases hbx' : b = x'
          · subst hbx'
            let rest : Finset (Fin n) := ((Finset.univ.erase x).erase y).erase b
            have hcard_rest : rest.card = n - 3 := by
              rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hx'y, Finset.mem_erase.mpr ⟨hx'ne, Finset.mem_univ _⟩⟩),
                Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.ne.symm, Finset.mem_univ _⟩),
                Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
            have hpt : ∀ a, plan a b = (if a = x then (1 - p) / (d1 * d2) else 0) +
                (if a ∈ rest then (1 - p) / (d1 * d2) else 0) := fun a => by
              have hmem : a ∈ rest ↔ a ≠ b ∧ a ≠ y ∧ a ≠ x := by simp [rest]
              dsimp [plan]
              by_cases hax : a = x
              · subst hax
                simp [hx'y, hmem]
              · by_cases hay : a = y
                · subst hay
                  simp [hax, hx'y.symm, hmem]
                · by_cases hab : a = b
                  · subst hab
                    simp [hax, hay, hmem]
                  · simp [hax, hay, hab, hmem]
            simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
              Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, hcard_rest]
            rw [if_pos True.intro, if_neg hx'y]
            have hn3c : ((n - 3 : ℕ) : ℝ) + 1 = d1 := by dsimp [d1]; exact_mod_cast (by omega : (n - 3) + 1 = n - 2)
            field_simp [hd1.ne', hd2.ne']; rw [← hn3c]; ring
          · by_cases hbx : b = x
            · subst hbx
              have hpt : ∀ a, plan a b = if a = b then (1 - p) / d2 else 0 := fun a => by
                dsimp [plan]
                rw [if_neg (by rintro ⟨_, h⟩; exact hxy.ne h),
                    if_neg (by rintro ⟨_, h⟩; exact hx'ne.symm h),
                    if_neg (by rintro ⟨_, _, _, h⟩; exact hx'ne.symm h)]
                by_cases hab : a = b
                · rw [if_pos hab, if_pos hab, if_pos hab]
                · rw [if_neg hab, if_neg hab]
              simp_rw [hpt, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
              rw [if_neg hxy.ne]
            · have hpt : ∀ a, plan a b = if a = b then (1 - p) / d2 else 0 := fun a => by
                dsimp [plan]
                rw [if_neg (by rintro ⟨_, h⟩; exact hby h),
                    if_neg (by rintro ⟨_, h⟩; exact hbx' h),
                    if_neg (by rintro ⟨_, _, _, h⟩; exact hbx' h)]
                by_cases hab : a = b
                · rw [if_pos hab, if_neg (hab ▸ hbx), if_neg (hab ▸ hby), if_neg (hab ▸ hbx'), if_pos hab]
                · rw [if_neg hab, if_neg hab]
              simp_rw [hpt, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
              rw [if_neg hby]
      · dsimp [plan] at hpos
        by_cases h1 : a = x ∧ b = y
        · rw [h1.1, h1.2, SimpleGraph.dist_eq_one_iff_adj.mpr hxy]; dsimp [φ]
          rw [if_pos rfl, if_neg hxy.ne.symm, if_neg hx'y.symm]; norm_num
        · rw [if_neg h1] at hpos
          by_cases h2 : a = x ∧ b = x'
          · rw [h2.1, h2.2, diam_two_adj_eq_two hconn hdiam hx'ne.symm hx'n]; dsimp [φ]
            rw [if_pos rfl, if_neg hx'ne, if_pos rfl]; norm_num
          · rw [if_neg h2] at hpos
            by_cases h3 : a ≠ x ∧ a ≠ y ∧ a ≠ x' ∧ b = x'
            · rw [h3.2.2.2]
              have hadj_ax' : G.Adj a x' := by
                by_contra hna; exact h3.1 (hmatch x' a x (fun h => h3.2.2.1 h.symm) hx'ne (fun h => hna h.symm) (fun h => hx'n h.symm))
              rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj_ax']; dsimp [φ]
              rw [if_neg h3.1, if_neg h3.2.2.1, if_neg hx'ne, if_pos rfl]; norm_num
            · rw [if_neg h3] at hpos
              by_cases h4 : a = b
              · rw [h4, G.dist_self]; simp
              · rw [if_neg h4] at hpos; linarith) hφxy
    have hsum_x : ∑ z ∈ Finset.univ.filter (G.Adj x), (φ z - φ y) = 0 := by
      refine Finset.sum_eq_zero fun z hz => ?_
      have hzx : z ≠ x := (Finset.mem_filter.mp hz).2.ne.symm
      have hzx' : z ≠ x' := fun h => hx'n (h ▸ (Finset.mem_filter.mp hz).2)
      dsimp [φ]; rw [if_neg hzx, if_neg hzx', if_neg hxy.ne.symm, if_neg hx'y.symm]; ring
    have hsum_y : ∑ z ∈ Finset.univ.filter (G.Adj y), (φ z - φ y) = 0 := by
      have : ∀ z ∈ Finset.univ.filter (G.Adj y), φ z - φ y =
          (if z = x then 1 else 0) + (if z = x' then -1 else 0) := fun z _ => by
        dsimp [φ]; rw [if_neg hxy.ne.symm, if_neg hx'y.symm]
        by_cases hzx : z = x
        · simp [hzx, hx'ne.symm]
        · by_cases hzx' : z = x'
          · simp [hzx', hx'ne]
          · simp [hzx, hzx']
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
        if_pos (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy.symm⟩),
        if_pos (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj_y_all x' hx'y⟩)]
      ring
    rw [hsum_x, hsum_y] at hcurv
    simpa using hcurv
  constructor
  · intro x y hxy
    rcases diam_two_partner_card hconn hdiam hmatch x with hdx | ⟨hdx, x', hx'ne, hx'n, _⟩
    · rcases diam_two_partner_card hconn hdiam hmatch y with hdy | ⟨hdy, y', hy'ne, hy'n, _⟩
      · refine ⟨((deg G x : ℝ) + 1) / (deg G x : ℝ), ?_, ?_⟩
        · have hpos : (0 : ℝ) < (deg G x : ℝ) := Nat.cast_pos.mpr (deg_pos_of_adj hxy)
          exact (one_le_div hpos).mpr (by linarith)
        · exact curvature_eq_of_eq_deg_shared hconn hxy fun z hzx hzy => by
            have hx_all : ∀ w, w ≠ x → G.Adj x w := fun w hw => by
              by_contra hna
              have hsub : Finset.univ.filter (G.Adj x) ⊆ (Finset.univ.erase x).erase w := fun z hz =>
                Finset.mem_erase.mpr ⟨fun he => hna (he ▸ (Finset.mem_filter.mp hz).2),
                  Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hz).2.ne.symm, Finset.mem_univ _⟩⟩
              have hc := Finset.card_le_card hsub
              rw [deg_eq G x, hdx, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hw, Finset.mem_univ _⟩),
                Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hc; omega
            have hy_all : ∀ w, w ≠ y → G.Adj y w := fun w hw => by
              by_contra hna
              have hsub : Finset.univ.filter (G.Adj y) ⊆ (Finset.univ.erase y).erase w := fun z hz =>
                Finset.mem_erase.mpr ⟨fun he => hna (he ▸ (Finset.mem_filter.mp hz).2),
                  Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hz).2.ne.symm, Finset.mem_univ _⟩⟩
              have hc := Finset.card_le_card hsub
              rw [deg_eq G y, hdy, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hw, Finset.mem_univ _⟩),
                Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hc; omega
            exact ⟨fun _ => hy_all z hzy, fun _ => hx_all z hzx⟩
      · exact ⟨1, le_rfl, hasEdgeCurvature_symm (hcurv_pf y x y' hxy.symm hy'ne hy'n hdx)⟩
    · rcases diam_two_partner_card hconn hdiam hmatch y with hdy | ⟨hdy, y', hy'ne, hy'n, _⟩
      · exact ⟨1, le_rfl, hcurv_pf x y x' hxy hx'ne hx'n hdy⟩
      · exact ⟨1, le_rfl, hcurv_pp x y x' y' hxy hx'ne hx'n hy'ne hy'n⟩
  · -- Existence of edge with curvature 1
    have hpair : ∃ x x' : Fin n, x ≠ x' ∧ ¬G.Adj x x' := by
      by_contra h; push Not at h
      haveI : Nonempty (Fin n) := hconn.nonempty
      obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
      have : G.dist u v ≤ 1 := by
        by_cases he : u = v
        · subst he; simp
        · rw [SimpleGraph.dist_eq_one_iff_adj.mpr (h u v he)]
      omega
    obtain ⟨x, x', hx'ne, hx'n⟩ := hpair
    have hdist2 := diam_two_adj_eq_two hconn hdiam hx'ne hx'n
    obtain ⟨w, hw⟩ := (hconn x x').exists_walk_length_eq_dist
    rw [hdist2] at hw
    cases w with
    | nil => simp at hw
    | @cons _ y _ hxy w1 =>
      cases w1 with
      | nil => simp at hw
      | @cons _ z _ hyz w2 =>
        cases w2 with
        | nil =>
          rcases diam_two_partner_card hconn hdiam hmatch y with hdy | ⟨_, y', hy'ne, hy'n, _⟩
          · exact ⟨x, y, hxy, hcurv_pf x y x' hxy hx'ne.symm hx'n hdy⟩
          · exact ⟨x, y, hxy, hcurv_pp x y x' y' hxy hx'ne.symm hx'n hy'ne hy'n⟩
        | cons _ _ => simp at hw

private lemma diam_two_same_deg_le_one {n : ℕ} {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    {x y : Fin n} (hxy : G.Adj x y) (hdeq : deg G x = deg G y)
    {k : ℝ} (hk1 : 1 ≤ k) (hk : HasEdgeCurvature G x y k) :
    (by classical exact (Finset.univ.filter fun z => G.Adj x z ∧ ¬G.Adj y z ∧ z ≠ y).card) ≤ 1 := by
  classical
  let φ : Fin n → ℝ := fun z => if z = x ∨ (G.Adj x z ∧ ¬G.Adj y z ∧ z ≠ y) then 1 else 0
  have hφ : ∀ u v, G.Adj u v → |φ u - φ v| ≤ 1 := fun u v _ => by
    dsimp [φ]; split_ifs <;> norm_num
  have hφx : φ x = 1 := by dsimp [φ]; rw [if_pos (Or.inl rfl)]
  have hφy : φ y = 0 := by dsimp [φ]; rw [if_neg (by rintro (h | ⟨_, _, h⟩); exact hxy.ne.symm h; exact h rfl)]
  have hφxy : φ x - φ y = 1 := by rw [hφx, hφy]; ring
  have hbound := curvature_le_of_lip hconn hxy hk hφ hφxy
  have hsum_x : ∑ z ∈ Finset.univ.filter (G.Adj x), (φ z - φ y) =
      ((Finset.univ.filter fun z => G.Adj x z ∧ ¬G.Adj y z ∧ z ≠ y).card : ℝ) := by
    have hpt : ∀ z ∈ Finset.univ.filter (G.Adj x), φ z - φ y =
        if z ∈ Finset.univ.filter (fun z => G.Adj x z ∧ ¬G.Adj y z ∧ z ≠ y) then 1 else 0 := by
      intro z hz
      have hzx : G.Adj x z := (Finset.mem_filter.mp hz).2
      rw [hφy, sub_zero]; dsimp [φ]
      by_cases hzy : z = y
      · simp [hzy, hxy.ne.symm]
      · by_cases hyz : G.Adj y z
        · simp [hzx.ne.symm, hyz, hzy]
        · simp [hzx, hyz, hzy]
    rw [Finset.sum_congr rfl hpt, Finset.sum_ite_mem, Finset.inter_eq_right.mpr
      (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2.1⟩),
      Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsum_y : ∑ z ∈ Finset.univ.filter (G.Adj y), (φ z - φ y) = 1 := by
    have hpt : ∀ z ∈ Finset.univ.filter (G.Adj y), φ z - φ y = if z = x then 1 else 0 := by
      intro z hz
      have hzy : G.Adj y z := (Finset.mem_filter.mp hz).2
      rw [hφy, sub_zero]; dsimp [φ]
      by_cases hzx : z = x
      · simp [hzx]
      · simp [hzx, hzy]
    rw [Finset.sum_congr rfl hpt, Finset.sum_ite_eq',
      if_pos (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy.symm⟩)]
  have hdx : (0 : ℝ) < (deg G x : ℝ) := Nat.cast_pos.mpr (deg_pos_of_adj hxy)
  rw [hsum_x, hsum_y, hdeq] at hbound
  have hle : ((Finset.univ.filter fun z => G.Adj x z ∧ ¬G.Adj y z ∧ z ≠ y).card : ℝ) ≤ 1 := by
    have h1 : ((Finset.univ.filter fun z => G.Adj x z ∧ ¬G.Adj y z ∧ z ≠ y).card : ℝ) / (deg G y : ℝ) ≤
        1 / (deg G y : ℝ) := by linarith
    have hd : (0 : ℝ) < (deg G y : ℝ) := Nat.cast_pos.mpr (deg_pos_of_adj hxy.symm)
    have := mul_le_mul_of_nonneg_right h1 hd.le
    field_simp [hd.ne'] at this; linarith
  exact_mod_cast hle

private lemma diam_two_same_deg_square {n : ℕ} {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    {x y x' : Fin n} (hxy : G.Adj x y) (hdeq : deg G x = deg G y)
    (hxx' : G.Adj x x') (hyx' : ¬G.Adj y x') (hx'y : x' ≠ y)
    {k : ℝ} (hk1 : 1 ≤ k) (hk : HasEdgeCurvature G x y k) :
    ∃ y' : Fin n, G.Adj y y' ∧ ¬G.Adj x y' ∧ y' ≠ x ∧ G.Adj x' y' := by
  classical
  by_contra hno; push Not at hno
  let φ : Fin n → ℝ := fun z =>
    if z = x' then 2 else if z = y ∨ (G.Adj y z ∧ ¬G.Adj x z ∧ z ≠ x) then 0 else 1
  have hφ : ∀ u v, G.Adj u v → |φ u - φ v| ≤ 1 := fun u v huv => by
    dsimp [φ]
    by_cases hu : u = x'
    · subst hu
      have hv0 : ¬(v = y ∨ (G.Adj y v ∧ ¬G.Adj x v ∧ v ≠ x)) := by
        rintro (rfl | ⟨h1, h2, h3⟩)
        · exact hyx' huv.symm
        · exact hno v h1 h2 h3 huv
      rw [if_pos rfl, if_neg huv.ne.symm, if_neg hv0]; norm_num
    · by_cases hv : v = x'
      · subst hv
        have hu0 : ¬(u = y ∨ (G.Adj y u ∧ ¬G.Adj x u ∧ u ≠ x)) := by
          rintro (rfl | ⟨h1, h2, h3⟩)
          · exact hyx' huv
          · exact hno u h1 h2 h3 huv.symm
        rw [if_neg hu, if_pos rfl, if_neg hu0]; norm_num
      · rw [if_neg hu, if_neg hv]; split_ifs <;> norm_num
  have hφx : φ x = 1 := by
    dsimp [φ]; rw [if_neg hxx'.ne, if_neg (by push Not; exact ⟨hxy.ne, fun _ _ => rfl⟩)]
  have hφy : φ y = 0 := by
    dsimp [φ]; rw [if_neg hx'y.symm, if_pos (Or.inl rfl)]
  have hbound := curvature_le_of_lip hconn hxy hk hφ (by rw [hφx, hφy]; ring)
  have hcard_le1 := diam_two_same_deg_le_one hconn hxy hdeq hk1 hk
  have hSx_eq : (Finset.univ.filter fun z => G.Adj x z ∧ ¬G.Adj y z ∧ z ≠ y) = {x'} := by
    have hmem : x' ∈ Finset.univ.filter fun z => G.Adj x z ∧ ¬G.Adj y z ∧ z ≠ y :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxx', hyx', hx'y⟩
    ext z; simp only [Finset.mem_singleton]
    constructor
    · intro hz; by_contra hne
      have := Finset.one_lt_card.mpr ⟨z, hz, x', hmem, hne⟩; omega
    · rintro rfl; exact hmem
  have hsum_x : ∑ z ∈ Finset.univ.filter (G.Adj x), (φ z - φ y) = (deg G x : ℝ) := by
    have hpt : ∀ z ∈ Finset.univ.filter (G.Adj x), φ z - φ y =
        1 + (if z = x' then 1 else 0) + (if z = y then -1 else 0) := by
      intro z hz
      have hzx : G.Adj x z := (Finset.mem_filter.mp hz).2
      rw [hφy, sub_zero]; dsimp [φ]
      by_cases h1 : z = x'
      · rw [h1, if_pos rfl, if_pos rfl, if_neg hx'y]; ring
      · by_cases h2 : z = y
        · subst h2; simp [h1]
        · simp [h1, h2, hzx]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_ite_eq', Finset.sum_ite_eq',
      if_pos (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxx'⟩),
      if_pos (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩), deg_eq G x]
    ring
  have hsum_y : ∑ z ∈ Finset.univ.filter (G.Adj y), (φ z - φ y) ≤ (deg G y : ℝ) - 1 := by
    let S := Finset.univ.filter fun z => G.Adj y z ∧ ¬G.Adj x z ∧ z ≠ x
    let I := Finset.univ.filter (G.Adj x) ∩ Finset.univ.filter (G.Adj y)
    have hpart : I.card + 2 = deg G x := by
      have hsub_union : Finset.univ.filter (G.Adj x) = I ∪ ({x', y} : Finset (Fin n)) := by
        ext z; simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hxz
          by_cases hzy : z = y
          · exact Or.inr (Or.inr hzy)
          · by_cases hyz : G.Adj y z
            · exact Or.inl ⟨hxz, hyz⟩
            · have hm : z ∈ Finset.univ.filter fun z => G.Adj x z ∧ ¬G.Adj y z ∧ z ≠ y :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxz, hyz, hzy⟩
              rw [hSx_eq, Finset.mem_singleton] at hm; exact Or.inr (Or.inl hm)
        · rintro (⟨hxz, _⟩ | rfl | rfl)
          · exact hxz
          · exact hxx'
          · exact hxy
      have hdisj : Disjoint I ({x', y} : Finset (Fin n)) := by
        rw [Finset.disjoint_right]; intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        simp only [I, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
        rcases hz with hz | hz <;> rw [hz]
        · exact fun _ => hyx'
        · exact fun _ => G.loopless.irrefl y
      have := congrArg Finset.card hsub_union
      rw [deg_eq G x, Finset.card_union_of_disjoint hdisj, Finset.card_pair hx'y] at this
      exact this.symm
    have hS_card : 1 ≤ S.card := by
      have hdisj2 : Disjoint I (insert x S) := by
        rw [Finset.disjoint_right]; intro z hz
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, S] at hz
        simp only [I, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
        rcases hz with hz | ⟨_, hnx, _⟩
        · rw [hz]; exact fun h => absurd h (G.loopless.irrefl x)
        · exact fun h => absurd h hnx
      have heq2 : Finset.univ.filter (G.Adj y) = I ∪ insert x S := by
        ext z; simp only [I, Finset.mem_union, Finset.mem_inter, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, S]
        constructor
        · intro hyz
          by_cases hzx : z = x
          · exact Or.inr (Or.inl hzx)
          · by_cases hxz : G.Adj x z
            · exact Or.inl ⟨hxz, hyz⟩
            · exact Or.inr (Or.inr ⟨hyz, hxz, hzx⟩)
        · rintro (⟨_, h⟩ | rfl | ⟨h, _, _⟩)
          · exact h
          · exact hxy.symm
          · exact h
      have hc := congrArg Finset.card heq2
      rw [deg_eq G y, Finset.card_union_of_disjoint hdisj2, Finset.card_insert_of_notMem (by
        simp [S])] at hc
      have hpe : I.card + 2 = deg G y := hpart.trans hdeq
      omega
    have hpt : ∀ z ∈ Finset.univ.filter (G.Adj y), φ z - φ y = if z ∈ S then 0 else 1 := by
      intro z hz
      have hzy : G.Adj y z := (Finset.mem_filter.mp hz).2
      have hzx' : z ≠ x' := fun h => hyx' (h ▸ hzy)
      rw [hφy, sub_zero]; dsimp [φ]; rw [if_neg hzx']
      by_cases hzs : z ∈ S
      · rw [if_pos (Or.inr (Finset.mem_filter.mp hzs).2), if_pos hzs]
      · rw [if_neg hzs, if_neg]
        rintro (hz | h)
        · exact G.loopless.irrefl y (hz ▸ hzy)
        · exact hzs (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hpt' : ∀ z ∈ Finset.univ.filter (G.Adj y), φ z - φ y = 1 - (if z ∈ S then 1 else 0) := by
      intro z hz; rw [hpt z hz]; by_cases hzs : z ∈ S <;> simp [hzs]
    rw [Finset.sum_congr rfl hpt', Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.sum_ite_mem, Finset.inter_eq_right.mpr (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2.1⟩),
      Finset.sum_const, nsmul_eq_mul, mul_one, deg_eq G y]
    have : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS_card
    linarith
  have hd : (0 : ℝ) < (deg G y : ℝ) := Nat.cast_pos.mpr (deg_pos_of_adj hxy.symm)
  rw [hsum_x, hdeq] at hbound
  have h1 : (deg G y : ℝ) / (deg G y : ℝ) = 1 := div_self hd.ne'
  have h2 : (∑ z ∈ Finset.univ.filter (G.Adj y), (φ z - φ y)) / (deg G y : ℝ) ≤
      ((deg G y : ℝ) - 1) / (deg G y : ℝ) := div_le_div_of_nonneg_right hsum_y hd.le
  rw [h1] at hbound
  have h3 : ((deg G y : ℝ) - 1) / (deg G y : ℝ) < 1 := (div_lt_one hd).mpr (by linarith)
  linarith

private lemma diam_two_diff_deg_props {n : ℕ} {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    {x y : Fin n} (hxy : G.Adj x y) (hlt : deg G x < deg G y)
    {k : ℝ} (hk1 : 1 ≤ k) (hk : HasEdgeCurvature G x y k) :
    (∀ z, G.Adj x z → z ≠ y → G.Adj y z) ∧
    deg G y = deg G x + 1 ∧
    ∃ z : Fin n, G.Adj y z ∧ ¬G.Adj x z ∧ z ≠ x ∧
      (∀ w, G.Adj y w → ¬G.Adj x w → w ≠ x → w = z) ∧
      (∀ u, G.Adj x u → u ≠ y → G.Adj u z) := by
  classical
  have hdx_pos : (0 : ℝ) < (deg G x : ℝ) := Nat.cast_pos.mpr (deg_pos_of_adj hxy)
  have hdy_pos : (0 : ℝ) < (deg G y : ℝ) := Nat.cast_pos.mpr (deg_pos_of_adj hxy.symm)
  have hlt_r : (deg G x : ℝ) < (deg G y : ℝ) := by exact_mod_cast hlt
  have hsub : ∀ z, G.Adj x z → z ≠ y → G.Adj y z := by
    by_contra h; push Not at h
    obtain ⟨w, hxw, hwy, hyw⟩ := h
    let φ : Fin n → ℝ := fun z => if z = x ∨ (G.Adj x z ∧ ¬G.Adj y z ∧ z ≠ y) then 1 else 0
    have hφ : ∀ u v, G.Adj u v → |φ u - φ v| ≤ 1 := fun u v _ => by
      dsimp [φ]; split_ifs <;> norm_num
    have hφy : φ y = 0 := by dsimp [φ]; rw [if_neg (by rintro (h | ⟨_, _, h⟩); exact hxy.ne.symm h; exact h rfl)]
    have hφx : φ x = 1 := by dsimp [φ]; rw [if_pos (Or.inl rfl)]
    have hbd := curvature_le_of_lip hconn hxy hk hφ (by rw [hφx, hφy]; ring)
    have hsum_x : 1 ≤ ∑ z ∈ Finset.univ.filter (G.Adj x), (φ z - φ y) := by
      have hw_mem : w ∈ Finset.univ.filter (G.Adj x) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxw⟩
      have hge := Finset.single_le_sum (f := fun z => φ z - φ y)
        (fun z _ => by rw [hφy, sub_zero]; dsimp [φ]; split_ifs <;> norm_num) hw_mem
      have hfw : φ w - φ y = 1 := by rw [hφy, sub_zero]; dsimp [φ]; rw [if_pos (Or.inr ⟨hxw, hyw, hwy⟩)]
      linarith
    have hsum_y : ∑ z ∈ Finset.univ.filter (G.Adj y), (φ z - φ y) = 1 := by
      have hpt : ∀ z ∈ Finset.univ.filter (G.Adj y), φ z - φ y = if z = x then 1 else 0 := fun z hz => by
        rw [hφy, sub_zero]; dsimp [φ]
        by_cases hzx : z = x
        · simp [hzx]
        · simp [hzx, (Finset.mem_filter.mp hz).2]
      rw [Finset.sum_congr rfl hpt, Finset.sum_ite_eq',
        if_pos (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy.symm⟩)]
    rw [hsum_y] at hbd
    have h1 : 1 / (deg G x : ℝ) ≤ (∑ z ∈ Finset.univ.filter (G.Adj x), (φ z - φ y)) / (deg G x : ℝ) :=
      div_le_div_of_nonneg_right hsum_x hdx_pos.le
    have h2 : 1 / (deg G y : ℝ) < 1 / (deg G x : ℝ) := one_div_lt_one_div_of_lt hdx_pos hlt_r
    linarith
  let S := Finset.univ.filter fun z => G.Adj y z ∧ ¬G.Adj x z ∧ z ≠ x
  have hS_card : S.card = deg G y - deg G x := by
    have heq : Finset.univ.filter (G.Adj y) =
        insert x ((Finset.univ.filter (G.Adj x)).erase y) ∪ S := by
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_insert, Finset.mem_erase, S]
      constructor
      · intro hyz
        by_cases hzx : z = x
        · exact Or.inl (Or.inl hzx)
        · by_cases hxz : G.Adj x z
          · exact Or.inl (Or.inr ⟨fun h => G.loopless.irrefl y (h ▸ hyz), hxz⟩)
          · exact Or.inr ⟨hyz, hxz, hzx⟩
      · rintro ((rfl | ⟨hzy, hxz⟩) | ⟨hyz, _, _⟩)
        · exact hxy.symm
        · exact hsub z hxz hzy
        · exact hyz
    have hdisj : Disjoint (insert x ((Finset.univ.filter (G.Adj x)).erase y)) S := by
      rw [Finset.disjoint_right]; intro z hz
      simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, S] at hz ⊢
      rintro (rfl | ⟨_, hxz⟩)
      · exact hz.2.2 rfl
      · exact hz.2.1 hxz
    have hc : (Finset.univ.filter (G.Adj y)).card =
        (insert x ((Finset.univ.filter (G.Adj x)).erase y)).card + S.card := by
      rw [heq, Finset.card_union_of_disjoint hdisj]
    have hx_nm : x ∉ (Finset.univ.filter (G.Adj x)).erase y := by simp [G.loopless.irrefl]
    rw [Finset.card_insert_of_notMem hx_nm,
      Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩),
      deg_eq G y, deg_eq G x] at hc
    have := deg_pos_of_adj hxy; omega
  have hdy_eq : deg G y = deg G x + 1 := by
    let φ : Fin n → ℝ := fun z => if z = x then 1 else if z ∈ S then -1 else 0
    have hφ : ∀ u v, G.Adj u v → |φ u - φ v| ≤ 1 := fun u v huv => by
      dsimp [φ]
      by_cases hu : u = x
      · subst hu
        have hvn : v ∉ S := fun hv => (Finset.mem_filter.mp hv).2.2.1 huv
        rw [if_pos rfl, if_neg huv.ne.symm, if_neg hvn]; norm_num
      · by_cases hv : v = x
        · subst hv
          have hun : u ∉ S := fun hu' => (Finset.mem_filter.mp hu').2.2.1 huv.symm
          rw [if_neg hu, if_pos rfl, if_neg hun]; norm_num
        · rw [if_neg hu, if_neg hv]; split_ifs <;> norm_num
    have hφx : φ x = 1 := by dsimp [φ]; rw [if_pos rfl]
    have hφy : φ y = 0 := by
      dsimp [φ]; rw [if_neg hxy.ne.symm, if_neg (fun hy => G.loopless.irrefl y (Finset.mem_filter.mp hy).2.1)]
    have hbd := curvature_le_of_lip hconn hxy hk hφ (by rw [hφx, hφy]; ring)
    have hsum_x : ∑ z ∈ Finset.univ.filter (G.Adj x), (φ z - φ y) = 0 := by
      refine Finset.sum_eq_zero fun z hz => ?_
      have hxz : G.Adj x z := (Finset.mem_filter.mp hz).2
      rw [hφy, sub_zero]; dsimp [φ]
      rw [if_neg hxz.ne.symm, if_neg (fun h => (Finset.mem_filter.mp h).2.2.1 hxz)]
    have hsum_y : ∑ z ∈ Finset.univ.filter (G.Adj y), (φ z - φ y) = 1 - (S.card : ℝ) := by
      have hpt : ∀ z ∈ Finset.univ.filter (G.Adj y), φ z - φ y =
          (if z = x then 1 else 0) - (if z ∈ S then 1 else 0) := fun z _ => by
        rw [hφy, sub_zero]; dsimp [φ]
        by_cases hzx : z = x
        · subst hzx; rw [if_pos rfl, if_pos rfl, if_neg (by simp [S])]; ring
        · by_cases hzs : z ∈ S <;> simp [hzx, hzs]
      rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_ite_eq',
        if_pos (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy.symm⟩),
        Finset.sum_ite_mem, Finset.inter_eq_right.mpr
          (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2.1⟩),
        Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum_x, hsum_y, zero_div, sub_zero] at hbd
    have hS1 : (S.card : ℝ) ≤ 1 := by
      have h1 : 0 ≤ (1 - (S.card : ℝ)) / (deg G y : ℝ) := by linarith
      have := mul_nonneg h1 hdy_pos.le
      rw [div_mul_cancel₀ _ hdy_pos.ne'] at this; linarith
    have : S.card ≤ 1 := by exact_mod_cast hS1
    omega
  have hS1 : S.card = 1 := by omega
  obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hS1
  have hz_mem : z ∈ S := by rw [hz_eq]; exact Finset.mem_singleton_self z
  obtain ⟨hyz, hnxz, hzx⟩ := (Finset.mem_filter.mp hz_mem).2
  refine ⟨hsub, hdy_eq, z, hyz, hnxz, hzx, fun w h1 h2 h3 => ?_, fun u hxu huy => ?_⟩
  · have hm : w ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3⟩
    rw [hz_eq, Finset.mem_singleton] at hm; exact hm
  · by_contra hna
    let φ : Fin n → ℝ := fun w =>
      if w = z then -1 else if w = x ∨ (G.Adj x w ∧ ¬G.Adj z w ∧ w ≠ y) then 1 else 0
    have hφ : ∀ a b, G.Adj a b → |φ a - φ b| ≤ 1 := fun a b hab => by
      dsimp [φ]
      by_cases ha : a = z
      · rw [if_pos ha]
        rw [if_neg (fun h : b = z => G.loopless.irrefl z (by rw [ha, h] at hab; exact hab))]
        have hb0 : ¬(b = x ∨ (G.Adj x b ∧ ¬G.Adj z b ∧ b ≠ y)) := by
          rintro (hbx | ⟨_, hnzb, _⟩)
          · exact hnxz (hbx ▸ ha ▸ hab.symm)
          · exact hnzb (ha ▸ hab)
        rw [if_neg hb0]; norm_num
      · by_cases hb : b = z
        · rw [if_neg ha, if_pos hb]
          have ha0 : ¬(a = x ∨ (G.Adj x a ∧ ¬G.Adj z a ∧ a ≠ y)) := by
            rintro (hax | ⟨_, hnza, _⟩)
            · exact hnxz (hax ▸ hb ▸ hab)
            · exact hnza (hb ▸ hab.symm)
          rw [if_neg ha0]; norm_num
        · rw [if_neg ha, if_neg hb]; split_ifs <;> norm_num
    have hφx : φ x = 1 := by dsimp [φ]; rw [if_neg hzx.symm, if_pos (Or.inl rfl)]
    have hφy : φ y = 0 := by
      have hzy : y ≠ z := fun h => G.loopless.irrefl y (h ▸ hyz)
      dsimp [φ]; rw [if_neg hzy, if_neg (by push Not; exact ⟨hxy.ne.symm, fun _ _ => rfl⟩)]
    have hbd := curvature_le_of_lip hconn hxy hk hφ (by rw [hφx, hφy]; ring)
    have hny_eq : Finset.univ.filter (G.Adj y) = insert x (insert z ((Finset.univ.filter (G.Adj x)).erase y)) := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase]
      constructor
      · intro hyw
        by_cases hwx : w = x
        · exact Or.inl hwx
        · by_cases hxw : G.Adj x w
          · exact Or.inr (Or.inr ⟨fun h => G.loopless.irrefl y (h ▸ hyw), hxw⟩)
          · have hm : w ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyw, hxw, hwx⟩
            rw [hz_eq, Finset.mem_singleton] at hm; exact Or.inr (Or.inl hm)
      · rintro (rfl | rfl | ⟨hwy, hxw⟩)
        · exact hxy.symm
        · exact hyz
        · exact hsub w hxw hwy
    have hx_nm : x ∉ insert z ((Finset.univ.filter (G.Adj x)).erase y) := by
      simp [hzx.symm, G.loopless.irrefl]
    have hz_nm : z ∉ (Finset.univ.filter (G.Adj x)).erase y := by simp [hnxz]
    have hsum_y_eq : ∑ w ∈ Finset.univ.filter (G.Adj y), (φ w - φ y) =
        ∑ w ∈ Finset.univ.filter (G.Adj x), (φ w - φ y) := by
      rw [hny_eq, Finset.sum_insert hx_nm, Finset.sum_insert hz_nm]
      have hφz : φ z = -1 := by dsimp [φ]; rw [if_pos rfl]
      rw [hφx, hφz, hφy]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩), hφy]
      ring
    have hsum_pos : 1 ≤ ∑ w ∈ Finset.univ.filter (G.Adj x), (φ w - φ y) := by
      have hu_mem : u ∈ Finset.univ.filter (G.Adj x) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxu⟩
      have hge := Finset.single_le_sum (f := fun w => φ w - φ y) (fun w hw => by
        rw [hφy, sub_zero]; dsimp [φ]
        rw [if_neg (fun h : w = z => hnxz (h ▸ (Finset.mem_filter.mp hw).2))]
        split_ifs <;> norm_num) hu_mem
      have hfu : φ u - φ y = 1 := by
        rw [hφy, sub_zero]; dsimp [φ]
        rw [if_neg (fun h : u = z => hnxz (h ▸ hxu)), if_pos (Or.inr ⟨hxu, fun h => hna h.symm, huy⟩)]
      linarith
    rw [hsum_y_eq] at hbd
    set A := ∑ w ∈ Finset.univ.filter (G.Adj x), (φ w - φ y)
    have hdiff : A / (deg G y : ℝ) - A / (deg G x : ℝ) < 0 := by
      have h1 : 1 / (deg G y : ℝ) < 1 / (deg G x : ℝ) := one_div_lt_one_div_of_lt hdx_pos hlt_r
      calc A / (deg G y : ℝ) - A / (deg G x : ℝ) = A * (1 / (deg G y : ℝ) - 1 / (deg G x : ℝ)) := by ring
        _ < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
    linarith

private lemma diam_two_fwd {n : ℕ} {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    (hdiam : G.diam = 2) (hbm : BonnetMyersSharpDiameterTwo G) :
    ∀ x y z : Fin n, x ≠ y → x ≠ z → ¬G.Adj x y → ¬G.Adj x z → y = z := by
  classical
  have hget : ∀ a b : Fin n, G.Adj a b → ∃ k : ℝ, 1 ≤ k ∧ HasEdgeCurvature G a b k := hbm.1
  by_cases hreg : ∀ a b : Fin n, G.Adj a b → deg G a = deg G b
  · -- Regular case (8-line contradiction from two distinct non-neighbors of x)
    intro x z1 z2 hxz1 hxz2 hnx1 hnx2
    by_contra hz12
    have hex_mid : ∀ z, x ≠ z → ¬G.Adj x z → ∃ u : Fin n, G.Adj x u ∧ G.Adj u z := fun z hne hna => by
      have hd2 := diam_two_adj_eq_two hconn hdiam hne hna
      obtain ⟨w, hw⟩ := (hconn x z).exists_walk_length_eq_dist
      rw [hd2] at hw
      cases w with
      | nil => simp at hw
      | @cons _ u _ hxu w1 =>
        cases w1 with
        | nil => simp at hw
        | @cons _ z' _ huz w2 =>
          cases w2 with
          | nil => exact ⟨u, hxu, huz⟩
          | cons _ _ => simp at hw
    obtain ⟨u, hxu, huz1⟩ := hex_mid z1 hxz1 hnx1
    obtain ⟨v, hxv, hvz2⟩ := hex_mid z2 hxz2 hnx2
    obtain ⟨ku, hku1, hku⟩ := hget x u hxu
    obtain ⟨kv, hkv1, hkv⟩ := hget x v hxv
    have hdu : deg G u = deg G x := (hreg x u hxu).symm
    have hdv : deg G v = deg G x := (hreg x v hxv).symm
    have hu_le1 := diam_two_same_deg_le_one hconn hxu.symm hdu hku1 (hasEdgeCurvature_symm hku)
    have hv_le1 := diam_two_same_deg_le_one hconn hxv.symm hdv hkv1 (hasEdgeCurvature_symm hkv)
    have huz2 : ¬G.Adj u z2 := fun h => by
      have h1 : z1 ∈ Finset.univ.filter fun w => G.Adj u w ∧ ¬G.Adj x w ∧ w ≠ x :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, huz1, hnx1, hxz1.symm⟩
      have h2 : z2 ∈ Finset.univ.filter fun w => G.Adj u w ∧ ¬G.Adj x w ∧ w ≠ x :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hnx2, hxz2.symm⟩
      have := Finset.one_lt_card.mpr ⟨z1, h1, z2, h2, hz12⟩; omega
    have hvz1 : ¬G.Adj v z1 := fun h => by
      have h1 : z1 ∈ Finset.univ.filter fun w => G.Adj v w ∧ ¬G.Adj x w ∧ w ≠ x :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hnx1, hxz1.symm⟩
      have h2 : z2 ∈ Finset.univ.filter fun w => G.Adj v w ∧ ¬G.Adj x w ∧ w ≠ x :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvz2, hnx2, hxz2.symm⟩
      have := Finset.one_lt_card.mpr ⟨z1, h1, z2, h2, hz12⟩; omega
    obtain ⟨x', hxx', hux', hx'u, hx'z1⟩ := diam_two_same_deg_square hconn hxu.symm hdu huz1 hnx1 hxz1.symm hku1 (hasEdgeCurvature_symm hku)
    obtain ⟨x'', hxx'', hvx'', hx''v, hx''z2⟩ := diam_two_same_deg_square hconn hxv.symm hdv hvz2 hnx2 hxz2.symm hkv1 (hasEdgeCurvature_symm hkv)
    have huv_ne : u ≠ v := fun h => huz2 (h ▸ hvz2)
    have hx'x'' : x' ≠ x'' := fun he => by
      obtain ⟨kx', hkx'1, hkx'⟩ := hget x x' hxx'
      have hle := diam_two_same_deg_le_one hconn hxx' (hreg x x' hxx') hkx'1 hkx'
      have h1 : u ∈ Finset.univ.filter fun w => G.Adj x w ∧ ¬G.Adj x' w ∧ w ≠ x' :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxu, fun h => hux' h.symm, hx'u.symm⟩
      have h2 : v ∈ Finset.univ.filter fun w => G.Adj x w ∧ ¬G.Adj x' w ∧ w ≠ x' :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxv, fun h => hvx'' (he ▸ h.symm), fun h => hx''v (he ▸ h.symm)⟩
      have := Finset.one_lt_card.mpr ⟨u, h1, v, h2, huv_ne⟩; omega
    have hux'' : G.Adj u x'' := by
      by_contra hna
      have hle := diam_two_same_deg_le_one hconn hxu (hreg x u hxu) hku1 hku
      have h1 : x' ∈ Finset.univ.filter fun w => G.Adj x w ∧ ¬G.Adj u w ∧ w ≠ u :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxx', hux', hx'u⟩
      have h2 : x'' ∈ Finset.univ.filter fun w => G.Adj x w ∧ ¬G.Adj u w ∧ w ≠ u :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxx'', hna, fun h => huz2 (h.symm ▸ hx''z2.symm)⟩
      have := Finset.one_lt_card.mpr ⟨x', h1, x'', h2, hx'x''⟩; omega
    have hx'x''_adj : G.Adj x' x'' := by
      by_contra hna
      obtain ⟨kx', hkx'1, hkx'⟩ := hget x x' hxx'
      have hle := diam_two_same_deg_le_one hconn hxx' (hreg x x' hxx') hkx'1 hkx'
      have h1 : u ∈ Finset.univ.filter fun w => G.Adj x w ∧ ¬G.Adj x' w ∧ w ≠ x' :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxu, fun h => hux' h.symm, hx'u.symm⟩
      have h2 : x'' ∈ Finset.univ.filter fun w => G.Adj x w ∧ ¬G.Adj x' w ∧ w ≠ x' :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxx'', hna, hx'x''.symm⟩
      have hne_ux'' : u ≠ x'' := fun h => huz2 (h.symm ▸ hx''z2.symm)
      have := Finset.one_lt_card.mpr ⟨u, h1, x'', h2, hne_ux''⟩; omega
    obtain ⟨kfin, hkfin1, hkfin⟩ := hget x'' u hux''.symm
    have hle_fin := diam_two_same_deg_le_one hconn hux''.symm (hreg x'' u hux''.symm) hkfin1 hkfin
    have h1 : x' ∈ Finset.univ.filter fun w => G.Adj x'' w ∧ ¬G.Adj u w ∧ w ≠ u :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'x''_adj.symm, hux', hx'u⟩
    have h2 : z2 ∈ Finset.univ.filter fun w => G.Adj x'' w ∧ ¬G.Adj u w ∧ w ≠ u :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx''z2.symm, huz2, fun h => hnx2 (h.symm ▸ hxu)⟩
    have hne_x'z2 : x' ≠ z2 := fun h => hnx2 (h.symm ▸ hxx')
    have := Finset.one_lt_card.mpr ⟨x', h1, z2, h2, hne_x'z2⟩; omega
  · -- Non-regular case: some edge has deg a < deg b, forcing n = deg a + 2 and all degrees ∈ {n-2, n-1}
    push Not at hreg
    obtain ⟨a0, b0, hab0, hne_deg⟩ := hreg
    have hex_lt : ∃ a b : Fin n, G.Adj a b ∧ deg G a < deg G b := by
      rcases lt_or_gt_of_ne hne_deg with h | h
      · exact ⟨a0, b0, hab0, h⟩
      · exact ⟨b0, a0, hab0.symm, h⟩
    have hcard_from_lt : ∀ a b : Fin n, G.Adj a b → deg G a < deg G b → n = deg G a + 2 := by
      intro a b hab hlt
      obtain ⟨k, hk1, hk⟩ := hget a b hab
      obtain ⟨hsub, hdb, z, hbz, hnaz, hza, hz_uniq, huz⟩ := diam_two_diff_deg_props hconn hab hlt hk1 hk
      have huniq_a : ∀ v : Fin n, v ≠ a → ¬G.Adj a v → v = z := fun v hva hna => by
        by_contra hvz
        have hd2 := diam_two_adj_eq_two hconn hdiam hva.symm hna
        obtain ⟨w, hw⟩ := (hconn a v).exists_walk_length_eq_dist
        rw [hd2] at hw
        cases w with
        | nil => simp at hw
        | @cons _ u _ hau w1 =>
          cases w1 with
          | nil => simp at hw
          | @cons _ v' _ huv w2 =>
            cases w2 with
            | nil =>
              have hub : u ≠ b := fun he => hvz (hz_uniq v (he ▸ huv) hna hva)
              have huaz : G.Adj u z := huz u hau hub
              obtain ⟨ku, hku1, hku⟩ := hget a u hau
              rcases lt_trichotomy (deg G u) (deg G a) with hlu | heu | hgu
              · obtain ⟨hsubu, _⟩ := diam_two_diff_deg_props hconn hau.symm hlu hku1 (hasEdgeCurvature_symm hku)
                exact hna (hsubu v huv hva)
              · have hle := diam_two_same_deg_le_one hconn hau.symm heu hku1 (hasEdgeCurvature_symm hku)
                have h1 : z ∈ Finset.univ.filter fun w => G.Adj u w ∧ ¬G.Adj a w ∧ w ≠ a :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, huaz, hnaz, hza⟩
                have h2 : v ∈ Finset.univ.filter fun w => G.Adj u w ∧ ¬G.Adj a w ∧ w ≠ a :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hna, hva⟩
                have := Finset.one_lt_card.mpr ⟨z, h1, v, h2, Ne.symm hvz⟩; omega
              · obtain ⟨_, _, z', _, _, _, hz'u, _⟩ := diam_two_diff_deg_props hconn hau hgu hku1 hku
                have h1 : z = z' := hz'u z huaz hnaz hza
                have h2 : v = z' := hz'u v huv hna hva
                exact hvz (h2.trans h1.symm)
            | cons _ _ => simp at hw
      have heq : Finset.univ.filter (G.Adj a) = (Finset.univ.erase a).erase z := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        constructor
        · intro hav; exact ⟨fun h => hnaz (h ▸ hav), hav.ne.symm, trivial⟩
        · rintro ⟨hvz, hva, _⟩
          by_contra hna; exact hvz (huniq_a v hva hna)
      have hc := congrArg Finset.card heq
      rw [deg_eq G a, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hza, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hc
      have hge2 : 2 ≤ n := by
        have := Finset.card_le_card (show ({a, z} : Finset (Fin n)) ⊆ Finset.univ from Finset.subset_univ _)
        rw [Finset.card_pair hza.symm, Finset.card_univ, Fintype.card_fin] at this; exact this
      omega
    obtain ⟨a, b, hab, hlt⟩ := hex_lt
    have hn_eq : n = deg G a + 2 := hcard_from_lt a b hab hlt
    have hdeg_ge : ∀ x : Fin n, n - 2 ≤ deg G x := fun x => by
      have : ∀ (u v : Fin n), G.Adj u v → (n - 2 ≤ deg G u → n - 2 ≤ deg G v) := fun u v huv hu => by
        rcases lt_or_ge (deg G v) (deg G u) with hlv | hgv
        · have hn' := hcard_from_lt v u huv.symm hlv; omega
        · omega
      have hwalk : ∀ {u v : Fin n} (w : G.Walk u v), n - 2 ≤ deg G u → n - 2 ≤ deg G v := by
        intro u v w; induction w with
        | nil => exact id
        | cons h _ ih => exact fun hu => ih (this _ _ h hu)
      obtain ⟨w⟩ := hconn a x
      exact hwalk w (by omega)
    intro x y z hxy hxz hny hnz
    by_contra hyz
    have hsub : Finset.univ.filter (G.Adj x) ⊆ ((Finset.univ.erase x).erase y).erase z := fun w hw => by
      have hxw : G.Adj x w := (Finset.mem_filter.mp hw).2
      exact Finset.mem_erase.mpr ⟨fun h => hnz (h ▸ hxw),
        Finset.mem_erase.mpr ⟨fun h => hny (h ▸ hxw),
          Finset.mem_erase.mpr ⟨hxw.ne.symm, Finset.mem_univ _⟩⟩⟩
    have hc := Finset.card_le_card hsub
    rw [deg_eq G x, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hyz, Finset.mem_erase.mpr ⟨hxz.symm, Finset.mem_univ _⟩⟩),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hc
    have h3 : 3 ≤ n := by
      have := Finset.card_le_card (show ({x, y, z} : Finset (Fin n)) ⊆ Finset.univ from Finset.subset_univ _)
      rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz,
        Finset.card_univ, Fintype.card_fin] at this; exact this
    have := hdeg_ge x; omega

end DiameterTwo

section Antitrees

private lemma atGraph_walk_exists {N : ℕ} {a : Fin N → ℕ} (ha : ∀ k, 0 < a k)
    (u v : Σ k : Fin N, Fin (a k)) :
    (u = v → (atGraph a).dist u v = 0) ∧
    (u.1 = v.1 → u ≠ v → (atGraph a).dist u v = 1) ∧
    (u.1 ≠ v.1 → (atGraph a).dist u v = Int.natAbs ((u.1.val : ℤ) - (v.1.val : ℤ))) := by
  have hconn : (atGraph a).Connected := by
    have hstep : ∀ (i j : Fin N) (hi : Fin (a i)) (hj : Fin (a j)),
        i.val ≤ j.val → (atGraph a).Reachable ⟨i, hi⟩ ⟨j, hj⟩ := by
      intro i j hi hj hij
      suffices ∀ d : ℕ, ∀ (i' : Fin N) (hi' : Fin (a i')), i'.val + d = j.val →
          (atGraph a).Reachable ⟨i', hi'⟩ ⟨j, hj⟩ from this (j.val - i.val) i hi (by omega)
      intro d; induction d with
      | zero =>
        intro i' hi' heq
        have hij' : i' = j := Fin.ext (by omega)
        subst hij'
        by_cases hh : hi' = hj
        · subst hh; exact SimpleGraph.Reachable.refl _
        · exact SimpleGraph.Adj.reachable ⟨fun h => hh (by cases h; rfl), Or.inl rfl⟩
      | succ d ih =>
        intro i' hi' heq
        have hlt : i'.val + 1 < N := by omega
        let m : Fin N := ⟨i'.val + 1, hlt⟩
        let hm : Fin (a m) := ⟨0, ha m⟩
        have hadj : (atGraph a).Adj ⟨i', hi'⟩ ⟨m, hm⟩ :=
          ⟨fun h => by have := congrArg (fun x => x.1.val) h; dsimp [m] at this; omega, Or.inr (Or.inl rfl)⟩
        exact hadj.reachable.trans (ih m hm (by dsimp [m]; omega))
    haveI : Nonempty (Σ k : Fin N, Fin (a k)) := ⟨u⟩
    refine SimpleGraph.Connected.mk fun u' v' => ?_
    rcases le_or_gt u'.1.val v'.1.val with h | h
    · exact hstep u'.1 v'.1 u'.2 v'.2 h
    · exact (hstep v'.1 u'.1 v'.2 u'.2 h.le).symm
  have hdist_le : ∀ (u' v' : Σ k : Fin N, Fin (a k)), u'.1.val < v'.1.val →
      (atGraph a).dist u' v' ≤ v'.1.val - u'.1.val := by
    intro u' v' hlt
    suffices ∀ d : ℕ, ∀ (u0 : Σ k : Fin N, Fin (a k)), u0.1.val + d = v'.1.val → 0 < d →
        (atGraph a).dist u0 v' ≤ d from this (v'.1.val - u'.1.val) u' (by omega) (by omega)
    intro d; induction d with
    | zero => intro _ _ h; omega
    | succ d ih =>
      intro u0 heq _
      by_cases hd0 : d = 0
      · subst hd0
        have hadj : (atGraph a).Adj u0 v' :=
          ⟨fun h => by have := congrArg (fun x => x.1.val) h; omega, Or.inr (Or.inl (by omega))⟩
        rw [(SimpleGraph.dist_eq_one_iff_adj.mpr hadj)]
      · let m : Fin N := ⟨u0.1.val + 1, by omega⟩
        let hm : Fin (a m) := ⟨0, ha m⟩
        have hadj : (atGraph a).Adj u0 ⟨m, hm⟩ :=
          ⟨fun h => by have := congrArg (fun x => x.1.val) h; dsimp [m] at this; omega, Or.inr (Or.inl rfl)⟩
        calc (atGraph a).dist u0 v'
            ≤ (atGraph a).dist u0 ⟨m, hm⟩ + (atGraph a).dist ⟨m, hm⟩ v' := hconn.dist_triangle
          _ ≤ 1 + d := add_le_add (by rw [(SimpleGraph.dist_eq_one_iff_adj.mpr hadj)]) (ih ⟨m, hm⟩ (by dsimp [m]; omega) (by omega))
          _ = d + 1 := by ring
  refine ⟨fun h => by subst h; simp, fun h1 h2 => ?_, fun hne => ?_⟩
  · have hadj : (atGraph a).Adj u v := ⟨h2, Or.inl (congrArg Fin.val h1)⟩
    exact (SimpleGraph.dist_eq_one_iff_adj.mpr hadj)
  · have hlip : ∀ p q : Σ k : Fin N, Fin (a k), (atGraph a).Adj p q →
        |(p.1.val : ℝ) - (q.1.val : ℝ)| ≤ 1 := fun p q ⟨_, h⟩ => by
      have : (p.1.val : ℝ) - (q.1.val : ℝ) = 0 ∨ (p.1.val : ℝ) - (q.1.val : ℝ) = -1 ∨ (p.1.val : ℝ) - (q.1.val : ℝ) = 1 := by
        rcases h with h | h | h
        · left
          have : (p.1.val : ℝ) = (q.1.val : ℝ) := by exact_mod_cast h
          linarith
        · right; left
          have : (p.1.val : ℝ) + 1 = (q.1.val : ℝ) := by exact_mod_cast h
          linarith
        · right; right
          have : (q.1.val : ℝ) + 1 = (p.1.val : ℝ) := by exact_mod_cast h
          linarith
      rcases this with h | h | h <;> rw [h] <;> norm_num
    obtain ⟨w, hw⟩ := (hconn u v).exists_walk_length_eq_dist
    have hlb_r : |(u.1.val : ℝ) - (v.1.val : ℝ)| ≤ ((atGraph a).dist u v : ℝ) :=
      hw ▸ abs_sub_le_walk_length hlip w
    have hlb : Int.natAbs ((u.1.val : ℤ) - (v.1.val : ℤ)) ≤ (atGraph a).dist u v := by
      have hcast : ((Int.natAbs ((u.1.val : ℤ) - (v.1.val : ℤ)) : ℕ) : ℝ) = |(u.1.val : ℝ) - (v.1.val : ℝ)| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]; push_cast; rfl
      exact_mod_cast (hcast.symm ▸ hlb_r)
    have hne_v : u.1.val ≠ v.1.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne_v with h | h
    · have hub := hdist_le u v h; omega
    · have hub : (atGraph a).dist u v ≤ u.1.val - v.1.val := by rw [SimpleGraph.dist_comm]; exact hdist_le v u h
      omega

private lemma atGraph_connected_diam {N : ℕ} {a : Fin N → ℕ} (hN : 2 ≤ N) (ha : ∀ k, 0 < a k) :
    (atGraph a).Connected ∧ (atGraph a).diam = N - 1 := by
  have hconn : (atGraph a).Connected := by
    have hstep : ∀ (i j : Fin N) (hi : Fin (a i)) (hj : Fin (a j)),
        i.val ≤ j.val → (atGraph a).Reachable ⟨i, hi⟩ ⟨j, hj⟩ := by
      intro i j hi hj hij
      suffices ∀ d : ℕ, ∀ (i' : Fin N) (hi' : Fin (a i')), i'.val + d = j.val →
          (atGraph a).Reachable ⟨i', hi'⟩ ⟨j, hj⟩ from this (j.val - i.val) i hi (by omega)
      intro d; induction d with
      | zero =>
        intro i' hi' heq
        have hij' : i' = j := Fin.ext (by omega)
        subst hij'
        by_cases hh : hi' = hj
        · subst hh; exact SimpleGraph.Reachable.refl _
        · exact SimpleGraph.Adj.reachable ⟨fun h => hh (by cases h; rfl), Or.inl rfl⟩
      | succ d ih =>
        intro i' hi' heq
        let m : Fin N := ⟨i'.val + 1, by omega⟩
        let hm : Fin (a m) := ⟨0, ha m⟩
        exact SimpleGraph.Adj.reachable (⟨fun h => by have := congrArg (fun x => x.1.val) h; dsimp [m] at this; omega,
          Or.inr (Or.inl rfl)⟩ : (atGraph a).Adj ⟨i', hi'⟩ ⟨m, hm⟩) |>.trans
          (ih m hm (by dsimp [m]; omega))
    haveI : Nonempty (Σ k : Fin N, Fin (a k)) := ⟨⟨⟨0, by omega⟩, ⟨0, ha ⟨0, by omega⟩⟩⟩⟩
    refine SimpleGraph.Connected.mk fun u v => ?_
    rcases le_or_gt u.1.val v.1.val with h | h
    · exact hstep u.1 v.1 u.2 v.2 h
    · exact (hstep v.1 u.1 v.2 u.2 h.le).symm
  haveI : Nonempty (Σ k : Fin N, Fin (a k)) := hconn.nonempty
  refine ⟨hconn, le_antisymm ?_ ?_⟩
  · obtain ⟨u, v, huv⟩ := (atGraph a).exists_dist_eq_diam
    rw [← huv]
    obtain ⟨h0, h1, h2⟩ := atGraph_walk_exists ha u v
    by_cases he : u = v
    · rw [h0 he]; omega
    · by_cases hl : u.1 = v.1
      · rw [h1 hl he]; omega
      · rw [h2 hl]; have := u.1.isLt; have := v.1.isLt; omega
  · let u : Σ k : Fin N, Fin (a k) := ⟨⟨0, by omega⟩, ⟨0, ha ⟨0, by omega⟩⟩⟩
    let v : Σ k : Fin N, Fin (a k) := ⟨⟨N - 1, by omega⟩, ⟨0, ha ⟨N - 1, by omega⟩⟩⟩
    have hne : u.1 ≠ v.1 := fun h => by have := congrArg Fin.val h; dsimp [u, v] at this; omega
    have hd : (atGraph a).dist u v = N - 1 := by
      rw [(atGraph_walk_exists ha u v).2.2 hne]; dsimp [u, v]; omega
    exact hd ▸ SimpleGraph.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.mp hconn)

private lemma atGraph_dist_eq {N : ℕ} {a : Fin N → ℕ} (ha : ∀ k, 0 < a k)
    (u v : Σ k : Fin N, Fin (a k)) :
    (atGraph a).dist u v = if u = v then 0 else max 1 (Int.natAbs ((u.1.val : ℤ) - (v.1.val : ℤ))) := by
  obtain ⟨h0, h1, h2⟩ := atGraph_walk_exists ha u v
  by_cases he : u = v
  · rw [if_pos he, h0 he]
  · rw [if_neg he]
    by_cases hl : u.1 = v.1
    · rw [h1 hl he, hl]; simp
    · rw [h2 hl]
      have : u.1.val ≠ v.1.val := fun h => hl (Fin.ext h)
      omega

private lemma layer_card {N : ℕ} {a : Fin N → ℕ} (k : ℤ) :
    ((Finset.univ.filter fun z : Σ i : Fin N, Fin (a i) => (z.1.val : ℤ) = k).card : ℝ) = layerSize a k := by
  dsimp [layerSize]
  split_ifs with h
  · let ki : Fin N := ⟨k.toNat, by omega⟩
    have hki_eq : (ki.val : ℤ) = k := by dsimp [ki]; exact Int.toNat_of_nonneg h.1
    let f : Fin (a ki) ≃ {z : Σ i : Fin N, Fin (a i) // (z.1.val : ℤ) = k} :=
      { toFun := fun j => ⟨⟨ki, j⟩, hki_eq⟩
        invFun := fun ⟨⟨i, j⟩, hi⟩ => (show i = ki from Fin.ext (by exact_mod_cast hi.trans hki_eq.symm)) ▸ j
        left_inv := fun j => by dsimp
        right_inv := fun ⟨⟨i, j⟩, hi⟩ => by
          have hi' : i = ki := Fin.ext (by exact_mod_cast hi.trans hki_eq.symm)
          subst hi'; rfl }
    have hc : (Finset.univ.filter fun z : Σ i : Fin N, Fin (a i) => (z.1.val : ℤ) = k).card =
        a ⟨k.toNat, by omega⟩ := by
      rw [← Fintype.card_subtype]
      simpa using (Fintype.card_congr f).symm
    exact_mod_cast hc
  · have hemp : (Finset.univ.filter fun z : Σ i : Fin N, Fin (a i) => (z.1.val : ℤ) = k) = ∅ := by
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hz; have := z.1.isLt; omega
    simp [hemp]

private lemma atGraph_deg_eq {N : ℕ} {a : Fin N → ℕ} (x : Σ k : Fin N, Fin (a k)) :
    (deg (atGraph a) x : ℝ) =
      layerSize a (x.1.val - 1) + layerSize a x.1.val + layerSize a (x.1.val + 1) - 1 := by
  classical
  let Lm := Finset.univ.filter fun z : Σ i : Fin N, Fin (a i) => (z.1.val : ℤ) = (x.1.val : ℤ) - 1
  let L0 := Finset.univ.filter fun z : Σ i : Fin N, Fin (a i) => (z.1.val : ℤ) = (x.1.val : ℤ)
  let Lp := Finset.univ.filter fun z : Σ i : Fin N, Fin (a i) => (z.1.val : ℤ) = (x.1.val : ℤ) + 1
  have hmem_x : x ∈ L0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have heq : Finset.univ.filter ((atGraph a).Adj x) = Lm ∪ L0.erase x ∪ Lp := by
    ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_erase, Lm, L0, Lp]
    change (x ≠ z ∧ (x.1.val = z.1.val ∨ x.1.val + 1 = z.1.val ∨ z.1.val + 1 = x.1.val)) ↔ _
    constructor
    · rintro ⟨hne, h⟩
      rcases h with h | h | h
      · exact Or.inl (Or.inr ⟨hne.symm, by omega⟩)
      · exact Or.inr (by omega)
      · exact Or.inl (Or.inl (by omega))
    · rintro ((h | ⟨hne, h⟩) | h)
      · exact ⟨fun he => by subst he; omega, Or.inr (Or.inr (by omega))⟩
      · exact ⟨hne.symm, Or.inl (by omega)⟩
      · exact ⟨fun he => by subst he; omega, Or.inr (Or.inl (by omega))⟩
  have hd1 : Disjoint Lm (L0.erase x) := Finset.disjoint_left.mpr fun z h1 h2 => by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp (Finset.mem_erase.mp h2).2).2; omega
  have hd2 : Disjoint (Lm ∪ L0.erase x) Lp := Finset.disjoint_left.mpr fun z h1 h2 => by
    have hp := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with h | h
    · have := (Finset.mem_filter.mp h).2; omega
    · have := (Finset.mem_filter.mp (Finset.mem_erase.mp h).2).2; omega
  have hc : deg (atGraph a) x = Lm.card + (L0.card - 1) + Lp.card := by
    rw [← deg_eq (atGraph a) x, heq, Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hd1, Finset.card_erase_of_mem hmem_x]
  have h1 : 1 ≤ L0.card := Finset.card_pos.mpr ⟨x, hmem_x⟩
  have hcr : (deg (atGraph a) x : ℝ) = (Lm.card : ℝ) + ((L0.card : ℝ) - 1) + (Lp.card : ℝ) := by
    rw [hc]; push_cast [Nat.cast_sub h1]; ring
  rw [hcr, layer_card, layer_card, layer_card]; ring

private lemma layerSize_pos {N : ℕ} {a : Fin N → ℕ} (ha : ∀ k, 0 < a k) {k : ℤ}
    (h0 : 0 ≤ k) (h1 : k < N) : 0 < layerSize a k := by
  dsimp [layerSize]; rw [dif_pos ⟨h0, h1⟩]; exact Nat.cast_pos.mpr (ha _)

private lemma layerSize_nonneg {N : ℕ} {a : Fin N → ℕ} (k : ℤ) : 0 ≤ layerSize a k := by
  dsimp [layerSize]; split_ifs <;> positivity

private lemma atGraph_radial_root_curv {N : ℕ} {a : Fin N → ℕ} (hN : 3 ≤ N)
    (ha : ∀ k, 0 < a k) (ha0 : a ⟨0, by omega⟩ = 1)
    {x y : Σ k : Fin N, Fin (a k)} (hx : x.1.val = 0) (hy : y.1.val = 1) :
    HasEdgeCurvature (atGraph a) x y ((layerSize a 1 + 1) / (layerSize a 1 + layerSize a 2)) := by
  classical
  have hconn := (atGraph_connected_diam (by omega : 2 ≤ N) ha).1
  have hxy : (atGraph a).Adj x y := ⟨fun h => by have := congrArg (fun z => z.1.val) h; omega,
    Or.inr (Or.inl (by omega))⟩
  have hA : layerSize a 0 = 1 := by dsimp [layerSize]; rw [dif_pos ⟨by omega, by omega⟩]; exact_mod_cast ha0
  have hAm : layerSize a (-1) = 0 := by simp [layerSize]
  set B := layerSize a 1
  set C := layerSize a 2
  have hB : 1 ≤ B := by
    dsimp [B, layerSize]; rw [dif_pos ⟨by omega, by omega⟩]; exact_mod_cast ha ⟨1, by omega⟩
  have hC : 1 ≤ C := by
    dsimp [C, layerSize]; rw [dif_pos ⟨by omega, by omega⟩]; exact_mod_cast ha ⟨2, by omega⟩
  have hdx : (deg (atGraph a) x : ℝ) = B := by
    rw [atGraph_deg_eq x, hx]; simp only [Nat.cast_zero, zero_sub, zero_add]
    rw [hAm, hA]; ring
  have hdy : (deg (atGraph a) y : ℝ) = B + C := by
    rw [atGraph_deg_eq y, hy]; norm_num
    rw [hA]; ring
  have hV0 : ∀ z : Σ k : Fin N, Fin (a k), z.1.val = 0 → z = x := fun z hz => by
    have hi : z.1 = x.1 := Fin.ext (by omega)
    cases z with | mk zi zj => cases x with | mk xi xj =>
      dsimp at hi; subst hi
      have h0 : a zi = 1 := by
        have : zi = ⟨0, by omega⟩ := Fin.ext (by omega)
        rwa [this]
      congr; exact Fin.ext (by omega)
  let φ : (Σ k : Fin N, Fin (a k)) → ℝ := fun z =>
    if z.1.val = 0 then 1 else if z.1.val = 1 then 0 else -1
  have hφ : ∀ u v, (atGraph a).Adj u v → |φ u - φ v| ≤ 1 := fun u v ⟨_, h⟩ => by
    dsimp [φ]
    by_cases hu0 : u.1.val = 0
    · rw [if_pos hu0]
      by_cases hv0 : v.1.val = 0
      · rw [if_pos hv0]; norm_num
      · rw [if_neg hv0, if_pos (by omega : v.1.val = 1)]; norm_num
    · rw [if_neg hu0]
      by_cases hu1 : u.1.val = 1
      · rw [if_pos hu1]; split_ifs <;> norm_num
      · rw [if_neg hu1]
        have hv0 : v.1.val ≠ 0 := by omega
        rw [if_neg hv0]; split_ifs <;> norm_num
  have hφxy : φ x - φ y = 1 := by dsimp [φ]; rw [if_pos hx, if_neg (by omega), if_pos hy]; ring
  have hp0 : 1 / (B + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hcurv := curvature_eq_of_plan_lip hconn hxy hφ hp0 (fun p hp_lo hp_hi => by
    have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp_hi.le
    have hpx : 0 ≤ p - (1 - p) / B := by
      have hm := (div_le_iff₀ (by linarith : 0 < B + 1)).mp hp_lo
      exact sub_nonneg.mpr ((div_le_iff₀ (by linarith : 0 < B)).mpr (by linarith))
    have hmx : ∀ z, lazyMass (atGraph a) x p z =
        if z.1.val = 0 then p else if z.1.val = 1 then (1 - p) / B else 0 := fun z => by
      dsimp [lazyMass]; rw [deg_eq (atGraph a) x, hdx]
      by_cases hz0 : z.1.val = 0
      · rw [if_pos (hV0 z hz0), if_pos hz0]
      · rw [if_neg (fun h : z = x => hz0 (h ▸ hx)), if_neg hz0]
        by_cases hz1 : z.1.val = 1
        · rw [if_pos ⟨fun h => hz0 (h ▸ hx), Or.inr (Or.inl (by omega))⟩, if_pos hz1]
        · rw [if_neg (fun ⟨_, h⟩ => by omega), if_neg hz1]
    have hmy : ∀ z, lazyMass (atGraph a) y p z =
        if z = y then p else if z.1.val ≤ 2 then (1 - p) / (B + C) else 0 := fun z => by
      dsimp [lazyMass]; rw [deg_eq (atGraph a) y, hdy]
      by_cases hzy : z = y
      · rw [if_pos hzy, if_pos hzy]
      · rw [if_neg hzy, if_neg hzy]
        by_cases hz2 : z.1.val ≤ 2
        · rw [if_pos ⟨Ne.symm hzy, by omega⟩, if_pos hz2]
        · rw [if_neg (fun ⟨_, h⟩ => by omega), if_neg hz2]
    let plan : (Σ k : Fin N, Fin (a k)) → (Σ k : Fin N, Fin (a k)) → ℝ := fun u v =>
      if u = x ∧ v = y then p - (1 - p) / B
      else if (u.1.val = 0 ∨ (u.1.val = 1 ∧ u ≠ y)) ∧ v.1.val = 2 then (1 - p) / (B * (B + C))
      else if u = v then
        if u = x ∨ (u.1.val = 1 ∧ u ≠ y) then (1 - p) / (B + C)
        else if u = y then (1 - p) / B
        else 0
      else 0
    have hε1 : 0 ≤ (1 - p) / B := div_nonneg h1p (by linarith)
    have hε2 : 0 ≤ (1 - p) / (B + C) := div_nonneg h1p (by linarith)
    have hε12 : 0 ≤ (1 - p) / (B * (B + C)) := div_nonneg h1p (by positivity)
    have hL1_card : ((Finset.univ.filter fun u : Σ k : Fin N, Fin (a k) => u.1.val = 1 ∧ u ≠ y).card : ℝ) = B - 1 := by
      have heq : (Finset.univ.filter fun u : Σ k : Fin N, Fin (a k) => u.1.val = 1 ∧ u ≠ y) =
          (Finset.univ.filter fun u : Σ k : Fin N, Fin (a k) => (u.1.val : ℤ) = 1).erase y := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h2, by omega⟩, fun ⟨h2, h1⟩ => ⟨by omega, h2⟩⟩
      rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)]
      have h1 : 1 ≤ (Finset.univ.filter fun u : Σ k : Fin N, Fin (a k) => (u.1.val : ℤ) = 1).card :=
        Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
      rw [Nat.cast_sub h1, Nat.cast_one, layer_card]
    have hL2_card : ((Finset.univ.filter fun v : Σ k : Fin N, Fin (a k) => v.1.val = 2).card : ℝ) = C := by
      have heq : (Finset.univ.filter fun v : Σ k : Fin N, Fin (a k) => v.1.val = 2) =
          (Finset.univ.filter fun v : Σ k : Fin N, Fin (a k) => (v.1.val : ℤ) = 2) := by
        ext v; simp; omega
      rw [heq, layer_card]
    refine ⟨plan, fun u v => by dsimp [plan]; split_ifs <;> linarith,
      fun u => ?_, fun v => ?_, fun u v hpos => ?_⟩
    · rw [hmx u]
      by_cases hu0 : u.1.val = 0
      · have hux : u = x := hV0 u hu0; subst hux
        have hpt : ∀ v, plan u v = (if v = y then p - (1 - p) / B else 0) +
            (if v.1.val = 2 then (1 - p) / (B * (B + C)) else 0) +
            (if v = u then (1 - p) / (B + C) else 0) := fun v => by
          dsimp [plan]
          by_cases hvy : v = y
          · rw [if_pos ⟨rfl, hvy⟩, if_pos hvy, if_neg (by rw [hvy]; omega), if_neg (by rw [hvy]; exact hxy.ne.symm)]; ring
          · rw [if_neg (by rintro ⟨_, h⟩; exact hvy h), if_neg hvy]
            by_cases hv2 : v.1.val = 2
            · rw [if_pos ⟨Or.inl hx, hv2⟩, if_pos hv2, if_neg (by intro h; rw [h] at hv2; omega)]; ring
            · rw [if_neg (by rintro ⟨_, h⟩; exact hv2 h), if_neg hv2]
              by_cases hvu : v = u
              · rw [if_pos hvu.symm, if_pos (Or.inl rfl), if_pos hvu]; ring
              · rw [if_neg (fun h => hvu h.symm), if_neg hvu]; ring
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
          Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, hL2_card, ite_true]
        rw [if_pos hu0]; field_simp [show B ≠ 0 by linarith, show B + C ≠ 0 by linarith]; ring
      · by_cases hu1 : u.1.val = 1
        · by_cases huy : u = y
          · subst huy
            have hpt : ∀ v, plan u v = if v = u then (1 - p) / B else 0 := fun v => by
              dsimp [plan]
              rw [if_neg (by rintro ⟨h, _⟩; exact hxy.ne.symm h),
                  if_neg (by rintro ⟨h | ⟨_, h⟩, _⟩; omega; exact h rfl)]
              by_cases hvu : v = u
              · rw [if_pos hvu.symm, if_neg (by rintro (h | ⟨_, h⟩); exact hxy.ne.symm h; exact h rfl), if_pos rfl, if_pos hvu]
              · rw [if_neg (fun h => hvu h.symm), if_neg hvu]
            simp_rw [hpt, Finset.sum_ite_eq', Finset.mem_univ, ite_true, if_neg hu0, if_pos hu1]
          · have hux : u ≠ x := fun h => hu0 (h ▸ hx)
            have hpt : ∀ v, plan u v = (if v.1.val = 2 then (1 - p) / (B * (B + C)) else 0) +
                (if v = u then (1 - p) / (B + C) else 0) := fun v => by
              dsimp [plan]
              rw [if_neg (by rintro ⟨h, _⟩; exact hux h)]
              by_cases hv2 : v.1.val = 2
              · rw [if_pos ⟨Or.inr ⟨hu1, huy⟩, hv2⟩, if_pos hv2, if_neg (by intro h; rw [h] at hv2; omega)]; ring
              · rw [if_neg (by rintro ⟨_, h⟩; exact hv2 h), if_neg hv2]
                by_cases hvu : v = u
                · rw [if_pos hvu.symm, if_pos (Or.inr ⟨hu1, huy⟩), if_pos hvu]; ring
                · rw [if_neg (fun h => hvu h.symm), if_neg hvu]; ring
            simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
              Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, hL2_card, ite_true]
            rw [if_neg hu0, if_pos hu1]; field_simp [show B ≠ 0 by linarith, show B + C ≠ 0 by linarith]; ring
        · have hux : u ≠ x := fun h => hu0 (h ▸ hx)
          have huy : u ≠ y := fun h => hu1 (h ▸ hy)
          have hpt : ∀ v, plan u v = 0 := fun v => by
            dsimp [plan]
            rw [if_neg (by rintro ⟨h, _⟩; exact hux h),
                if_neg (by rintro ⟨h | ⟨h, _⟩, _⟩; exact hu0 h; exact hu1 h)]
            by_cases huv : u = v
            · rw [if_pos huv, if_neg (by rintro (h | ⟨h, _⟩); exact hux h; exact hu1 h), if_neg huy]
            · rw [if_neg huv]
          simp [hpt, hu0, hu1]
    · rw [hmy v]
      by_cases hvy : v = y
      · subst hvy
        have hpt : ∀ u, plan u v = (if u = x then p - (1 - p) / B else 0) +
            (if u = v then (1 - p) / B else 0) := fun u => by
          dsimp [plan]
          by_cases hux : u = x
          · rw [if_pos ⟨hux, rfl⟩, if_pos hux, if_neg (by rw [hux]; exact hxy.ne)]; ring
          · rw [if_neg (by rintro ⟨h, _⟩; exact hux h),
                if_neg (by rintro ⟨_, h⟩; omega), if_neg hux]
            by_cases huv : u = v
            · rw [if_pos huv, if_neg (by rw [huv]; rintro (h | ⟨_, h⟩); exact hxy.ne.symm h; exact h rfl), if_pos huv]; ring
            · rw [if_neg huv, if_neg huv]; ring
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring
      · by_cases hv2 : v.1.val = 2
        · have hpt : ∀ u, plan u v = (if u = x then (1 - p) / (B * (B + C)) else 0) +
              (if u.1.val = 1 ∧ u ≠ y then (1 - p) / (B * (B + C)) else 0) := fun u => by
            dsimp [plan]
            by_cases hux : u = x
            · rw [if_neg (by rintro ⟨_, h⟩; exact hvy h), if_pos ⟨Or.inl (hux ▸ hx), hv2⟩,
                  if_pos hux, if_neg (by rintro ⟨h, _⟩; rw [hux, hx] at h; omega)]; ring
            · by_cases hu1 : u.1.val = 1 ∧ u ≠ y
              · rw [if_neg (by rintro ⟨h, _⟩; exact hux h), if_pos ⟨Or.inr hu1, hv2⟩,
                    if_neg hux, if_pos hu1]; ring
              · have hu0 : u.1.val ≠ 0 := fun h => hux (hV0 u h)
                rw [if_neg (by rintro ⟨h, _⟩; exact hux h),
                    if_neg (by rintro ⟨h | h, _⟩; exact hu0 h; exact hu1 h),
                    if_neg hux, if_neg hu1]
                by_cases huv : u = v
                · rw [if_pos huv]
                  rw [if_neg (by
                    rintro (h | ⟨h, _⟩)
                    · have hvx := congrArg (fun z => z.1.val) (huv.symm.trans h); rw [hx] at hvx; omega
                    · rw [huv] at h; omega)]
                  rw [if_neg (huv ▸ hvy)]; ring
                · rw [if_neg huv]; ring
          simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
            Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, hL1_card]
          rw [if_pos True.intro, if_neg hvy, if_pos (by omega : v.1.val ≤ 2)]
          field_simp [show B ≠ 0 by linarith, show B + C ≠ 0 by linarith]; ring
        · by_cases hv_le : v.1.val ≤ 2
          · have hvx_or : v = x ∨ (v.1.val = 1 ∧ v ≠ y) := by
              by_cases hv0 : v.1.val = 0
              · exact Or.inl (hV0 v hv0)
              · exact Or.inr ⟨by omega, hvy⟩
            have hpt : ∀ u, plan u v = if u = v then (1 - p) / (B + C) else 0 := fun u => by
              dsimp [plan]
              rw [if_neg (by rintro ⟨_, h⟩; exact hvy h),
                  if_neg (by rintro ⟨_, h⟩; exact hv2 h)]
              by_cases huv : u = v
              · rw [if_pos huv, if_pos (huv ▸ hvx_or), if_pos huv]
              · rw [if_neg huv, if_neg huv]
            simp_rw [hpt, Finset.sum_ite_eq', Finset.mem_univ, ite_true, if_neg hvy, if_pos hv_le]
          · have hpt : ∀ u, plan u v = 0 := fun u => by
              dsimp [plan]
              rw [if_neg (by rintro ⟨_, h⟩; exact hvy h),
                  if_neg (by rintro ⟨_, h⟩; exact hv2 h)]
              by_cases huv : u = v
              · rw [if_pos huv, if_neg (by rw [huv]; rintro (h | ⟨h, _⟩); rw [h, hx] at hv_le; omega; omega),
                    if_neg (by rw [huv]; exact hvy)]
              · rw [if_neg huv]
            simp [hpt, hvy, hv_le]
    · dsimp [plan] at hpos
      by_cases h1 : u = x ∧ v = y
      · rw [h1.1, h1.2, SimpleGraph.dist_eq_one_iff_adj.mpr hxy]; dsimp [φ]; rw [if_pos hx, if_neg (by omega), if_pos hy]; norm_num
      · rw [if_neg h1] at hpos
        by_cases h2 : (u.1.val = 0 ∨ (u.1.val = 1 ∧ u ≠ y)) ∧ v.1.val = 2
        · rcases h2.1 with hu0 | ⟨hu1, _⟩
          · rw [atGraph_dist_eq ha u v, if_neg (fun h => by subst h; omega), h2.2, hu0]; dsimp [φ]
            rw [if_pos hu0, if_neg (by omega), if_neg (by omega)]; norm_num
          · rw [atGraph_dist_eq ha u v, if_neg (fun h => by subst h; omega), h2.2, hu1]; dsimp [φ]
            rw [if_neg (by omega), if_pos hu1, if_neg (by omega), if_neg (by omega)]; norm_num
        · rw [if_neg h2] at hpos
          by_cases h3 : u = v
          · rw [h3, (atGraph a).dist_self]; simp
          · rw [if_neg h3] at hpos; linarith) hφxy
  have hsum_x : ∑ z ∈ Finset.univ.filter ((atGraph a).Adj x), (φ z - φ y) = 0 := by
    refine Finset.sum_eq_zero fun z hz => ?_
    obtain ⟨hne, h⟩ := (Finset.mem_filter.mp hz).2
    have hz1 : z.1.val = 1 := by
      rcases h with h | h | h
      · exact absurd (hV0 z (by omega)) hne.symm
      · omega
      · omega
    dsimp [φ]; rw [if_neg (by omega), if_pos hz1, if_neg (by omega), if_pos hy]; ring
  have hsum_y : ∑ z ∈ Finset.univ.filter ((atGraph a).Adj y), (φ z - φ y) = 1 - C := by
    have hpt : ∀ z ∈ Finset.univ.filter ((atGraph a).Adj y), φ z - φ y =
        (if z = x then 1 else 0) - (if (z.1.val : ℤ) = 2 then 1 else 0) := fun z hz => by
      dsimp [φ]; rw [if_neg (by omega : y.1.val ≠ 0), if_pos hy, sub_zero]
      by_cases hz0 : z.1.val = 0
      · rw [if_pos hz0, if_pos (hV0 z hz0), if_neg (by omega)]; ring
      · rw [if_neg hz0, if_neg (fun h : z = x => hz0 (h ▸ hx))]
        by_cases hz1 : z.1.val = 1
        · rw [if_pos hz1, if_neg (by omega)]; ring
        · obtain ⟨_, h⟩ := (Finset.mem_filter.mp hz).2
          have hz2 : z.1.val = 2 := by omega
          rw [if_neg hz1, if_pos (by omega : (z.1.val : ℤ) = 2)]; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      if_pos (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy.symm⟩),
      Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsub_eq : (Finset.univ.filter ((atGraph a).Adj y)).filter (fun z => (z.1.val : ℤ) = 2) =
        Finset.univ.filter (fun z : Σ k : Fin N, Fin (a k) => (z.1.val : ℤ) = 2) := by
      ext z
      constructor
      · intro hz; exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, (Finset.mem_filter.mp hz).2⟩
      · intro hz
        have hz2 : (z.1.val : ℤ) = 2 := (Finset.mem_filter.mp hz).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ z,
          ⟨fun he => by rw [← he] at hz2; omega, Or.inr (Or.inl (by omega))⟩⟩, hz2⟩
    rw [hsub_eq, layer_card]
  rw [hsum_x, hsum_y, hdx, hdy] at hcurv
  convert hcurv using 1
  field_simp [show B + C ≠ 0 by linarith]; ring

private lemma atGraph_radial_inner_curv_le {N : ℕ} {a : Fin N → ℕ} (ha : ∀ k, 0 < a k)
    {x y : Σ k : Fin N, Fin (a k)} (hk : 1 ≤ x.1.val) (hy : y.1.val = x.1.val + 1)
    (hAD : layerSize a ((x.1.val : ℤ) - 1) ≤ layerSize a ((x.1.val : ℤ) + 2)) :
    HasEdgeCurvature (atGraph a) x y
      ((2 * layerSize a x.1.val + layerSize a (x.1.val + 1) - 1) /
        (layerSize a x.1.val + layerSize a (x.1.val + 1) + layerSize a (x.1.val + 2) - 1) -
       (2 * layerSize a (x.1.val - 1) + layerSize a x.1.val - 1) /
        (layerSize a (x.1.val - 1) + layerSize a x.1.val + layerSize a (x.1.val + 1) - 1)) := by
  classical
  have hN2 : 2 ≤ N := by have := y.1.isLt; omega
  have hconn := (atGraph_connected_diam hN2 ha).1
  have hxy : (atGraph a).Adj x y :=
    ⟨fun h => by have := congrArg (fun z => z.1.val) h; omega, Or.inr (Or.inl hy.symm)⟩
  set k : ℤ := (x.1.val : ℤ)
  set A := layerSize a (k - 1)
  set B := layerSize a k
  set C := layerSize a (k + 1)
  set D := layerSize a (k + 2)
  have hA : 1 ≤ A := by
    dsimp [A, k, layerSize]; split_ifs with h
    · exact_mod_cast ha ⟨((x.1.val : ℤ) - 1).toNat, by omega⟩
    · exfalso; apply h; exact ⟨by omega, by have := x.1.isLt; omega⟩
  have hB : 1 ≤ B := by
    dsimp [B, k, layerSize]; split_ifs with h
    · exact_mod_cast ha x.1
    · exfalso; apply h; exact ⟨by omega, by have := x.1.isLt; omega⟩
  have hC : 1 ≤ C := by
    dsimp [C, k, layerSize]; split_ifs with h
    · have he : (⟨((x.1.val : ℤ) + 1).toNat, by omega⟩ : Fin N) = y.1 :=
        Fin.ext (by change ((x.1.val : ℤ) + 1).toNat = y.1.val; omega)
      have hp : (1 : ℕ) ≤ a ⟨((x.1.val : ℤ) + 1).toNat, by omega⟩ := by rw [he]; exact ha y.1
      exact_mod_cast hp
    · exfalso; apply h; exact ⟨by omega, by have := y.1.isLt; omega⟩
  have hD0 : 0 ≤ D := layerSize_nonneg _
  set dx := A + B + C - 1
  set dy := B + C + D - 1
  have hdx_pos : 0 < dx := by linarith
  have hdy_pos : 0 < dy := by linarith
  have hdx_eq : (deg (atGraph a) x : ℝ) = dx := by
    have := atGraph_deg_eq x; simpa [A, B, C, k, dx] using this
  have hdy_eq : (deg (atGraph a) y : ℝ) = dy := by
    have h1 := atGraph_deg_eq y; rw [hy] at h1
    rw [h1]; dsimp [B, C, D, k, dy]
    push_cast; rw [show (x.1.val : ℤ) + 1 - 1 = (x.1.val : ℤ) by ring,
                   show (x.1.val : ℤ) + 1 + 1 = (x.1.val : ℤ) + 2 by ring]
  let φ : (Σ i : Fin N, Fin (a i)) → ℝ := fun z =>
    if (z.1.val : ℤ) ≤ k - 1 then 2
    else if (z.1.val : ℤ) = k then 1
    else if (z.1.val : ℤ) = k + 1 then 0
    else -1
  have hφ : ∀ u v, (atGraph a).Adj u v → |φ u - φ v| ≤ 1 := fun u v ⟨_, h⟩ => by
    dsimp [φ]
    by_cases hu0 : (u.1.val : ℤ) ≤ k - 1
    · rw [if_pos hu0]
      by_cases hv0 : (v.1.val : ℤ) ≤ k - 1
      · rw [if_pos hv0]; norm_num
      · rw [if_neg hv0, if_pos (by dsimp [k] at *; omega : (v.1.val : ℤ) = k)]; norm_num
    · rw [if_neg hu0]
      by_cases hu1 : (u.1.val : ℤ) = k
      · rw [if_pos hu1]
        by_cases hv0 : (v.1.val : ℤ) ≤ k - 1
        · rw [if_pos hv0]; norm_num
        · rw [if_neg hv0]
          by_cases hv1 : (v.1.val : ℤ) = k
          · rw [if_pos hv1]; norm_num
          · rw [if_neg hv1, if_pos (by dsimp [k] at *; omega : (v.1.val : ℤ) = k + 1)]; norm_num
      · rw [if_neg hu1]
        by_cases hu2 : (u.1.val : ℤ) = k + 1
        · rw [if_pos hu2, if_neg (by dsimp [k] at *; omega : ¬((v.1.val : ℤ) ≤ k - 1))]
          split_ifs <;> norm_num
        · rw [if_neg hu2, if_neg (by dsimp [k] at *; omega : ¬((v.1.val : ℤ) ≤ k - 1)),
              if_neg (by dsimp [k] at *; omega : ¬((v.1.val : ℤ) = k))]
          split_ifs <;> norm_num
  have hφxy : φ x - φ y = 1 := by
    dsimp [φ]
    rw [if_neg (by dsimp [k]; omega), if_pos rfl,
      if_neg (by dsimp [k]; omega), if_neg (by dsimp [k]; omega), if_pos (by dsimp [k]; omega)]
    ring
  have hcard_L : ∀ lev : ℤ, ((Finset.univ.filter fun z : Σ i : Fin N, Fin (a i) => (z.1.val : ℤ) = lev).card : ℝ) = layerSize a lev :=
    fun lev => layer_card lev
  have hcard_Lk_ex : ((Finset.univ.filter fun z : Σ i : Fin N, Fin (a i) => (z.1.val : ℤ) = k ∧ z ≠ x).card : ℝ) = B - 1 := by
    have heq : (Finset.univ.filter fun z : Σ i : Fin N, Fin (a i) => (z.1.val : ℤ) = k ∧ z ≠ x) =
        (Finset.univ.filter fun z : Σ i : Fin N, Fin (a i) => (z.1.val : ℤ) = k).erase x := by
      ext z; simp [and_comm]
    have hmx' : x ∈ Finset.univ.filter (fun z : Σ i : Fin N, Fin (a i) => (z.1.val : ℤ) = k) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩
    rw [heq, Finset.card_erase_of_mem hmx']
    have h1 : 1 ≤ (Finset.univ.filter fun z : Σ i : Fin N, Fin (a i) => (z.1.val : ℤ) = k).card :=
      Finset.card_pos.mpr ⟨x, hmx'⟩
    rw [Nat.cast_sub h1, Nat.cast_one, layer_card k]
  have hcard_Lk1_ey : ((Finset.univ.filter fun z : Σ i : Fin N, Fin (a i) => (z.1.val : ℤ) = k + 1 ∧ z ≠ y).card : ℝ) = C - 1 := by
    have heq : (Finset.univ.filter fun z : Σ i : Fin N, Fin (a i) => (z.1.val : ℤ) = k + 1 ∧ z ≠ y) =
        (Finset.univ.filter fun z : Σ i : Fin N, Fin (a i) => (z.1.val : ℤ) = k + 1).erase y := by
      ext z; simp [and_comm]
    rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [k]; omega⟩)]
    have h1 : 1 ≤ (Finset.univ.filter fun z : Σ i : Fin N, Fin (a i) => (z.1.val : ℤ) = k + 1).card :=
      Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [k]; omega⟩⟩
    push_cast [Nat.cast_sub h1]; exact congrArg (· - 1) (layer_card (k + 1))
  have hcurv := curvature_eq_of_plan_lip hconn hxy hφ (by norm_num : (1 : ℝ) / 2 < 1) (fun p hp_lo hp_hi => by
    have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp_hi.le
    have hmx : ∀ z, lazyMass (atGraph a) x p z =
        if z = x then p else if (z.1.val : ℤ) = k - 1 ∨ (z.1.val : ℤ) = k ∨ (z.1.val : ℤ) = k + 1 then (1 - p) / dx else 0 := fun z => by
      dsimp [lazyMass]; rw [deg_eq (atGraph a) x, hdx_eq]
      by_cases hzx : z = x
      · rw [if_pos hzx, if_pos hzx]
      · rw [if_neg hzx, if_neg hzx]
        by_cases hh : (z.1.val : ℤ) = k - 1 ∨ (z.1.val : ℤ) = k ∨ (z.1.val : ℤ) = k + 1
        · rw [if_pos ⟨Ne.symm hzx, by dsimp [k] at hh; omega⟩, if_pos hh]
        · rw [if_neg (fun ⟨_, h⟩ => by dsimp [k] at hh; omega), if_neg hh]
    have hmy : ∀ z, lazyMass (atGraph a) y p z =
        if z = y then p else if (z.1.val : ℤ) = k ∨ (z.1.val : ℤ) = k + 1 ∨ (z.1.val : ℤ) = k + 2 then (1 - p) / dy else 0 := fun z => by
      dsimp [lazyMass]; rw [deg_eq (atGraph a) y, hdy_eq]
      by_cases hzy : z = y
      · rw [if_pos hzy, if_pos hzy]
      · rw [if_neg hzy, if_neg hzy]
        by_cases hh : (z.1.val : ℤ) = k ∨ (z.1.val : ℤ) = k + 1 ∨ (z.1.val : ℤ) = k + 2
        · rw [if_pos ⟨Ne.symm hzy, by dsimp [k] at hh; omega⟩, if_pos hh]
        · rw [if_neg (fun ⟨_, h⟩ => by dsimp [k] at hh; omega), if_neg hh]
    have hD : 1 ≤ D := le_trans hA hAD
    set δ := 1 / dx - 1 / dy
    have hδ : 0 ≤ δ := by
      dsimp [δ]; rw [show 1 / dx - 1 / dy = (D - A) / (dx * dy) by
        field_simp [hdx_pos.ne', hdy_pos.ne']; dsimp [dx, dy]; ring]
      exact div_nonneg (by linarith) (mul_nonneg hdx_pos.le hdy_pos.le)
    have hxd_nn : 0 ≤ 1 / dy - (C - 1) * δ / D := by
      have hrew : 1 / dy - (C - 1) * δ / D = (D * (A + B) + (C - 1) * A) / (D * dx * dy) := by
        dsimp [δ]; field_simp [hdx_pos.ne', hdy_pos.ne', show D ≠ 0 by linarith]
        dsimp [dx, dy]; ring
      rw [hrew]; exact div_nonneg (by nlinarith) (by positivity)
    have hxy_nn : 0 ≤ p - (1 - p) / dy - (1 - p) * (D / dy - (C - 1) * δ) := by
      have hle1 : 1 / dy + (D / dy - (C - 1) * δ) ≤ 1 := by
        have h1 : (D + 1) / dy ≤ 1 := (div_le_one hdy_pos).mpr (by dsimp [dy]; linarith)
        have h2 : 0 ≤ (C - 1) * δ := mul_nonneg (by linarith) hδ
        have h3 : (D + 1) / dy = 1 / dy + D / dy := by ring
        linarith
      have h4 : (1 - p) * (1 / dy + (D / dy - (C - 1) * δ)) ≤ 1 - p := by
        simpa using mul_le_mul_of_nonneg_left hle1 h1p
      have h5 : p - (1 - p) / dy - (1 - p) * (D / dy - (C - 1) * δ) =
          p - (1 - p) * (1 / dy + (D / dy - (C - 1) * δ)) := by ring
      linarith
    let plan : (Σ i : Fin N, Fin (a i)) → (Σ i : Fin N, Fin (a i)) → ℝ := fun u v =>
      if (u.1.val : ℤ) = k - 1 ∧ v = y then (1 - p) / dx
      else if (u.1.val : ℤ) = k ∧ u ≠ x ∧ v = y then (1 - p) * δ
      else if (u.1.val : ℤ) = k + 1 ∧ u ≠ y ∧ (v.1.val : ℤ) = k + 2 then (1 - p) * δ / D
      else if u = x ∧ (v.1.val : ℤ) = k + 2 then (1 - p) * (1 / dy - (C - 1) * δ / D)
      else if u = x ∧ v = y then p - (1 - p) / dy - (1 - p) * (D / dy - (C - 1) * δ)
      else if u = v then
        if u = x then (1 - p) / dy
        else if u = y then (1 - p) / dx
        else if (u.1.val : ℤ) = k ∨ (u.1.val : ℤ) = k + 1 then (1 - p) / dy
        else 0
      else 0
    refine ⟨plan, fun u v => by
      dsimp [plan]
      by_cases h1 : (u.1.val : ℤ) = k - 1 ∧ v = y
      · rw [if_pos h1]; positivity
      · rw [if_neg h1]
        by_cases h2 : (u.1.val : ℤ) = k ∧ u ≠ x ∧ v = y
        · rw [if_pos h2]; exact mul_nonneg h1p hδ
        · rw [if_neg h2]
          by_cases h3 : (u.1.val : ℤ) = k + 1 ∧ u ≠ y ∧ (v.1.val : ℤ) = k + 2
          · rw [if_pos h3]; exact div_nonneg (mul_nonneg h1p hδ) (by linarith)
          · rw [if_neg h3]
            by_cases h4 : u = x ∧ (v.1.val : ℤ) = k + 2
            · rw [if_pos h4]; exact mul_nonneg h1p hxd_nn
            · rw [if_neg h4]
              by_cases h5 : u = x ∧ v = y
              · rw [if_pos h5]; exact hxy_nn
              · rw [if_neg h5]
                by_cases h6 : u = v
                · rw [if_pos h6]
                  by_cases ha1 : u = x
                  · rw [if_pos ha1]; positivity
                  · rw [if_neg ha1]
                    by_cases ha2 : u = y
                    · rw [if_pos ha2]; positivity
                    · rw [if_neg ha2]
                      by_cases ha3 : (u.1.val : ℤ) = k ∨ (u.1.val : ℤ) = k + 1
                      · rw [if_pos ha3]; positivity
                      · rw [if_neg ha3]
                · rw [if_neg h6],
      fun u => ?_, fun v => ?_, fun u v hpos => ?_⟩
    · rw [hmx u]
      by_cases hu_m : (u.1.val : ℤ) = k - 1
      · have hpt : ∀ v, plan u v = if v = y then (1 - p) / dx else 0 := fun v => by
          dsimp [plan]
          by_cases hvy : v = y
          · rw [if_pos ⟨hu_m, hvy⟩, if_pos hvy]
          · rw [if_neg (by rintro ⟨_, h⟩; exact hvy h),
                if_neg (by rintro ⟨h, _⟩; omega),
                if_neg (by rintro ⟨h, _, _⟩; omega),
                if_neg (by rintro ⟨h, _⟩; rw [h] at hu_m; dsimp [k] at hu_m; omega),
                if_neg (by rintro ⟨_, h⟩; exact hvy h), if_neg hvy]
            by_cases huv : u = v
            · rw [if_pos huv, if_neg (by rintro h; rw [h] at hu_m; dsimp [k] at hu_m; omega),
                  if_neg (by rintro h; rw [h] at hu_m; dsimp [k] at hu_m; omega),
                  if_neg (by rintro (h | h) <;> omega)]
            · rw [if_neg huv]
        simp_rw [hpt, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [if_neg (fun h => by subst h; dsimp [k] at hu_m; omega), if_pos (Or.inl hu_m)]
      · by_cases hux : u = x
        · subst hux
          have hu_k : (u.1.val : ℤ) = k := rfl
          have hpt : ∀ v, plan u v =
              (if (v.1.val : ℤ) = k + 2 then (1 - p) * (1 / dy - (C - 1) * δ / D) else 0) +
              (if v = y then p - (1 - p) / dy - (1 - p) * (D / dy - (C - 1) * δ) else 0) +
              (if v = u then (1 - p) / dy else 0) := fun v => by
            dsimp [plan]
            rw [if_neg (by rintro ⟨h, _⟩; omega),
                if_neg (by rintro ⟨_, h, _⟩; exact h rfl),
                if_neg (by rintro ⟨h, _, _⟩; dsimp [k] at h; omega)]
            by_cases hv2 : (v.1.val : ℤ) = k + 2
            · rw [if_pos ⟨rfl, hv2⟩, if_pos hv2,
                  if_neg (by intro h; rw [h] at hv2; dsimp [k] at hv2; omega),
                  if_neg (by intro h; rw [h] at hv2; omega)]; ring
            · rw [if_neg (by rintro ⟨_, h⟩; exact hv2 h), if_neg hv2]
              by_cases hvy : v = y
              · rw [if_pos ⟨rfl, hvy⟩, if_pos hvy, if_neg (by rw [hvy]; exact hxy.ne.symm)]; ring
              · rw [if_neg (by rintro ⟨_, h⟩; exact hvy h), if_neg hvy]
                by_cases hvu : v = u
                · rw [if_pos hvu.symm, if_pos rfl, if_pos hvu]; ring
                · rw [if_neg (fun h => hvu h.symm), if_neg hvu]; ring
          simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
            Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, hcard_L, ite_true]
          rw [show layerSize a (k + 2) = D from rfl]
          field_simp [show D ≠ 0 by linarith]; ring
        · by_cases huk : (u.1.val : ℤ) = k
          · have hpt : ∀ v, plan u v =
                (if v = y then (1 - p) * δ else 0) + (if v = u then (1 - p) / dy else 0) := fun v => by
              dsimp [plan]
              rw [if_neg (by rintro ⟨h, _⟩; omega)]
              by_cases hvy : v = y
              · rw [if_pos ⟨huk, hux, hvy⟩, if_pos hvy, if_neg (by intro h; rw [← h, hvy] at huk; dsimp [k] at huk; omega)]; ring
              · rw [if_neg (by rintro ⟨_, _, h⟩; exact hvy h),
                    if_neg (by rintro ⟨h, _, _⟩; omega),
                    if_neg (by rintro ⟨h, _⟩; exact hux h),
                    if_neg (by rintro ⟨h, _⟩; exact hux h), if_neg hvy]
                by_cases hvu : v = u
                · rw [if_pos hvu.symm, if_neg hux, if_neg (by intro h; rw [h] at huk; dsimp [k] at huk; omega),
                      if_pos (Or.inl huk), if_pos hvu]; ring
                · rw [if_neg (fun h => hvu h.symm), if_neg hvu]; ring
            simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
            rw [if_neg hux, if_pos (Or.inr (Or.inl huk))]; dsimp [δ]; ring
          · by_cases huy : u = y
            · subst huy
              have hu_k1 : (u.1.val : ℤ) = k + 1 := by dsimp [k]; omega
              have hpt : ∀ v, plan u v = if v = u then (1 - p) / dx else 0 := fun v => by
                dsimp [plan]
                rw [if_neg (by rintro ⟨h, _⟩; omega),
                    if_neg (by rintro ⟨h, _⟩; omega),
                    if_neg (by rintro ⟨_, h, _⟩; exact h rfl),
                    if_neg (by rintro ⟨h, _⟩; exact hux h),
                    if_neg (by rintro ⟨h, _⟩; exact hux h)]
                by_cases hvu : v = u
                · rw [if_pos hvu.symm, if_neg hux, if_pos rfl, if_pos hvu]
                · rw [if_neg (fun h => hvu h.symm), if_neg hvu]
              simp_rw [hpt, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
              rw [if_neg hux, if_pos (Or.inr (Or.inr hu_k1))]
            · by_cases huk1 : (u.1.val : ℤ) = k + 1
              · have hpt : ∀ v, plan u v =
                    (if (v.1.val : ℤ) = k + 2 then (1 - p) * δ / D else 0) +
                    (if v = u then (1 - p) / dy else 0) := fun v => by
                  dsimp [plan]
                  rw [if_neg (by rintro ⟨h, _⟩; omega),
                      if_neg (by rintro ⟨h, _, _⟩; omega)]
                  by_cases hv2 : (v.1.val : ℤ) = k + 2
                  · rw [if_pos ⟨huk1, huy, hv2⟩, if_pos hv2, if_neg (by intro h; rw [h] at hv2; omega)]; ring
                  · rw [if_neg (by rintro ⟨_, _, h⟩; exact hv2 h),
                        if_neg (by rintro ⟨h, _⟩; exact hux h),
                        if_neg (by rintro ⟨h, _⟩; exact hux h), if_neg hv2]
                    by_cases hvu : v = u
                    · rw [if_pos hvu.symm, if_neg hux, if_neg huy, if_pos (Or.inr huk1), if_pos hvu]; ring
                    · rw [if_neg (fun h => hvu h.symm), if_neg hvu]; ring
                simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
                  Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, hcard_L, ite_true]
                rw [if_neg hux, if_pos (Or.inr (Or.inr huk1))]
                change D * ((1 - p) * δ / D) + (1 - p) / dy = (1 - p) / dx
                dsimp [δ]; field_simp [show D ≠ 0 by linarith, hdx_pos.ne', hdy_pos.ne']; ring
              · have hpt : ∀ v, plan u v = 0 := fun v => by
                  dsimp [plan]
                  rw [if_neg (by rintro ⟨h, _⟩; exact hu_m h),
                      if_neg (by rintro ⟨h, _⟩; exact huk h),
                      if_neg (by rintro ⟨h, _, _⟩; exact huk1 h),
                      if_neg (by rintro ⟨h, _⟩; exact hux h),
                      if_neg (by rintro ⟨h, _⟩; exact hux h)]
                  by_cases huv : u = v
                  · rw [if_pos huv, if_neg hux, if_neg huy, if_neg (by rintro (h | h); exact huk h; exact huk1 h)]
                  · rw [if_neg huv]
                simp [hpt, hux, hu_m, huk, huk1]
    · rw [hmy v]
      by_cases hvy : v = y
      · subst hvy
        have hv_k1 : (v.1.val : ℤ) = k + 1 := by dsimp [k]; omega
        have hpt : ∀ u, plan u v =
            (if (u.1.val : ℤ) = k - 1 then (1 - p) / dx else 0) +
            (if (u.1.val : ℤ) = k ∧ u ≠ x then (1 - p) * δ else 0) +
            (if u = x then p - (1 - p) / dy - (1 - p) * (D / dy - (C - 1) * δ) else 0) +
            (if u = v then (1 - p) / dx else 0) := fun u => by
          dsimp [plan]
          by_cases hum : (u.1.val : ℤ) = k - 1
          · rw [if_pos ⟨hum, rfl⟩, if_pos hum,
                if_neg (by rintro ⟨h, _⟩; omega),
                if_neg (by intro h; subst h; dsimp [k] at hum; omega),
                if_neg (by intro h; subst h; omega)]; ring
          · rw [if_neg (by rintro ⟨h, _⟩; exact hum h), if_neg hum]
            by_cases hukx : (u.1.val : ℤ) = k ∧ u ≠ x
            · rw [if_pos ⟨hukx.1, hukx.2, rfl⟩, if_pos hukx, if_neg hukx.2,
                  if_neg (by intro h; rw [h] at hukx; omega)]; ring
            · rw [if_neg (by rintro ⟨h1, h2, _⟩; exact hukx ⟨h1, h2⟩), if_neg hukx,
                  if_neg (by rintro ⟨_, h⟩; omega),
                  if_neg (by rintro ⟨_, h⟩; omega)]
              by_cases hux : u = x
              · rw [if_pos ⟨hux, rfl⟩, if_pos hux, if_neg (hux ▸ hxy.ne)]; ring
              · rw [if_neg (by rintro ⟨h, _⟩; exact hux h), if_neg hux]
                by_cases huv : u = v
                · rw [if_pos huv, if_neg hux, if_pos huv, if_pos huv]; ring
                · rw [if_neg huv, if_neg hux, if_neg huv]; ring
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
          Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, hcard_L, hcard_Lk_ex, ite_true]
        change A * ((1 - p) / dx) + (B - 1) * ((1 - p) * δ) +
          (p - (1 - p) / dy - (1 - p) * (D / dy - (C - 1) * δ)) + (1 - p) / dx = p
        dsimp [δ]; field_simp [hdx_pos.ne', hdy_pos.ne']; dsimp [dx, dy]; ring
      · by_cases hv_p2 : (v.1.val : ℤ) = k + 2
        · have hpt : ∀ u, plan u v =
              (if (u.1.val : ℤ) = k + 1 ∧ u ≠ y then (1 - p) * δ / D else 0) +
              (if u = x then (1 - p) * (1 / dy - (C - 1) * δ / D) else 0) := fun u => by
            dsimp [plan]
            rw [if_neg (by rintro ⟨_, h⟩; exact hvy h),
                if_neg (by rintro ⟨_, _, h⟩; exact hvy h)]
            by_cases hu1y : (u.1.val : ℤ) = k + 1 ∧ u ≠ y
            · rw [if_pos ⟨hu1y.1, hu1y.2, hv_p2⟩, if_pos hu1y, if_neg (by intro h; rw [h] at hu1y; dsimp [k] at hu1y; omega)]; ring
            · rw [if_neg (by rintro ⟨h1, h2, _⟩; exact hu1y ⟨h1, h2⟩), if_neg hu1y]
              by_cases hux : u = x
              · rw [if_pos ⟨hux, hv_p2⟩, if_pos hux]; ring
              · rw [if_neg (by rintro ⟨h, _⟩; exact hux h),
                    if_neg (by rintro ⟨_, h⟩; exact hvy h), if_neg hux]
                by_cases huv : u = v
                · rw [if_pos huv, if_neg (huv ▸ hvy),
                      if_neg (by rw [huv]; rintro (h | h) <;> omega), if_neg hux]; ring
                · rw [if_neg huv, if_neg hux]; ring
          simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
            Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, hcard_Lk1_ey, ite_true]
          rw [if_neg hvy, if_pos (Or.inr (Or.inr hv_p2))]; ring
        · by_cases hvx : v = x
          · subst hvx
            have hpt : ∀ u, plan u v = if u = v then (1 - p) / dy else 0 := fun u => by
              dsimp [plan]
              rw [if_neg (by rintro ⟨_, h⟩; exact hvy h),
                  if_neg (by rintro ⟨_, _, h⟩; exact hvy h),
                  if_neg (by rintro ⟨_, _, h⟩; exact hv_p2 h),
                  if_neg (by rintro ⟨_, h⟩; exact hv_p2 h),
                  if_neg (by rintro ⟨_, h⟩; exact hvy h)]
              by_cases huv : u = v
              · rw [if_pos huv, if_pos huv, if_pos huv]
              · rw [if_neg huv, if_neg huv]
            simp_rw [hpt, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
            rw [if_neg hvy, if_pos (Or.inl rfl)]
          · by_cases hvkk1 : (v.1.val : ℤ) = k ∨ (v.1.val : ℤ) = k + 1
            · have hpt : ∀ u, plan u v = if u = v then (1 - p) / dy else 0 := fun u => by
                dsimp [plan]
                rw [if_neg (by rintro ⟨_, h⟩; exact hvy h),
                    if_neg (by rintro ⟨_, _, h⟩; exact hvy h),
                    if_neg (by rintro ⟨_, _, h⟩; exact hv_p2 h),
                    if_neg (by rintro ⟨_, h⟩; exact hv_p2 h),
                    if_neg (by rintro ⟨_, h⟩; exact hvy h)]
                by_cases huv : u = v
                · rw [if_pos huv, if_neg (by rw [huv]; exact hvx), if_neg (by rw [huv]; exact hvy),
                      if_pos (by rw [huv]; exact hvkk1), if_pos huv]
                · rw [if_neg huv, if_neg huv]
              simp_rw [hpt, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
              rw [if_neg hvy, if_pos (by rcases hvkk1 with h | h; exact Or.inl h; exact Or.inr (Or.inl h))]
            · have hpt : ∀ u, plan u v = 0 := fun u => by
                dsimp [plan]
                rw [if_neg (by rintro ⟨_, h⟩; exact hvy h),
                    if_neg (by rintro ⟨_, _, h⟩; exact hvy h),
                    if_neg (by rintro ⟨_, _, h⟩; exact hv_p2 h),
                    if_neg (by rintro ⟨_, h⟩; exact hv_p2 h),
                    if_neg (by rintro ⟨_, h⟩; exact hvy h)]
                by_cases huv : u = v
                · rw [if_pos huv, if_neg (by rw [huv]; exact hvx), if_neg (by rw [huv]; exact hvy),
                      if_neg (by rw [huv]; exact hvkk1)]
                · rw [if_neg huv]
              rw [Finset.sum_eq_zero (fun u _ => hpt u), if_neg hvy,
                if_neg (by rintro (h | h | h); exact hvkk1 (Or.inl h); exact hvkk1 (Or.inr h); exact hv_p2 h)]
    · dsimp [plan] at hpos
      by_cases h1 : (u.1.val : ℤ) = k - 1 ∧ v = y
      · rw [h1.2, atGraph_dist_eq ha u y, if_neg (fun h => by subst h; dsimp [k] at h1; omega)]
        dsimp [φ]
        rw [if_pos (by dsimp [k] at *; omega), if_neg (by dsimp [k] at *; omega), if_neg (by dsimp [k] at *; omega), if_pos (by dsimp [k] at *; omega)]
        have hdv : ((u.1.val : ℤ) - (y.1.val : ℤ)).natAbs = 2 := by dsimp [k] at *; omega
        rw [hdv]; norm_num
      · rw [if_neg h1] at hpos
        by_cases h2 : (u.1.val : ℤ) = k ∧ u ≠ x ∧ v = y
        · rw [h2.2.2, atGraph_dist_eq ha u y, if_neg (fun h => by subst h; dsimp [k] at h2; omega)]
          dsimp [φ]
          rw [if_neg (by dsimp [k] at *; omega), if_pos h2.1, if_neg (by dsimp [k] at *; omega), if_neg (by dsimp [k] at *; omega), if_pos (by dsimp [k] at *; omega)]
          have hdv : ((u.1.val : ℤ) - (y.1.val : ℤ)).natAbs = 1 := by dsimp [k] at *; omega
          rw [hdv]; norm_num
        · rw [if_neg h2] at hpos
          by_cases h3 : (u.1.val : ℤ) = k + 1 ∧ u ≠ y ∧ (v.1.val : ℤ) = k + 2
          · rw [atGraph_dist_eq ha u v, if_neg (fun h => by subst h; omega)]
            dsimp [φ]
            rw [if_neg (by dsimp [k] at *; omega), if_neg (by dsimp [k] at *; omega), if_pos h3.1,
              if_neg (by dsimp [k] at *; omega), if_neg (by dsimp [k] at *; omega), if_neg (by dsimp [k] at *; omega)]
            have hdv : ((u.1.val : ℤ) - (v.1.val : ℤ)).natAbs = 1 := by dsimp [k] at *; omega
            rw [hdv]; norm_num
          · rw [if_neg h3] at hpos
            by_cases h4 : u = x ∧ (v.1.val : ℤ) = k + 2
            · rw [h4.1, atGraph_dist_eq ha x v, if_neg (fun h => by subst h; dsimp [k] at h4; omega)]
              dsimp [φ]
              rw [if_neg (by dsimp [k] at *; omega), if_pos rfl,
                if_neg (by dsimp [k] at *; omega), if_neg (by dsimp [k] at *; omega), if_neg (by dsimp [k] at *; omega)]
              have hdv : ((x.1.val : ℤ) - (v.1.val : ℤ)).natAbs = 2 := by dsimp [k] at *; omega
              rw [hdv]; norm_num
            · rw [if_neg h4] at hpos
              by_cases h5 : u = x ∧ v = y
              · rw [h5.1, h5.2, SimpleGraph.dist_eq_one_iff_adj.mpr hxy, hφxy]; norm_num
              · rw [if_neg h5] at hpos
                by_cases h6 : u = v
                · rw [h6, (atGraph a).dist_self]; simp
                · rw [if_neg h6] at hpos; linarith) hφxy
  have hφy : φ y = 0 := by
    dsimp [φ]; rw [if_neg (by dsimp [k]; omega), if_neg (by dsimp [k]; omega), if_pos (by dsimp [k]; omega)]
  have hsum_x : ∑ z ∈ Finset.univ.filter ((atGraph a).Adj x), (φ z - φ y) = 2 * A + B - 1 := by
    have hpt : ∀ z ∈ Finset.univ.filter ((atGraph a).Adj x), φ z - φ y =
        (if (z.1.val : ℤ) = k - 1 then 2 else 0) + (if (z.1.val : ℤ) = k ∧ z ≠ x then 1 else 0) := fun z hz => by
      obtain ⟨hne, h⟩ := (Finset.mem_filter.mp hz).2
      rw [hφy, sub_zero]; dsimp [φ]
      by_cases h1 : (z.1.val : ℤ) = k - 1
      · rw [if_pos (by omega), if_pos h1, if_neg (by omega)]; ring
      · by_cases h2 : (z.1.val : ℤ) = k
        · rw [if_neg (by omega), if_pos h2, if_neg h1, if_pos ⟨h2, hne.symm⟩]; ring
        · have h3 : (z.1.val : ℤ) = k + 1 := by dsimp [k] at h1 h2 ⊢; omega
          rw [if_neg (by omega), if_neg h2, if_pos h3, if_neg h1, if_neg (by simp [h2])]; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib,
      Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have he1 : (Finset.univ.filter ((atGraph a).Adj x)).filter (fun z => (z.1.val : ℤ) = k - 1) =
        Finset.univ.filter (fun z : Σ i : Fin N, Fin (a i) => (z.1.val : ℤ) = k - 1) := by
      ext z; constructor
      · intro hz; exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, (Finset.mem_filter.mp hz).2⟩
      · intro hz
        have h : (z.1.val : ℤ) = k - 1 := (Finset.mem_filter.mp hz).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ z,
          ⟨fun he => by rw [← he] at h; dsimp [k] at h; omega, Or.inr (Or.inr (by dsimp [k] at h; omega))⟩⟩, h⟩
    have he2 : (Finset.univ.filter ((atGraph a).Adj x)).filter (fun z => (z.1.val : ℤ) = k ∧ z ≠ x) =
        Finset.univ.filter (fun z : Σ i : Fin N, Fin (a i) => (z.1.val : ℤ) = k ∧ z ≠ x) := by
      ext z; constructor
      · intro hz; exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, (Finset.mem_filter.mp hz).2⟩
      · intro hz
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hz).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ z,
          ⟨h2.symm, Or.inl (by dsimp [k] at h1; omega)⟩⟩, h1, h2⟩
    rw [he1, he2, hcard_L, hcard_Lk_ex]; ring
  have hsum_y : ∑ z ∈ Finset.univ.filter ((atGraph a).Adj y), (φ z - φ y) = B - D := by
    have hpt : ∀ z ∈ Finset.univ.filter ((atGraph a).Adj y), φ z - φ y =
        (if (z.1.val : ℤ) = k then 1 else 0) - (if (z.1.val : ℤ) = k + 2 then 1 else 0) := fun z hz => by
      obtain ⟨_, h⟩ := (Finset.mem_filter.mp hz).2
      rw [hφy, sub_zero]; dsimp [φ]
      by_cases h1 : (z.1.val : ℤ) = k
      · rw [if_neg (by omega), if_pos h1, if_pos h1, if_neg (by omega)]; ring
      · by_cases h2 : (z.1.val : ℤ) = k + 1
        · rw [if_neg (by omega), if_neg h1, if_pos h2, if_neg h1, if_neg (by omega)]; ring
        · have h3 : (z.1.val : ℤ) = k + 2 := by dsimp [k] at h1 h2 ⊢; omega
          rw [if_neg (by omega), if_neg h1, if_neg h2, if_neg h1, if_pos h3]; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib,
      Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have he1 : (Finset.univ.filter ((atGraph a).Adj y)).filter (fun z => (z.1.val : ℤ) = k) =
        Finset.univ.filter (fun z : Σ i : Fin N, Fin (a i) => (z.1.val : ℤ) = k) := by
      ext z; constructor
      · intro hz; exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, (Finset.mem_filter.mp hz).2⟩
      · intro hz
        have h : (z.1.val : ℤ) = k := (Finset.mem_filter.mp hz).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ z,
          ⟨fun he => by rw [← he] at h; dsimp [k] at h; omega, Or.inr (Or.inr (by dsimp [k] at h; omega))⟩⟩, h⟩
    have he2 : (Finset.univ.filter ((atGraph a).Adj y)).filter (fun z => (z.1.val : ℤ) = k + 2) =
        Finset.univ.filter (fun z : Σ i : Fin N, Fin (a i) => (z.1.val : ℤ) = k + 2) := by
      ext z; constructor
      · intro hz; exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, (Finset.mem_filter.mp hz).2⟩
      · intro hz
        have h : (z.1.val : ℤ) = k + 2 := (Finset.mem_filter.mp hz).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ z,
          ⟨fun he => by rw [← he] at h; dsimp [k] at h; omega, Or.inr (Or.inl (by dsimp [k] at h; omega))⟩⟩, h⟩
    rw [he1, he2, hcard_L, hcard_L]
  rw [hsum_x, hsum_y, hdx_eq, hdy_eq] at hcurv
  convert hcurv using 1
  field_simp [hdx_pos.ne', hdy_pos.ne']; dsimp [dx, dy]; ring


private lemma atGraph_radial_inner_curv_gt {N : ℕ} {a : Fin N → ℕ} (ha : ∀ k, 0 < a k)
    {x y : Σ k : Fin N, Fin (a k)} (hk : 1 ≤ x.1.val) (hy : y.1.val = x.1.val + 1)
    (hAD : layerSize a ((x.1.val : ℤ) + 2) < layerSize a ((x.1.val : ℤ) - 1)) :
    HasEdgeCurvature (atGraph a) x y
      ((2 * layerSize a x.1.val + layerSize a (x.1.val + 1) - 1) /
        (layerSize a x.1.val + layerSize a (x.1.val + 1) + layerSize a (x.1.val + 2) - 1) -
       (2 * layerSize a (x.1.val - 1) + layerSize a x.1.val - 1) /
        (layerSize a (x.1.val - 1) + layerSize a x.1.val + layerSize a (x.1.val + 1) - 1)) := by
  classical
  have hN2 : 2 ≤ N := by have := y.1.isLt; omega
  have hconn := (atGraph_connected_diam hN2 ha).1
  have hxy : (atGraph a).Adj x y :=
    ⟨fun h => by have := congrArg (fun z => z.1.val) h; omega, Or.inr (Or.inl hy.symm)⟩
  set k : ℤ := (x.1.val : ℤ)
  set A := layerSize a (k - 1)
  set B := layerSize a k
  set C := layerSize a (k + 1)
  set D := layerSize a (k + 2)
  have hA : 1 ≤ A := by
    dsimp [A, k, layerSize]; split_ifs with h
    · exact_mod_cast ha ⟨((x.1.val : ℤ) - 1).toNat, by omega⟩
    · exfalso; apply h; exact ⟨by omega, by have := x.1.isLt; omega⟩
  have hB : 1 ≤ B := by
    dsimp [B, k, layerSize]; split_ifs with h
    · exact_mod_cast ha x.1
    · exfalso; apply h; exact ⟨by omega, by have := x.1.isLt; omega⟩
  have hC : 1 ≤ C := by
    dsimp [C, k, layerSize]; split_ifs with h
    · have he : (⟨((x.1.val : ℤ) + 1).toNat, by omega⟩ : Fin N) = y.1 :=
        Fin.ext (by change ((x.1.val : ℤ) + 1).toNat = y.1.val; omega)
      have hp : (1 : ℕ) ≤ a ⟨((x.1.val : ℤ) + 1).toNat, by omega⟩ := by rw [he]; exact ha y.1
      exact_mod_cast hp
    · exfalso; apply h; exact ⟨by omega, by have := y.1.isLt; omega⟩
  have hD0 : 0 ≤ D := layerSize_nonneg _
  set dx := A + B + C - 1
  set dy := B + C + D - 1
  have hdx_pos : 0 < dx := by linarith
  have hdy_pos : 0 < dy := by linarith
  have hdx_eq : (deg (atGraph a) x : ℝ) = dx := by
    have := atGraph_deg_eq x; simpa [A, B, C, k, dx] using this
  have hdy_eq : (deg (atGraph a) y : ℝ) = dy := by
    have h1 := atGraph_deg_eq y; rw [hy] at h1
    rw [h1]; dsimp [B, C, D, k, dy]
    push_cast; rw [show (x.1.val : ℤ) + 1 - 1 = (x.1.val : ℤ) by ring,
                   show (x.1.val : ℤ) + 1 + 1 = (x.1.val : ℤ) + 2 by ring]
  let φ : (Σ i : Fin N, Fin (a i)) → ℝ := fun z =>
    if (z.1.val : ℤ) ≤ k - 1 then 2
    else if (z.1.val : ℤ) = k then 1
    else if (z.1.val : ℤ) = k + 1 then 0
    else -1
  have hφ : ∀ u v, (atGraph a).Adj u v → |φ u - φ v| ≤ 1 := fun u v ⟨_, h⟩ => by
    dsimp [φ]
    by_cases hu0 : (u.1.val : ℤ) ≤ k - 1
    · rw [if_pos hu0]
      by_cases hv0 : (v.1.val : ℤ) ≤ k - 1
      · rw [if_pos hv0]; norm_num
      · rw [if_neg hv0, if_pos (by dsimp [k] at *; omega : (v.1.val : ℤ) = k)]; norm_num
    · rw [if_neg hu0]
      by_cases hu1 : (u.1.val : ℤ) = k
      · rw [if_pos hu1]
        by_cases hv0 : (v.1.val : ℤ) ≤ k - 1
        · rw [if_pos hv0]; norm_num
        · rw [if_neg hv0]
          by_cases hv1 : (v.1.val : ℤ) = k
          · rw [if_pos hv1]; norm_num
          · rw [if_neg hv1, if_pos (by dsimp [k] at *; omega : (v.1.val : ℤ) = k + 1)]; norm_num
      · rw [if_neg hu1]
        by_cases hu2 : (u.1.val : ℤ) = k + 1
        · rw [if_pos hu2, if_neg (by dsimp [k] at *; omega : ¬((v.1.val : ℤ) ≤ k - 1))]
          split_ifs <;> norm_num
        · rw [if_neg hu2, if_neg (by dsimp [k] at *; omega : ¬((v.1.val : ℤ) ≤ k - 1)),
              if_neg (by dsimp [k] at *; omega : ¬((v.1.val : ℤ) = k))]
          split_ifs <;> norm_num
  have hφxy : φ x - φ y = 1 := by
    dsimp [φ]
    rw [if_neg (by dsimp [k]; omega), if_pos rfl,
      if_neg (by dsimp [k]; omega), if_neg (by dsimp [k]; omega), if_pos (by dsimp [k]; omega)]
    ring
  have hcard_L : ∀ lev : ℤ, ((Finset.univ.filter fun z : Σ i : Fin N, Fin (a i) => (z.1.val : ℤ) = lev).card : ℝ) = layerSize a lev :=
    fun lev => layer_card lev
  have hcard_Lk_ex : ((Finset.univ.filter fun z : Σ i : Fin N, Fin (a i) => (z.1.val : ℤ) = k ∧ z ≠ x).card : ℝ) = B - 1 := by
    have heq : (Finset.univ.filter fun z : Σ i : Fin N, Fin (a i) => (z.1.val : ℤ) = k ∧ z ≠ x) =
        (Finset.univ.filter fun z : Σ i : Fin N, Fin (a i) => (z.1.val : ℤ) = k).erase x := by
      ext z; simp [and_comm]
    have hmx' : x ∈ Finset.univ.filter (fun z : Σ i : Fin N, Fin (a i) => (z.1.val : ℤ) = k) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩
    rw [heq, Finset.card_erase_of_mem hmx']
    have h1 : 1 ≤ (Finset.univ.filter fun z : Σ i : Fin N, Fin (a i) => (z.1.val : ℤ) = k).card :=
      Finset.card_pos.mpr ⟨x, hmx'⟩
    rw [Nat.cast_sub h1, Nat.cast_one, layer_card k]
  have hcard_Lk1_ey : ((Finset.univ.filter fun z : Σ i : Fin N, Fin (a i) => (z.1.val : ℤ) = k + 1 ∧ z ≠ y).card : ℝ) = C - 1 := by
    have heq : (Finset.univ.filter fun z : Σ i : Fin N, Fin (a i) => (z.1.val : ℤ) = k + 1 ∧ z ≠ y) =
        (Finset.univ.filter fun z : Σ i : Fin N, Fin (a i) => (z.1.val : ℤ) = k + 1).erase y := by
      ext z; simp [and_comm]
    rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [k]; omega⟩)]
    have h1 : 1 ≤ (Finset.univ.filter fun z : Σ i : Fin N, Fin (a i) => (z.1.val : ℤ) = k + 1).card :=
      Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [k]; omega⟩⟩
    push_cast [Nat.cast_sub h1]; exact congrArg (· - 1) (layer_card (k + 1))
  have hcurv := curvature_eq_of_plan_lip hconn hxy hφ (by norm_num : (1 : ℝ) / 2 < 1) (fun p hp_lo hp_hi => by
    have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp_hi.le
    have hmx : ∀ z, lazyMass (atGraph a) x p z =
        if z = x then p else if (z.1.val : ℤ) = k - 1 ∨ (z.1.val : ℤ) = k ∨ (z.1.val : ℤ) = k + 1 then (1 - p) / dx else 0 := fun z => by
      dsimp [lazyMass]; rw [deg_eq (atGraph a) x, hdx_eq]
      by_cases hzx : z = x
      · rw [if_pos hzx, if_pos hzx]
      · rw [if_neg hzx, if_neg hzx]
        by_cases hh : (z.1.val : ℤ) = k - 1 ∨ (z.1.val : ℤ) = k ∨ (z.1.val : ℤ) = k + 1
        · rw [if_pos ⟨Ne.symm hzx, by dsimp [k] at hh; omega⟩, if_pos hh]
        · rw [if_neg (fun ⟨_, h⟩ => by dsimp [k] at hh; omega), if_neg hh]
    have hmy : ∀ z, lazyMass (atGraph a) y p z =
        if z = y then p else if (z.1.val : ℤ) = k ∨ (z.1.val : ℤ) = k + 1 ∨ (z.1.val : ℤ) = k + 2 then (1 - p) / dy else 0 := fun z => by
      dsimp [lazyMass]; rw [deg_eq (atGraph a) y, hdy_eq]
      by_cases hzy : z = y
      · rw [if_pos hzy, if_pos hzy]
      · rw [if_neg hzy, if_neg hzy]
        by_cases hh : (z.1.val : ℤ) = k ∨ (z.1.val : ℤ) = k + 1 ∨ (z.1.val : ℤ) = k + 2
        · rw [if_pos ⟨Ne.symm hzy, by dsimp [k] at hh; omega⟩, if_pos hh]
        · rw [if_neg (fun ⟨_, h⟩ => by dsimp [k] at hh; omega), if_neg hh]
    set δ := 1 / dy - 1 / dx
    have hδ : 0 ≤ δ := by
      dsimp [δ]; rw [show 1 / dy - 1 / dx = (A - D) / (dx * dy) by
        field_simp [hdx_pos.ne', hdy_pos.ne']; dsimp [dx, dy]; ring]
      exact div_nonneg (by linarith) (mul_nonneg hdx_pos.le hdy_pos.le)
    have hua_nn : 0 ≤ 1 / dx - (B - 1) * δ / A := by
      have hrew : 1 / dx - (B - 1) * δ / A = (A * (C + D) + (B - 1) * D) / (A * dx * dy) := by
        dsimp [δ]; field_simp [hdx_pos.ne', hdy_pos.ne', show A ≠ 0 by linarith]
        dsimp [dx, dy]; ring
      rw [hrew]; exact div_nonneg (by nlinarith) (by positivity)
    have hxy_nn : 0 ≤ p - (1 - p) / dy - (1 - p) * ((C - 1) * δ + D / dy) := by
      have hle1 : 1 / dy + ((C - 1) * δ + D / dy) ≤ 1 := by
        have : (C + D) / dy ≤ 1 := (div_le_one hdy_pos).mpr (by dsimp [dy]; linarith)
        have : (C - 1) * (1 / dy - 1 / dx) ≤ (C - 1) / dy := by
          have hmul := mul_le_mul_of_nonneg_left (show 1 / dy - 1 / dx ≤ 1 / dy by linarith [show 0 ≤ 1 / dx by positivity]) (by linarith : 0 ≤ C - 1)
          rw [mul_one_div] at hmul; exact hmul
        have : (C + D) / dy = 1 / dy + (C - 1) / dy + D / dy := by ring
        linarith
      have h4 : (1 - p) * (1 / dy + ((C - 1) * δ + D / dy)) ≤ 1 - p := by
        simpa using mul_le_mul_of_nonneg_left hle1 h1p
      have h5 : p - (1 - p) / dy - (1 - p) * ((C - 1) * δ + D / dy) =
          p - (1 - p) * (1 / dy + ((C - 1) * δ + D / dy)) := by ring
      linarith
    let plan : (Σ i : Fin N, Fin (a i)) → (Σ i : Fin N, Fin (a i)) → ℝ := fun u v =>
      if (u.1.val : ℤ) = k - 1 ∧ (v.1.val : ℤ) = k ∧ v ≠ x then (1 - p) * δ / A
      else if (u.1.val : ℤ) = k - 1 ∧ v = y then (1 - p) * (1 / dx - (B - 1) * δ / A)
      else if u = x ∧ (v.1.val : ℤ) = k + 1 ∧ v ≠ y then (1 - p) * δ
      else if u = x ∧ (v.1.val : ℤ) = k + 2 then (1 - p) / dy
      else if u = x ∧ v = y then p - (1 - p) / dy - (1 - p) * ((C - 1) * δ + D / dy)
      else if u = v then
        if u = x then (1 - p) / dy
        else if (u.1.val : ℤ) = k ∨ (u.1.val : ℤ) = k + 1 then (1 - p) / dx
        else 0
      else 0
    refine ⟨plan, fun u v => by
      dsimp [plan]
      by_cases h1 : (u.1.val : ℤ) = k - 1 ∧ (v.1.val : ℤ) = k ∧ v ≠ x
      · rw [if_pos h1]; exact div_nonneg (mul_nonneg h1p hδ) (by linarith)
      · rw [if_neg h1]
        by_cases h2 : (u.1.val : ℤ) = k - 1 ∧ v = y
        · rw [if_pos h2]; exact mul_nonneg h1p hua_nn
        · rw [if_neg h2]
          by_cases h3 : u = x ∧ (v.1.val : ℤ) = k + 1 ∧ v ≠ y
          · rw [if_pos h3]; exact mul_nonneg h1p hδ
          · rw [if_neg h3]
            by_cases h4 : u = x ∧ (v.1.val : ℤ) = k + 2
            · rw [if_pos h4]; positivity
            · rw [if_neg h4]
              by_cases h5 : u = x ∧ v = y
              · rw [if_pos h5]; exact hxy_nn
              · rw [if_neg h5]
                by_cases h6 : u = v
                · rw [if_pos h6]
                  by_cases ha1 : u = x
                  · rw [if_pos ha1]; positivity
                  · rw [if_neg ha1]
                    by_cases ha2 : (u.1.val : ℤ) = k ∨ (u.1.val : ℤ) = k + 1
                    · rw [if_pos ha2]; positivity
                    · rw [if_neg ha2]
                · rw [if_neg h6],
      fun u => ?_, fun v => ?_, fun u v hpos => ?_⟩
    · rw [hmx u]
      by_cases hu_m : (u.1.val : ℤ) = k - 1
      · have hpt : ∀ v, plan u v =
            (if (v.1.val : ℤ) = k ∧ v ≠ x then (1 - p) * δ / A else 0) +
            (if v = y then (1 - p) * (1 / dx - (B - 1) * δ / A) else 0) := fun v => by
          dsimp [plan]
          by_cases hvkx : (v.1.val : ℤ) = k ∧ v ≠ x
          · rw [if_pos ⟨hu_m, hvkx⟩, if_pos hvkx, if_neg (by intro h; rw [h] at hvkx; dsimp [k] at hvkx; omega)]; ring
          · rw [if_neg (by rintro ⟨_, h⟩; exact hvkx h), if_neg hvkx]
            by_cases hvy : v = y
            · rw [if_pos ⟨hu_m, hvy⟩, if_pos hvy]; ring
            · rw [if_neg (by rintro ⟨_, h⟩; exact hvy h),
                  if_neg (by rintro ⟨h, _⟩; rw [h] at hu_m; dsimp [k] at hu_m; omega),
                  if_neg (by rintro ⟨h, _⟩; rw [h] at hu_m; dsimp [k] at hu_m; omega),
                  if_neg (by rintro ⟨h, _⟩; rw [h] at hu_m; dsimp [k] at hu_m; omega), if_neg hvy]
              by_cases huv : u = v
              · rw [if_pos huv, if_neg (by rintro h; rw [h] at hu_m; dsimp [k] at hu_m; omega),
                    if_neg (by rintro (h | h) <;> omega)]; ring
              · rw [if_neg huv]; ring
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
          Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, hcard_Lk_ex, ite_true]
        rw [if_neg (fun h => by rw [h] at hu_m; dsimp [k] at hu_m; omega), if_pos (Or.inl hu_m)]; ring
      · by_cases hux : u = x
        · subst hux
          have hu_k : (u.1.val : ℤ) = k := rfl
          have hpt : ∀ v, plan u v =
              (if (v.1.val : ℤ) = k + 1 ∧ v ≠ y then (1 - p) * δ else 0) +
              (if (v.1.val : ℤ) = k + 2 then (1 - p) / dy else 0) +
              (if v = y then p - (1 - p) / dy - (1 - p) * ((C - 1) * δ + D / dy) else 0) +
              (if v = u then (1 - p) / dy else 0) := fun v => by
            dsimp [plan]
            rw [if_neg (by rintro ⟨h, _⟩; omega),
                if_neg (by rintro ⟨h, _⟩; omega)]
            by_cases hv1y : (v.1.val : ℤ) = k + 1 ∧ v ≠ y
            · rw [if_pos ⟨rfl, hv1y⟩, if_pos hv1y,
                  if_neg (by omega), if_neg hv1y.2,
                  if_neg (by intro h; rw [h] at hv1y; omega)]; ring
            · rw [if_neg (by rintro ⟨_, h⟩; exact hv1y h), if_neg hv1y]
              by_cases hv2 : (v.1.val : ℤ) = k + 2
              · rw [if_pos ⟨rfl, hv2⟩, if_pos hv2,
                    if_neg (by intro h; rw [h] at hv2; dsimp [k] at hv2; omega),
                    if_neg (by intro h; rw [h] at hv2; omega)]; ring
              · rw [if_neg (by rintro ⟨_, h⟩; exact hv2 h), if_neg hv2]
                by_cases hvy : v = y
                · rw [if_pos ⟨rfl, hvy⟩, if_pos hvy, if_neg (by rw [hvy]; exact hxy.ne.symm)]; ring
                · rw [if_neg (by rintro ⟨_, h⟩; exact hvy h), if_neg hvy]
                  by_cases hvu : v = u
                  · rw [if_pos hvu.symm, if_pos rfl, if_pos hvu]; ring
                  · rw [if_neg (fun h => hvu h.symm), if_neg hvu]; ring
          simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
            Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, hcard_Lk1_ey, hcard_L, ite_true]
          rw [show layerSize a (k + 2) = D from rfl]; ring
        · by_cases hukk1 : (u.1.val : ℤ) = k ∨ (u.1.val : ℤ) = k + 1
          · have hpt : ∀ v, plan u v = if v = u then (1 - p) / dx else 0 := fun v => by
              dsimp [plan]
              rw [if_neg (by rintro ⟨h, _⟩; omega),
                  if_neg (by rintro ⟨h, _⟩; omega),
                  if_neg (by rintro ⟨h, _⟩; exact hux h),
                  if_neg (by rintro ⟨h, _⟩; exact hux h),
                  if_neg (by rintro ⟨h, _⟩; exact hux h)]
              by_cases hvu : v = u
              · rw [if_pos hvu.symm, if_neg hux, if_pos hukk1, if_pos hvu]
              · rw [if_neg (fun h => hvu h.symm), if_neg hvu]
            simp_rw [hpt, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
            rw [if_neg hux, if_pos (Or.inr hukk1)]
          · have hpt : ∀ v, plan u v = 0 := fun v => by
              dsimp [plan]
              rw [if_neg (by rintro ⟨h, _⟩; exact hu_m h),
                  if_neg (by rintro ⟨h, _⟩; exact hu_m h),
                  if_neg (by rintro ⟨h, _⟩; exact hux h),
                  if_neg (by rintro ⟨h, _⟩; exact hux h),
                  if_neg (by rintro ⟨h, _⟩; exact hux h)]
              by_cases huv : u = v
              · rw [if_pos huv, if_neg hux, if_neg hukk1]
              · rw [if_neg huv]
            rw [Finset.sum_eq_zero (fun v _ => hpt v), if_neg hux,
              if_neg (by rintro (h | h | h); exact hu_m h; exact hukk1 (Or.inl h); exact hukk1 (Or.inr h))]
    · rw [hmy v]
      by_cases hvy : v = y
      · subst hvy
        have hv_k1 : (v.1.val : ℤ) = k + 1 := by dsimp [k]; omega
        have hpt : ∀ u, plan u v =
            (if (u.1.val : ℤ) = k - 1 then (1 - p) * (1 / dx - (B - 1) * δ / A) else 0) +
            (if u = x then p - (1 - p) / dy - (1 - p) * ((C - 1) * δ + D / dy) else 0) +
            (if u = v then (1 - p) / dx else 0) := fun u => by
          dsimp [plan]
          rw [if_neg (by rintro ⟨_, h, _⟩; omega)]
          by_cases hum : (u.1.val : ℤ) = k - 1
          · rw [if_pos ⟨hum, rfl⟩, if_pos hum,
                if_neg (by intro h; subst h; dsimp [k] at hum; omega),
                if_neg (by intro h; subst h; omega)]; ring
          · rw [if_neg (by rintro ⟨h, _⟩; exact hum h), if_neg hum,
                if_neg (by rintro ⟨_, _, h⟩; exact h rfl),
                if_neg (by rintro ⟨_, h⟩; omega)]
            by_cases hux : u = x
            · rw [if_pos ⟨hux, rfl⟩, if_pos hux, if_neg (hux ▸ hxy.ne)]; ring
            · rw [if_neg (by rintro ⟨h, _⟩; exact hux h), if_neg hux]
              by_cases huv : u = v
              · rw [if_pos huv, if_neg hux, if_pos (Or.inr (by rw [huv]; exact hv_k1)), if_pos huv]; ring
              · rw [if_neg huv, if_neg hux, if_neg huv]; ring
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
          Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, hcard_L, ite_true]
        change A * ((1 - p) * (1 / dx - (B - 1) * δ / A)) +
          (p - (1 - p) / dy - (1 - p) * ((C - 1) * δ + D / dy)) + (1 - p) / dx = p
        dsimp [δ]; field_simp [show A ≠ 0 by linarith, hdx_pos.ne', hdy_pos.ne']; dsimp [dx, dy]; ring
      · by_cases hv_x : v = x
        · subst hv_x
          have hpt : ∀ u, plan u v = if u = v then (1 - p) / dy else 0 := fun u => by
            dsimp [plan]
            rw [if_neg (by rintro ⟨_, _, h⟩; exact h rfl),
                if_neg (by rintro ⟨_, h⟩; exact hvy h),
                if_neg (by rintro ⟨_, h, _⟩; dsimp [k] at h; omega),
                if_neg (by rintro ⟨_, h⟩; dsimp [k] at h; omega),
                if_neg (by rintro ⟨_, h⟩; exact hvy h)]
            by_cases huv : u = v
            · rw [if_pos huv, if_pos huv, if_pos huv]
            · rw [if_neg huv, if_neg huv]
          simp_rw [hpt, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          rw [if_neg hvy, if_pos (Or.inl rfl)]
        · by_cases hv_k : (v.1.val : ℤ) = k
          · have hpt : ∀ u, plan u v =
                (if (u.1.val : ℤ) = k - 1 then (1 - p) * δ / A else 0) +
                (if u = v then (1 - p) / dx else 0) := fun u => by
              dsimp [plan]
              by_cases hum : (u.1.val : ℤ) = k - 1
              · rw [if_pos ⟨hum, hv_k, hv_x⟩, if_pos hum, if_neg (by intro h; rw [h] at hum; omega)]; ring
              · rw [if_neg (by rintro ⟨h, _⟩; exact hum h), if_neg hum,
                    if_neg (by rintro ⟨_, h⟩; exact hvy h),
                    if_neg (by rintro ⟨_, h, _⟩; omega),
                    if_neg (by rintro ⟨_, h⟩; omega),
                    if_neg (by rintro ⟨_, h⟩; exact hvy h)]
                by_cases huv : u = v
                · rw [if_pos huv, if_neg (by rw [huv]; exact hv_x), if_pos (Or.inl (by rw [huv]; exact hv_k)), if_pos huv]; ring
                · rw [if_neg huv, if_neg huv]; ring
            simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
              Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, hcard_L, ite_true]
            rw [if_neg hvy, if_pos (Or.inl hv_k)]
            change A * ((1 - p) * δ / A) + (1 - p) / dx = (1 - p) / dy
            dsimp [δ]; field_simp [show A ≠ 0 by linarith, hdx_pos.ne', hdy_pos.ne']; ring
          · by_cases hv_k1 : (v.1.val : ℤ) = k + 1
            · have hpt : ∀ u, plan u v =
                  (if u = x then (1 - p) * δ else 0) + (if u = v then (1 - p) / dx else 0) := fun u => by
                dsimp [plan]
                rw [if_neg (by rintro ⟨_, h, _⟩; omega),
                    if_neg (by rintro ⟨_, h⟩; exact hvy h)]
                by_cases hux : u = x
                · rw [if_pos ⟨hux, hv_k1, hvy⟩, if_pos hux, if_neg (by rw [hux]; exact fun h => hv_x h.symm)]; ring
                · rw [if_neg (by rintro ⟨h, _⟩; exact hux h), if_neg hux,
                      if_neg (by rintro ⟨h, _⟩; exact hux h),
                      if_neg (by rintro ⟨h, _⟩; exact hux h)]
                  by_cases huv : u = v
                  · rw [if_pos huv, if_neg hux, if_pos (Or.inr (by rw [huv]; exact hv_k1)), if_pos huv]; ring
                  · rw [if_neg huv, if_neg hux, if_neg huv]; ring
              simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
              rw [if_neg hvy, if_pos (Or.inr (Or.inl hv_k1))]; dsimp [δ]; ring
            · by_cases hv_k2 : (v.1.val : ℤ) = k + 2
              · have hpt : ∀ u, plan u v = if u = x then (1 - p) / dy else 0 := fun u => by
                  dsimp [plan]
                  rw [if_neg (by rintro ⟨_, h, _⟩; omega),
                      if_neg (by rintro ⟨_, h⟩; exact hvy h),
                      if_neg (by rintro ⟨_, h, _⟩; omega)]
                  by_cases hux : u = x
                  · rw [if_pos ⟨hux, hv_k2⟩, if_pos hux]
                  · rw [if_neg (by rintro ⟨h, _⟩; exact hux h),
                        if_neg (by rintro ⟨_, h⟩; exact hvy h), if_neg hux]
                    by_cases huv : u = v
                    · rw [if_pos huv, if_neg (by rw [huv]; rintro (h | h) <;> omega), if_neg hux]
                    · rw [if_neg huv, if_neg hux]
                rw [Finset.sum_congr rfl (fun u _ => hpt u), Finset.sum_ite_eq', if_pos (Finset.mem_univ x)]
                rw [if_neg hvy, if_pos (Or.inr (Or.inr hv_k2))]
              · have hpt : ∀ u, plan u v = 0 := fun u => by
                  dsimp [plan]
                  rw [if_neg (by rintro ⟨_, h, _⟩; exact hv_k h),
                      if_neg (by rintro ⟨_, h⟩; exact hvy h),
                      if_neg (by rintro ⟨_, h, _⟩; exact hv_k1 h),
                      if_neg (by rintro ⟨_, h⟩; exact hv_k2 h),
                      if_neg (by rintro ⟨_, h⟩; exact hvy h)]
                  by_cases huv : u = v
                  · rw [if_pos huv, if_neg (huv ▸ hv_x), if_neg (by rw [huv]; rintro (h | h); exact hv_k h; exact hv_k1 h)]
                  · rw [if_neg huv]
                rw [Finset.sum_eq_zero (fun u _ => hpt u), if_neg hvy,
                  if_neg (by rintro (h | h | h); exact hv_k h; exact hv_k1 h; exact hv_k2 h)]
    · dsimp [plan] at hpos
      by_cases h1 : (u.1.val : ℤ) = k - 1 ∧ (v.1.val : ℤ) = k ∧ v ≠ x
      · rw [atGraph_dist_eq ha u v, if_neg (fun h => by subst h; omega)]
        dsimp [φ]; rw [if_pos (by dsimp [k] at *; omega), if_neg (by dsimp [k] at *; omega), if_pos h1.2.1]
        have hdv : ((u.1.val : ℤ) - (v.1.val : ℤ)).natAbs = 1 := by dsimp [k] at *; omega
        rw [hdv]; norm_num
      · rw [if_neg h1] at hpos
        by_cases h2 : (u.1.val : ℤ) = k - 1 ∧ v = y
        · rw [h2.2, atGraph_dist_eq ha u y, if_neg (fun h => by subst h; dsimp [k] at h2; omega)]
          dsimp [φ]; rw [if_pos (by dsimp [k] at *; omega), if_neg (by dsimp [k] at *; omega), if_neg (by dsimp [k] at *; omega), if_pos (by dsimp [k] at *; omega)]
          have hdv : ((u.1.val : ℤ) - (y.1.val : ℤ)).natAbs = 2 := by dsimp [k] at *; omega
          rw [hdv]; norm_num
        · rw [if_neg h2] at hpos
          by_cases h3 : u = x ∧ (v.1.val : ℤ) = k + 1 ∧ v ≠ y
          · rw [h3.1, atGraph_dist_eq ha x v, if_neg (fun h => by rw [← h] at h3; dsimp [k] at h3; omega)]
            have hx1 : ¬((x.1.val : ℤ) ≤ k - 1) := by dsimp [k]; omega
            have hv1 : ¬((v.1.val : ℤ) ≤ k - 1) := by have := h3.2.1; omega
            have hv2 : (v.1.val : ℤ) ≠ k := by have := h3.2.1; omega
            have hdv : ((x.1.val : ℤ) - (v.1.val : ℤ)).natAbs = 1 := by have := h3.2.1; dsimp [k] at this; omega
            have hφx' : φ x = 1 := by dsimp [φ]; rw [if_neg hx1, if_pos rfl]
            have hφv' : φ v = 0 := by dsimp [φ]; rw [if_neg hv1, if_neg hv2, if_pos h3.2.1]
            rw [hφx', hφv', hdv]; norm_num
          · rw [if_neg h3] at hpos
            by_cases h4 : u = x ∧ (v.1.val : ℤ) = k + 2
            · rw [h4.1, atGraph_dist_eq ha x v, if_neg (fun h => by rw [← h] at h4; dsimp [k] at h4; omega)]
              have hx1 : ¬((x.1.val : ℤ) ≤ k - 1) := by dsimp [k]; omega
              have hv1 : ¬((v.1.val : ℤ) ≤ k - 1) := by have := h4.2; omega
              have hv2 : (v.1.val : ℤ) ≠ k := by have := h4.2; omega
              have hv3 : (v.1.val : ℤ) ≠ k + 1 := by have := h4.2; omega
              have hdv : ((x.1.val : ℤ) - (v.1.val : ℤ)).natAbs = 2 := by have := h4.2; dsimp [k] at this; omega
              have hφx' : φ x = 1 := by dsimp [φ]; rw [if_neg hx1, if_pos rfl]
              have hφv' : φ v = -1 := by dsimp [φ]; rw [if_neg hv1, if_neg hv2, if_neg hv3]
              rw [hφx', hφv', hdv]; norm_num
            · rw [if_neg h4] at hpos
              by_cases h5 : u = x ∧ v = y
              · rw [h5.1, h5.2, SimpleGraph.dist_eq_one_iff_adj.mpr hxy, hφxy]; norm_num
              · rw [if_neg h5] at hpos
                by_cases h6 : u = v
                · rw [h6, (atGraph a).dist_self]; simp
                · rw [if_neg h6] at hpos; linarith) hφxy
  have hφy : φ y = 0 := by
    dsimp [φ]; rw [if_neg (by dsimp [k]; omega), if_neg (by dsimp [k]; omega), if_pos (by dsimp [k]; omega)]
  have hsum_x : ∑ z ∈ Finset.univ.filter ((atGraph a).Adj x), (φ z - φ y) = 2 * A + B - 1 := by
    have hpt : ∀ z ∈ Finset.univ.filter ((atGraph a).Adj x), φ z - φ y =
        (if (z.1.val : ℤ) = k - 1 then 2 else 0) + (if (z.1.val : ℤ) = k ∧ z ≠ x then 1 else 0) := fun z hz => by
      obtain ⟨hne, h⟩ := (Finset.mem_filter.mp hz).2
      rw [hφy, sub_zero]; dsimp [φ]
      by_cases h1 : (z.1.val : ℤ) = k - 1
      · rw [if_pos (by omega), if_pos h1, if_neg (by omega)]; ring
      · by_cases h2 : (z.1.val : ℤ) = k
        · rw [if_neg (by omega), if_pos h2, if_neg h1, if_pos ⟨h2, hne.symm⟩]; ring
        · have h3 : (z.1.val : ℤ) = k + 1 := by dsimp [k] at h1 h2 ⊢; omega
          rw [if_neg (by omega), if_neg h2, if_pos h3, if_neg h1, if_neg (by simp [h2])]; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib,
      Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have he1 : (Finset.univ.filter ((atGraph a).Adj x)).filter (fun z => (z.1.val : ℤ) = k - 1) =
        Finset.univ.filter (fun z : Σ i : Fin N, Fin (a i) => (z.1.val : ℤ) = k - 1) := by
      ext z; constructor
      · intro hz; exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, (Finset.mem_filter.mp hz).2⟩
      · intro hz
        have h : (z.1.val : ℤ) = k - 1 := (Finset.mem_filter.mp hz).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ z,
          ⟨fun he => by rw [← he] at h; dsimp [k] at h; omega, Or.inr (Or.inr (by dsimp [k] at h; omega))⟩⟩, h⟩
    have he2 : (Finset.univ.filter ((atGraph a).Adj x)).filter (fun z => (z.1.val : ℤ) = k ∧ z ≠ x) =
        Finset.univ.filter (fun z : Σ i : Fin N, Fin (a i) => (z.1.val : ℤ) = k ∧ z ≠ x) := by
      ext z; constructor
      · intro hz; exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, (Finset.mem_filter.mp hz).2⟩
      · intro hz
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hz).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ z,
          ⟨h2.symm, Or.inl (by dsimp [k] at h1; omega)⟩⟩, h1, h2⟩
    rw [he1, he2, hcard_L, hcard_Lk_ex]; ring
  have hsum_y : ∑ z ∈ Finset.univ.filter ((atGraph a).Adj y), (φ z - φ y) = B - D := by
    have hpt : ∀ z ∈ Finset.univ.filter ((atGraph a).Adj y), φ z - φ y =
        (if (z.1.val : ℤ) = k then 1 else 0) - (if (z.1.val : ℤ) = k + 2 then 1 else 0) := fun z hz => by
      obtain ⟨_, h⟩ := (Finset.mem_filter.mp hz).2
      rw [hφy, sub_zero]; dsimp [φ]
      by_cases h1 : (z.1.val : ℤ) = k
      · rw [if_neg (by omega), if_pos h1, if_pos h1, if_neg (by omega)]; ring
      · by_cases h2 : (z.1.val : ℤ) = k + 1
        · rw [if_neg (by omega), if_neg h1, if_pos h2, if_neg h1, if_neg (by omega)]; ring
        · have h3 : (z.1.val : ℤ) = k + 2 := by dsimp [k] at h1 h2 ⊢; omega
          rw [if_neg (by omega), if_neg h1, if_neg h2, if_neg h1, if_pos h3]; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib,
      Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have he1 : (Finset.univ.filter ((atGraph a).Adj y)).filter (fun z => (z.1.val : ℤ) = k) =
        Finset.univ.filter (fun z : Σ i : Fin N, Fin (a i) => (z.1.val : ℤ) = k) := by
      ext z; constructor
      · intro hz; exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, (Finset.mem_filter.mp hz).2⟩
      · intro hz
        have h : (z.1.val : ℤ) = k := (Finset.mem_filter.mp hz).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ z,
          ⟨fun he => by rw [← he] at h; dsimp [k] at h; omega, Or.inr (Or.inr (by dsimp [k] at h; omega))⟩⟩, h⟩
    have he2 : (Finset.univ.filter ((atGraph a).Adj y)).filter (fun z => (z.1.val : ℤ) = k + 2) =
        Finset.univ.filter (fun z : Σ i : Fin N, Fin (a i) => (z.1.val : ℤ) = k + 2) := by
      ext z; constructor
      · intro hz; exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, (Finset.mem_filter.mp hz).2⟩
      · intro hz
        have h : (z.1.val : ℤ) = k + 2 := (Finset.mem_filter.mp hz).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ z,
          ⟨fun he => by rw [← he] at h; dsimp [k] at h; omega, Or.inr (Or.inl (by dsimp [k] at h; omega))⟩⟩, h⟩
    rw [he1, he2, hcard_L, hcard_L]
  rw [hsum_x, hsum_y, hdx_eq, hdy_eq] at hcurv
  convert hcurv using 1
  field_simp [hdx_pos.ne', hdy_pos.ne']; dsimp [dx, dy]; ring


private lemma atGraph_radial_inner_curv {N : ℕ} {a : Fin N → ℕ} (ha : ∀ k, 0 < a k)
    {x y : Σ k : Fin N, Fin (a k)} (hk : 1 ≤ x.1.val) (hy : y.1.val = x.1.val + 1) :
    HasEdgeCurvature (atGraph a) x y
      ((2 * layerSize a x.1.val + layerSize a (x.1.val + 1) - 1) /
        (layerSize a x.1.val + layerSize a (x.1.val + 1) + layerSize a (x.1.val + 2) - 1) -
       (2 * layerSize a (x.1.val - 1) + layerSize a x.1.val - 1) /
        (layerSize a (x.1.val - 1) + layerSize a x.1.val + layerSize a (x.1.val + 1) - 1)) := by
  by_cases hAD : layerSize a ((x.1.val : ℤ) - 1) ≤ layerSize a ((x.1.val : ℤ) + 2)
  · exact atGraph_radial_inner_curv_le ha hk hy hAD
  · exact atGraph_radial_inner_curv_gt ha hk hy (lt_of_not_ge hAD)

private lemma atGraph_spherical_curv {N : ℕ} {a : Fin N → ℕ} (ha : ∀ k, 0 < a k)
    {x y : Σ k : Fin N, Fin (a k)} (hl : x.1.val = y.1.val) (hne : x ≠ y) :
    HasEdgeCurvature (atGraph a) x y
      ((layerSize a (x.1.val - 1) + layerSize a x.1.val + layerSize a (x.1.val + 1)) /
       (layerSize a (x.1.val - 1) + layerSize a x.1.val + layerSize a (x.1.val + 1) - 1)) := by
  have hN1 : 2 ≤ N ∨ N = 1 := by have := x.1.isLt; omega
  have hconn : (atGraph a).Connected := by
    rcases hN1 with hN2 | hN1
    · exact (atGraph_connected_diam hN2 ha).1
    · haveI : Nonempty (Σ k : Fin N, Fin (a k)) := ⟨x⟩
      refine SimpleGraph.Connected.mk fun u v => ?_
      by_cases huv : u = v
      · subst huv; exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable ⟨huv, Or.inl (by have := u.1.isLt; have := v.1.isLt; omega)⟩
  have hxy : (atGraph a).Adj x y := ⟨hne, Or.inl hl⟩
  have hc := curvature_eq_of_eq_deg_shared hconn hxy fun z hzx hzy => by
    simp only [atGraph, hzx.symm, hzy.symm, ne_eq, not_false_eq_true, true_and, hl]
  rw [atGraph_deg_eq x] at hc
  convert hc using 1; ring

end Antitrees

section SymmetricalAntitrees

private lemma at_edge_curv_val {N : ℕ} {a : Fin N → ℕ} (hN : 3 ≤ N) (ha : ∀ k, 0 < a k)
    (ha0 : a ⟨0, by omega⟩ = 1) (u v : Σ k : Fin N, Fin (a k)) (huv : (atGraph a).Adj u v) :
    (u.1.val = 0 ∧ v.1.val = 1 → HasEdgeCurvature (atGraph a) u v ((layerSize a 1 + 1) / (layerSize a 1 + layerSize a 2))) ∧
    (v.1.val = 0 ∧ u.1.val = 1 → HasEdgeCurvature (atGraph a) u v ((layerSize a 1 + 1) / (layerSize a 1 + layerSize a 2))) ∧
    (1 ≤ u.1.val ∧ v.1.val = u.1.val + 1 → HasEdgeCurvature (atGraph a) u v
      ((2 * layerSize a u.1.val + layerSize a (u.1.val + 1) - 1) /
        (layerSize a u.1.val + layerSize a (u.1.val + 1) + layerSize a (u.1.val + 2) - 1) -
       (2 * layerSize a (u.1.val - 1) + layerSize a u.1.val - 1) /
        (layerSize a (u.1.val - 1) + layerSize a u.1.val + layerSize a (u.1.val + 1) - 1))) ∧
    (1 ≤ v.1.val ∧ u.1.val = v.1.val + 1 → HasEdgeCurvature (atGraph a) u v
      ((2 * layerSize a v.1.val + layerSize a (v.1.val + 1) - 1) /
        (layerSize a v.1.val + layerSize a (v.1.val + 1) + layerSize a (v.1.val + 2) - 1) -
       (2 * layerSize a (v.1.val - 1) + layerSize a v.1.val - 1) /
        (layerSize a (v.1.val - 1) + layerSize a v.1.val + layerSize a (v.1.val + 1) - 1))) ∧
    (1 ≤ u.1.val ∧ u.1.val = v.1.val → HasEdgeCurvature (atGraph a) u v
      ((layerSize a (u.1.val - 1) + layerSize a u.1.val + layerSize a (u.1.val + 1)) /
       (layerSize a (u.1.val - 1) + layerSize a u.1.val + layerSize a (u.1.val + 1) - 1))) := by
  refine ⟨fun ⟨h1, h2⟩ => atGraph_radial_root_curv hN ha ha0 h1 h2,
    fun ⟨h1, h2⟩ => hasEdgeCurvature_symm (atGraph_radial_root_curv hN ha ha0 h1 h2),
    fun ⟨h1, h2⟩ => atGraph_radial_inner_curv ha h1 h2,
    fun ⟨h1, h2⟩ => hasEdgeCurvature_symm (atGraph_radial_inner_curv ha h1 h2),
    fun ⟨h1, h2⟩ => atGraph_spherical_curv ha h2 huv.1⟩

private lemma at_edge_classify {N : ℕ} {a : Fin N → ℕ} (hN : 3 ≤ N) (ha0 : a ⟨0, by omega⟩ = 1)
    {u v : Σ k : Fin N, Fin (a k)} (huv : (atGraph a).Adj u v) :
    (u.1.val = 0 ∧ v.1.val = 1) ∨ (v.1.val = 0 ∧ u.1.val = 1) ∨
    (1 ≤ u.1.val ∧ v.1.val = u.1.val + 1) ∨ (1 ≤ v.1.val ∧ u.1.val = v.1.val + 1) ∨
    (1 ≤ u.1.val ∧ u.1.val = v.1.val) := by
  obtain ⟨hne, h⟩ := huv
  rcases h with h | h | h
  · by_cases hu0 : u.1.val = 0
    · exfalso; apply hne
      have hi : u.1 = v.1 := Fin.ext h
      cases u with | mk ui uj => cases v with | mk vi vj =>
        dsimp at hi; subst hi
        have h1 : a ui = 1 := by
          have : ui = ⟨0, by omega⟩ := Fin.ext hu0; rwa [this]
        congr; exact Fin.ext (by omega)
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, h⟩)))
  · by_cases hu0 : u.1.val = 0
    · exact Or.inl ⟨hu0, by omega⟩
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, h.symm⟩))
  · by_cases hv0 : v.1.val = 0
    · exact Or.inr (Or.inl ⟨hv0, by omega⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h.symm⟩)))

private lemma sph_ge_one {N : ℕ} {a : Fin N → ℕ} (ha : ∀ k, 0 < a k) (k : ℤ)
    (h0 : 1 ≤ k) (h1 : k < N) :
    1 ≤ (layerSize a (k - 1) + layerSize a k + layerSize a (k + 1)) /
        (layerSize a (k - 1) + layerSize a k + layerSize a (k + 1) - 1) := by
  have hAB : 1 ≤ layerSize a (k - 1) := by dsimp [layerSize]; rw [dif_pos ⟨by omega, by omega⟩]; exact_mod_cast ha _
  have hBB : 1 ≤ layerSize a k := by dsimp [layerSize]; rw [dif_pos ⟨by omega, by omega⟩]; exact_mod_cast ha _
  have hC := layerSize_nonneg (a := a) (k + 1)
  have hden : 0 < layerSize a (k - 1) + layerSize a k + layerSize a (k + 1) - 1 := by linarith
  exact (one_le_div hden).mpr (by linarith)

private lemma bm_at_diam3 (b : ℕ) (hb : 0 < b) :
    BonnetMyersSharp (atGraph ![1, b, b, 1]) 3 ↔ b = 3 := by
  let a : Fin 4 → ℕ := ![1, b, b, 1]
  have ha : ∀ k : Fin 4, 0 < a k := fun k => by fin_cases k <;> simp [a, hb]
  have hb_r : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hl : ∀ i : ℤ, layerSize a i =
      if i = 0 then (1 : ℝ) else if i = 1 then (b : ℝ) else if i = 2 then (b : ℝ) else if i = 3 then (1 : ℝ) else (0 : ℝ) := fun i => by
    by_cases h0 : i = 0; · subst h0; simp [layerSize, a]
    by_cases h1 : i = 1; · subst h1; simp [layerSize, a]
    by_cases h2 : i = 2; · subst h2; simp [layerSize, a]
    by_cases h3 : i = 3; · subst h3; simp [layerSize, a]
    rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3]; dsimp [layerSize]; rw [dif_neg (by omega)]
  constructor
  · intro ⟨hall, _⟩
    let v0 : Σ k : Fin 4, Fin (a k) := ⟨0, ⟨0, by simp [a]⟩⟩
    let v1 : Σ k : Fin 4, Fin (a k) := ⟨1, ⟨0, by simp [a, hb]⟩⟩
    let v2 : Σ k : Fin 4, Fin (a k) := ⟨2, ⟨0, by simp [a, hb]⟩⟩
    obtain ⟨k01, hk01, hc01⟩ := hall v0 v1 ⟨by intro h; have := congrArg (fun z => z.1.val) h; simp [v0, v1] at this, Or.inr (Or.inl rfl)⟩
    obtain ⟨k12, hk12, hc12⟩ := hall v1 v2 ⟨by intro h; have := congrArg (fun z => z.1.val) h; simp [v1, v2] at this, Or.inr (Or.inl rfl)⟩
    have e01 := hasEdgeCurvature_unique hc01 (atGraph_radial_root_curv (by norm_num) ha rfl (x := v0) (y := v1) rfl rfl)
    have e12 := hasEdgeCurvature_unique hc12 (atGraph_radial_inner_curv ha (by simp [v1]) rfl)
    simp only [v1, hl] at e01 e12
    norm_num at e01 e12
    rw [e01] at hk01; rw [e12] at hk12
    have hle : (b : ℝ) ≤ 3 := by
      have h := (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) (by linarith : (0 : ℝ) < b + b)).mp hk01; linarith
    have hge : 3 ≤ (b : ℝ) := by
      have : (2 * (b : ℝ) + b - 1) / (b + b) - (2 + b - 1) / (1 + b + b - 1) = (b - 1) / b := by
        field_simp [show (b : ℝ) ≠ 0 by linarith, show (b : ℝ) + b ≠ 0 by linarith, show 1 + (b : ℝ) + b - 1 ≠ 0 by linarith]; ring
      rw [this] at hk12
      have h := (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) (by linarith : (0 : ℝ) < b)).mp hk12; linarith
    have : (b : ℝ) = 3 := le_antisymm hle hge
    exact_mod_cast this
  · rintro rfl
    refine ⟨fun u v huv => ?_, ?_⟩
    · have hv := at_edge_curv_val (by norm_num) ha rfl u v huv
      rcases at_edge_classify (by norm_num) rfl huv with h | h | h | h | h
      · exact ⟨2 / 3, le_rfl, by convert hv.1 h using 1; simp [hl]; norm_num⟩
      · exact ⟨2 / 3, le_rfl, by convert hv.2.1 h using 1; simp [hl]; norm_num⟩
      · refine ⟨2 / 3, le_rfl, by
          have := hv.2.2.1 h; convert this using 1
          have : u.1.val = 1 ∨ u.1.val = 2 := by have := v.1.isLt; omega
          rcases this with hu | hu <;> simp [hu, hl] <;> norm_num⟩
      · refine ⟨2 / 3, le_rfl, by
          have := hv.2.2.2.1 h; convert this using 1
          have : v.1.val = 1 ∨ v.1.val = 2 := by have := u.1.isLt; omega
          rcases this with hv' | hv' <;> simp [hv', hl] <;> norm_num⟩
      · exact ⟨_, le_trans (by norm_num) (sph_ge_one ha u.1.val (by omega) (by exact_mod_cast u.1.isLt)), hv.2.2.2.2 h⟩
    · let v0 : Σ k : Fin 4, Fin (a k) := ⟨0, ⟨0, by simp [a]⟩⟩
      let v1 : Σ k : Fin 4, Fin (a k) := ⟨1, ⟨0, by simp [a]⟩⟩
      refine ⟨v0, v1, ⟨by intro h; have := congrArg (fun z => z.1.val) h; simp [v0, v1] at this, Or.inr (Or.inl rfl)⟩, ?_⟩
      convert atGraph_radial_root_curv (by norm_num) ha rfl (x := v0) (y := v1) rfl rfl using 1
      simp [hl]; norm_num

private lemma bm_at_diam4 (b c : ℕ) (hb : 0 < b) (hc : 0 < c) :
    BonnetMyersSharp (atGraph ![1, b, c, b, 1]) 4 ↔ c = b + 2 := by
  let a : Fin 5 → ℕ := ![1, b, c, b, 1]
  have ha : ∀ k : Fin 5, 0 < a k := fun k => by fin_cases k <;> simp [a, hb, hc]
  have hb_r : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hc_r : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hl : ∀ i : ℤ, layerSize a i =
      if i = 0 then (1 : ℝ) else if i = 1 then (b : ℝ) else if i = 2 then (c : ℝ) else if i = 3 then (b : ℝ) else if i = 4 then (1 : ℝ) else (0 : ℝ) := fun i => by
    by_cases h0 : i = 0; · subst h0; simp [layerSize, a]
    by_cases h1 : i = 1; · subst h1; simp [layerSize, a]
    by_cases h2 : i = 2; · subst h2; simp [layerSize, a]
    by_cases h3 : i = 3; · subst h3; simp [layerSize, a]
    by_cases h4 : i = 4; · subst h4; simp [layerSize, a]
    rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4]; dsimp [layerSize]; rw [dif_neg (by omega)]
  constructor
  · intro ⟨hall, _⟩
    let v0 : Σ k : Fin 5, Fin (a k) := ⟨0, ⟨0, by simp [a]⟩⟩
    let v1 : Σ k : Fin 5, Fin (a k) := ⟨1, ⟨0, by simp [a, hb]⟩⟩
    let v2 : Σ k : Fin 5, Fin (a k) := ⟨2, ⟨0, by simp [a, hc]⟩⟩
    obtain ⟨k01, hk01, hc01⟩ := hall v0 v1 ⟨by intro h; have := congrArg (fun z => z.1.val) h; simp [v0, v1] at this, Or.inr (Or.inl rfl)⟩
    obtain ⟨k12, hk12, hc12⟩ := hall v1 v2 ⟨by intro h; have := congrArg (fun z => z.1.val) h; simp [v1, v2] at this, Or.inr (Or.inl rfl)⟩
    have e01 := hasEdgeCurvature_unique hc01 (atGraph_radial_root_curv (by norm_num) ha rfl (x := v0) (y := v1) rfl rfl)
    have e12 := hasEdgeCurvature_unique hc12 (atGraph_radial_inner_curv ha (by simp [v1]) rfl)
    simp only [v1, hl] at e01 e12
    norm_num at e01 e12
    rw [e01] at hk01; rw [e12] at hk12
    have h1 : (b : ℝ) + c ≤ 2 * (b + 1) := by
      have h := (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) (by linarith : (0 : ℝ) < b + c)).mp hk01; linarith
    have h2 : 2 * (b + 1) ≤ (b : ℝ) + c := by
      have hsum : (2 * (b : ℝ) + c - 1) / (b + c + b - 1) = 1 := by
        have hpos : (b : ℝ) + c + b - 1 ≠ 0 := by linarith
        field_simp [hpos]; ring
      rw [hsum] at hk12
      have hk' : (b + 1) / ((b : ℝ) + c) ≤ 1 / 2 := by
        have hrew : (2 * 1 + (b : ℝ) - 1) / (1 + b + c - 1) = (b + 1) / (b + c) := by ring
        linarith
      have h := (div_le_div_iff₀ (by linarith : (0 : ℝ) < b + c) (by norm_num : (0 : ℝ) < 2)).mp hk'; linarith
    have : (c : ℝ) = (b : ℝ) + 2 := by linarith
    exact_mod_cast this
  · rintro rfl
    refine ⟨fun u v huv => ?_, ?_⟩
    · have hv := at_edge_curv_val (by norm_num) ha rfl u v huv
      rcases at_edge_classify (by norm_num) rfl huv with h | h | h | h | h
      · exact ⟨1 / 2, by norm_num, by convert hv.1 h using 1; simp [hl]; field_simp [show (b : ℝ) + 1 ≠ 0 by linarith]; ring⟩
      · exact ⟨1 / 2, by norm_num, by convert hv.2.1 h using 1; simp [hl]; field_simp [show (b : ℝ) + 1 ≠ 0 by linarith]; ring⟩
      · refine ⟨1 / 2, by norm_num, by
          have := hv.2.2.1 h; convert this using 1
          have : u.1.val = 1 ∨ u.1.val = 2 ∨ u.1.val = 3 := by have := v.1.isLt; omega
          rcases this with hu | hu | hu <;> (
            simp [hu, hl]; push_cast
            field_simp [show (b : ℝ) + 1 ≠ 0 by linarith, show (b : ℝ) + (b + 2) ≠ 0 by linarith,
              show (b : ℝ) + (b + 2) + b - 1 ≠ 0 by linarith, show (b : ℝ) + 2 + b ≠ 0 by linarith,
              show 1 + (b : ℝ) + (b + 2) - 1 ≠ 0 by linarith, show (b : ℝ) + 1 + 1 ≠ 0 by linarith]; ring)⟩
      · refine ⟨1 / 2, by norm_num, by
          have := hv.2.2.2.1 h; convert this using 1
          have : v.1.val = 1 ∨ v.1.val = 2 ∨ v.1.val = 3 := by have := u.1.isLt; omega
          rcases this with hv' | hv' | hv' <;> (
            simp [hv', hl]; push_cast
            field_simp [show (b : ℝ) + 1 ≠ 0 by linarith, show (b : ℝ) + (b + 2) ≠ 0 by linarith,
              show (b : ℝ) + (b + 2) + b - 1 ≠ 0 by linarith, show (b : ℝ) + 2 + b ≠ 0 by linarith,
              show 1 + (b : ℝ) + (b + 2) - 1 ≠ 0 by linarith, show (b : ℝ) + 1 + 1 ≠ 0 by linarith]; ring)⟩
      · exact ⟨_, le_trans (by norm_num) (sph_ge_one ha u.1.val (by omega) (by exact_mod_cast u.1.isLt)), hv.2.2.2.2 h⟩
    · let v0 : Σ k : Fin 5, Fin (a k) := ⟨0, ⟨0, by simp [a]⟩⟩
      let v1 : Σ k : Fin 5, Fin (a k) := ⟨1, ⟨0, by simp [a, hb]⟩⟩
      refine ⟨v0, v1, ⟨by intro h; have := congrArg (fun z => z.1.val) h; simp [v0, v1] at this, Or.inr (Or.inl rfl)⟩, ?_⟩
      convert atGraph_radial_root_curv (by norm_num) ha rfl (x := v0) (y := v1) rfl rfl using 1
      simp [hl]; field_simp [show (b : ℝ) + 1 ≠ 0 by linarith]; ring

private lemma bm_at_diam5 (b c : ℕ) (hb : 0 < b) (hc : 0 < c) :
    ¬BonnetMyersSharp (atGraph ![1, b, c, c, b, 1]) 5 := by
  intro ⟨hall, _⟩
  let a : Fin 6 → ℕ := ![1, b, c, c, b, 1]
  have ha : ∀ k : Fin 6, 0 < a k := fun k => by fin_cases k <;> simp [a, hb, hc]
  have hb_r : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hc_r : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hl : ∀ i : ℤ, layerSize a i =
      if i = 0 then (1 : ℝ) else if i = 1 then (b : ℝ) else if i = 2 then (c : ℝ) else if i = 3 then (c : ℝ) else if i = 4 then (b : ℝ) else if i = 5 then (1 : ℝ) else (0 : ℝ) := fun i => by
    by_cases h0 : i = 0; · subst h0; simp [layerSize, a]
    by_cases h1 : i = 1; · subst h1; simp [layerSize, a]
    by_cases h2 : i = 2; · subst h2; simp [layerSize, a]
    by_cases h3 : i = 3; · subst h3; simp [layerSize, a]
    by_cases h4 : i = 4; · subst h4; simp [layerSize, a]
    by_cases h5 : i = 5; · subst h5; simp [layerSize, a]
    rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5]; dsimp [layerSize]; rw [dif_neg (by omega)]
  let v0 : Σ k : Fin 6, Fin (a k) := ⟨0, ⟨0, by simp [a]⟩⟩
  let v1 : Σ k : Fin 6, Fin (a k) := ⟨1, ⟨0, by simp [a, hb]⟩⟩
  let v2 : Σ k : Fin 6, Fin (a k) := ⟨2, ⟨0, by simp [a, hc]⟩⟩
  let v3 : Σ k : Fin 6, Fin (a k) := ⟨3, ⟨0, by simp [a, hc]⟩⟩
  obtain ⟨k01, hk01, hc01⟩ := hall v0 v1 ⟨by intro h; have := congrArg (fun z => z.1.val) h; simp [v0, v1] at this, Or.inr (Or.inl rfl)⟩
  obtain ⟨k12, hk12, hc12⟩ := hall v1 v2 ⟨by intro h; have := congrArg (fun z => z.1.val) h; simp [v1, v2] at this, Or.inr (Or.inl rfl)⟩
  obtain ⟨k23, hk23, hc23⟩ := hall v2 v3 ⟨by intro h; have := congrArg (fun z => z.1.val) h; simp [v2, v3] at this, Or.inr (Or.inl rfl)⟩
  have e01 := hasEdgeCurvature_unique hc01 (atGraph_radial_root_curv (by norm_num) ha rfl (x := v0) (y := v1) rfl rfl)
  have e12 := hasEdgeCurvature_unique hc12 (atGraph_radial_inner_curv ha (by simp [v1]) rfl)
  have e23 := hasEdgeCurvature_unique hc23 (atGraph_radial_inner_curv ha (by simp [v2]) rfl)
  simp only [v1, v2, hl] at e01 e12 e23
  norm_num at e01 e12 e23
  rw [e01] at hk01; rw [e12] at hk12; rw [e23] at hk23
  have hi1 : 2 * (c : ℝ) ≤ 3 * b + 5 := by
    have h := (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 5) (by linarith : (0 : ℝ) < b + c)).mp hk01; linarith
  have hi3 : 6 * (b : ℝ) - 1 ≤ 3 * c := by
    have hq_den : (b : ℝ) + 2 * c - 1 ≠ 0 := by linarith
    have hq : (2 * (c : ℝ) + c - 1) / (c + c + b - 1) - (2 * b + c - 1) / (b + c + c - 1) =
        (2 * (c - b)) / (b + 2 * c - 1) := by
      rw [show (c : ℝ) + c + b - 1 = b + 2 * c - 1 by ring,
          show (b : ℝ) + c + c - 1 = b + 2 * c - 1 by ring]
      field_simp [hq_den]; ring
    rw [hq] at hk23
    have h := (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 5) (by linarith : (0 : ℝ) < b + 2 * c - 1)).mp hk23; linarith
  have hb5 : b ≤ 5 := by
    by_contra h
    have hb6 : (6 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 6 ≤ b)
    linarith
  have hi1n : 2 * c ≤ 3 * b + 5 := by exact_mod_cast hi1
  have hi3n : 6 * b ≤ 3 * c + 1 := by exact_mod_cast (by linarith : 6 * (b : ℝ) ≤ 3 * c + 1)
  have h12 : 2 * ((b : ℝ) + c) * (b + 2 * c - 1) ≤ 5 * ((2 * b + c - 1) * (b + c) - (b + 1) * (b + 2 * c - 1)) := by
    have hsub : (2 * (b : ℝ) + c - 1) / (b + c + c - 1) - (2 + b - 1) / (1 + b + c - 1) =
        ((2 * b + c - 1) * (b + c) - (b + 1) * (b + 2 * c - 1)) / ((b + c) * (b + 2 * c - 1)) := by
      rw [show 1 + (b : ℝ) + c - 1 = b + c by ring,
          show (b : ℝ) + c + c - 1 = b + 2 * c - 1 by ring,
          show (2 : ℝ) + b - 1 = b + 1 by ring]
      field_simp [show (b : ℝ) + c ≠ 0 by linarith, show (b : ℝ) + 2 * c - 1 ≠ 0 by linarith]
    rw [hsub] at hk12
    have h := (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 5) (mul_pos (by linarith : (0 : ℝ) < b + c) (by linarith : (0 : ℝ) < b + 2 * c - 1))).mp hk12
    linarith
  have h12z : (2 * ((b : ℤ) + c) * (b + 2 * c - 1)) ≤ 5 * ((2 * b + c - 1) * (b + c) - (b + 1) * (b + 2 * c - 1)) := by
    have h12r : (2 * ((b : ℝ) + c) * (b + 2 * c - 1)) ≤ 5 * ((2 * b + c - 1) * (b + c) - (b + 1) * (b + 2 * c - 1)) := h12
    exact_mod_cast h12r
  have hcontra : ∀ b' c' : ℕ, 0 < b' → 0 < c' → b' ≤ 5 →
      2 * c' ≤ 3 * b' + 5 → 6 * b' ≤ 3 * c' + 1 →
      (2 * ((b' : ℤ) + c') * (b' + 2 * c' - 1)) ≤ 5 * ((2 * b' + c' - 1) * (b' + c') - (b' + 1) * (b' + 2 * c' - 1)) →
      False := by
    intro b' c' hb' hc' h5 h1 h2 h3
    have hbc : b' < 6 ∧ c' < 11 := by omega
    have hdec : ∀ b ∈ Finset.range 6, ∀ c ∈ Finset.range 11,
        0 < b → 0 < c → 2 * c ≤ 3 * b + 5 → 6 * b ≤ 3 * c + 1 →
        ¬ (2 * ((b : ℤ) + c) * (b + 2 * c - 1) ≤ 5 * ((2 * b + c - 1) * (b + c) - (b + 1) * (b + 2 * c - 1))) := by
      decide
    exact hdec b' (Finset.mem_range.mpr hbc.1) c' (Finset.mem_range.mpr hbc.2) hb' hc' h1 h2 h3
  exact hcontra b c hb hc hb5 hi1n hi3n h12z

private lemma bm_at_diam6 (b c d : ℕ) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    BonnetMyersSharp (atGraph ![1, b, c, d, c, b, 1]) 6 ↔ c = 2 * b + 3 ∧ d = 3 * b + 1 := by
  let a : Fin 7 → ℕ := ![1, b, c, d, c, b, 1]
  have ha : ∀ k : Fin 7, 0 < a k := fun k => by fin_cases k <;> simp [a, hb, hc, hd]
  have hb_r : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hc_r : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hd_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hl : ∀ i : ℤ, layerSize a i =
      if i = 0 then (1 : ℝ) else if i = 1 then (b : ℝ) else if i = 2 then (c : ℝ) else if i = 3 then (d : ℝ)
      else if i = 4 then (c : ℝ) else if i = 5 then (b : ℝ) else if i = 6 then (1 : ℝ) else (0 : ℝ) := fun i => by
    by_cases h0 : i = 0; · subst h0; simp [layerSize, a]
    by_cases h1 : i = 1; · subst h1; simp [layerSize, a]
    by_cases h2 : i = 2; · subst h2; simp [layerSize, a]
    by_cases h3 : i = 3; · subst h3; simp [layerSize, a]
    by_cases h4 : i = 4; · subst h4; simp [layerSize, a]
    by_cases h5 : i = 5; · subst h5; simp [layerSize, a]
    by_cases h6 : i = 6; · subst h6; simp [layerSize, a]
    rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6]; dsimp [layerSize]; rw [dif_neg (by omega)]
  constructor
  · intro ⟨hall, _⟩
    let v0 : Σ k : Fin 7, Fin (a k) := ⟨0, ⟨0, by simp [a]⟩⟩
    let v1 : Σ k : Fin 7, Fin (a k) := ⟨1, ⟨0, by simp [a, hb]⟩⟩
    let v2 : Σ k : Fin 7, Fin (a k) := ⟨2, ⟨0, by simp [a, hc]⟩⟩
    let v3 : Σ k : Fin 7, Fin (a k) := ⟨3, ⟨0, by simp [a, hd]⟩⟩
    obtain ⟨k01, hk01, hc01⟩ := hall v0 v1 ⟨by intro h; have := congrArg (fun z => z.1.val) h; simp [v0, v1] at this, Or.inr (Or.inl rfl)⟩
    obtain ⟨k12, hk12, hc12⟩ := hall v1 v2 ⟨by intro h; have := congrArg (fun z => z.1.val) h; simp [v1, v2] at this, Or.inr (Or.inl rfl)⟩
    obtain ⟨k23, hk23, hc23⟩ := hall v2 v3 ⟨by intro h; have := congrArg (fun z => z.1.val) h; simp [v2, v3] at this, Or.inr (Or.inl rfl)⟩
    have e01 := hasEdgeCurvature_unique hc01 (atGraph_radial_root_curv (by norm_num) ha rfl (x := v0) (y := v1) rfl rfl)
    have e12 := hasEdgeCurvature_unique hc12 (atGraph_radial_inner_curv ha (by simp [v1]) rfl)
    have e23 := hasEdgeCurvature_unique hc23 (atGraph_radial_inner_curv ha (by simp [v2]) rfl)
    simp only [v1, v2, hl] at e01 e12 e23
    norm_num at e01 e12 e23
    rw [e01] at hk01; rw [e12] at hk12; rw [e23] at hk23
    have hsum1 : (2 * (c : ℝ) + d - 1) / (c + d + c - 1) = 1 := by
      field_simp [show (c : ℝ) + d + c - 1 ≠ 0 by linarith]; ring
    have hrew1 : (2 + (b : ℝ) - 1) / (1 + b + c - 1) = (b + 1) / (b + c) := by
      field_simp [show (b : ℝ) + c ≠ 0 by linarith, show 1 + (b : ℝ) + c - 1 ≠ 0 by linarith]; ring
    rw [hsum1] at hk23
    rw [hrew1] at hk12
    have htel : (b + 1) / ((b : ℝ) + c) = 1 / 3 := by linarith
    have hce : (c : ℝ) = 2 * b + 3 := by
      have h := (div_eq_div_iff (show (b : ℝ) + c ≠ 0 by linarith) (by norm_num : (3 : ℝ) ≠ 0)).mp htel
      linarith
    have hde_q : (2 * (b : ℝ) + c - 1) / (b + c + d - 1) = 2 / 3 := by linarith
    have hde : (d : ℝ) = 3 * b + 1 := by
      have h := (div_eq_div_iff (show (b : ℝ) + c + d - 1 ≠ 0 by linarith) (by norm_num : (3 : ℝ) ≠ 0)).mp hde_q
      linarith
    exact ⟨by exact_mod_cast hce, by exact_mod_cast hde⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨fun u v huv => ?_, ?_⟩
    · have hv := at_edge_curv_val (by norm_num) ha rfl u v huv
      rcases at_edge_classify (by norm_num) rfl huv with h | h | h | h | h
      · exact ⟨1 / 3, by norm_num, by convert hv.1 h using 1; simp [hl]; field_simp [show (b : ℝ) + 1 ≠ 0 by linarith]; ring⟩
      · exact ⟨1 / 3, by norm_num, by convert hv.2.1 h using 1; simp [hl]; field_simp [show (b : ℝ) + 1 ≠ 0 by linarith]; ring⟩
      · refine ⟨1 / 3, by norm_num, by
          have := hv.2.2.1 h; convert this using 1
          have : u.1.val = 1 ∨ u.1.val = 2 ∨ u.1.val = 3 ∨ u.1.val = 4 ∨ u.1.val = 5 := by have := v.1.isLt; omega
          rcases this with hu | hu | hu | hu | hu <;> (
            simp [hu, hl]; push_cast
            field_simp [show (b : ℝ) + 1 ≠ 0 by linarith, show (b : ℝ) + (2 * b + 3) ≠ 0 by linarith,
              show 1 + (b : ℝ) + (2 * b + 3) - 1 ≠ 0 by linarith,
              show (b : ℝ) + (2 * b + 3) + (3 * b + 1) - 1 ≠ 0 by linarith,
              show (2 * (b : ℝ) + 3) + (3 * b + 1) + (2 * b + 3) - 1 ≠ 0 by linarith,
              show (3 * (b : ℝ) + 1) + (2 * b + 3) + b - 1 ≠ 0 by linarith,
              show (2 * (b : ℝ) + 3) + b + 1 - 1 ≠ 0 by linarith]; ring)⟩
      · refine ⟨1 / 3, by norm_num, by
          have := hv.2.2.2.1 h; convert this using 1
          have : v.1.val = 1 ∨ v.1.val = 2 ∨ v.1.val = 3 ∨ v.1.val = 4 ∨ v.1.val = 5 := by have := u.1.isLt; omega
          rcases this with hv' | hv' | hv' | hv' | hv' <;> (
            simp [hv', hl]; push_cast
            field_simp [show (b : ℝ) + 1 ≠ 0 by linarith, show (b : ℝ) + (2 * b + 3) ≠ 0 by linarith,
              show 1 + (b : ℝ) + (2 * b + 3) - 1 ≠ 0 by linarith,
              show (b : ℝ) + (2 * b + 3) + (3 * b + 1) - 1 ≠ 0 by linarith,
              show (2 * (b : ℝ) + 3) + (3 * b + 1) + (2 * b + 3) - 1 ≠ 0 by linarith,
              show (3 * (b : ℝ) + 1) + (2 * b + 3) + b - 1 ≠ 0 by linarith,
              show (2 * (b : ℝ) + 3) + b + 1 - 1 ≠ 0 by linarith]; ring)⟩
      · exact ⟨_, le_trans (by norm_num) (sph_ge_one ha u.1.val (by omega) (by exact_mod_cast u.1.isLt)), hv.2.2.2.2 h⟩
    · let v0 : Σ k : Fin 7, Fin (a k) := ⟨0, ⟨0, by simp [a]⟩⟩
      let v1 : Σ k : Fin 7, Fin (a k) := ⟨1, ⟨0, by simp [a, hb]⟩⟩
      refine ⟨v0, v1, ⟨by intro h; have := congrArg (fun z => z.1.val) h; simp [v0, v1] at this, Or.inr (Or.inl rfl)⟩, ?_⟩
      convert atGraph_radial_root_curv (by norm_num) ha rfl (x := v0) (y := v1) rfl rfl using 1
      simp [hl]; field_simp [show (b : ℝ) + 1 ≠ 0 by linarith]; ring

end SymmetricalAntitrees

end Arxiv240504703Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_04703_c2.main := by
  refine ⟨fun n G hconn hdiam => ⟨Arxiv240504703Proof.diam_two_fwd hconn hdiam,
    Arxiv240504703Proof.diam_two_bwd hconn hdiam⟩,
    fun N a hN ha => Arxiv240504703Proof.atGraph_connected_diam hN ha,
    fun N a hN ha ha0 =>
      ⟨fun x y hx hy => Arxiv240504703Proof.atGraph_radial_root_curv hN ha ha0 hx hy,
       fun x y hx hy => Arxiv240504703Proof.atGraph_radial_inner_curv ha hx hy,
       fun x y hx hl hne => Arxiv240504703Proof.atGraph_spherical_curv ha (hl ▸ rfl) hne⟩,
    fun b hb => Arxiv240504703Proof.bm_at_diam3 b hb,
    fun b c hb hc => Arxiv240504703Proof.bm_at_diam4 b c hb hc,
    fun b c hb hc => Arxiv240504703Proof.bm_at_diam5 b c hb hc,
    fun b c d hb hc hd => Arxiv240504703Proof.bm_at_diam6 b c d hb hc hd⟩
