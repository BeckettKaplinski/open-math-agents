import OMAStatements.S_mo_296411_c2

open OMA.S_mo_296411_c2

namespace E8Coordinates

noncomputable section

open Finset

/- 格点的内积是整数，沿根的反射保持格与根集。 -/
private theorem integral {x y : V} (hx : InLattice x) (hy : InLattice y) :
    ∃ n : ℤ, x ⬝ᵥ y = n := by
  obtain ⟨b, z, k, _, hz, rfl⟩ := hx
  obtain ⟨c, w, l, _, hw, rfl⟩ := hy
  refine ⟨(∑ i, z i * w i) + c * k + b * l + 2 * b * c, ?_⟩
  have h (i : Fin 8) : coords b z i * coords c w i =
      (z i : ℝ) * w i + c / (2 : ℝ) * z i + b / (2 : ℝ) * w i + (b : ℝ) * c / 4 := by
    unfold coords
    ring
  rw [dotProduct, sum_congr rfl (fun i _ => h i), sum_add_distrib, sum_add_distrib,
    sum_add_distrib, ← mul_sum, ← mul_sum, ← Int.cast_sum, ← Int.cast_sum, hz, hw]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

private theorem sub_int {x y : V} (hx : InLattice x) (hy : InLattice y) (n : ℤ) :
    InLattice (x - (n : ℝ) • y) := by
  obtain ⟨b, z, k, _, hz, rfl⟩ := hx
  obtain ⟨c, w, l, _, hw, rfl⟩ := hy
  let q := (b - n * c) / 2
  refine ⟨(b - n * c) % 2, fun i => z i - n * w i + q, k - n * l + 4 * q,
    by omega, ?_, ?_⟩
  · rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, hz, hw]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
    ring
  · have eq : ((b - n * c) % 2 : ℤ) = b - n * c - 2 * q := by unfold q; omega
    funext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, coords, eq]
    push_cast
    ring

private def reflect (a x : V) : V := x - (x ⬝ᵥ a) • a

private theorem refl_right (a x y : V) : reflect a x ⬝ᵥ y = x ⬝ᵥ reflect a y := by
  simp only [reflect, sub_dotProduct, smul_dotProduct, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, dotProduct_comm a y]
  ring

private theorem refl_dot {a : V} (ha : IsRoot a) (x : V) :
    reflect a x ⬝ᵥ a = -(x ⬝ᵥ a) := by
  rw [reflect, sub_dotProduct, smul_dotProduct, smul_eq_mul, ha.2]
  ring

private theorem invol {a : V} (ha : IsRoot a) : Function.Involutive (reflect a) := by
  intro x
  change reflect a x - (reflect a x ⬝ᵥ a) • a = x
  rw [refl_dot ha, neg_smul, sub_neg_eq_add, reflect, sub_add_cancel]

private theorem refl_pair {a : V} (ha : IsRoot a) (x y : V) :
    reflect a x ⬝ᵥ reflect a y = x ⬝ᵥ y := by
  rw [refl_right, invol ha y]

private theorem refl_lattice {a x : V} (ha : IsRoot a) (hx : InLattice x) :
    InLattice (reflect a x) := by
  obtain ⟨n, hn⟩ := integral hx ha.1
  rw [reflect, hn]
  exact sub_int hx ha.1 n

private theorem refl_root {a x : V} (ha : IsRoot a) (hx : IsRoot x) :
    IsRoot (reflect a x) :=
  ⟨refl_lattice ha hx.1, (refl_pair ha x x).trans hx.2⟩

private theorem refl_regular {a x : V} (ha : IsRoot a) (hx : Regular x) :
    Regular (reflect a x) := by
  intro y hy
  rw [refl_right]
  exact hx _ (refl_root ha hy)

private theorem square_nonneg (x : V) : 0 ≤ x ⬝ᵥ x :=
  sum_nonneg fun i _ => mul_self_nonneg (x i)

private theorem sq_bound {x : V} (hx : IsRoot x) (i : Fin 8) : x i * x i ≤ 2 := by
  rw [← hx.2]
  exact single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg _) (mem_univ i)

private theorem coord_bound {b z : ℤ} (hb : b = 0 ∨ b = 1)
    (h : ((z : ℝ) + b / 2) * (z + b / 2 : ℝ) ≤ 2) : -2 ≤ z ∧ z ≤ 2 := by
  have hh : (-2 : ℝ) ≤ z ∧ (z : ℝ) ≤ 2 := by
    rcases hb with rfl | rfl <;> norm_num at h <;> constructor <;> nlinarith
  exact_mod_cast hh

private theorem roots_finite : ∃ R : Finset V, ∀ a, a ∈ R ↔ IsRoot a := by
  classical
  let f : Bool × (Fin 8 → Set.Icc (-2 : ℤ) 2) → V :=
    fun p => coords (if p.1 then 1 else 0) (fun i => p.2 i)
  have hfin : {a : V | IsRoot a}.Finite := by
    apply (Set.finite_range f).subset
    intro a ha
    change IsRoot a at ha
    obtain ⟨b, z, k, hb, _, he⟩ := ha.1
    have hz (i : Fin 8) : z i ∈ Set.Icc (-2 : ℤ) 2 := by
      have h := sq_bound ha i
      rw [he] at h
      exact coord_bound hb h
    let w : Fin 8 → Set.Icc (-2 : ℤ) 2 := fun i => ⟨z i, hz i⟩
    rcases hb with rfl | rfl
    · exact ⟨(false, w), he.symm⟩
    · exact ⟨(true, w), he.symm⟩
  exact ⟨hfin.toFinset, fun a => hfin.mem_toFinset⟩

/- 参考室的方向。整根只有两个非零项，半整根的各项绝对值都是 1/2。 -/
private def rho : V := ![0, 1, 2, 3, 4, 5, 6, 23]

private theorem rho_lattice : InLattice rho := by
  refine ⟨0, ![0, 1, 2, 3, 4, 5, 6, 23], 22, Or.inl rfl, ?_, ?_⟩
  · norm_num [Fin.sum_univ_succ]
  · funext i
    fin_cases i <;> norm_num [rho, coords]

private theorem rho_norm : rho ⬝ᵥ rho = 620 := by
  norm_num [dotProduct, rho, Fin.sum_univ_succ]

private theorem rho_mono : StrictMono rho := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i <;> norm_num [rho]
  exact (by norm_num : (1 : ℝ) < 2)

private theorem rho_int (a : V) (ha : IsRoot a) (z : Fin 8 → ℤ)
    (he : ∀ i, a i = (z i : ℝ)) : rho ⬝ᵥ a ≠ 0 := by
  have small (i : Fin 8) : a i = -1 ∨ a i = 0 ∨ a i = 1 := by
    have h := sq_bound ha i
    rw [he] at h ⊢
    have hb : (-2 : ℝ) < z i ∧ (z i : ℝ) < 2 := by constructor <;> nlinarith
    have hz : (-2 : ℤ) < z i ∧ z i < 2 := by exact_mod_cast hb
    have he' : z i = -1 ∨ z i = 0 ∨ z i = 1 := by omega
    exact_mod_cast he'
  let S := univ.filter fun i => a i ≠ 0
  have hc : S.card = 2 := by
    have h : (S.card : ℝ) = 2 := by
      unfold S
      rw [← sum_boole, ← ha.2, dotProduct]
      apply sum_congr rfl
      intro i _
      rcases small i with hi | hi | hi <;> norm_num [hi]
    exact_mod_cast h
  obtain ⟨i, j, hij, hs⟩ := card_eq_two.mp hc
  have hn (k) (hk : k ∈ S) : a k = -1 ∨ a k = 1 := by
    have H := (mem_filter.mp hk).2
    exact (small k).imp_right (fun h => h.resolve_left H)
  have hi := hn i (by rw [hs]; simp)
  have hj := hn j (by rw [hs]; simp)
  have e : rho ⬝ᵥ a = rho i * a i + rho j * a j := by
    calc
      _ = ∑ k ∈ S, rho k * a k := by
        symm
        apply sum_subset (subset_univ S)
        intro k hk hk'
        have : a k = 0 := by simpa [S] using hk'
        rw [this, mul_zero]
      _ = _ := by rw [hs, sum_pair hij]
  have nn (k : Fin 8) : 0 ≤ rho k := by
    have := rho_mono.monotone (show (0 : Fin 8) ≤ k from Fin.zero_le _)
    exact this
  have hne := rho_mono.injective.ne hij
  rw [e]
  rcases hi with hi | hi <;> rcases hj with hj | hj <;>
    rw [hi, hj] <;> intro h <;> apply hne <;> linarith [nn i, nn j]

private theorem rho_half (a : V) (ha : IsRoot a) (z : Fin 8 → ℤ)
    (he : ∀ i, a i = (z i : ℝ) + 1 / 2) : rho ⬝ᵥ a ≠ 0 := by
  have low (i : Fin 8) (_ : i ∈ univ) : (1 : ℝ) / 4 ≤ a i * a i := by
    rw [he i]
    rcases le_or_gt 0 (z i) with h | h
    · have hz : (0 : ℝ) ≤ z i := by exact_mod_cast h
      nlinarith
    · have hz : (z i : ℝ) ≤ -1 := by exact_mod_cast (show z i ≤ -1 by omega)
      nlinarith
  have heq : (∑ _i : Fin 8, (1 : ℝ) / 4) = ∑ i, a i * a i := by
    change _ = a ⬝ᵥ a
    rw [ha.2]
    norm_num
  have sign (i : Fin 8) : a i = -1/2 ∨ a i = 1/2 := by
    have h := (sum_eq_sum_iff_of_le low).mp heq i (mem_univ i)
    rcases le_total (a i) 0 with hi | hi
    · left
      nlinarith
    · right
      nlinarith
  have bd (i : Fin 8) : -1/2 ≤ a i ∧ a i ≤ 1/2 := by
    rcases sign i with hi | hi <;> rw [hi] <;> norm_num
  intro h
  norm_num [dotProduct, rho, Fin.sum_univ_succ] at h
  change a 1 + (2 * a 2 + (3 * a 3 + (4 * a 4 + (5 * a 5 + (6 * a 6 + 23 * a 7))))) = 0 at h
  rcases sign 7 with h7 | h7 <;> linarith only [h, h7, bd 1, bd 2, bd 3, bd 4, bd 5, bd 6]

private theorem rho_reg : Regular rho := by
  intro a ha
  obtain ⟨b, z, k, hb, _, he⟩ := ha.1
  rcases hb with rfl | rfl
  · apply rho_int a ha z
    intro i
    simp [he, coords]
  · apply rho_half a ha z
    intro i
    simp [he, coords]

/- 八条简单根及 rho 在此基下的展开。 -/
private def offset : Fin 8 → ℤ := ![1, 0, 0, 0, 0, 0, 0, 0]

private def rows : Fin 8 → Fin 8 → ℤ :=
  ![![0, -1, -1, -1, -1, -1, -1, 0],
    ![1, 1, 0, 0, 0, 0, 0, 0],
    ![-1, 1, 0, 0, 0, 0, 0, 0],
    ![0, -1, 1, 0, 0, 0, 0, 0],
    ![0, 0, -1, 1, 0, 0, 0, 0],
    ![0, 0, 0, -1, 1, 0, 0, 0],
    ![0, 0, 0, 0, -1, 1, 0, 0],
    ![0, 0, 0, 0, 0, -1, 1, 0]]

private def alpha (i : Fin 8) := coords (offset i) (rows i)

set_option maxHeartbeats 600000 in
private theorem simple_root (i : Fin 8) : IsRoot (alpha i) := by
  refine ⟨⟨offset i, rows i, ![-3, 1, 0, 0, 0, 0, 0, 0] i, ?_, ?_, rfl⟩, ?_⟩
  · fin_cases i <;> norm_num [offset]
  · fin_cases i <;> norm_num [rows, Fin.sum_univ_succ]
  · fin_cases i <;> norm_num [alpha, coords, offset, rows, dotProduct, Fin.sum_univ_succ]

private theorem simple_one (i : Fin 8) : rho ⬝ᵥ alpha i = 1 := by
  fin_cases i <;> norm_num [rho, alpha, coords, offset, rows, dotProduct, Fin.sum_univ_succ]

private def weight : V := ![46, 68, 91, 135, 110, 84, 57, 29]

private theorem expansion (x : V) : x ⬝ᵥ rho = ∑ i, weight i * (x ⬝ᵥ alpha i) := by
  norm_num [weight, rho, alpha, coords, offset, rows, dotProduct, Fin.sum_univ_succ]
  ring

set_option maxHeartbeats 800000 in
private theorem determine (x : V) (h : ∀ i, x ⬝ᵥ alpha i = 2) : x = (2 : ℝ) • rho := by
  have h0 : x ⬝ᵥ coords 1 ![0, -1, -1, -1, -1, -1, -1, 0] = 2 := h 0
  have h1 : x ⬝ᵥ coords 0 ![1, 1, 0, 0, 0, 0, 0, 0] = 2 := h 1
  have h2 : x ⬝ᵥ coords 0 ![-1, 1, 0, 0, 0, 0, 0, 0] = 2 := h 2
  have h3 : x ⬝ᵥ coords 0 ![0, -1, 1, 0, 0, 0, 0, 0] = 2 := h 3
  have h4 : x ⬝ᵥ coords 0 ![0, 0, -1, 1, 0, 0, 0, 0] = 2 := h 4
  have h5 : x ⬝ᵥ coords 0 ![0, 0, 0, -1, 1, 0, 0, 0] = 2 := h 5
  have h6 : x ⬝ᵥ coords 0 ![0, 0, 0, 0, -1, 1, 0, 0] = 2 := h 6
  have h7 : x ⬝ᵥ coords 0 ![0, 0, 0, 0, 0, -1, 1, 0] = 2 := h 7
  norm_num [coords, dotProduct, Fin.sum_univ_succ] at h0 h1 h2 h3 h4 h5 h6 h7
  funext i
  fin_cases i <;> norm_num [rho] <;> linarith!

/- 高度为 1 的根的反射置换其余正根。 -/
private theorem gap_of_regular {x : V} (hl : InLattice x) (hr : Regular x)
    (a : V) (ha : IsRoot a) : 1 ≤ |x ⬝ᵥ a| := by
  obtain ⟨n, hn⟩ := integral hl ha.1
  have ne := hr a ha
  rw [hn] at ne ⊢
  have hn' : n ≠ 0 := by exact_mod_cast ne
  rw [le_abs]
  exact_mod_cast (show 1 ≤ n ∨ 1 ≤ -n by omega)

private theorem root_bound {a b : V} (ha : IsRoot a) (hb : IsRoot b)
    (hne : b ≠ a) : b ⬝ᵥ a ≤ 1 := by
  have h : 0 < (b - a) ⬝ᵥ (b - a) :=
    lt_of_le_of_ne (square_nonneg _) (Ne.symm (mt dotProduct_self_eq_zero.mp (sub_ne_zero.mpr hne)))
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, ha.2, hb.2, dotProduct_comm a b] at h
  obtain ⟨n, hn⟩ := integral hb.1 ha.1
  rw [hn] at h ⊢
  have h' : (n : ℝ) < 2 := by linarith
  have hn' : n < 2 := by exact_mod_cast h'
  exact_mod_cast (show n ≤ 1 by omega)

private theorem perm_pos {a b : V} (ha : IsRoot a) (ht : rho ⬝ᵥ a = 1)
    (hb : IsRoot b) (hp : 0 < rho ⬝ᵥ b) (hne : b ≠ a) :
    0 < rho ⬝ᵥ reflect a b ∧ reflect a b ≠ a := by
  have ge := gap_of_regular rho_lattice rho_reg b hb
  rw [abs_of_pos hp] at ge
  have pr : 0 < rho ⬝ᵥ reflect a b := by
    apply lt_of_le_of_ne _ (rho_reg _ (refl_root ha hb)).symm
    rw [reflect, dotProduct_sub, dotProduct_smul, smul_eq_mul, ht, mul_one]
    exact sub_nonneg.mpr ((root_bound ha hb hne).trans ge)
  refine ⟨pr, fun he => ?_⟩
  have e : b = reflect a a := (invol ha b).symm.trans (congrArg (reflect a) he)
  rw [e, reflect, dotProduct_sub, dotProduct_smul, smul_eq_mul, ht, ha.2] at hp
  norm_num at hp

private theorem sum_at_root {P : Finset V}
    (hP : ∀ b, b ∈ P ↔ IsRoot b ∧ 0 < rho ⬝ᵥ b)
    {a : V} (ha : IsRoot a) (ht : rho ⬝ᵥ a = 1) :
    (∑ b ∈ P, b) ⬝ᵥ a = 2 := by
  classical
  have hm : a ∈ P := (hP a).mpr ⟨ha, by rw [ht]; norm_num⟩
  have perm (b) (hb : b ∈ P.erase a) : reflect a b ∈ P.erase a := by
    obtain ⟨hne, hb'⟩ := mem_erase.mp hb
    obtain ⟨hr, hp⟩ := (hP b).mp hb'
    obtain ⟨hp', hne'⟩ := perm_pos ha ht hr hp hne
    exact mem_erase.mpr ⟨hne', (hP _).mpr ⟨refl_root ha hr, hp'⟩⟩
  have neg : (∑ b ∈ P.erase a, -(b ⬝ᵥ a)) = ∑ b ∈ P.erase a, b ⬝ᵥ a := by
    apply sum_bij (fun b _ => reflect a b) perm
    · exact fun _ _ _ _ h => (invol ha).injective h
    · exact fun b hb => ⟨_, perm b hb, invol ha b⟩
    · exact fun b _ => (refl_dot ha b).symm
  rw [sum_neg_distrib] at neg
  rw [sum_dotProduct, ← sum_erase_add P (fun b => b ⬝ᵥ a) hm, ha.2]
  linarith

private theorem base_sum : HalfSum rho rho := by
  classical
  obtain ⟨R, hR⟩ := roots_finite
  let P := R.filter fun a => 0 < rho ⬝ᵥ a
  have hP (a) : a ∈ P ↔ IsRoot a ∧ 0 < rho ⬝ᵥ a := by
    simp only [P, mem_filter, hR]
  exact ⟨P, hP, determine _ fun i => sum_at_root hP (simple_root i) (simple_one i)⟩

private theorem refl_half {a h x : V} (ha : IsRoot a) (hx : HalfSum h x) :
    HalfSum (reflect a h) (reflect a x) := by
  classical
  obtain ⟨P, hP, hs⟩ := hx
  refine ⟨P.image (reflect a), fun b => ?_, ?_⟩
  · rw [mem_image]
    constructor
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨hr, hp⟩ := (hP c).mp hc
      rw [refl_pair ha]
      exact ⟨refl_root ha hr, hp⟩
    · rintro ⟨hb, hp⟩
      rw [refl_right] at hp
      exact ⟨_, (hP _).mpr ⟨refl_root ha hb, hp⟩, invol ha b⟩
  · rw [sum_image (invol ha).injective.injOn]
    have eq : (∑ b ∈ P, reflect a b) = reflect a (∑ b ∈ P, b) := by
      simp only [reflect, sum_sub_distrib, sum_dotProduct, sum_smul]
    rw [eq, hs, reflect, smul_dotProduct, smul_eq_mul, mul_smul, reflect, smul_sub]

/- 对任意正则方向 h，反射只会重排它与所有根的内积。
因此在反例中可以最大化与 rho 的内积。此时每个根上的符号都正确。 -/
private def SameChamber (x : V) : Prop :=
  ∀ a, IsRoot a → (0 < x ⬝ᵥ a ↔ 0 < rho ⬝ᵥ a)

private theorem by_chambers (C : V → Prop)
    (base : ∀ x, SameChamber x → C x)
    (step : ∀ a, IsRoot a → ∀ x, C (reflect a x) → C x)
    (h : V) (hr : Regular h) : C h := by
  classical
  by_contra bad
  obtain ⟨R, hR⟩ := roots_finite
  let U := R.image fun a => h ⬝ᵥ a
  let B (x : V) := Regular x ∧ ¬ C x ∧ ∀ a, IsRoot a → x ⬝ᵥ a ∈ U
  let heights := (Fintype.piFinset fun _ : Fin 8 => U).image
    (fun t => ∑ i, weight i * t i)
  let T := heights.filter fun d => ∃ x, B x ∧ x ⬝ᵥ rho = d
  have memT (x : V) (hx : B x) : x ⬝ᵥ rho ∈ T := by
    apply mem_filter.mpr
    refine ⟨?_, x, hx, rfl⟩
    apply mem_image.mpr
    exact ⟨fun i => x ⬝ᵥ alpha i,
      Fintype.mem_piFinset.mpr fun i => hx.2.2 _ (simple_root i), (expansion x).symm⟩
  have bh : B h := ⟨hr, bad, fun a ha => mem_image.mpr ⟨a, (hR a).mpr ha, rfl⟩⟩
  obtain ⟨d, hd, hmax⟩ := exists_max_image T id ⟨_, memT h bh⟩
  obtain ⟨x, hx, rfl⟩ := (mem_filter.mp hd).2
  apply hx.2.1
  apply base
  intro a ha
  have br : B (reflect a x) := by
    refine ⟨refl_regular ha hx.1, fun hc => hx.2.1 (step a ha x hc), ?_⟩
    intro b hb
    rw [refl_right]
    exact hx.2.2 _ (refl_root ha hb)
  have hle : reflect a x ⬝ᵥ rho ≤ x ⬝ᵥ rho := hmax _ (memT _ br)
  rw [reflect, sub_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm a rho] at hle
  have hn := hx.1 a ha
  have hn' := rho_reg a ha
  constructor
  · intro hp
    by_contra! hnp
    linarith [mul_neg_of_pos_of_neg hp (lt_of_le_of_ne hnp hn')]
  · intro hp
    by_contra! hnp
    linarith [mul_neg_of_neg_of_pos (lt_of_le_of_ne hnp hn) hp]

private theorem base_half {h : V} (hc : SameChamber h) : HalfSum h rho := by
  obtain ⟨P, hP, hs⟩ := base_sum
  refine ⟨P, fun a => ?_, hs⟩
  rw [hP]
  exact and_congr_right fun ha => (hc a ha).symm

private theorem unique_half {h x y : V} (hx : HalfSum h x) (hy : HalfSum h y) : x = y := by
  obtain ⟨P, hP, hs⟩ := hx
  obtain ⟨Q, hQ, ht⟩ := hy
  have eq : P = Q := Finset.ext fun a => (hP a).trans (hQ a).symm
  subst Q
  funext i
  have hi := congrFun (hs.symm.trans ht) i
  simp only [Pi.smul_apply, smul_eq_mul] at hi
  linarith

private theorem necessary {x : V} (hx : IsWeyl x) :
    InLattice x ∧ x ⬝ᵥ x = 620 ∧ Regular x := by
  obtain ⟨h, hr, hh⟩ := hx
  refine by_chambers (fun u => ∀ y, HalfSum u y →
    InLattice y ∧ y ⬝ᵥ y = 620 ∧ Regular y) ?_ ?_ h hr x hh
  · intro u hu y hy
    rw [unique_half hy (base_half hu)]
    exact ⟨rho_lattice, rho_norm, rho_reg⟩
  · intro a ha u ih y hy
    obtain ⟨hl, hn, hr'⟩ := ih _ (refl_half ha hy)
    rw [refl_pair ha] at hn
    have hl' := refl_lattice ha hl
    have hr'' := refl_regular ha hr'
    rw [invol ha y] at hl' hr''
    exact ⟨hl', hn, hr''⟩

/- 在参考室中，间距条件强迫 x 与每条简单根的内积至少为 1。
由正系数展开可得 x 与 rho 的内积至少为 620，等范数遂迫使二者相等。 -/
private theorem minimum {x : V} (hc : SameChamber x) (hn : x ⬝ᵥ x = 620)
    (hg : ∀ a, IsRoot a → 1 ≤ |x ⬝ᵥ a|) : x = rho := by
  have hge : rho ⬝ᵥ rho ≤ x ⬝ᵥ rho := by
    rw [expansion rho, expansion x]
    apply sum_le_sum
    intro i _
    have hp : 0 < x ⬝ᵥ alpha i := (hc _ (simple_root i)).mpr (by rw [simple_one]; norm_num)
    have hi := hg _ (simple_root i)
    rw [abs_of_pos hp] at hi
    rw [simple_one]
    apply mul_le_mul_of_nonneg_left hi
    fin_cases i <;> norm_num [weight]
  apply sub_eq_zero.mp
  apply dotProduct_self_eq_zero.mp
  apply le_antisymm _ (square_nonneg _)
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm rho x]
  linarith [rho_norm]

private theorem sufficient {x : V} (hn : x ⬝ᵥ x = 620)
    (hg : ∀ a, IsRoot a → 1 ≤ |x ⬝ᵥ a|) : IsWeyl x := by
  have hr : Regular x := by
    intro a ha he
    have h := hg a ha
    rw [he, abs_zero] at h
    norm_num at h
  refine ⟨x, hr, ?_⟩
  refine by_chambers (fun y => y ⬝ᵥ y = 620 →
    (∀ a, IsRoot a → 1 ≤ |y ⬝ᵥ a|) → HalfSum y y) ?_ ?_ x hr hn hg
  · intro y hc hy gy
    rw [minimum hc hy gy]
    exact base_sum
  · intro a ha y ih hy gy
    have hrn := (refl_pair ha y y).trans hy
    have hrg (b) (hb : IsRoot b) : 1 ≤ |reflect a y ⬝ᵥ b| := by
      rw [refl_right]
      exact gy _ (refl_root ha hb)
    have hs := refl_half ha (ih hrn hrg)
    rw [invol ha y] at hs
    exact hs

end

end E8Coordinates

open E8Coordinates

theorem OMA.solution : type_of% @OMA.S_mo_296411_c2.main := by
  intro x
  constructor
  · constructor
    · intro hx
      obtain ⟨hl, hn, hr⟩ := necessary hx
      exact ⟨hn, gap_of_regular hl hr⟩
    · rintro ⟨hn, hg⟩
      exact sufficient hn hg
  · refine ⟨necessary, ?_⟩
    rintro ⟨hl, hn, hr⟩
    exact sufficient hn (gap_of_regular hl hr)

