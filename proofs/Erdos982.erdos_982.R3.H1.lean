import OMAReductions.R_Erdos982_erdos_982_R3

-- Step Erdos982.erdos_982.R3.H1: hypothesis H1 of reduction Erdos982.erdos_982.R3
-- Credit: @PythonProgrammer77
-- H1 := ∀ m : ℕ, 2 ≤ m → ∀ p : Fin (2 * m) → ℝ²,   Function.Injective p → IsCcwConvexPolygon p →   ∀ (S : Finset (Fin (2 * m))) (c : ℝ²) (r : ℝ),     (S.card + 2 = 2 * m ∧ 0 < r ∧ ∀ j ∈ S, dist (p j) c = r) →     (∀ v, v ∉ S → c ≠ p v → ∀ j ∈ S, ∃ t ∈ S, t ≠ j ∧ dist (p v) (p t) = dist (p v) (p j)) →     (∀ j ∈ S, ∀ v, v ∉ S → ∃ t ∈ S, t ≠ j ∧ dist (p j) (p t) = dist (p j) (p v)) →     ∃ v, m ≤ ({d : ℝ | ∃ j, j ≠ v ∧ d = dist (p v) (p j)}).ncard

/-!
For a circle pin, all the other points of the core pair by chord length
except one, unless the pin already gives enough distances. An off-circle
pin pairs the whole core. We project the sum of the radius vectors
perpendicular to each pin to keep track of the unique unpaired point.
-/

open EuclideanGeometry Finset
open scoped RealInnerProductSpace
noncomputable section
namespace PinnedCore
private abbrev V := EuclideanSpace ℝ (Fin 2)
private abbrev sqn (x : V) := ⟪x,x⟫
private def D (x y : V) : V := sqn x • y - ⟪x,y⟫ • x
private lemma sqpos {x : V} (h : x ≠ 0) : 0 < sqn x := by
  rw [sqn,real_inner_self_eq_norm_sq]
  exact pow_pos (norm_pos_iff.mpr h) _
private lemma expand (x y : V) :
    dist x y ^ 2 = sqn x + sqn y - 2 * ⟪x,y⟫ := by
  rw [dist_eq_norm,← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,
    inner_sub_right,real_inner_comm x y]
  unfold sqn
  ring
private lemma chord {x y : V} (h : x ≠ y) (he : sqn y = sqn x) : ⟪x,y⟫ < sqn x := by
  have hh := pow_pos (dist_pos.mpr h) 2
  rw [expand,he] at hh
  linarith

private lemma gram (q x y : V) :
    (sqn x * ⟪q,y⟫ - ⟪q,x⟫ * ⟪x,y⟫)^2 =
      (sqn q * sqn x - ⟪q,x⟫^2) * (sqn x * sqn y - ⟪x,y⟫^2) := by
  simp only [sqn, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    Pi.star_apply, star_trivial]
  ring

private lemma pair {q x y : V} (h : x ≠ y) (he : sqn y = sqn x)
    (e : ⟪q,y⟫ = ⟪q,x⟫) :
    sqn q • (x+y) = (2 * ⟪q,x⟫) • q := by
  have g := gram q x y
  rw [he,e] at g
  have w := chord h he
  have aux : (sqn x - ⟪x,y⟫) *
      (sqn q * (sqn x + ⟪x,y⟫) - 2*⟪q,x⟫^2) = 0 := by
    have nx : sqn x ≠ 0 := by
      intro hn
      have ex := (inner_self_eq_zero (𝕜 := ℝ)).mp hn
      have ey := (inner_self_eq_zero (𝕜 := ℝ)).mp (he.trans hn)
      exact h (ex.trans ey.symm)
    apply mul_left_cancel₀ nx
    rw [mul_zero]
    linear_combination -g
  have a := (mul_eq_zero.mp aux).resolve_left (sub_ne_zero.mpr w.ne')
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    inner_add_left,inner_add_right,real_inner_comm x y,real_inner_comm q x,real_inner_comm q y]
  unfold sqn at he a ⊢
  rw [he,e]
  linear_combination 2 * ⟪q,q⟫ * a

private lemma D_pair {q x y : V} (h : x ≠ y) (he : sqn y = sqn x)
    (e : ⟪q,y⟫ = ⟪q,x⟫) : D q x + D q y = 0 := by
  unfold D
  rw [e,sub_add_sub_comm, ← smul_add, pair h he e, two_mul,add_smul,sub_self]

private lemma D_sum {ι} (T : Finset ι) (f : ι → V) (q : V) :
    ∑ i ∈ T, D q (f i) = D q (∑ i ∈ T, f i) := by
  simp only [D,inner_sum,Finset.sum_sub_distrib,Finset.smul_sum,Finset.sum_smul]

private lemma axis {q t : V} (h : q ≠ 0) (e : D q t = 0) :
    t = (⟪q,t⟫ / sqn q) • q := by
  have hq := (sqpos h).ne'
  have a := sub_eq_zero.mp e
  calc t = (sqn q)⁻¹ • (sqn q • t) := (inv_smul_smul₀ hq _).symm
       _ = _ := by rw [a, smul_smul, div_eq_inv_mul]

/- If a row has room for exactly two entries of each length, its
   perpendicular sum vanishes. One entry less leaves a unique singleton. -/
private lemma full {ι : Type} (T : Finset ι) (A : Finset ℝ) (f : ι → ℝ) (w : ι → V)
    (maps : ∀ i ∈ T, f i ∈ A) (size : 2*A.card ≤ T.card)
    (bound : ∀ r, (T.filter fun i => f i = r).card ≤ 2)
    (cancel : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → f i = f j → w i + w j = 0) :
    (∑ i ∈ T, w i) = 0 ∧ ∀ r ∈ A,
      ∃ i ∈ T, ∃ j ∈ T, i ≠ j ∧ f i = r ∧ f j = r := by
  classical
  have all (r : ℝ) (hr : r ∈ A) : (T.filter fun i => f i = r).card = 2 := by
    by_contra hn
    have z : ∑ y ∈ A, (T.filter fun i => f i = y).card < ∑ _y ∈ A, (2:ℕ) :=
      sum_lt_sum (fun y _ => bound y) ⟨r,hr,lt_of_le_of_ne (bound r) hn⟩
    rw [← card_eq_sum_card_fiberwise (f := f) (s := T) (t := A) (fun i h => maps i h),
      sum_const,smul_eq_mul] at z
    omega
  have details (r : ℝ) (hr : r ∈ A) :
      ∃ i j, i ≠ j ∧ (T.filter fun i => f i = r) = {i,j} ∧
        (i ∈ T ∧ f i = r) ∧ (j ∈ T ∧ f j = r) := by
    obtain ⟨i,j,hij,h⟩ := card_eq_two.mp (all r hr)
    exact ⟨i,j,hij,h,mem_filter.mp (show i ∈ T.filter (fun l => f l = r) by rw [h];simp),mem_filter.mp (show j ∈ T.filter (fun l => f l = r) by rw [h];simp)⟩
  constructor
  · rw [← sum_fiberwise_of_maps_to maps w]
    apply sum_eq_zero
    intro r hr
    obtain ⟨i,j,hij,h,⟨hi,fi⟩,hj,fj⟩ := details r hr
    rw [h,sum_pair hij, cancel i hi j hj hij (fi.trans fj.symm)]
  · intro r hr
    obtain ⟨i,j,hij,_,⟨hi,fi⟩,hj,fj⟩ := details r hr
    exact ⟨i,hi,j,hj,hij,fi,fj⟩

private lemma oneShort {ι : Type} (T : Finset ι) (f : ι → ℝ) (w : ι → V)
    (size : 2*(T.image f).card ≤ T.card+1) (odd : Odd T.card)
    (bound : ∀ r, (T.filter fun i => f i = r).card ≤ 2)
    (cancel : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → f i = f j → w i + w j = 0) :
    ∃ a ∈ T, (∑ i ∈ T, w i) = w a ∧
      ∀ i ∈ T, i ≠ a → ∃ j ∈ T, j ≠ i ∧ f j = f i := by
  classical
  obtain ⟨r,hr,one⟩ : ∃ r ∈ T.image f, (T.filter fun i => f i = r).card = 1 := by
    by_contra! nope
    have z := T.card_eq_sum_card_image f
    have two (r : ℝ) (h : r ∈ T.image f) : (T.filter fun i => f i = r).card = 2 := by
      obtain ⟨i,hi,e⟩ := mem_image.mp h
      have := card_pos.mpr (show (T.filter fun i => f i = r).Nonempty from
        ⟨i,mem_filter.mpr ⟨hi,e⟩⟩)
      have := nope r h
      have := bound r
      omega
    rw [sum_congr rfl two,sum_const,smul_eq_mul] at z
    obtain ⟨k,hk⟩ := odd
    omega
  obtain ⟨a,ha⟩ := card_eq_one.mp one
  have h : a ∈ T ∧ f a = r := mem_filter.mp (show a ∈ T.filter (fun l => f l = r) by rw [ha];simp)
  have maps (i) (hi : i ∈ T.erase a) : f i ∈ (T.image f).erase r := by
    obtain ⟨hn,hm⟩ := mem_erase.mp hi
    exact mem_erase.mpr ⟨fun e => hn (mem_singleton.mp (ha ▸ mem_filter.mpr ⟨hm,e⟩)),
      mem_image_of_mem f hm⟩
  obtain ⟨zero,pairs⟩ := full (T.erase a) ((T.image f).erase r) f w maps
    (by rw [card_erase_of_mem hr,card_erase_of_mem h.1];omega)
    (fun r => (card_le_card (filter_subset_filter _ (erase_subset a T))).trans (bound r))
    (fun i hi j hj => cancel i (mem_of_mem_erase hi) j (mem_of_mem_erase hj))
  refine ⟨a,h.1,?_,?_⟩
  · rw [← add_sum_erase T w h.1,zero,add_zero]
  · intro i hi hn
    obtain ⟨u,hu,v,hv,huv,fu,fv⟩ := pairs _ (maps i (mem_erase.mpr ⟨hn,hi⟩))
    by_cases h' : u = i
    · exact ⟨v,mem_of_mem_erase hv, by exact fun h => huv (h'.trans h.symm),fv⟩
    · exact ⟨u,mem_of_mem_erase hu,h',fu⟩

/- Consecutive polygon edges provide strict separation of any pinned
   vertex from all the remaining vertices. -/
private def area : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  (Module.Oriented.positiveOrientation (R := ℝ) (M := V) (ι := Fin 2)).areaForm

private lemma area_pos {x y z : V} (h : (∡ x y z).sign = 1) :
    0 < area (x-y) (z-y) := by
  rw [Real.Angle.sign,sign_eq_one_iff,EuclideanGeometry.oangle,Orientation.oangle,
    Real.Angle.sin_coe,Complex.sin_arg] at h
  rcases (div_pos_iff.mp h) with h|h
  · simpa [area,Orientation.kahler_apply_apply,Complex.real_smul] using h.1
  · exact (h.2.not_ge (norm_nonneg _)).elim

private lemma support {n : ℕ} (hn : 3 ≤ n) (p : Fin n → V)
    (hp : IsCcwConvexPolygon p) (i : Fin n) :
    ∃ L : V →ₗ[ℝ] ℝ, ∀ j, j ≠ i → L (p i) < L (p j) := by
  let u : Fin n := ⟨if i.val = 0 then n-1 else i.val-1,by split <;> omega⟩
  let v : Fin n := ⟨if i.val+1 = n then 0 else i.val+1,by split <;> omega⟩
  have hu : (i.val = 0 ∧ u.val = n-1) ∨ (i.val ≠ 0 ∧ u.val = i.val-1) := by
    change (_ ∧ (if i.val = 0 then n-1 else i.val-1) = _) ∨ (_ ∧ (if i.val = 0 then n-1 else i.val-1) = _)
    split <;> simp_all
  have hv : (i.val+1 = n ∧ v.val = 0) ∨ (i.val+1 ≠ n ∧ v.val = i.val+1) := by
    change (_ ∧ (if i.val+1 = n then 0 else i.val+1) = _) ∨ (_ ∧ (if i.val+1 = n then 0 else i.val+1) = _)
    split <;> simp_all
  have huv : u ≠ v := by omega
  have h₁ (j : Fin n) (h : j ≠ i) (hj : j ≠ u) : 0 < area (p u - p i) (p j - p i) := by
    apply area_pos
    have k : (u < i ∧ i < j) ∨ (i < j ∧ j < u) ∨ (j < u ∧ u < i) := by omega
    rcases k with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
    · exact hp a b
    · exact hp.sign_oangle'' a b
    · exact hp.sign_oangle' a b
  have h₂ (j : Fin n) (h : j ≠ i) (hj : j ≠ v) : 0 < area (p j - p i) (p v - p i) := by
    apply area_pos
    have k : (j < i ∧ i < v) ∨ (i < v ∧ v < j) ∨ (v < j ∧ j < i) := by omega
    rcases k with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
    · exact hp a b
    · exact hp.sign_oangle'' a b
    · exact hp.sign_oangle' a b
  refine ⟨area (p u - p i) + area.flip (p v - p i),?_⟩
  intro j h
  rw [← sub_pos, ← map_sub,LinearMap.add_apply,LinearMap.flip_apply]
  have self (x : V) : area x x = 0 := Orientation.areaForm_apply_self _ _
  by_cases hu : j = u
  · subst j
    rw [self,zero_add]
    exact h₂ u h huv
  by_cases hv : j = v
  · subst j
    rw [self, add_zero]
    exact h₁ v h hu
  exact add_pos (h₁ j h hu) (h₂ j h hv)

open scoped Classical
private def radii {n} (p : Fin n → V) (v : Fin n) :=
  (univ.erase v).image (fun i => dist (p v) (p i))

private structure Scene {m : ℕ} (p : Fin (2*m) → V) (S : Finset (Fin (2*m))) (b : ℝ) : Prop where
  inj : Function.Injective p
  sep : ∀ i, ∃ L : V →ₗ[ℝ] ℝ, ∀ j, j ≠ i → L (p i) < L (p j)
  big : 3 ≤ m
  size : S.card + 2 = 2*m
  pos : 0 < b
  circle : ∀ i ∈ S, sqn (p i) = b
  bad : ∀ v, (radii p v).card < m
  copy : ∀ j ∈ S, ∀ v ∉ S, ∃ t ∈ S, t ≠ j ∧ dist (p j) (p t) = dist (p j) (p v)

variable {m : ℕ} {p : Fin (2*m) → V} {S : Finset (Fin (2*m))} {b : ℝ}

private lemma Scene.nz (h : Scene p S b) {i} (hi : i ∈ S) : p i ≠ 0 := by
  have := h.circle i hi
  intro e
  rw [e,sqn,inner_zero_left] at this
  exact h.pos.ne this

private lemma Scene.proj (h : Scene p S b) {q : V} {i j} (hi : i ∈ S) (hj : j ∈ S)
    (e : dist q (p i) = dist q (p j)) : ⟪q,p j⟫ = ⟪q,p i⟫ := by
  have := congrArg (fun r : ℝ => r^2) e
  rw [expand,expand,h.circle _ hi,h.circle _ hj] at this
  linarith

private lemma Scene.fiber (h : Scene p S b) {q : V} (hq : q ≠ 0)
    (T : Finset (Fin (2*m))) (sub : T ⊆ S) (r : ℝ) :
    (T.filter fun i => dist q (p i) = r).card ≤ 2 := by
  by_contra! big
  obtain ⟨i,j,k,hi,hj,hk,hij,hik,hjk⟩ := two_lt_card_iff.mp big
  obtain ⟨ia,ib⟩ := mem_filter.mp hi
  obtain ⟨ja,jb⟩ := mem_filter.mp hj
  obtain ⟨ka,kb⟩ := mem_filter.mp hk
  have a := pair (h.inj.ne hij) ((h.circle j (sub ja)).trans (h.circle i (sub ia)).symm)
    (h.proj (sub ia) (sub ja) (ib.trans jb.symm))
  have d := pair (h.inj.ne hik) ((h.circle k (sub ka)).trans (h.circle i (sub ia)).symm)
    (h.proj (sub ia) (sub ka) (ib.trans kb.symm))
  exact hjk (h.inj (add_left_cancel (smul_right_injective V (sqpos hq).ne' (a.trans d.symm))))

private lemma Scene.cancel (h : Scene p S b) (q : V) {i j} (hi : i ∈ S) (hj : j ∈ S)
    (hne : i ≠ j) (e : dist q (p i) = dist q (p j)) :
    D q (p i) + D q (p j) = 0 :=
  D_pair (h.inj.ne hne) ((h.circle j hj).trans (h.circle i hi).symm) (h.proj hi hj e)

private lemma Scene.outside (h : Scene p S b) {v} (hv : v ∉ S) (hq : p v ≠ 0) :
    D (p v) (∑ i ∈ S, p i) = 0 ∧
    ∀ r ∈ radii p v, ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ dist (p v) (p i) = r ∧ dist (p v) (p j) = r := by
  rw [← D_sum]
  apply full S (radii p v) (fun i => dist (p v) (p i)) (fun i => D (p v) (p i))
  · intro i hi
    exact mem_image_of_mem _ (mem_erase.mpr ⟨fun e => hv (e ▸ hi),mem_univ _⟩)
  · have := h.bad v
    have := h.size
    omega
  · exact h.fiber hq S (Subset.rfl)
  · exact fun _ hi _ hj => h.cancel _ hi hj

private lemma Scene.defect (h : Scene p S b) {v} (hv : v ∈ S) :
    ∃ a ∈ S.erase v, D (p v) (∑ i ∈ S, p i) = D (p v) (p a) ∧
      ∀ i ∈ S.erase v, i ≠ a → ∃ j ∈ S.erase v, j ≠ i ∧ dist (p v) (p j) = dist (p v) (p i) := by
  have sub : (S.erase v).image (fun i => dist (p v) (p i)) ⊆ radii p v :=
    image_mono _ (erase_subset_erase _ (subset_univ S))
  have size := h.size
  have ce := card_erase_of_mem hv
  rw [← D_sum,← add_sum_erase S (fun i => D (p v) (p i)) hv]
  have zero : D (p v) (p v) = 0 := sub_self _
  simp only [zero,zero_add]
  apply oneShort (S.erase v) (fun i => dist (p v) (p i)) (fun i => D (p v) (p i))
  · have := card_le_card sub
    have := h.bad v
    omega
  · have big := h.big
    refine ⟨m-2,?_⟩
    omega
  · exact h.fiber (h.nz hv) _ (erase_subset _ _)
  · exact fun _ hi _ hj => h.cancel _ (mem_of_mem_erase hi) (mem_of_mem_erase hj)

private lemma Scene.ne (h : Scene p S b) : S.Nonempty := by
  have := h.big
  have := h.size
  exact card_pos.mp (by omega)

/- Every core point has a pair of equal chords. The mean of the paired
   endpoints is a scalar multiple, strictly less than one, of that point.
   Thus no linear functional is strictly positive on the whole core. -/
private lemma Scene.low (h : Scene p S b) (L : V →ₗ[ℝ] ℝ) :
    ∃ j ∈ S, L (p j) ≤ 0 := by
  obtain ⟨i,hi,hle⟩ := S.exists_min_image (fun i => L (p i)) h.ne
  refine ⟨i,hi,?_⟩
  obtain ⟨t,ht,_,ht'⟩ := h.defect hi
  have huge : 4 ≤ S.card := by have := h.size; have := h.big; omega
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < ((S.erase i).erase t).card by
    rw [card_erase_of_mem ht,card_erase_of_mem hi];omega)
  obtain ⟨jt,ji⟩ := mem_erase.mp hj
  obtain ⟨k,ki,kj,e⟩ := ht' j ji jt
  have hjs := mem_of_mem_erase ji
  have hks := mem_of_mem_erase ki
  have ep := pair (h.inj.ne kj) ((h.circle j hjs).trans (h.circle k hks).symm)
    (h.proj hks hjs e)
  have eq := congrArg L ep
  rw [map_smul,map_add,map_smul,smul_eq_mul,smul_eq_mul] at eq
  have strict := chord (h.inj.ne (mem_erase.mp ki).1.symm)
    ((h.circle k hks).trans (h.circle i hi).symm)
  by_contra! pos
  have less := mul_lt_mul_of_pos_right strict pos
  have hp := sqpos (h.nz hi)
  have ha := mul_le_mul_of_nonneg_left (hle j hjs) hp.le
  have hb := mul_le_mul_of_nonneg_left (hle k hks) hp.le
  linarith

private lemma Scene.support (h : Scene p S b) {v} (hv : v ∉ S) :
    ∃ L : V →ₗ[ℝ] ℝ, L (p v) < 0 ∧ ∀ j, j ≠ v → L (p v) < L (p j) := by
  obtain ⟨L,hL⟩ := h.sep v
  obtain ⟨j,hj,hj'⟩ := h.low L
  exact ⟨L,(hL j (fun e => hv (e ▸ hj))).trans_le hj',hL⟩

private lemma Scene.outNZ (h : Scene p S b) {v} (hv : v ∉ S) : p v ≠ 0 := by
  obtain ⟨L,hL,_⟩ := h.support hv
  intro e
  rw [e,map_zero] at hL
  exact hL.false

private lemma Scene.exposed (h : Scene p S b) {v} (hv : v ∉ S) (i) (hi : i ∈ S) :
    ⟪p v,p i⟫ < sqn (p v) := by
  obtain ⟨L,hL,sep⟩ := h.support hv
  have ha := sqpos (h.outNZ hv)
  have r : dist (p v) (p i) ∈ radii p v :=
    mem_image_of_mem _ (mem_erase.mpr ⟨fun e => hv (e ▸ hi),mem_univ _⟩)
  obtain ⟨j,hj,k,hk,jk,ej,ek⟩ := (h.outside hv (h.outNZ hv)).2 _ r
  have eq := congrArg L (pair (h.inj.ne jk) ((h.circle k hk).trans (h.circle j hj).symm)
    (h.proj hj hk (ej.trans ek.symm)))
  rw [map_smul,map_add,map_smul,smul_eq_mul,smul_eq_mul,h.proj hi hj ej.symm] at eq
  have less := add_lt_add (sep j (fun e => hv (e ▸ hj))) (sep k (fun e => hv (e ▸ hk)))
  have := mul_lt_mul_of_pos_left less ha
  apply lt_of_mul_lt_mul_right _ (neg_nonneg.mpr hL.le)
  linarith

private lemma Scene.anti (h : Scene p S b) (z : ∑ i ∈ S, p i = 0) {i} (hi : i ∈ S) :
    ∃ k ∈ S, p k = -p i := by
  obtain ⟨k,hk,e,_⟩ := h.defect hi
  obtain ⟨ne,hk⟩ := mem_erase.mp hk
  rw [z] at e
  have a : D (p i) (p k) = 0 := e.symm.trans (by simp [D])
  have u := congrArg (fun t => ⟪t,p k⟫) a
  simp only [D,inner_sub_left,real_inner_smul_left,inner_zero_left] at u
  change sqn (p i) * sqn (p k) - ⟪p i,p k⟫ * ⟪p i,p k⟫ = 0 at u
  rw [h.circle _ hi,h.circle _ hk] at u
  have lt := chord (h.inj.ne ne.symm) ((h.circle k hk).trans (h.circle i hi).symm)
  rw [h.circle i hi] at lt
  have e' : ⟪p i,p k⟫ = -b := by
    have := mul_eq_zero.mp (show (b - ⟪p i,p k⟫) * (b + ⟪p i,p k⟫) = 0 by nlinarith)
    rcases this with h|h <;> linarith
  refine ⟨k,hk,?_⟩
  rw [axis (h.nz hi) a, e',h.circle _ hi,neg_div,div_self h.pos.ne',neg_smul,one_smul]

private lemma Scene.radius (h : Scene p S b) {u v}
    (hu : u ∉ S) (_hv : v ∉ S) (hne : u ≠ v)
    {t : ℝ} (ht : t < 0) (e : p u = t • p v) : sqn (p v) ≤ b := by
  have mem : dist (p u) (p v) ∈ radii p u :=
    mem_image_of_mem _ (mem_erase.mpr ⟨hne.symm,mem_univ _⟩)
  obtain ⟨j,hj,_,_,_,ej,_⟩ := (h.outside hu (h.outNZ hu)).2 _ mem
  have eq : dist (p u) (p v) = ‖p u‖ + ‖p v‖ := by
    rw [dist_eq_norm,e,show t • p v - p v = (t-1) • p v by rw [sub_smul,one_smul],
      norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_neg ht,
      abs_of_neg (show t-1 < 0 by linarith)]
    ring
  have l := norm_sub_le (p u) (p j)
  rw [← dist_eq_norm,ej,eq] at l
  rw [← h.circle j hj,sqn,sqn,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) _

private lemma Scene.negative (h : Scene p S b) {u v}
    (hu : u ∉ S) (hv : v ∉ S) (hne : u ≠ v)
    {t : ℝ} (e : p u = t • p v) : t < 0 := by
  obtain ⟨L,hL,l⟩ := h.support hv
  obtain ⟨K,hK,k⟩ := h.support hu
  have a := l u hne
  have d := k v hne.symm
  rw [e,map_smul,smul_eq_mul] at a d hK
  by_contra! ht
  have x : t < 1 := by
    by_contra! hn
    have := mul_le_mul_of_nonpos_right hn hL.le
    linarith
  have y : K (p v) < 0 := lt_of_not_ge (fun hn => hK.not_ge (mul_nonneg ht hn))
  have := mul_le_mul_of_nonpos_right x.le y.le
  linarith

private lemma Scene.choose (h : Scene p S b) :
    ∃ v ∉ S, (∃ α : ℝ, 0 ≤ α ∧ (∑ i ∈ S, p i) = α • p v) ∧
      ∀ j ∈ S, sqn (p v) + 2 * ⟪p v,p j⟫ ≤ 3*b := by
  have cc : (univ \ S).card = 2 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    have := h.size
    omega
  obtain ⟨u,v,ne,uv⟩ := card_eq_two.mp cc
  have hu : u ∉ S := (mem_sdiff.mp (show u ∈ univ \ S by rw [uv];simp)).2
  have hv : v ∉ S := (mem_sdiff.mp (show v ∈ univ \ S by rw [uv];simp)).2
  by_cases z : ∑ i ∈ S, p i = 0
  · refine ⟨v,hv,⟨0,le_rfl,by rw [zero_smul,z]⟩,?_⟩
    intro j hj
    obtain ⟨k,hk,ek⟩ := h.anti z hj
    obtain ⟨t,ht,_,et⟩ := h.copy k hk v hv
    have eq := congrArg (fun r : ℝ => r^2) (et.trans (dist_comm _ _))
    rw [expand,expand,h.circle _ ht,h.circle _ hk,ek,inner_neg_right] at eq
    have l : 0 ≤ sqn (p k + p t) := by rw [sqn,real_inner_self_eq_norm_sq];positivity
    simp only [sqn,inner_add_left,inner_add_right,real_inner_comm (p k) (p t)] at l
    rw [← sqn,← sqn,h.circle _ hk,h.circle _ ht] at l
    rw [ek] at l
    linarith
  have one (i j) (hi : i ∉ S) (hj : j ∉ S) (hn : j ≠ i)
      {a d : ℝ} (ha : (∑ k ∈ S, p k) = a • p i)
      (hd : (∑ k ∈ S, p k) = d • p j) :
      d/a < 0 ∧ ∀ k ∈ S, sqn (p i) + 2*⟪p i,p k⟫ ≤ 3*b := by
    have dd : d ≠ 0 := fun e => z (by rw [hd,e,zero_smul])
    have e : p j = (a/d) • p i := by
      rw [div_eq_inv_mul, mul_smul,← ha, hd,inv_smul_smul₀ dd]
    have lt := h.negative hj hi hn e
    refine ⟨by rw [← inv_div];exact inv_lt_zero.mpr lt,?_⟩
    intro k hk
    have r := h.radius hj hi hn lt e
    have m := h.exposed hi k hk
    linarith
  have au := axis (h.outNZ hu) (h.outside hu (h.outNZ hu)).1
  have av := axis (h.outNZ hv) (h.outside hv (h.outNZ hv)).1
  have d := one u v hu hv ne.symm au av
  rcases div_neg_iff.mp d.1 with ⟨pos,_⟩|⟨_,pos⟩
  · exact ⟨v,hv,⟨_,pos.le,av⟩,(one v u hv hu ne av au).2⟩
  · exact ⟨u,hu,⟨_,pos.le,au⟩,d.2⟩

/- A chord from a maximum-projection point with nonnegative perpendicular
   contribution cannot be as short as the distance to the chosen pin. -/
private lemma shortChord {a b x y z : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hxa : x < a)
    (cap : a+2*x ≤ 3*b) (hy : y < b) (hz : z ≤ x)
    (eq : 2*y=b-a+2*x)
    (g : (b*z-x*y)^2 = (a*b-x^2)*(b*b-y^2)) :
    b*z-x*y < 0 := by
  by_contra! hn
  have top : b*z-x*y ≤ x*(b-y) := by nlinarith [mul_le_mul_of_nonneg_left hz hb.le]
  have est := pow_le_pow_left₀ hn top 2
  rw [g] at est
  have low : 2*x ≤ b+y := by linarith
  have high : 2*x^2 < a*(b+y) := by
    have := mul_lt_mul_of_pos_left hxa hx
    have := mul_le_mul_of_nonneg_left low ha.le
    nlinarith
  have impossible := mul_pos (mul_pos hb (sub_pos.mpr hy)) (sub_pos.mpr high)
  linarith only [est,show 0 < b*(b-y)*(a*(b+y)-2*x^2) from impossible,
    show (a*b-x^2)*(b*b-y^2) - (x*(b-y))^2 = b*(b-y)*(a*(b+y)-2*x^2) by ring]

private lemma Scene.maximum (h : Scene p S b) {v} (hv : v ∉ S)
    {α : ℝ} (ha : 0 ≤ α) (ea : ∑ i ∈ S, p i = α • p v) :
    ∃ j ∈ S, 0 < ⟪p v,p j⟫ ∧ ∀ i ∈ S, ⟪p v,p i⟫ ≤ ⟪p v,p j⟫ := by
  obtain ⟨j,hj,hmax⟩ := S.exists_max_image (fun i => ⟪p v,p i⟫) h.ne
  refine ⟨j,hj,?_,hmax⟩
  by_contra! hn
  have nonpos (i) (hi : i ∈ S) := (hmax i hi).trans hn
  have total : 0 ≤ ∑ i ∈ S, ⟪p v,p i⟫ := by
    rw [← inner_sum,ea,real_inner_smul_right]
    exact mul_nonneg ha (sqpos (h.outNZ hv)).le
  have zero (i) (hi : i ∈ S) : ⟪p v,p i⟫ = 0 := by
    by_contra ne
    have bad : ∑ l ∈ S, ⟪p v,p l⟫ < ∑ _i ∈ S, (0:ℝ) :=
      sum_lt_sum nonpos ⟨i,hi,lt_of_le_of_ne (nonpos i hi) ne⟩
    simp only [sum_const_zero] at bad
    exact total.not_gt bad
  have mem (i) (hi : i ∈ S) : dist (p v) (p i) = dist (p v) (p j) := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [expand,expand,zero _ hi,zero _ hj,h.circle _ hi,h.circle _ hj]
  have le := h.fiber (h.outNZ hv) S Subset.rfl (dist (p v) (p j))
  rw [filter_true_of_mem mem] at le
  have := h.size
  have := h.big
  omega

private theorem Scene.impossible (h : Scene p S b) : False := by
  obtain ⟨v,hv,⟨α,hα,ea⟩,cap⟩ := h.choose
  obtain ⟨j,hj,pos,mx⟩ := h.maximum hv hα ea
  have short (t) (ht : t ∈ S) (tj : t ≠ j) (e : dist (p j) (p t) = dist (p j) (p v)) :
      ⟪p v,D (p j) (p t)⟫ < 0 := by
    have lt := chord (h.inj.ne tj.symm) ((h.circle _ ht).trans (h.circle _ hj).symm)
    rw [h.circle _ hj] at lt
    have eq := congrArg (fun r : ℝ => r^2) (e.trans (dist_comm _ _))
    rw [expand,expand,h.circle _ hj,h.circle _ ht] at eq
    have g := gram (p v) (p j) (p t)
    rw [h.circle _ hj,h.circle _ ht] at g
    rw [D,inner_sub_right,real_inner_smul_right,real_inner_smul_right,h.circle _ hj,
      mul_comm ⟪p j,p t⟫]
    exact shortChord (sqpos (h.outNZ hv)) h.pos pos (h.exposed hv j hj)
      (cap _ hj) lt (mx _ ht) (by linarith) g
  obtain ⟨a,ha,defect,mate⟩ := h.defect hj
  obtain ⟨t,ht,tj,e⟩ := h.copy j hj v hv
  have neg := short t ht tj e
  by_cases at' : t = a
  · subst t
    rw [← defect,ea,D,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_smul_right,real_inner_smul_right,real_inner_comm (p v) (p j)] at neg
    have l := real_inner_mul_inner_self_le (p v) (p j)
    unfold sqn at neg
    nlinarith [mul_le_mul_of_nonneg_left l hα]
  · obtain ⟨k,hk,kt,ek⟩ := mate t (mem_erase.mpr ⟨tj,ht⟩) at'
    have ks := mem_of_mem_erase hk
    have other := short k ks (mem_erase.mp hk).1 (ek.trans e)
    have eq := h.cancel (p j) ks ht kt ek
    have z := congrArg (fun x => ⟪p v,x⟫) eq
    rw [inner_add_right,inner_zero_right] at z
    linarith

/- In the four-point case each row would be constant. The three vectors
   from the first vertex would then have a nonsingular Gram matrix. -/
private lemma four (p : Fin 4 → V) (hi : Function.Injective p)
    (hb : ∀ v, (radii p v).card < 2) : False := by
  have same (i j k : Fin 4) (hj : j ≠ i) (hk : k ≠ i) :
      dist (p i) (p j) = dist (p i) (p k) := by
    have one : (radii p i).card ≤ 1 := by have := hb i;omega
    exact card_le_one.mp one _ (mem_image_of_mem (fun a => dist (p i) (p a)) (mem_erase.mpr ⟨hj,mem_univ _⟩))
      _ (mem_image_of_mem (fun a => dist (p i) (p a)) (mem_erase.mpr ⟨hk,mem_univ _⟩))
  let x := fun i => p i - p 0
  let a := dist (p 0) (p 1) ^ 2
  have pos : 0 < a := pow_pos (dist_pos.mpr (hi.ne (by decide))) _
  have diag (i : Fin 4) (h : i ≠ 0) : sqn (x i) = a := by
    rw [sqn,real_inner_self_eq_norm_sq]
    unfold a x
    rw [← dist_eq_norm,dist_comm,same 0 i 1 h (by decide)]
  have off (i j : Fin 4) (h : i ≠ 0) (k : j ≠ 0) (hne : j ≠ i) : ⟪x i,x j⟫ = a/2 := by
    have e : dist (x i) (x j) ^ 2 = a := by
      unfold x a
      rw [dist_sub_right,same i j 0 hne h.symm,dist_comm,same 0 i 1 h (by decide)]
    rw [expand,diag i h,diag j k] at e
    linarith
  have g := gram (x 1) (x 2) (x 3)
  rw [diag 1 (by decide),diag 2 (by decide),diag 3 (by decide),
    off 1 3 (by decide) (by decide) (by decide),off 1 2 (by decide) (by decide) (by decide),
    off 2 3 (by decide) (by decide) (by decide)] at g
  have zero : a^4 = 0 := by linear_combination -2 * g
  exact (pow_ne_zero 4 pos.ne') zero

end PinnedCore

open PinnedCore
theorem OMA.solution : OMA.R_Erdos982_erdos_982_R3.H1 := by
  intro m hm p hi hp S c r core _ copy
  obtain ⟨size,hr,on⟩ := core
  by_contra! fail
  have bad (v) : (radii p v).card < m := by
    unfold radii
    rw [OMA.R_Erdos982_erdos_982_R3.all_images]
    exact fail v
  have big : 3 ≤ m := by
    by_contra! small
    have eq : m = 2 := by omega
    subst m
    exact four p hi bad
  let z := fun i => p i - c
  have he (i j) : dist (z i) (z j) = dist (p i) (p j) := dist_sub_right _ _ _
  apply Scene.impossible (p := z) (S := S) (b := r^2)
  refine ⟨fun _ _ h => hi (sub_left_inj.mp h),?_,big,size,pow_pos hr _,?_,?_,?_⟩
  · intro i
    obtain ⟨L,h⟩ := support (by omega) p hp i
    refine ⟨L,fun j hj => ?_⟩
    simpa only [z,map_sub,sub_lt_sub_iff_right] using h j hj
  · intro i h
    rw [sqn,real_inner_self_eq_norm_sq,← on i h,dist_eq_norm]
  · intro v
    simpa only [radii,he] using bad v
  · intro i hi v hv
    obtain ⟨t,ht,ne,e⟩ := copy i hi v hv
    exact ⟨t,ht,ne,by rw [he,he,e]⟩

end
