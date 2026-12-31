import OMAReductions.R_mse_100293_c2_R1_H2_R1

-- Credit: @Dirac-sea1
-- Source: https://math.stackexchange.com/questions/100293/tiling-with-polyominos
-- Parent formalization by @Genbox, R1 by @minimumnz. Apache-2.0.
-- Background on dilation, decomposition and the scalar problem:
-- https://arxiv.org/abs/2010.03254 and https://arxiv.org/abs/2505.06757 ,
-- Greenfeld and Tao. Some elementary shift and lattice lemmas shared with
-- my proof of mse-100293-c2.R1.H1, which is not an import or dependency.
--
-- New simultaneous argument for finite binary exact-one systems.
-- The relevant result is exact_periodic, applied below to four columns.
-- Use a minimal subsystem under the chosen sublattice, but take directional
-- means along the original periods. Nonperiodic polynomial phases in a
-- probability row confine its support to two entries. Recover binary
-- endpoints by minimal recurrence. Replace complementary pairs using
-- translation orbits, then repeat compatible boundary profiles on strips.
-- A single exact cover equation alone need not supply separate affine
-- relations. The high-complexity hypothesis and the root remain open.

open OMA.S_mse_100293_c2 Finset Function
namespace LatticeCover

/-! Shift operators, polynomial differences and lattice arithmetic. -/

abbrev G := ℤ × ℤ

section Prime

variable {p : ℕ} [Fact p.Prime]

abbrev Ops (p : ℕ) := Module.End (ZMod p) (G → ZMod p)

def shiftOp (p : ℕ) (v : G) : Ops p where
  toFun f x := f (x - v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fact p.Prime] in
lemma shift_pow (v : G) (n : ℕ) :
    (shiftOp p v)^n = shiftOp p (n • v) := by
  induction n with
  | zero =>
    rw [pow_zero, zero_smul]
    ext f x
    exact congrArg f (sub_zero x).symm
  | succ n ih =>
    rw [pow_succ,ih,succ_nsmul]
    ext f x
    exact congrArg f (sub_sub x (n • v) v)

end Prime

def east : G := (1,0)
def north : G := (0,1)

section Difference

variable {A : Type} [AddCommGroup A]

def diff (f : G → A) (v : G) : G → A := fun x => f (x + v) - f x

def Low : ℕ → (G → A) → Prop
  | 0, f => ∀ x y, f x = f y
  | k+1, f => ∀ v, Low k (diff f v)

def Uniform (f : G → A) (m : ℕ) : Prop := ∀ v, Periodic f (m • v)

end Difference

/-! Determinants and a few common lattice multiples. -/

def wedge (a b : G) : ℤ := a.1*b.2 - a.2*b.1

lemma rev_wedge (a b : G) : wedge b a = -wedge a b := by unfold wedge; ring

lemma wedge_self (a : G) : wedge a a = 0 := by unfold wedge; ring

lemma wedge_trans {a b c : G} (hb : b ≠ 0) (ab : wedge a b = 0) (bc : wedge b c = 0) :
    wedge a c = 0 := by
  have eq1 : b.1 * wedge a c = a.1 * wedge b c + c.1 * wedge a b := by unfold wedge; ring
  have eq2 : b.2 * wedge a c = a.2 * wedge b c + c.2 * wedge a b := by unfold wedge; ring
  by_contra ne
  rw [ab,bc] at eq1 eq2
  simp only [mul_zero,add_zero,mul_eq_zero,ne,or_false] at eq1 eq2
  exact hb (Prod.ext eq1 eq2)

lemma along {a b : G} (h : wedge a b = 0) (i : ℕ) :
    wedge a (i • b) = 0 := by
  have eq : wedge a (i • b) = (i : ℤ) * wedge a b := by
    simp only [wedge, Prod.smul_fst, Prod.smul_snd]
    simp only [nsmul_eq_mul]
    ring
  rw [eq,h,mul_zero]

lemma nonzero_scale {n : ℕ} (hn : 0 < n) {v : G} (hv : v ≠ 0) : n • v ≠ 0 := by
  intro eq
  have nz : (n : ℤ) ≠ 0 := by omega
  have h1 := congrArg Prod.fst eq
  have h2 := congrArg Prod.snd eq
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_zero, Prod.snd_zero] at h1 h2
  simp only [nsmul_eq_mul, mul_eq_zero,nz,false_or] at h1 h2
  exact hv (Prod.ext h1 h2)

lemma multiples (S : Finset ℤ) :
    ∃ k : ℕ, 0 < k ∧ ∀ z ∈ S, z ≠ 0 → z ∣ (k : ℤ) := by
  let k := (S.sup Int.natAbs).factorial
  refine ⟨k,Nat.factorial_pos _,?_⟩
  intro z hz nz
  have h : z.natAbs ∣ k := Nat.dvd_factorial (Int.natAbs_pos.mpr nz) (le_sup hz)
  exact dvd_trans Int.dvd_natAbs_self (Int.natCast_dvd_natCast.mpr h)

/-- Pick a common multiple of the coordinate contents of the vectors. -/
lemma line_multiples (D : Finset G) :
    ∃ n : ℕ, 0 < n ∧ ∀ v ∈ D, v ≠ 0 → ∀ z, wedge v z = 0 → ∃ t : ℤ, n • z = t • v := by
  obtain ⟨n,hn,h⟩ := multiples (D.image Prod.fst ∪ D.image Prod.snd)
  refine ⟨n,hn,?_⟩
  intro v hv nz z par
  rw [← Nat.cast_smul_eq_nsmul ℤ n]
  unfold wedge at par
  by_cases vx : v.1 = 0
  · have vy : v.2 ≠ 0 := fun hy => nz (Prod.ext vx hy)
    obtain ⟨r,hr⟩ := h _ (mem_union_right _ (mem_image_of_mem Prod.snd hv)) vy
    refine ⟨r * z.2,?_⟩
    rw [hr]
    ext <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    · linear_combination -r * par
    · ring
  · obtain ⟨r,hr⟩ := h _ (mem_union_left _ (mem_image_of_mem Prod.fst hv)) vx
    refine ⟨r * z.1,?_⟩
    rw [hr]
    ext <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    · ring
    · linear_combination r * par

def Spans (n : ℕ) (v w : G) : Prop := ∀ z : G, ∃ i j : ℤ, n • z = i • v + j • w

lemma cross_multiples (D E : Finset G) (r : ℕ) (hr : 0 < r) :
    ∃ n : ℕ, 0 < n ∧ r ∣ n ∧ ∀ v ∈ D, ∀ w ∈ E, wedge v w ≠ 0 → Spans n v w := by
  obtain ⟨k,hk,h⟩ := multiples ((D ×ˢ E).image (fun p => wedge p.1 p.2))
  refine ⟨r*k,Nat.mul_pos hr hk,dvd_mul_right _ _,?_⟩
  intro v hv w hw nz z
  obtain ⟨t,ht⟩ := h _ (mem_image_of_mem (fun p : G × G => wedge p.1 p.2)
    (show (v,w) ∈ D ×ˢ E from mem_product.mpr ⟨hv,hw⟩)) nz
  refine ⟨r*t*wedge z w,r*t*wedge v z,?_⟩
  rw [← Nat.cast_smul_eq_nsmul ℤ (r*k),Nat.cast_mul,ht]
  ext <;> simp only [wedge, Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,
    smul_eq_mul] <;> ring

/-- A residue class, without choosing representatives. -/
def InClass (n : ℕ) (r x : G) := ∃ z : G, x = r+n • z

lemma by_class {n : ℕ} {r x y : G} (hr : InClass n r x) (hy : InClass n r y) :
    ∃ z : G, y = x + n • z := by
  obtain ⟨u,rfl⟩ := hr
  obtain ⟨v,rfl⟩ := hy
  exact ⟨v-u,by rw [smul_sub]; abel⟩

lemma class_add {n : ℕ} {r x : G} (h : InClass n r x) (z : G) : InClass n r (x+n • z) := by
  obtain ⟨t,rfl⟩ := h
  exact ⟨t+z,by rw [smul_add,add_assoc]⟩

lemma class_self (n : ℕ) (x : G) : InClass n x x := ⟨0,by simp⟩

noncomputable def reps (n : ℕ) : Finset G := Ico (0 : ℤ) n ×ˢ Ico (0 : ℤ) n

lemma representative {n : ℕ} (hn : 0 < n) (x : G) :
    ∃ r ∈ reps n, InClass n r x := by
  have pos : 0 < (n : ℤ) := by omega
  refine ⟨(x.1 % n, x.2 % n),mem_product.mpr
    ⟨mem_Ico.mpr ⟨Int.emod_nonneg _ pos.ne',Int.emod_lt_of_pos _ pos⟩,
      mem_Ico.mpr ⟨Int.emod_nonneg _ pos.ne',Int.emod_lt_of_pos _ pos⟩⟩,
    (x.1 / n, x.2 / n),?_⟩
  ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd]
  · exact (Int.emod_add_mul_ediv _ _).symm
  · exact (Int.emod_add_mul_ediv _ _).symm

def bit (a : G → Bool) (x : G) : ℝ := if a x then 1 else 0

lemma diff_per {A : Type} [AddCommGroup A] {f : G → A} {h : G}
    (p : Periodic f h) (u : G) : Periodic (diff f u) h := by
  intro x
  unfold diff
  rw [add_right_comm x h u, p _,p x]

noncomputable def circle : ℝ →+ AddCircle (1 : ℝ) where
  toFun x := x
  map_zero' := rfl
  map_add' := AddCircle.coe_add _

lemma circle_one : circle 1 = 0 := AddCircle.coe_period _

lemma circle_inj {x y : ℝ} (hx : 0 ≤ x) (hx' : x < 1) (hy : 0 ≤ y) (hy' : y < 1)
    (eq : circle x = circle y) : x = y := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (p:=(1:ℝ)) (a:=0)
    ⟨hx,by simpa using hx'⟩ ⟨hy,by simpa using hy'⟩).mp eq

section EAction

/-! Elementary dynamics of the shift. -/

open Set Filter Topology

section Shift

variable {A B : Type}

def move (x : G) (f : G → A) : G → A := fun z => f (z+x)

lemma move_add (x y : G) (f : G → A) : move x (move y f) = move (x+y) f := by
  funext z
  simp only [move,add_assoc]

lemma move_zero (f : G → A) : move 0 f = f := by funext x; simp [move]

def Stable (S : Set (G → A)) : Prop := ∀ x, ∀ f ∈ S, move x f ∈ S

variable [TopologicalSpace A] [TopologicalSpace B]

def hull (f : G → A) : Set (G → A) := closure (Set.range fun x => move x f)

lemma cont_move (x : G) : Continuous (move (A:=A) x) :=
  continuous_pi fun z => continuous_apply (z+x)

lemma hull_closed (f : G → A) : IsClosed (hull f) := isClosed_closure

lemma mem_hull (f : G → A) : f ∈ hull f :=
  subset_closure (show f ∈ Set.range (fun x => move x f) from ⟨0,move_zero f⟩)

lemma move_hull (f : G → A) (x : G) : move x f ∈ hull f := subset_closure (Set.mem_range_self _)

lemma hull_small {S : Set (G → A)} (hs : Stable S) (cl : IsClosed S) {f : G → A}
    (hm : f ∈ S) : hull f ⊆ S :=
  closure_minimal (Set.range_subset_iff.mpr fun x => hs x _ hm) cl

lemma hull_map {T : (G → A) → (G → B)} (c : Continuous T)
    (eq : ∀ x f, T (move x f) = move x (T f)) {f g : G → A} (h : g ∈ hull f) :
    T g ∈ hull (T f) := by
  have sub : hull f ⊆ T ⁻¹' hull (T f) := by
    refine closure_minimal (Set.range_subset_iff.mpr fun x => ?_)
      ((hull_closed _).preimage c)
    exact mem_preimage.mpr ((eq x f).symm ▸ move_hull (T f) x)
  exact sub h

lemma hull_stable (f : G → A) : Stable (hull f) := by
  intro x g hg
  have c : Continuous (move (A:=A) x) := cont_move _
  refine (show hull f ⊆ move x ⁻¹' hull f from ?_) hg
  refine closure_minimal (Set.range_subset_iff.mpr fun y => ?_)
    ((hull_closed f).preimage c)
  exact mem_preimage.mpr (by rw [move_add]; apply move_hull)

def Mini (S : Set (G → A)) : Prop :=
  S.Nonempty ∧ IsCompact S ∧ Stable S ∧
  ∀ T ⊆ S, T.Nonempty → IsClosed T → Stable T → S ⊆ T

lemma mini_exists [T2Space A] {S : Set (G → A)} (ne : S.Nonempty)
    (cmp : IsCompact S) (st : Stable S) : ∃ T ⊆ S, Mini T := by
  let Z := {T : Set (G → A) | T.Nonempty ∧ IsCompact T ∧ Stable T}
  have hs : S ∈ Z := ⟨ne,cmp,st⟩
  have chain : ∀ c ⊆ Z, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ l ∈ Z, ∀ s ∈ c, l ⊆ s := by
    intro c hc lin hne
    let I := ⋂ i : ↥c, i.val
    have aux (i : ↥c) : i.val.Nonempty ∧ IsCompact i.val ∧ Stable i.val := hc i.property
    have sub (i : ↥c) : I ⊆ i.val := iInter_subset _ i
    have both : Directed (· ⊇ ·) (fun i : ↥c => i.val) := by
      intro i j
      by_cases eq : i.val = j.val
      · exact ⟨i,le_rfl,eq.le⟩
      rcases lin i.property j.property eq with le|le
      · exact ⟨i,le_rfl,le⟩
      · exact ⟨j,le,le_rfl⟩
    have cmps (i : ↥c) := (aux i).2.1
    have cls (i : ↥c) := (cmps i).isClosed
    obtain ⟨v,hv⟩ := hne
    have : Nonempty ↥c := ⟨⟨v,hv⟩⟩
    have ok : I.Nonempty :=
      IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _ both
        (fun i => (aux i).1) cmps cls
    refine ⟨I,⟨ok,(cmps ⟨v,hv⟩).of_isClosed_subset (isClosed_iInter cls) (sub _),?_⟩,
      fun i hi => sub ⟨i,hi⟩⟩
    exact fun x f hf => Set.mem_iInter.mpr fun i => (aux i).2.2 x f (sub i hf)
  obtain ⟨T,small,mt⟩ := zorn_superset_nonempty Z chain S hs
  have hT : T.Nonempty ∧ IsCompact T ∧ Stable T := mt.1
  refine ⟨T,small,hT.1,hT.2.1,hT.2.2,?_⟩
  intro R sr rn cl rs
  exact mt.2 ⟨rn,hT.2.1.of_isClosed_subset cl sr,rs⟩ sr

lemma Mini.hull_eq [T2Space A] {S : Set (G → A)} (m : Mini S)
    {f : G → A} (h : f ∈ S) : hull f = S := by
  have sub := hull_small m.2.2.1 m.2.1.isClosed h
  exact Set.Subset.antisymm sub
    (m.2.2.2 _ sub ⟨f,mem_hull _⟩ (hull_closed _) (hull_stable _))

lemma Mini.factor [T2Space A] {S : Set (G → A)} (m : Mini S) {T : (G → A) → (G → B)}
    (c : Continuous T) (eq : ∀ x f, T (move x f) = move x (T f)) : Mini (T '' S) := by
  refine ⟨m.1.image _,m.2.1.image c,?_,?_⟩
  · rintro x _ ⟨f,hf,rfl⟩
    exact ⟨_,m.2.2.1 x f hf,eq x f⟩
  · intro U sub ne cl st
    obtain ⟨g,hg⟩ := ne
    obtain ⟨f,hf,rfl⟩ := sub hg
    have pre : S ⊆ S ∩ T ⁻¹' U := by
      refine m.2.2.2 _ inter_subset_left ⟨f,hf,hg⟩ ?_ ?_
      · exact m.2.1.isClosed.inter (cl.preimage c)
      · rintro x y ⟨hy,hn⟩
        exact ⟨m.2.2.1 x y hy,mem_preimage.mpr (by rw [eq]; exact st x _ hn)⟩
    exact Set.image_subset_iff.mpr fun y hy => (pre hy).2

end Shift

end EAction

section ETorsion

/-! Small nonzero steps in a circle and powers of a shift. -/

open Filter Topology

abbrev C := AddCircle (1 : ℝ)

lemma circle_cont : Continuous circle := AddCircle.continuous_mk' _

lemma circle_repr (u : C) : ∃ x : ℝ, circle x = u := by
  exact QuotientAddGroup.mk'_surjective _ u

lemma circle_tiny (u : C) : ∃ x : ℝ, circle x = u ∧ |x| = ‖u‖ := by
  obtain ⟨s,rfl⟩ := circle_repr u
  refine ⟨s - ↑(round s), ?_,?_⟩
  · rw [map_sub, (show circle ↑(round s) = 0 from (AddCircle.coe_eq_zero_iff _).mpr
      ⟨round s,by simp⟩),sub_zero]
  · change _ = ‖(s : C)‖
    rw [AddCircle.norm_eq]
    simp

lemma circle_unit (u : C) : ∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧ circle x = u := by
  obtain ⟨s,rfl⟩ := circle_repr u
  refine ⟨Int.fract s,Int.fract_nonneg _,Int.fract_lt_one _,?_⟩
  rw [Int.fract, map_sub, (show circle ↑⌊s⌋ = 0 from
    (AddCircle.coe_eq_zero_iff _).mpr ⟨⌊s⌋,by simp⟩),sub_zero]

lemma circle_unique {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 < y) (hy' : y < 1)
    (eq : circle x = circle y) : x = y := by
  have lt : x < 1 := by
    by_contra! h
    rw [le_antisymm hx' h,circle_one] at eq
    have : y = 0 := circle_inj hy.le hy' le_rfl zero_lt_one (by rw [← eq,map_zero])
    exact hy.ne' this
  exact circle_inj hx lt hy.le hy' eq

lemma real_approx {x : ℝ} (nz : x ≠ 0) (y : ℝ) : ∃ n : ℤ, |n*x-y| ≤ |x| := by
  let n := ⌊y/x⌋
  refine ⟨n,?_⟩
  have eq : (n : ℝ)*x-y = ((n : ℝ)-y/x)*x := by
    rw [sub_mul,div_mul_cancel₀ _ nz]
  rw [eq,abs_mul]
  apply mul_le_of_le_one_left (abs_nonneg _)
  have low : (n : ℝ) ≤ y/x := Int.floor_le _
  have high : y/x < (n : ℝ)+1 := Int.lt_floor_add_one _
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma shear (d a : ℕ → C) (nz : ∀ j, d j ≠ 0) (hd : Tendsto d atTop (𝓝 0)) (u : C) :
    ∃ n : ℕ → ℤ, Tendsto (fun j => a j + n j • d j) atTop (𝓝 u) := by
  choose x hx eq using fun j => circle_tiny (d j)
  choose y hy using fun j => circle_repr (u-a j)
  have hnx (j : ℕ) : x j ≠ 0 := by
    intro z
    exact nz j (by rw [← hx,z,map_zero])
  choose n hn using fun j => real_approx (hnx j) (y j)
  have small : Tendsto (fun j => (n j : ℝ)*x j-y j) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun j => ‖d j‖) atTop (𝓝 0) by simpa using hd.norm)
      (fun _ => abs_nonneg _)
    exact fun j => (hn j).trans_eq (eq j)
  refine ⟨n,?_⟩
  have cc := (circle_cont.tendsto _).comp small
  rw [map_zero] at cc
  have eg : (fun j => a j + n j • d j) =
      (fun j => circle ((n j : ℝ)*x j-y j) + u) := by
    funext j
    rw [map_sub,hy,← zsmul_eq_mul,map_zsmul,hx]
    abel
  rw [eg]
  simpa only [Function.comp_def,zero_add] using cc.add_const u

lemma smul_step {A : Type} [AddCommGroup A] {f : G → A} {d : G} {c : A}
    (e : ∀ x, f (x+d) = f x+c) (n : ℤ) (x : G) :
    f (x+n • d) = f x+n • c := by
  induction n using Int.induction_on with
  | zero => simp
  | succ i hi =>
    rw [add_smul,one_smul,← add_assoc,e,hi,add_smul,one_smul,add_assoc]
  | pred i hi =>
    rw [sub_smul,one_smul,sub_smul,one_smul]
    have hh := e (x+(-(i:ℤ) • d-d))
    rw [add_assoc,sub_add_cancel,hi] at hh
    rw [← add_sub_assoc (f x),hh]
    abel

end ETorsion

section EStab

/-! Constant translations preserving a minimal family of phase tuples. -/

open Set Filter Topology

section Stab

variable {I : Type} {S : Set (G → I → C)}

def offsets (S : Set (G → I → C)) : Set (I → C) :=
  {d | ∃ f ∈ S, (fun x => f x + d) ∈ S}

lemma Mini.shift (m : Mini S) {d : I → C} (hd : d ∈ offsets S) {f : G → I → C}
    (hf : f ∈ S) : (fun x => f x + d) ∈ S := by
  obtain ⟨g,hg,h⟩ := hd
  let T := fun (p : G → I → C) (x : G) => p x + d
  have c : Continuous T := continuous_pi fun x => (continuous_apply x).add continuous_const
  have e : ∀ x p, T (move x p) = move x (T p) := fun _ _ => rfl
  rw [← m.hull_eq hg] at hf
  have r := hull_map c e hf
  rw [m.hull_eq h] at r
  exact r

lemma Mini.offsets_closed (m : Mini S) : IsClosed (offsets S) := by
  obtain ⟨f,hf⟩ := m.1
  let T := fun (d : I → C) x => f x + d
  have c : Continuous T := continuous_pi fun _ => continuous_const.add continuous_id'
  have eq : offsets S = T ⁻¹' S := by
    ext d
    exact ⟨fun hd => m.shift hd hf,fun h => ⟨f,hf,h⟩⟩
  rw [eq]
  exact m.2.1.isClosed.preimage c

lemma offsets_neg {d : I → C} (hd : d ∈ offsets S) : -d ∈ offsets S := by
  obtain ⟨f,hf,h⟩ := hd
  exact ⟨_,h,by simpa using hf⟩

def Mini.group (m : Mini S) : AddSubgroup (I → C) where
  carrier := offsets S
  zero_mem' := by
    obtain ⟨f,hf⟩ := m.1
    exact ⟨_,hf,by simpa using hf⟩
  add_mem' := by
    intro a b ha hb
    obtain ⟨f,hf,h⟩ := ha
    exact ⟨_,hf,by simpa only [add_assoc] using m.shift hb h⟩
  neg_mem' := offsets_neg

end Stab

lemma circle_infinite : Infinite C := by
  let S := Set.Ico (0:ℝ) 1
  have : Infinite ↥S := Set.infinite_coe_iff.mpr (Set.Ico_infinite zero_lt_one)
  exact Infinite.of_injective (fun x : ↥S => circle x.val) fun x y eq =>
    Subtype.ext (circle_inj x.property.1 x.property.2 y.property.1 y.property.2 eq)

section Projection

variable {I : Type} [Fintype I] {S : Set (G → I → C)}

lemma Mini.tiny (m : Mini S) (inf : (offsets S).Infinite) :
    ∃ i : I, ∃ d : ℕ → I → C,
      (∀ n, d n ∈ offsets S) ∧ (∀ n, d n i ≠ 0) ∧ Tendsto d atTop (𝓝 0) := by
  let P := fun i : I => (fun v : I → C => v i) '' offsets S
  have s : ∃ i, (P i).Infinite := by
    by_contra! h
    exact inf ((Set.Finite.pi' (t:=P) h).subset fun v hv i => ⟨v,hv,rfl⟩)
  obtain ⟨i,hi⟩ := s
  let e := Set.Infinite.natEmbedding (P i) hi
  have term (j) : ∃ a ∈ offsets S, a i = (e j).val := (e j).property
  choose a ha h using term
  obtain ⟨v,φ,t,hφ⟩ := CompactSpace.tendsto_subseq a
  refine ⟨i,fun n => a (φ (n+1)) - a (φ n),?_,?_,?_⟩
  · exact fun n => m.group.sub_mem (ha _) (ha _)
  · intro n
    change a (φ (n+1)) i - a (φ n) i ≠ 0
    rw [sub_ne_zero]
    intro eq
    have he : φ (n+1) = φ n := e.injective (Subtype.ext
      ((h _).symm.trans (eq.trans (h _))))
    exact (t (Nat.lt_succ_self n)).ne' he
  · simpa only [Function.comp_def,sub_self] using
      (hφ.comp (tendsto_add_atTop_nat 1)).sub hφ

lemma Mini.wide (m : Mini S) (inf : (offsets S).Infinite) :
    ∃ i : I, ∀ u : C, ∃ d ∈ offsets S, d i = u := by
  obtain ⟨i,d,hd,dn,lim⟩ := m.tiny inf
  refine ⟨i,fun u => ?_⟩
  obtain ⟨n,hn⟩ := shear (fun j => d j i) (fun _ => 0) dn (tendsto_pi_nhds.mp lim i) u
  let w := fun j => n j • d j
  have hw (j) : w j ∈ offsets S := m.group.zsmul_mem (hd j) (n j)
  obtain ⟨v,φ,t,hφ⟩ := CompactSpace.tendsto_subseq w
  refine ⟨v,m.offsets_closed.mem_of_tendsto hφ (.of_forall fun j => hw _),?_⟩
  exact tendsto_nhds_unique (tendsto_pi_nhds.mp hφ i) (by
    simpa only [Function.comp_def,w,Pi.smul_apply,zero_add] using hn.comp t.tendsto_atTop)

end Projection

end EStab

section EGradient

/-! The stabilizer of the derivative. -/

open Set Filter Topology

def axis (b : Bool) : G := if b then east else north

section Gradient

variable {I : Type}

def grad (f : G → I → C) (x : G) (j : Bool × I) : C :=
  f (x+axis j.1) j.2 - f x j.2

lemma grad_cont : Continuous (grad (I:=I)) :=
  by unfold grad; fun_prop

lemma grad_move (a : G) (f : G → I → C) : grad (move a f) = move a (grad f) := by
  funext x j
  simp only [grad,move,add_right_comm x a (axis j.1)]

lemma grad_eq {f g : G → I → C} (he : grad f = grad g) :
    g = fun x => f x + (g 0 - f 0) := by
  have p (b : Bool) : Periodic (g-f) (axis b) := by
    intro x
    funext i
    have eq := congrFun (congrFun he x) (b,i)
    simp only [grad] at eq
    simp only [Pi.sub_apply]
    rw [sub_eq_iff_eq_add.mp eq]
    abel
  funext x
  have ve : x = x.1 • axis true + x.2 • axis false := by
    ext <;> simp [axis,east,north]
  have q := ((p true).zsmul x.1).add_period ((p false).zsmul x.2) (0:G)
  rw [zero_add,← ve,Pi.sub_apply,Pi.sub_apply] at q
  exact (sub_eq_iff_eq_add.mp q).trans (add_comm _ _)

lemma low_pi {A : Type} [AddCommGroup A] {f : G → I → A} {k : ℕ} :
    Low k f ↔ ∀ i, Low k (fun x => f x i) := by
  induction k generalizing f with
  | zero =>
    exact ⟨fun h i x y => congrFun (h x y) i,fun h x y => funext fun i => h i x y⟩
  | succ k ih =>
    exact ⟨fun h i v => (ih.mp (h v)) i,fun h v => ih.mpr fun i => h i v⟩

lemma low_grad {f : G → I → C} {k : ℕ} (h : Low (k+1) f) : Low k (grad f) :=
  low_pi.mpr fun j => (low_pi.mp (h (axis j.1))) j.2

end Gradient

section ShiftGrad

variable {I : Type} [Fintype I] {S : Set (G → I → C)}

lemma Mini.grad_finite (m : Mini S) (fin : (offsets S).Finite) :
    (offsets (grad '' S)).Finite := by
  by_contra inf
  have mm := m.factor grad_cont grad_move
  obtain ⟨⟨b,i⟩,d,hd,dn,lim⟩ := mm.tiny inf
  obtain ⟨f,hf⟩ := m.1
  have term (j) : ∃ g ∈ S, grad g = fun x => grad f x + d j :=
    mm.shift (hd j) (show grad f ∈ grad '' S from ⟨f,hf,rfl⟩)
  choose g hg eg using term
  have : Infinite C := circle_infinite
  obtain ⟨u,hu⟩ := (fin.image (fun v => v i)).exists_notMem
  obtain ⟨n,hn⟩ := shear (fun j => d j (b,i)) (fun j => g j 0 i - f 0 i)
    dn (tendsto_pi_nhds.mp lim (b,i)) u
  let a := fun j => n j • axis b
  let F := fun j => move (a j) f
  let L := fun j => move (a j) (g j)
  have e (j) : L j 0 i - F j 0 i = (g j 0 i - f 0 i) + n j • d j (b,i) := by
    have step (x) :
        (g j (x+axis b) i - f (x+axis b) i) = (g j x i - f x i) + d j (b,i) := by
      have h := congrFun (congrFun (eg j) x) (b,i)
      change g j (x+axis b) i - g j x i = f (x+axis b) i - f x i + d j (b,i) at h
      rw [sub_eq_iff_eq_add.mp h]
      abel
    exact smul_step (f:=fun x => g j x i - f x i) step (n j) 0
  have both (j) : (F j,L j) ∈ S ×ˢ S := ⟨m.2.2.1 _ _ hf,m.2.2.1 _ _ (hg j)⟩
  obtain ⟨⟨r,s⟩,⟨hr,hs⟩,φ,t,hφ⟩ := (m.2.1.prod m.2.1).tendsto_subseq both
  have rf : Tendsto (F ∘ φ) atTop (𝓝 r) := (continuous_fst.tendsto _).comp hφ
  have sl : Tendsto (L ∘ φ) atTop (𝓝 s) := (continuous_snd.tendsto _).comp hφ
  have eq : grad r = grad s := by
    funext x
    have w := (tendsto_pi_nhds.mp ((grad_cont.tendsto _).comp sl) x).sub
      (tendsto_pi_nhds.mp ((grad_cont.tendsto _).comp rf) x)
    apply Eq.symm
    apply sub_eq_zero.mp
    apply tendsto_nhds_unique w
    simpa only [comp_def,L,F,grad_move,eg,move,add_sub_cancel_left]
      using lim.comp t.tendsto_atTop
  have v : s 0 - r 0 ∈ offsets S := ⟨r,hr,by rw [← grad_eq eq]; exact hs⟩
  apply hu
  refine ⟨_,v,?_⟩
  have z := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp sl 0) i).sub
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp rf 0) i)
  exact tendsto_nhds_unique z (by
    simpa only [comp_def,e] using hn.comp t.tendsto_atTop)

end ShiftGrad

end EGradient

section EPeriod

/-! Finite constant stabilizer forces full periodicity for polynomial phase tuples. -/

open Set

section MiniPer

variable {I : Type} {S : Set (G → I → C)} {f : G → I → C}

lemma Mini.grad_period (m : Mini S) (hf : f ∈ S) (fin : (offsets S).Finite)
    {v : G} (per : Periodic (grad f) v) : ∃ k : ℕ, 0 < k ∧ Periodic f (k • v) := by
  let d := fun n : ℕ => f (n • v) - f 0
  have eq (n : ℕ) : move (n • v) f = fun x => f x + d n := by
    have p : grad f = grad (move (n • v) f) := by
      rw [grad_move]
      exact funext fun x => (per.nsmul n x).symm
    simpa only [move,zero_add,d] using grad_eq p
  have map : Set.MapsTo d Set.univ (offsets S) := by
    intro n _
    exact ⟨f,hf,by rw [← eq]; exact m.2.2.1 _ _ hf⟩
  obtain ⟨n,_,l,_,ne,h⟩ :=
    (Set.infinite_univ (α:=ℕ)).exists_ne_map_eq_of_mapsTo map fin
  have aux (a b : ℕ) (ab : a < b) (e : d a = d b) :
      ∃ k : ℕ, 0 < k ∧ Periodic f (k • v) := by
    have hb : b = a + (b-a) := by omega
    refine ⟨b-a,by omega,?_⟩
    intro x
    have mb : move (b • v) f = move (a • v) f := by rw [eq,eq,e]
    have g := congrFun mb (x - a • v)
    change f (x-a • v + b • v) = f (x-a • v + a • v) at g
    rw [sub_add_cancel, hb, add_smul,← add_assoc,sub_add_cancel] at g
    exact g
  rcases ne.lt_or_gt with lt|lt
  · exact aux _ _ lt h
  · exact aux _ _ lt h.symm

lemma Mini.uniform [Fintype I] (m : Mini S) (hf : f ∈ S) (fin : (offsets S).Finite)
    {k : ℕ} (l : Low k f) : ∃ n : ℕ, 0 < n ∧ Uniform f n := by
  induction k generalizing I with
  | zero => exact ⟨1,by decide,fun _ x => l _ x⟩
  | succ k ih =>
    obtain ⟨n,hn,u⟩ := ih (m.factor grad_cont grad_move)
      ⟨f,hf,rfl⟩ (m.grad_finite fin) (low_grad l)
    obtain ⟨i,hi,he⟩ := m.grad_period hf fin (u east)
    obtain ⟨j,hj,hv⟩ := m.grad_period hf fin (u north)
    refine ⟨i*j*n,by positivity,?_⟩
    intro v
    have ve : v = v.1 • east + v.2 • north := by ext <;> simp [east,north]
    conv => rhs; rw [ve]
    rw [smul_add, smul_comm (i*j*n) v.1, smul_comm (i*j*n) v.2]
    have e : Periodic f ((i*j*n) • east) := by
      rw [mul_smul,mul_comm,mul_smul]
      exact he.nsmul j
    have w : Periodic f ((i*j*n) • north) := by
      rw [mul_smul,mul_smul]
      exact hv.nsmul i
    exact (e.zsmul _).add_period (w.zsmul _)

end MiniPer

end EPeriod

section ESimplex

/-! A subgroup of phase vectors lifted from the probability simplex
can vary in at most two entries. -/

open Set

section Simplex

variable {I : Type} [Fintype I]

def Normal (b : I → ℝ) : Prop := (∀ i, 0 ≤ b i) ∧ ∑ i, b i = 1

noncomputable def phase (b : I → ℝ) : I → C := fun i => circle (b i)

omit [Fintype I] in
lemma phase_cont : Continuous (phase (I:=I)) :=
  continuous_pi fun i => circle_cont.comp (continuous_apply i)

lemma Normal.le_one {b : I → ℝ} (h : Normal b) (i : I) : b i ≤ 1 := by
  exact (Finset.single_le_sum (f:=b) (fun j _ => h.1 j) (Finset.mem_univ i)).trans_eq h.2

lemma Normal.pair {b : I → ℝ} (h : Normal b) {i j : I} (ne : i ≠ j) :
    b i + b j ≤ 1 := by
  classical
  have t : ∑ k ∈ ({i,j} : Finset I), b k ≤ ∑ k, b k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => h.1 k)
  simpa [ne,h.2] using t

lemma Normal.phase_sum {b : I → ℝ} (h : Normal b) : ∑ i, phase b i = 0 := by
  unfold phase
  rw [← map_sum,h.2,circle_one]

lemma sum_to_one {x y : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) (y0 : 0 ≤ y) (y1 : y ≤ 1)
    (eq : circle y = -circle x) (ne : circle x ≠ 0) : x+y = 1 := by
  have lt : 0 < x := lt_of_le_of_ne x0 (fun h => ne (by rw [← h,map_zero]))
  have hi : x < 1 := lt_of_le_of_ne x1 (fun h => ne (by rw [h,circle_one]))
  have hy : y = 1 - x := circle_unique y0 y1 (by linarith) (by linarith)
    (by rw [map_sub,circle_one,zero_sub,eq])
  linarith

def Lifts (d : I → C) : Prop := ∃ b, Normal b ∧ phase b = d

lemma Lifts.no_three {d : I → C} (l : Lifts d) (r : Lifts (-d))
    {i j k : I} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (ni : d i ≠ 0) (nj : d j ≠ 0) : d k = 0 := by
  classical
  by_contra nk
  obtain ⟨b,hb,bp⟩ := l
  obtain ⟨c,hc,cp⟩ := r
  have eq (a : I) (n : d a ≠ 0) : b a + c a = 1 := by
    apply sum_to_one (hb.1 _) (hb.le_one _) (hc.1 _) (hc.le_one _)
    · change phase c a = -phase b a
      rw [bp,cp,Pi.neg_apply]
    · change phase b a ≠ 0
      rw [bp]
      exact n
  have t : ∑ a ∈ ({i,j,k} : Finset I), (b a + c a) ≤ ∑ a, (b a + c a) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun a _ _ => add_nonneg (hb.1 a) (hc.1 a))
  rw [sum_add_distrib (s:=Finset.univ),hb.2,hc.2] at t
  simp only [sum_insert (by simp [ij,ik] : i ∉ ({j,k} : Finset I)),
    sum_insert (by simp [jk] : j ∉ ({k} : Finset I)),sum_singleton,eq _ ni,eq _ nj,eq _ nk] at t
  linarith

end Simplex

section Two

variable {I : Type} [Fintype I]

lemma third_nonzero : circle (1/3) + circle (1/3) ≠ 0 := by
  rw [← map_add]
  intro h
  have eq : (1:ℝ)/3+1/3 = 0 := circle_inj (by norm_num) (by norm_num)
    le_rfl zero_lt_one (by rw [h,map_zero])
  norm_num at eq

lemma Lifts.sum_zero {d : I → C} (h : Lifts d) : ∑ i, d i = 0 := by
  obtain ⟨b,hb,rfl⟩ := h
  exact hb.phase_sum

lemma Lifts.pair {H : AddSubgroup (I → C)} (h : ∀ d ∈ H, Lifts d)
    (i : I) (wide : ∀ u : C, ∃ d ∈ H, d i = u) :
    ∃ j, j ≠ i ∧ ∀ v ∈ H, ∀ k, k ≠ i → k ≠ j → v k = 0 := by
  classical
  obtain ⟨d,hd,ed⟩ := wide (circle (1/3))
  have di : d i + d i ≠ 0 := by rw [ed]; exact third_nonzero
  have ni : d i ≠ 0 := fun hi => di (by rw [hi,add_zero])
  have ex : ∃ j, j ≠ i ∧ d j ≠ 0 := by
    by_contra! t
    apply ni
    rw [← Finset.sum_eq_single i (f:=d) (s:=Finset.univ)
      (fun j _ ne => t j ne) (by simp),(h d hd).sum_zero]
  obtain ⟨j,ji,nj⟩ := ex
  have bound {u : I → C} (hu : u ∈ H) {k : I} (ki : k ≠ i) (kj : k ≠ j) :
      u i ≠ 0 → u j ≠ 0 → u k = 0 :=
    (h u hu).no_three (h _ (H.neg_mem hu)) ji.symm ki.symm kj.symm
  have outside (k) (ki : k ≠ i) (kj : k ≠ j) : d k = 0 := bound hd ki kj ni nj
  have sum : d i + d j = 0 := by
    have s : ∑ k ∈ ({i,j} : Finset I), d k = ∑ k, d k :=
      sum_subset (Finset.subset_univ _) (fun k _ nk => outside k
        (by intro e; simp [e] at nk) (by intro e; simp [e] at nk))
    simpa [ji.symm,(h d hd).sum_zero] using s
  have dj : d j + d j ≠ 0 := by
    have t : d j = -d i := eq_neg_of_add_eq_zero_right sum
    rw [t,← neg_add,neg_ne_zero]
    exact di
  refine ⟨j,ji,fun v hv k ki kj => ?_⟩
  by_contra vk
  have p := bound (H.add_mem hd hv) ki kj
  have m := bound (H.sub_mem hd hv) ki kj
  simp only [Pi.add_apply,Pi.sub_apply,outside k ki kj,zero_add,zero_sub] at p m
  have bad {x y : C} (nz : x+x ≠ 0) (add : x+y = 0) (sub : x-y = 0) : False := by
    rw [← sub_eq_zero.mp sub] at add
    exact nz add
  by_cases vi : v i = 0
  · have a : d j + v j = 0 := by
      by_contra ne
      exact vk (p (by simpa [vi] using ni) ne)
    have b : d j - v j = 0 := by
      by_contra ne
      exact (neg_ne_zero.mpr vk) (m (by simpa [vi] using ni) ne)
    exact bad dj a b
  · have vj : v j = 0 := by
      by_contra ne
      exact vk (bound hv ki kj vi ne)
    have a : d i + v i = 0 := by
      by_contra ne
      exact vk (p ne (by simpa [vj] using nj))
    have b : d i - v i = 0 := by
      by_contra ne
      exact (neg_ne_zero.mpr vk) (m ne (by simpa [vj] using nj))
    exact bad di a b

end Two

end ESimplex

section ERow

/-! Polynomial phases of fractional exact-one rows. -/

open Set Filter Topology

section Sat

variable {I : Type} [Fintype I] {S : Set (G → I → C)}

lemma saturation {z : I → C} (cl : IsClosed (offsets S))
    (i : I) (wide : ∀ u : C, ∃ d ∈ offsets S, d i = u)
    (lift : ∀ d ∈ offsets S, Lifts (z+d)) : -z ∈ offsets S := by
  classical
  let ε := fun n : ℕ => 1/((↑(n+1) : ℝ)+1)
  have le (n : ℕ) : 0 < ε n ∧ ε n < 1 := by
    unfold ε
    exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by push_cast; linarith [(Nat.cast_nonneg (α:=ℝ) n)])⟩
  have lim : Tendsto ε atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
  choose d hd de using fun n => wide (circle (1-ε n) - z i)
  choose b hb eq using fun n => lift _ (hd n)
  have top (n : ℕ) : b n i = 1-ε n := by
    apply circle_unique ((hb n).1 i) ((hb n).le_one i)
      (sub_pos.mpr (le n).2) (sub_lt_self _ (le n).1)
    change phase (b n) i = _
    rw [eq,Pi.add_apply,de,add_sub_cancel]
  let v := fun k : I => if k = i then (1:ℝ) else 0
  have l : Tendsto b atTop (𝓝 v) := by
    apply tendsto_pi_nhds.mpr
    intro k
    by_cases ki : k = i
    · simpa only [ki,v,if_true,top,sub_zero] using
        (tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop)).sub lim
    · simp only [v,if_neg ki]
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
        (fun n => (hb n).1 k)
      intro n
      have p := (hb n).pair ki
      rw [top] at p
      linarith
  have pv : phase v = 0 := by
    funext k
    simp only [phase,v,Pi.zero_apply]
    split <;> simp [circle_one]
  have t := ((phase_cont.tendsto _).comp l).sub_const z
  rw [pv,zero_sub] at t
  apply cl.mem_of_tendsto t
  exact .of_forall fun n => by simpa only [comp_apply,eq,add_sub_cancel_left] using hd n

lemma Mini.simplex_cases (m : Mini S) (lift : ∀ f ∈ S, ∀ x : G, Lifts (f x))
    (inf : (offsets S).Infinite) :
    ∃ i j : I, j ≠ i ∧ (∀ u : C, ∃ d ∈ offsets S, d i = u) ∧
      ∀ f ∈ S, ∀ x k, k ≠ i → k ≠ j → f x k = 0 := by
  obtain ⟨i,w⟩ := m.wide inf
  have site (f) (hf : f ∈ S) (x) : f x ∈ offsets S := by
    have hn : -f x ∈ offsets S := saturation m.offsets_closed i w
      fun _ h => lift _ (m.shift h hf) x
    simpa using offsets_neg hn
  have ls : ∀ d ∈ m.group, Lifts d := by
    intro d hd
    obtain ⟨f,hf⟩ := m.1
    have r : d - f 0 ∈ offsets S := m.group.sub_mem hd (site f hf _)
    have t := lift _ (m.shift r hf) 0
    simpa only [add_sub_cancel] using t
  obtain ⟨j,ji,s⟩ := Lifts.pair ls i w
  exact ⟨i,j,ji,w,fun f hf x => s _ (site f hf x)⟩

end Sat

/-! A compact minimal family sees every open pattern within bounded distance. -/

open Set

section Visits

variable {A : Type} [TopologicalSpace A] [T2Space A] {S : Set (G → A)}

lemma Mini.visits (m : Mini S) {U : Set (G → A)} (op : IsOpen U)
    {g : G → A} (hg : g ∈ S) (ug : g ∈ U) :
    ∃ D : Finset G, ∀ f ∈ S, ∃ a ∈ D, move a f ∈ U := by
  let W : G → Set (G → A) := fun a => (move a) ⁻¹' U
  have ow (a : G) : IsOpen (W a) := op.preimage (cont_move a)
  have cov : S ⊆ ⋃ a, W a := by
    intro f hf
    by_contra h
    have c : hull f ⊆ Uᶜ := by
      refine closure_minimal (Set.range_subset_iff.mpr fun a => ?_) op.isClosed_compl
      exact fun hm => h (Set.mem_iUnion.mpr ⟨a,hm⟩)
    rw [m.hull_eq hf] at c
    exact c hg ug
  obtain ⟨D,hD⟩ := m.2.1.elim_finite_subcover W ow cov
  refine ⟨D,fun _ hf => ?_⟩
  obtain ⟨a,ha,p⟩ := Set.mem_iUnion₂.mp (hD hf)
  exact ⟨a,ha,p⟩

lemma Mini.pattern (m : Mini S) {U : Set (G → A)} (op : IsOpen U)
    {f : G → A} (hf : f ∈ S) (uf : f ∈ U) :
    ∃ D : Finset G, ∀ x : G, ∃ a ∈ D, move (x+a) f ∈ U := by
  obtain ⟨D,h⟩ := m.visits op hf uf
  refine ⟨D,fun x => ?_⟩
  obtain ⟨a,ha,hx⟩ := h _ (m.2.2.1 x _ hf)
  exact ⟨a,ha,by rw [add_comm,← move_add]; exact hx⟩

end Visits

section Fractional

variable {I : Type} [Fintype I] {S : Set (G → I → ℝ)}

noncomputable def phases (f : G → I → ℝ) : G → I → C := fun x => phase (f x)

omit [Fintype I] in
lemma phases_cont : Continuous (phases (I:=I)) :=
  continuous_pi fun x => phase_cont.comp (continuous_apply x)

lemma Mini.fractional (m : Mini S) (rows : ∀ f ∈ S, ∀ x : G, Normal (f x))
    {b : G → I → ℝ} (hb : b ∈ S) {k : ℕ} (pol : Low k (phases b))
    (nonper : ¬∃ n : ℕ, 0 < n ∧ Uniform (phases b) n) :
    ∃ i j : I, j ≠ i ∧ ∀ x a, a ≠ i → a ≠ j → b x a = 0 := by
  classical
  have eq : ∀ x (f : G → I → ℝ), phases (move x f) = move x (phases f) := fun _ _ => rfl
  have mm := m.factor phases_cont eq
  have lift : ∀ f ∈ phases '' S, ∀ x, Lifts (f x) := by
    rintro _ ⟨f,hf,rfl⟩ x
    exact ⟨f x,rows f hf x,rfl⟩
  have inf : (offsets (phases '' S)).Infinite :=
    fun fin => nonper (mm.uniform ⟨_,hb,rfl⟩ fin pol)
  obtain ⟨i,j,ji,wide,out⟩ := mm.simplex_cases lift inf
  refine ⟨i,j,ji,fun x a ai aj => ?_⟩
  have bin (f) (hf : f ∈ S) (y : G) (pos : 0 < f y a) : f y a = 1 := by
    have z : circle (f y a) = 0 := out (phases f) ⟨f,hf,rfl⟩ y a ai aj
    by_contra ne
    have lt := lt_of_le_of_ne ((rows f hf y).le_one a) ne
    exact pos.ne' (circle_inj pos.le lt le_rfl zero_lt_one (by rw [z,map_zero]))
  by_contra ne
  let U := {f : G → I → ℝ | 0 < f x a}
  have op : IsOpen U := isOpen_lt continuous_const (by fun_prop)
  obtain ⟨D,hD⟩ := m.visits op hb (lt_of_le_of_ne ((rows b hb x).1 a) (Ne.symm ne))
  have : Infinite C := circle_infinite
  obtain ⟨u,hu⟩ := (D.finite_toSet.image (fun z => -phases b (x+z) i)).exists_notMem
  obtain ⟨d,hd,de⟩ := wide u
  obtain ⟨f,hf,pe⟩ := mm.shift hd (show phases b ∈ phases '' S from ⟨b,hb,rfl⟩)
  obtain ⟨z,hz,p⟩ := hD f hf
  have one := bin f hf (x+z) p
  have pair := (rows f hf (x+z)).pair ai
  have zero : f (x+z) i = 0 := by linarith [(rows f hf (x+z)).1 i]
  have ci : phases f (x+z) i = 0 := by simp [phases,phase,zero]
  simp only [pe,Pi.add_apply,de] at ci
  exact hu ⟨z,hz,(eq_neg_of_add_eq_zero_right ci).symm⟩

end Fractional

end ERow

section EMean

/-! Simultaneous translation-invariant Cesàro limits of bounded sequences. -/

open Filter Topology

noncomputable def tailU : Filter ℕ := ↑(Ultrafilter.of (atTop : Filter ℕ))

lemma tailU_le : tailU ≤ atTop := Ultrafilter.of_le (atTop : Filter ℕ)

lemma tailU_ne : tailU.NeBot := by unfold tailU; infer_instance

noncomputable def ces (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ t ∈ range (n+1), u t) / ((n:ℝ)+1)

def Mean (u : ℕ → ℝ) (x : ℝ) : Prop := Tendsto (fun n => ces u n) tailU (𝓝 x)

lemma mean_const (a : ℝ) : Mean (fun _ => a) a := by
  have eq : ces (fun _ => a) = fun _ => a := by
    funext n
    simp only [ces,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    exact mul_div_cancel_left₀ _ (by positivity)
  rw [Mean,eq]
  exact tendsto_const_nhds

lemma Mean.unique {u : ℕ → ℝ} {x y : ℝ} (hx : Mean u x) (hy : Mean u y) : x = y := by
  have := tailU_ne
  exact tendsto_nhds_unique hx hy

lemma Mean.mul {u : ℕ → ℝ} {x : ℝ} (hx : Mean u x) (a : ℝ) :
    Mean (fun t => a * u t) (a*x) := by
  simpa only [Mean,ces,← mul_sum, mul_div_assoc] using
    (show Tendsto (ces u) tailU (𝓝 x) from hx).const_mul a

lemma Mean.sub {u v : ℕ → ℝ} {x y : ℝ} (hx : Mean u x) (hy : Mean v y) :
    Mean (fun t => u t - v t) (x-y) := by
  unfold Mean at *
  simpa only [ces,sum_sub_distrib,sub_div] using hx.sub hy

lemma Mean.sum {I : Type} {u : I → ℕ → ℝ} {x : I → ℝ} (S : Finset I)
    (h : ∀ i ∈ S, Mean (u i) (x i)) : Mean (fun t => ∑ i ∈ S, u i t) (∑ i ∈ S, x i) := by
  unfold Mean at *
  have hh := tendsto_finsetSum (f:=fun i => ces (u i)) S h
  have eq (n) : ces (fun t => ∑ i ∈ S, u i t) n = ∑ i ∈ S, ces (u i) n := by
    unfold ces
    rw [← sum_div,sum_comm]
  rw [show ces (fun t => ∑ i ∈ S, u i t) = fun n => ∑ i ∈ S, ces (u i) n from funext eq]
  exact hh

lemma ces_mono {u v : ℕ → ℝ} (h : ∀ t, u t ≤ v t) (n : ℕ) : ces u n ≤ ces v n :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)

lemma Mean.le {u v : ℕ → ℝ} {x y : ℝ} (hx : Mean u x) (hy : Mean v y)
    (h : ∀ t, u t ≤ v t) : x ≤ y := by
  have := tailU_ne
  exact le_of_tendsto_of_tendsto hx hy (.of_forall (ces_mono h))

lemma Mean.eq_const {u : ℕ → ℝ} {x a : ℝ} (hx : Mean u x) (h : ∀ t, u t = a) :
    x = a := hx.unique (by rw [funext h]; exact mean_const _)

lemma ces_const (a : ℝ) (n : ℕ) : ces (fun _ => a) n = a := by
  simp only [ces,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  exact mul_div_cancel_left₀ _ (by positivity)

lemma mean_exists {u : ℕ → ℝ} {B : ℝ} (h : ∀ t, |u t| ≤ B) :
    ∃ x, |x| ≤ B ∧ Mean u x := by
  let U := Ultrafilter.map (ces u) (Ultrafilter.of atTop)
  have inU : (U : Filter ℝ) ≤ 𝓟 (Set.Icc (-B) B) := by
    rw [Ultrafilter.coe_map,le_principal_iff,Filter.mem_map]
    apply Filter.Eventually.of_forall
    intro n
    change -B ≤ ces u n ∧ ces u n ≤ B
    exact ⟨(ces_const (-B) n).symm.le.trans
      (ces_mono (fun t => (abs_le.mp (h t)).1) n),
      (ces_mono (fun t => (abs_le.mp (h t)).2) n).trans_eq (ces_const B n)⟩
  obtain ⟨x,hx,l⟩ := isCompact_Icc.ultrafilter_le_nhds U inU
  exact ⟨x,abs_le.mpr hx,l⟩

lemma Mean.step {u : ℕ → ℝ} {x B : ℝ} (hx : Mean u x) (h : ∀ t, |u t| ≤ B) :
    Mean (fun k => u (k+1)) x := by
  have sm : Tendsto (fun n => (u (n+1) - u 0) / ((n:ℝ)+1)) tailU (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    have hi : Tendsto (fun n : ℕ => (B+B) / ((n:ℝ)+1)) tailU (𝓝 0) := by
      simpa only [mul_one_div,mul_zero] using
        (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left tailU_le).const_mul (B+B)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hi
      (fun _ => abs_nonneg _) ?_
    intro n
    simp only [Function.comp_apply]
    rw [abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)+1)]
    exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add (h _) (h _)))
      (by positivity)
  have e : ces (fun k => u (k+1)) =
      fun n => (u (n+1)-u 0)/((n:ℝ)+1) + ces u n := by
    funext n
    unfold ces
    rw [← add_div,← sum_range_sub, sum_sub_distrib,sub_add_cancel]
  rw [Mean,e]
  simpa only [zero_add] using sm.add (show Tendsto (ces u) tailU (𝓝 x) from hx)

def Along (v : G) (a b : G → ℝ) := ∀ x, Mean (fun k => a (x+k • v)) (b x)

lemma along_mean {a : G → ℝ} {B : ℝ} (bound : ∀ x, |a x| ≤ B) (v : G) :
    ∃ b, Along v a b ∧ Periodic b v ∧ ∀ x, |b x| ≤ B := by
  choose b hb m using fun x => mean_exists (u:=fun k => a (x+k • v)) (fun _ => bound _)
  refine ⟨b,m,?_,hb⟩
  intro x
  apply (m _).unique
  simpa only [succ_nsmul',add_assoc] using (m x).step (B:=B) (fun _ => bound _)

lemma Along.per {a b : G → ℝ} {v w : G} (h : Along v a b) (p : Periodic a w) :
    Periodic b w := by
  intro x
  apply (h _).unique
  simpa only [add_right_comm x w,p _] using h x

lemma Along.fix {a b : G → ℝ} {v : G} (h : Along v a b) (p : Periodic a v) : b = a :=
  funext fun x => (h x).eq_const fun k => p.nsmul k x

end EMean

section EEndpoint

/-! For a minimal joint configuration, finite-range directional
averages transfer both endpoint values back to the binary input. -/

def Binary (a : G → ℝ) : Prop := ∀ x, a x = 0 ∨ a x = 1

lemma Binary.bounds {a : G → ℝ} (h : Binary a) (x : G) : 0 ≤ a x ∧ a x ≤ 1 := by
  rcases h x with e|e <;> simp [e]

lemma Binary.opt {a : G → ℝ} (h : Binary a) (x : G) : circle (a x) = 0 := by
  rcases h x with e|e <;> simp [e,circle_one]

lemma Along.bounds {a b : G → ℝ} {v : G} (h : Along v a b) (ha : Binary a) (x : G) :
    0 ≤ b x ∧ b x ≤ 1 :=
  ⟨(mean_const _).le (h x) (fun _ => (ha.bounds _).1),
    (h x).le (mean_const _) (fun _ => (ha.bounds _).2)⟩

lemma no_mismatch {a b : G → ℝ} {q : ℕ} {v r : G} (hq : 0 < q)
    (ha : Binary a) (h : Along v a b) (p : Periodic b v) (D : Finset G)
    (recur : ∀ t : G, ∃ z ∈ D, a (r+q • (t+z)) = 1 ∧ b (r+q • (t+z)) = 0) : False := by
  classical
  let E := (D.filter fun z => b (r+q • z) = 0) ×ˢ range q
  let x := fun u : G × ℕ => r+q • u.1-u.2 • v
  have zero (u) (hu : u ∈ E) : b (x u) = 0 := by
    have z := (mem_filter.mp (mem_product.mp hu).1).2
    unfold x
    rw [sub_eq_add_neg,(p.nsmul _).neg _,z]
  have hit (n : ℕ) : ∃ u ∈ E, a (x u+n • v) = 1 := by
    obtain ⟨z,hz,one,zero⟩ := recur ((n/q) • v)
    have both : r+q • ((n/q) • v+z) = r+q • z+(q*(n/q)) • v := by
      rw [add_comm ((n/q) • v),smul_add,← add_assoc,mul_smul]
    rw [both,p.nsmul _ _] at zero
    refine ⟨(z,n%q),mem_product.mpr
      ⟨mem_filter.mpr ⟨hz,zero⟩,mem_range.mpr (Nat.mod_lt _ hq)⟩,?_⟩
    rw [both] at one
    have eq : n • v = (n%q) • v + (q*(n/q)) • v := by rw [← add_smul,Nat.mod_add_div]
    change a (r+q • z-(n%q) • v+n • v) = 1
    rw [eq,← add_assoc,sub_add_cancel,one]
  have hi : (1:ℝ) ≤ ∑ u ∈ E, b (x u) := by
    apply (mean_const _).le (Mean.sum (u:=fun u t => a (x u+t • v))
      (x:=fun u => b (x u)) E (fun _ _ => h _))
    intro n
    obtain ⟨u,hu,he⟩ := hit n
    exact he.symm.le.trans (Finset.single_le_sum (f:=fun j => a (x j+n • v))
      (fun _ _ => (ha.bounds _).1) hu)
  rw [sum_eq_zero zero] at hi
  exact one_pos.not_ge hi

lemma Mini.repeats {A B : Type} [TopologicalSpace A] [TopologicalSpace B] [T2Space A]
    [T2Space B] {S : Set (G → A)} (m : Mini S) {f : G → A} (hf : f ∈ S)
    (c : A → B) (hc : Continuous c) (fin : (Set.range fun t => c (f t)).Finite) (x : G) :
    ∃ D : Finset G, ∀ t : G, ∃ z ∈ D, c (f (x+(t+z))) = c (f x) := by
  let F := (Set.range fun t => c (f t)) \ {c (f x)}
  let U := {g : G → A | c (g x) ∉ F}
  have op : IsOpen U := ((fin.sdiff (t:={c (f x)})).isClosed.isOpen_compl).preimage
    (hc.comp (continuous_apply x))
  obtain ⟨D,hD⟩ := m.pattern op hf (show f ∈ U from fun e => e.2 rfl)
  refine ⟨D,fun t => ?_⟩
  obtain ⟨z,hz,r⟩ := hD t
  exact ⟨z,hz,Classical.byContradiction fun ne => r ⟨Set.mem_range_self _,ne⟩⟩

lemma Along.transfer {a b : G → ℝ} {q : ℕ} {v r : G} (h : Along v a b)
    (hq : 0 < q) (ha : Binary a) (p : Periodic b v)
    (recurs : ∃ D : Finset G, ∀ t : G, ∃ z ∈ D,
      a (r+q • (t+z)) = a r ∧ b (r+q • (t+z)) = b r)
    (endpt : b r = 0 ∨ b r = 1) : a r = b r := by
  by_contra ne
  obtain ⟨D,hD⟩ := recurs
  rcases ha r with az|az <;> rcases endpt with bz|bz <;> try exact ne (az.trans bz.symm)
  · let ca := fun y => 1-a y
    let cb := fun y => 1-b y
    have bin : Binary ca := by
      intro y
      rcases ha y with e|e <;> simp [ca,e]
    have alongc : Along v ca cb := fun y => (mean_const 1).sub (h y)
    have pc : Periodic cb v := fun y => by simp only [cb,p y]
    apply no_mismatch (r:=r) hq bin alongc pc D
    intro t
    obtain ⟨z,hz,e,g⟩ := hD t
    exact ⟨z,hz,by simp only [ca,e,az,sub_zero],by simp only [cb,g,bz,sub_self]⟩
  · apply no_mismatch (r:=r) hq ha h p D
    intro t
    obtain ⟨z,hz,e,g⟩ := hD t
    exact ⟨z,hz,e.trans az,g.trans bz⟩

end EEndpoint

section EPiece

/-! A direction, possibly a different one on each residue class. -/

def Piece (a : G → ℝ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∀ x : G, ∃ v : G, v ≠ 0 ∧ Periodic (fun t => a (x+k • t)) v

lemma east_nz : east ≠ 0 := by simp [east]

lemma piece_of_period {a : G → ℝ} {w : G} (h : Periodic a w) (hw : w ≠ 0) : Piece a :=
  ⟨1,by decide,fun _ => ⟨w,hw,fun t => by simp only [one_smul,← add_assoc,h _]⟩⟩

lemma piece_const (c : ℝ) : Piece (fun _ => c) := piece_of_period (fun _ => rfl) east_nz

lemma Piece.flip {a b : G → ℝ} (h : Piece a) (e : ∀ x, a x+b x = 1) : Piece b := by
  obtain ⟨k,hk,r⟩ := h
  refine ⟨k,hk,fun x => ?_⟩
  obtain ⟨v,nz,p⟩ := r x
  refine ⟨v,nz,fun t => ?_⟩
  have j := e (x+k • (t+v))
  have l := e (x+k • t)
  exact add_left_cancel ((congrArg (· + b (x+k • (t+v))) (p t).symm).trans (j.trans l.symm))

lemma Piece.shift {a : G → ℝ} (h : Piece a) (d : G) : Piece (move d a) := by
  obtain ⟨k,hk,r⟩ := h
  refine ⟨k,hk,fun x => ?_⟩
  obtain ⟨v,nz,p⟩ := r (x+d)
  exact ⟨v,nz,fun t => by simpa only [LatticeCover.move,add_right_comm x d] using p t⟩

def Full {A : Type} (f : G → A) := ∃ n : ℕ, 0 < n ∧ Uniform f n

lemma Full.finite {A : Type} {f : G → A} (h : Full f) : (Set.range f).Finite := by
  obtain ⟨n,hn,u⟩ := h
  apply ((reps n).finite_toSet.image f).subset
  rintro _ ⟨x,rfl⟩
  obtain ⟨r,hr,t,rfl⟩ := representative hn x
  exact ⟨r,hr,(u t r).symm⟩

lemma Full.common {A I : Type} [Fintype I] {a : I → G → A}
    (h : ∀ i, Full (a i)) : ∃ n : ℕ, 0 < n ∧ ∀ i, Uniform (a i) n := by
  choose k hk p using h
  refine ⟨∏ i, k i,prod_pos (fun i _ => hk i),?_⟩
  intro i u
  obtain ⟨m,hm⟩ := dvd_prod_of_mem k (mem_univ i)
  rw [hm,mul_smul]
  exact p i (m • u)

lemma phase_finite {b : G → ℝ} (hb : ∀ t, 0 ≤ b t ∧ b t ≤ 1)
    (h : Full (fun t => circle (b t))) : (Set.range b).Finite := by
  obtain ⟨n,hn,u⟩ := h
  apply (((reps n).finite_toSet.image b).insert 0 |>.insert 1).subset
  rintro _ ⟨x,rfl⟩
  by_cases top : b x = 1
  · exact Set.mem_insert_iff.mpr (.inl top)
  by_cases bot : b x = 0
  · exact Set.mem_insert_iff.mpr (.inr (Set.mem_insert_iff.mpr (.inl bot)))
  refine Set.mem_insert_iff.mpr (.inr (Set.mem_insert_iff.mpr (.inr ?_)))
  obtain ⟨r,hr,t,hx⟩ := representative hn x
  exact ⟨r,hr,circle_unique (hb _).1 (hb _).2 (lt_of_le_of_ne (hb _).1 (Ne.symm bot))
    (lt_of_le_of_ne (hb _).2 top) (hx ▸ (u t r).symm)⟩

lemma phase_binary {x : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (z : circle x = 0) :
    x = 0 ∨ x = 1 := by
  by_cases t : x = 1
  · exact .inr t
  exact .inl (circle_inj hx.1 (lt_of_le_of_ne hx.2 t) le_rfl zero_lt_one (by rw [z,map_zero]))

lemma piece_of_means {J : Type} [Fintype J] {a : G → ℝ} {b : J → G → ℝ}
    {v : J → G} (nz : ∀ j, v j ≠ 0)
    (per : ∀ j, Periodic (b j) (v j)) (bd : ∀ j t, 0 ≤ b j t ∧ b j t ≤ 1)
    (tr : ∀ j, (Set.range (b j)).Finite → ∀ t, b j t = 0 ∨ b j t = 1 → a t = b j t)
    (hc : ∃ c : ℝ, ∀ x, a x = c + ∑ j, b j x)
    (reg : ∀ j, Full (fun t => circle (b j t))) : Piece a := by
  obtain ⟨n,hn,p⟩ := Full.common (a:=fun j t => circle (b j t)) reg
  obtain ⟨c,ac⟩ := hc
  refine ⟨n,hn,fun x => ?_⟩
  by_cases z : ∃ j, circle (b j x) = 0
  · obtain ⟨j,hj⟩ := z
    have eq (t) : a (x+n • t) = b j (x+n • t) :=
      tr j (phase_finite (bd j) (reg j)) _ (phase_binary (bd _ _) ((p j t x).trans hj))
    refine ⟨v j,nz j,fun t => ?_⟩
    change a (x+n • (t+v j)) = a (x+n • t)
    rw [eq,eq,smul_add,← add_assoc,(per j).nsmul n _]
  · push Not at z
    have eq (j t) : b j (x+n • t) = b j x := by
      apply circle_unique (bd j _).1 (bd j _).2 _ _ (p j t x)
      · exact lt_of_le_of_ne (bd j _).1 fun h => z j (by rw [← h,map_zero])
      · exact lt_of_le_of_ne (bd j _).2 fun h => z j (by rw [h,circle_one])
    exact ⟨east,east_nz,fun _ => by simp only [ac,eq]⟩

end EPiece

section EPair

/-! A uniform choice for rows made up of complementary translates. -/

def translated (a : G → ℝ) : Set (G → ℝ) := Set.range fun x => move x a

def flipBit (a : G → ℝ) := fun x => 1-a x

lemma move_flipBit (x : G) (a : G → ℝ) :
    move x (flipBit a) = flipBit (move x a) := rfl

lemma translated_move (a : G → ℝ) (d : G) : translated (move d a) = translated a := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x,rfl⟩
    exact ⟨x+d,(move_add _ _ _).symm⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨x-d,by simp only [move_add,sub_add_cancel]⟩

lemma not_piece {a : G → ℝ} (h : Binary a) (np : ¬Piece a) :
    translated a ≠ translated (flipBit a) := by
  intro e
  obtain ⟨v,hv⟩ : ∃ v, move v a = flipBit a := by
    have r : flipBit a ∈ translated a := by rw [e]; exact ⟨0,move_zero _⟩
    exact r
  have nz : v ≠ 0 := by
    rintro rfl
    rw [move_zero] at hv
    have neq := congrFun hv 0
    unfold flipBit at neq
    rcases h 0 with z|z <;> linarith
  have per : Periodic a ((2:ℕ) • v) := by
    have r : move (v+v) a = a := by
      rw [← move_add,hv,move_flipBit,hv]
      funext x
      simp [flipBit]
    rw [two_smul]
    exact fun x => congrFun r x
  exact np (piece_of_period per (nonzero_scale (by decide) nz))

noncomputable def replaceBit (a : G → ℝ) : G → ℝ := by
  classical
  exact if Piece a then a else fun _ =>
    if WellOrderingRel (translated a) (translated (flipBit a)) then 1 else 0

lemma replace_piece (a : G → ℝ) : Piece (replaceBit a) := by
  classical
  unfold replaceBit
  split
  · assumption
  · apply piece_const

lemma replace_bin {a : G → ℝ} (ha : Binary a) : Binary (replaceBit a) := by
  classical
  unfold replaceBit
  split
  · exact ha
  · intro x
    split <;> simp

lemma replace_eq {a : G → ℝ} (h : Piece a) : replaceBit a = a := by
  classical
  simp only [replaceBit,if_pos h]

lemma replace_zero {a : G → ℝ} (z : ∀ t, a t = 0) (t) : replaceBit a t = 0 := by
  rw [funext z,replace_eq (piece_const _)]

lemma replace_move (a : G → ℝ) (x : G) :
    replaceBit (move x a) = move x (replaceBit a) := by
  classical
  by_cases p : Piece a
  · rw [replace_eq p,replace_eq (p.shift x)]
  have np : ¬Piece (move x a) := by
    intro m
    exact p (by simpa only [move_add,neg_add_cancel,move_zero] using m.shift (-x))
  simp only [replaceBit,if_neg np,if_neg p,← move_flipBit,translated_move]
  rfl

lemma replace_pair {a b : G → ℝ} (ha : Binary a) (e : ∀ x, a x+b x = 1) (t) :
    replaceBit a t + replaceBit b t = 1 := by
  classical
  by_cases p : Piece a
  · rw [replace_eq p,replace_eq (p.flip e),e]
  have np : ¬Piece b := fun pb => p (pb.flip fun x => by rw [add_comm,e])
  have fb : flipBit b = a := funext fun x => (sub_eq_iff_eq_add).mpr (e x).symm
  have fa : flipBit a = b :=
    funext fun x => sub_eq_iff_eq_add.mpr (by rw [add_comm,e])
  have ne := not_piece ha p
  rw [fa] at ne
  simp only [replaceBit,if_neg np,if_neg p,fb,fa]
  rcases trichotomous_of WellOrderingRel (translated a) (translated b) with lt|eq|gt
  · rw [if_pos lt,if_neg (asymm_of _ lt),add_zero]
  · exact False.elim (ne eq)
  · rw [if_pos gt,if_neg (asymm_of _ gt),zero_add]

lemma sum_two {I : Type} [Fintype I] {i j : I} (ne : i ≠ j)
    (u : I → ℝ) (outside : ∀ k, k ≠ i → k ≠ j → u k = 0) :
    ∑ k, u k = u i + u j := by
  classical
  have s : ∑ k ∈ ({i,j} : Finset I), u k = ∑ k, u k :=
    sum_subset (Finset.subset_univ _) (fun k _ nk => outside k
      (by intro r; simp [r] at nk) (by intro r; simp [r] at nk))
  simpa [ne] using s.symm

lemma replace_row {I : Type} [Fintype I] (a : I → G → ℝ) (ha : ∀ i, Binary (a i))
    (one : ∀ x, ∑ i, a i x = 1)
    (pair : (∀ i, Piece (a i)) ∨
      (∃ i j : I, j ≠ i ∧ ∀ k, k ≠ i → k ≠ j → ∀ x, a k x = 0))
    (t : G) : ∑ i, replaceBit (a i) t = 1 := by
  rcases pair with p|⟨i,j,nj,o⟩
  · simpa only [fun i => replace_eq (p i)] using one t
  · rw [sum_two nj.symm _ (fun k ki kj => replace_zero (o k ki kj) t)]
    apply replace_pair (ha i) _ t
    intro x
    exact (sum_two nj.symm _ (fun k ki kj => o k ki kj x)).symm.trans (one x)

end EPair

section EFamily

/-! A single minimal configuration for all rows under a chosen sublattice. -/

def Row {V I : Type} [Fintype I] (a : V → G → ℝ) (i : I → V) (d : I → G) : Prop :=
  ∀ x, ∑ s, a (i s) (x+d s) = 1

def Keeps {V : Type} (a a' : V → G → ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] (i : I → V) (d : I → G), Row a i d → Row a' i d

lemma Keeps.refl {V : Type} (a : V → G → ℝ) : Keeps a a := fun _ _ _ _ h => h

lemma Keeps.trans {V : Type} {a b c : V → G → ℝ} (h : Keeps a b) (l : Keeps b c) :
    Keeps a c := fun I _ i d r => l I i d (h I i d r)

section System

variable {V J : Type} [Fintype J]

abbrev Terms (V J : Type) := G → V → J → ℝ

noncomputable def total (f : Terms V J) (i : V) (x : G) : ℝ := ∑ j, f x i j

lemma total_cont (i : V) (x : G) : Continuous (fun f : Terms V J => total f i x) := by
  unfold total
  exact continuous_finsetSum _ fun j _ => by fun_prop

def Spec (a : V → G → ℝ) (h : J → G) (B : ℝ) (f : Terms V J) : Prop :=
  (∀ x i j, |f x i j| ≤ B) ∧
  (∀ i j, Periodic (fun x => f x i j) (h j)) ∧
  (∀ i, Binary (total f i)) ∧ Keeps a (total f)

lemma Spec.shift {a : V → G → ℝ} {h : J → G} {B : ℝ} {f : Terms V J}
    (s : Spec a h B f) (v : G) : Spec a h B (move v f) := by
  refine ⟨fun _ _ _ => s.1 _ _ _,?_,fun _ _ => s.2.2.1 _ _,?_⟩
  · intro i j x
    change f (x+h j+v) i j = f (x+v) i j
    rw [add_right_comm]
    exact s.2.1 i j _
  · intro I _ i d r x
    have e := s.2.2.2 I i d r (x+v)
    simpa only [total,move,add_right_comm x v] using e

lemma spec_compact (a : V → G → ℝ) (h : J → G) (B : ℝ) :
    IsCompact {f | Spec a h B f} := by
  have bd : IsCompact {f : Terms V J | ∀ x i j, |f x i j| ≤ B} := by
    have c : IsCompact {t : ℝ | |t| ≤ B} := by
      simpa only [abs_le,Set.Icc] using (isCompact_Icc (a:=-B) (b:=B))
    have k : IsCompact {g : J → ℝ | ∀ j, |g j| ≤ B} :=
      isCompact_pi_infinite (s:=fun _ => {t : ℝ | |t| ≤ B}) (fun _ => c)
    have l : IsCompact {g : V → J → ℝ | ∀ i j, |g i j| ≤ B} :=
      isCompact_pi_infinite (s:=fun _ => {g : J → ℝ | ∀ j, |g j| ≤ B}) (fun _ => k)
    exact isCompact_pi_infinite (s:=fun _ => {g : V → J → ℝ | ∀ i j, |g i j| ≤ B})
      (fun _ => l)
  have per : IsClosed {f : Terms V J | ∀ i j, Periodic (fun x => f x i j) (h j)} := by
    simp only [Periodic,Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun x =>
      isClosed_eq (by fun_prop) (by fun_prop)
  have bin : IsClosed {f : Terms V J | ∀ i, Binary (total f i)} := by
    simp only [Binary,Set.ofPred_forall]
    refine isClosed_iInter fun i => isClosed_iInter fun x => ?_
    exact (isClosed_eq (total_cont i x) continuous_const).union
      (isClosed_eq (total_cont i x) continuous_const)
  have sums : IsClosed {f : Terms V J | Keeps a (total f)} := by
    simp only [Keeps,Row,Set.ofPred_forall]
    refine isClosed_iInter fun I => isClosed_iInter fun inst => isClosed_iInter fun i =>
      isClosed_iInter fun d => isClosed_iInter fun _ => isClosed_iInter fun x => ?_
    exact isClosed_eq (continuous_finsetSum _ fun _ _ => total_cont _ _) continuous_const
  exact bd.inter_right (per.inter (bin.inter sums))

end System

section Orbit

variable {A : Type}

def orbitQ (q : ℕ) (f : G → A) (t : G) : G → A := move (q • t) f

lemma orbitQ_move (q : ℕ) (f : G → A) (z : G) :
    move z (orbitQ q f) = orbitQ q (move (q • z) f) := by
  funext t
  change move (q • (t+z)) f = move (q • t) (move (q • z) f)
  rw [move_add,smul_add]

variable [TopologicalSpace A] [T2Space A]

def RecurrentQ (q : ℕ) (f : G → A) : Prop := Mini (hull (orbitQ q f))

lemma pick_minimal {S : Set (G → A)} (ne : S.Nonempty) (cmp : IsCompact S)
    (st : Stable S) (q : ℕ) : ∃ f ∈ S, RecurrentQ q f := by
  have c : Continuous (orbitQ (A:=A) q) := continuous_pi fun _ => cont_move _
  have s : Stable (orbitQ q '' S) := by
    rintro x _ ⟨f,hf,rfl⟩
    exact ⟨_,st (q • x) f hf,(orbitQ_move _ _ _).symm⟩
  obtain ⟨X,sub,m⟩ := mini_exists (ne.image _) (cmp.image c) s
  obtain ⟨u,hu⟩ := m.1
  obtain ⟨f,hf,rfl⟩ := sub hu
  exact ⟨f,hf,by rw [RecurrentQ,m.hull_eq hu]; exact m⟩

lemma RecurrentQ.factor {B : Type} [TopologicalSpace B] [T2Space B]
    {f : G → A} {q : ℕ} (m : RecurrentQ q f) {g : G → B}
    (R : (G → A) → B) (c : Continuous R) (e : ∀ t, g t = R (move (q • t) f)) :
    Mini (hull g) := by
  let T := fun (u : G → G → A) (z : G) => R (u z)
  have cc : Continuous T := continuous_pi fun z => c.comp (continuous_apply z)
  have mm := Mini.factor m cc (fun _ _ => rfl)
  have gg : g ∈ T '' hull (orbitQ q f) := ⟨_,mem_hull _,(funext e).symm⟩
  rw [mm.hull_eq gg]
  exact mm

end Orbit

end EFamily

section EProjection

/-! Directional projection in one common scale. -/

lemma finite_low_sum {I : Type} [DecidableEq I] {A : Type} [AddCommGroup A] {u r : G} {n : ℕ} {S : Finset I}
    {v : I → G} {f : G → A} {g : I → G → A}
    (sp : ∀ i ∈ S, Spans n u (v i)) (p : Periodic f u)
    (pg : ∀ i ∈ S, Periodic (g i) (v i))
    (eq : ∀ x, f x + ∑ i ∈ S, g i x = 0) :
    Low S.card (fun t => f (r+n • t)) := by
  induction S using Finset.induction_on generalizing f g with
  | empty =>
    simp only [sum_empty,add_zero] at eq
    rw [card_empty,Low]
    exact fun _ _ => (eq _).trans (eq _).symm
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi,Low]
    intro z
    obtain ⟨a,b,hab⟩ := sp i (mem_insert_self i S) z
    let w := b • v i
    have hg := (pg i (mem_insert_self i S)).zsmul b
    have d : diff (fun t => f (r+n • t)) z = (fun t => diff f w (r+n • t)) := by
      funext t
      simp only [diff,w]
      rw [smul_add,hab,add_comm (a • u),← add_assoc,← add_assoc,(p.zsmul a) _]
    rw [d]
    apply ih (g:=fun j => diff (g j) w) (fun j hj => sp j (mem_insert_of_mem hj))
      (diff_per p _) (fun j hj => diff_per (pg j (mem_insert_of_mem hj)) _)
    intro y
    have e := eq (y+w)
    have e' := eq y
    rw [sum_insert hi,hg y] at e
    rw [sum_insert hi] at e'
    simp only [diff,sum_sub_distrib]
    rw [eq_neg_of_add_eq_zero_left e,eq_neg_of_add_eq_zero_left e']
    abel

lemma Low.plus {A : Type} [AddCommGroup A] {k : ℕ} {f : G → A} (h : Low k f) (c : A) :
    Low k (fun t => f t + c) := by
  cases k with
  | zero => exact fun x y => congrArg (· + c) (h x y)
  | succ k =>
    intro v
    have e : diff (fun t => f t + c) v = diff f v := by funext x; simp only [diff]; abel
    rw [e]
    exact h v

section Project

variable {V J : Type} [Fintype J] {a : V → G → ℝ} {h : J → G} {B : ℝ}
  {q : ℕ} {f : Terms V J}

def Related (q : ℕ) (v : G) (a b c : G → ℝ) : Prop :=
  Along v a b ∧ Periodic b v ∧ ∀ r, ∃ u, ∀ t, b (r+q • t) = c (r+q • t) + u

lemma Spec.project (s : Spec a h B f) (sp : ∀ j l, l ≠ j → Spans q (h j) (h l))
    (i : V) (j : J) :
    ∃ b, Related q (h j) (total f i) b (fun x => f x i j) := by
  classical
  choose c hc pc _ using fun l => along_mean (a:=fun x => f x i l)
    (B:=B) (fun x => s.1 x i l) (h j)
  let b := fun x => ∑ l, c l x
  refine ⟨b,?_,?_,?_⟩
  · intro x
    exact Mean.sum (u:=fun l t => f (x+t • h j) i l) (x:=fun l => c l x)
      univ (fun l _ => hc l x)
  · intro x
    exact sum_congr rfl fun l _ => pc l x
  · intro r
    refine ⟨∑ l ∈ univ.erase j, c l r,fun t => ?_⟩
    unfold b
    rw [← add_sum_erase _ _ (mem_univ j),(hc j).fix (s.2.1 i j)]
    congr 1
    apply sum_congr rfl
    intro l hl
    obtain ⟨u,v,eq⟩ := sp j l (mem_erase.mp hl).1 t
    rw [eq,← add_assoc,((hc l).per (s.2.1 i l)).zsmul v _,
      (pc l).zsmul u _]

lemma Spec.polynomial (s : Spec a h B f) (sp : ∀ j l, l ≠ j → Spans q (h j) (h l))
    {i : V} {j : J} {b : G → ℝ}
    (rel : Related q (h j) (total f i) b (fun x => f x i j)) (r : G) :
    Low (Fintype.card J - 1) (fun t => circle (b (r+q • t))) := by
  classical
  obtain ⟨u,e⟩ := rel.2.2 r
  simp only [e,map_add]
  apply Low.plus
  have card : (univ.erase j).card = Fintype.card J - 1 := by simp
  rw [← card]
  refine finite_low_sum (v:=h) (u:=h j) (f:=fun x => circle (f x i j))
    (g:=fun l x => circle (f x i l)) (fun l hl => sp j l (mem_erase.mp hl).1)
    (fun x => congrArg circle (s.2.1 i j x))
    (fun l _ x => congrArg circle (s.2.1 i l x)) ?_
  intro x
  rw [← map_sum,← map_add,add_sum_erase _ _ (mem_univ _)]
  exact (s.2.2.1 i).opt x

end Project

end EProjection

section ERegular

/-! Regular cosets by endpoint transfer. -/

def restrictQ {A : Type} (q : ℕ) (r : G) (a : G → A) : G → A := fun t => a (r+q • t)

lemma Binary.finite {a : G → ℝ} (h : Binary a) : (Set.range a).Finite := by
  apply (Set.toFinite ({0,1} : Set ℝ)).subset
  rintro _ ⟨x,rfl⟩
  simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using h x

lemma restrictQ_per {A : Type} {a : G → A} {v : G} (p : Periodic a v) (q : ℕ) (r : G) :
    Periodic (restrictQ q r a) v := by
  intro t
  unfold restrictQ
  rw [smul_add,← add_assoc,p.nsmul q _]

section Regular

variable {V J : Type} [Fintype J] {a : V → G → ℝ} {h : J → G} {B : ℝ}
  {q : ℕ} {f : Terms V J}

lemma Spec.endpoint (s : Spec a h B f) (m : RecurrentQ q f) (hq : 0 < q)
    {i : V} {j : J} {b : G → ℝ}
    (rel : Related q (h j) (total f i) b (fun x => f x i j)) (r : G)
    (fin : (Set.range (restrictQ q r b)).Finite)
    (t : G) (endpt : restrictQ q r b t = 0 ∨ restrictQ q r b t = 1) :
    restrictQ q r (total f i) t = restrictQ q r b t := by
  obtain ⟨c,hc⟩ := rel.2.2 r
  let R := fun w : Terms V J => (total w i r,w r i j+c)
  have cont : Continuous R := (total_cont i r).prodMk (by fun_prop)
  have e (z) : R (orbitQ q f z) = (total f i (r+q • z),b (r+q • z)) := by rw [hc]; rfl
  have ff : (Set.range fun z => R (orbitQ q f z)).Finite := by
    apply ((s.2.2.1 i).finite.prod fin).subset
    rintro _ ⟨z,rfl⟩
    simp only [e]
    exact ⟨Set.mem_range_self _,⟨z,rfl⟩⟩
  obtain ⟨D,hD⟩ := Mini.repeats m (mem_hull _) R cont ff t
  refine rel.1.transfer (r:=r+q • t) hq (s.2.2.1 i) rel.2.1 ⟨D,?_⟩ endpt
  intro x
  obtain ⟨z,hz,hz'⟩ := hD x
  rw [e,e,smul_add q t,← add_assoc,Prod.mk.injEq] at hz'
  exact ⟨z,hz,hz'⟩

lemma Spec.regular (s : Spec a h B f) (m : RecurrentQ q f) (hq : 0 < q)
    (nz : ∀ j, h j ≠ 0) {i : V} {b : J → G → ℝ}
    (rel : ∀ j, Related q (h j) (total f i) (b j) (fun x => f x i j)) (r : G)
    (reg : ∀ j, Full (fun t => circle (b j (r+q • t)))) :
    Piece (restrictQ q r (total f i)) := by
  refine piece_of_means (b:=fun j => restrictQ q r (b j)) nz
    (fun j => restrictQ_per (rel j).2.1 _ _)
    (fun j _ => (rel j).1.bounds (s.2.2.1 i) _)
    (fun j => s.endpoint m hq (rel j) r) ?_ reg
  choose c e using fun j => (rel j).2.2 r
  refine ⟨-(∑ j, c j),fun x => ?_⟩
  simp only [restrictQ,total,e,sum_add_distrib]
  abel

end Regular

end ERegular

section EClassify

/-! Nonregular occurrences come in disjoint complementary pairs in every row. -/

lemma normal_hull {I : Type} [Fintype I] {w : G → I → ℝ} (n : ∀ t, Normal (w t)) :
    ∀ f ∈ hull w, ∀ x, Normal (f x) := by
  let T := {f : G → I → ℝ | ∀ x, Normal (f x)}
  have st : Stable T := fun _ _ hf x => hf _
  have cl : IsClosed T := by
    unfold T
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro x
    have bd : IsClosed {f : G → I → ℝ | ∀ i, 0 ≤ f x i} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop)
    have su : IsClosed {f : G → I → ℝ | ∑ i, f x i = 1} :=
      isClosed_eq (continuous_finsetSum _ fun _ _ => by fun_prop) continuous_const
    exact bd.inter su
  exact fun _ hf => hull_small st cl n hf

section Classify

variable {V J I : Type} [Fintype J] [Fintype I] {a : V → G → ℝ} {h : J → G} {B : ℝ}
  {q : ℕ} {f : Terms V J} {i : I → V} {d : I → G}

lemma Spec.pair (s : Spec a h B f) (m : RecurrentQ q f) (hq : 0 < q)
    (sp : ∀ j l, l ≠ j → Spans q (h j) (h l))
    (row : Row (total f) i d) {j : J} {b : I → G → ℝ}
    (rel : ∀ u, Related q (h j) (total f (i u)) (b u) (fun x => f x (i u) j))
    {u : I} (bad : ¬Full (fun t => circle (b u (d u+q • t)))) :
    ∃ y z : I, z ≠ y ∧ ∀ k, k ≠ y → k ≠ z → ∀ t, total f (i k) (d k+q • t) = 0 := by
  let w := fun (t : G) (k : I) => b k (d k+q • t)
  have prob (t) : Normal (w t) := by
    refine ⟨fun k => ((rel k).1.bounds (s.2.2.1 _) _).1,?_⟩
    have l := Mean.sum (u:=fun k n => total f (i k) (d k+q • t+n • h j))
      (x:=w t) univ (fun k _ => (rel k).1 (d k+q • t))
    refine l.eq_const (fun n => ?_)
    have r := row (q • t+n • h j)
    simpa only [add_assoc,add_comm (d _) (q • t+n • h j)] using r
  choose c e using fun k => (rel k).2.2 (d k)
  have min : Mini (hull w) := by
    apply m.factor (fun g k => g (d k) (i k) j + c k) (by fun_prop)
    intro t
    exact funext fun k => e k t
  have pol : Low (Fintype.card J-1) (phases w) :=
    low_pi.mpr fun k => s.polynomial sp (rel k) (d k)
  have np : ¬Full (phases w) := by
    rintro ⟨n,hn,hp⟩
    exact bad ⟨n,hn,fun v t => congrFun (hp v t) u⟩
  obtain ⟨y,z,nz,o⟩ := min.fractional (normal_hull prob) (mem_hull _) pol np
  refine ⟨y,z,nz,fun k ky kz t => ?_⟩
  have zz : ∀ t, restrictQ q (d k) (b k) t = 0 := fun t => o t k ky kz
  have fin : (Set.range (restrictQ q (d k) (b k))).Finite :=
    Binary.finite (fun t => .inl (zz t))
  exact (s.endpoint m hq (rel k) (d k) fin t (.inl (zz t))).trans (zz t)

lemma Spec.correct (s : Spec a h B f) (m : RecurrentQ q f) (hq : 0 < q)
    (nz : ∀ j, h j ≠ 0) (sp : ∀ j l, l ≠ j → Spans q (h j) (h l))
    (row : Row (total f) i d) (t : G) :
    ∑ k, replaceBit (restrictQ q (d k) (total f (i k))) t = 1 := by
  apply replace_row _ (fun _ _ => s.2.2.1 _ _) _ _ t
  · intro x
    simpa only [restrictQ,add_comm (q • x)] using row (q • x)
  · by_cases all : ∀ k, Piece (restrictQ q (d k) (total f (i k)))
    · exact Or.inl all
    push Not at all
    obtain ⟨k,hk⟩ := all
    choose b rel using s.project sp
    have ex : ∃ j, ¬Full (fun t => circle (b (i k) j (d k+q • t))) := by
      by_contra! reg
      exact hk (s.regular m hq nz (rel (i k)) (d k) reg)
    obtain ⟨j,bad⟩ := ex
    exact Or.inr (s.pair m hq sp row (b:=fun l => b (i l) j)
      (fun l => rel (i l) j) (u:=k) bad)

end Classify

end EClassify

section ECores

/-! Reassemble all residue classes, making the same choice at every translate. -/

noncomputable def patchQ (q : ℕ) (a : G → ℝ) : G → ℝ :=
  fun x => replaceBit (restrictQ q x a) 0

lemma grid_shift {A : Type} (q : ℕ) (a : G → A) (x t : G) :
    restrictQ q (x+q • t) a = move t (restrictQ q x a) := by
  funext z
  change a (x+q • t+q • z) = a (x+q • (z+t))
  rw [add_comm z t,smul_add,add_assoc]

lemma patch_restrict (q : ℕ) (a : G → ℝ) (x : G) :
    restrictQ q x (patchQ q a) = replaceBit (restrictQ q x a) := by
  funext t
  change replaceBit (restrictQ q (x+q • t) a) 0 = _
  rw [grid_shift,replace_move]
  simp only [move,zero_add]

lemma Piece.finer {a : G → ℝ} {k n : ℕ} (p : ∀ r, ∃ v : G, v ≠ 0 ∧ Periodic (restrictQ k r a) v)
    (dv : k ∣ n) (r : G) : ∃ v : G, v ≠ 0 ∧ Periodic (restrictQ n r a) v := by
  obtain ⟨v,hv,pv⟩ := p r
  obtain ⟨l,rfl⟩ := dv
  refine ⟨v,hv,fun t => ?_⟩
  simpa only [restrictQ,mul_smul,smul_add] using (pv.nsmul l) (l • t)

lemma Piece.common {V : Type} [Fintype V] {a : V → G → ℝ} (h : ∀ i, Piece (a i)) :
    ∃ n : ℕ, 0 < n ∧ ∀ i r, ∃ v : G, v ≠ 0 ∧ Periodic (restrictQ n r (a i)) v := by
  choose k hk p using h
  exact ⟨∏ i, k i,prod_pos (fun i _ => hk i),fun i =>
    Piece.finer (a:=a i) (p i) (dvd_prod_of_mem k (mem_univ i))⟩

lemma patch_piece {q : ℕ} (hq : 0 < q) (a : G → ℝ) : Piece (patchQ q a) := by
  let u := fun r : ↥(reps q) => restrictQ q r.val (patchQ q a)
  have p (r : ↥(reps q)) : Piece (u r) := by
    unfold u
    rw [patch_restrict]
    exact replace_piece _
  obtain ⟨n,hn,h⟩ := Piece.common p
  refine ⟨q*n,Nat.mul_pos hq hn,fun x => ?_⟩
  obtain ⟨r,hr,z,rfl⟩ := representative hq x
  obtain ⟨v,nz,hv⟩ := h ⟨r,hr⟩ z
  exact ⟨v,nz,fun t => by
    simpa only [u,restrictQ,mul_smul,smul_add,add_assoc] using hv t⟩

lemma pick_pieces {V J : Type} [Fintype J] {a : V → G → ℝ} {h : J → G} {B : ℝ}
    {q : ℕ} (ne : ∃ f, Spec a h B f) (hq : 0 < q)
    (nz : ∀ j, h j ≠ 0) (sp : ∀ j l, l ≠ j → Spans q (h j) (h l)) :
    ∃ b, Keeps a b ∧ (∀ i, Binary (b i)) ∧ ∀ i, Piece (b i) := by
  obtain ⟨f,s,m⟩ := pick_minimal ne (spec_compact a h B) (fun v _ r => Spec.shift r v) q
  change Spec a h B f at s
  refine ⟨fun i => patchQ q (total f i),?_,?_,fun i => patch_piece hq _⟩
  · intro I _ i d row x
    have r : Row (total f) i (fun l => x + d l) := by
      intro z
      simpa only [add_assoc] using s.2.2.2 I i d row (z+x)
    exact s.correct m hq nz sp r 0
  · intro i x
    exact replace_bin (a:=restrictQ q x (total f i)) (fun _ => s.2.2.1 i _) _

end ECores

section EAxes

/-! A selected period on each class and a common lattice scale. -/

noncomputable def pick (s : Set G) : G := by
  classical
  exact if h : s.Nonempty then h.choose else 0

lemma picked {s : Set G} (hs : s.Nonempty) : pick s ∈ s := by
  classical
  rw [pick, dif_pos hs]
  exact hs.choose_spec


def localPeriods (a : G → ℝ) : Set G := {w | w ≠ 0 ∧ Periodic a w}

lemma localPeriods_move (a : G → ℝ) (t : G) : localPeriods (move t a) = localPeriods a := by
  ext v
  constructor
  · rintro ⟨nz,p⟩
    refine ⟨nz,fun x => ?_⟩
    have e := p (x-t)
    simpa only [move,add_right_comm (x-t) v t,sub_add_cancel] using e
  · rintro ⟨nz,p⟩
    exact ⟨nz,fun x => by simp only [move,add_right_comm x v t,p _]⟩

section Pose

variable {V : Type}

def Axes (a : V → G → ℝ) (w : V → G → G) (D : Finset G) (K : ℕ) : Prop :=
  (∀ i x, w i x ∈ D) ∧ (∀ v ∈ D, v ≠ 0) ∧
  (∀ i, Uniform (w i) K) ∧
  (∀ i x (t : ℤ), a i (x+t • w i x) = a i x) ∧
  (∀ v ∈ D, ∀ z, wedge v z = 0 → ∃ t : ℤ, K • z = t • v) ∧
  (∀ v ∈ D, ∀ u ∈ D, wedge v u ≠ 0 → Spans K v u)

lemma axes_exists [Fintype V] {a : V → G → ℝ} (h : ∀ i, Piece (a i)) :
    ∃ w D K, 0 < K ∧ Axes a w D K := by
  obtain ⟨q,hq,e⟩ := Piece.common h
  let p := fun i x => pick (localPeriods (restrictQ q x (a i)))
  have good (i x) : p i x ≠ 0 ∧ Periodic (restrictQ q x (a i)) (p i x) :=
    picked (s:=localPeriods (restrictQ q x (a i))) (e i x)
  let w := fun i x => q • p i x
  have u (i) : Uniform (w i) q := by
    intro v x
    simp only [w,p,grid_shift,localPeriods_move]
  let D := ((univ : Finset V) ×ˢ reps q).image (fun z => w z.1 z.2)
  have mem (i x) : w i x ∈ D := by
    obtain ⟨r,hr,z,rfl⟩ := representative hq x
    exact mem_image.mpr ⟨(i,r),mem_product.mpr ⟨mem_univ _,hr⟩,(u i z r).symm⟩
  have nz (v) (hv : v ∈ D) : v ≠ 0 := by
    obtain ⟨⟨i,r⟩,_,rfl⟩ := mem_image.mp hv
    exact nonzero_scale hq (good i r).1
  obtain ⟨n,hn,hline⟩ := line_multiples D
  obtain ⟨K,hK,d,sp⟩ := cross_multiples D D (q*n) (Nat.mul_pos hq hn)
  refine ⟨w,D,K,hK,mem,nz,?_,?_,?_,sp⟩
  · obtain ⟨l,hl⟩ := dvd_trans (dvd_mul_right q n) d
    intro i v
    rw [hl,mul_smul]
    exact u i _
  · intro i x t
    have eq := (good i x).2.zsmul t 0
    simpa only [restrictQ,zero_add,smul_zero,add_zero,w,smul_comm q t] using eq
  · intro v hv z par
    obtain ⟨j,hj⟩ := hline v hv (nz _ hv) z par
    obtain ⟨l,hl⟩ := dvd_trans (dvd_mul_left n q) d
    exact ⟨l*j,by rw [hl,mul_comm n l,mul_smul,hj,mul_smul,Nat.cast_smul_eq_nsmul]⟩

variable {a : V → G → ℝ} {w : V → G → G} {D : Finset G} {K : ℕ}

lemma Axes.shift (h : Axes a w D K) (i : V) (x v : G) : w i (x+K • v) = w i x :=
  h.2.2.1 i v x

lemma Axes.along (h : Axes a w D K) {i : V} {x y : G}
    (eq : InClass K x y) (par : wedge (w i x) (y-x) = 0) : a i y = a i x := by
  obtain ⟨z,rfl⟩ := eq
  rw [add_sub_cancel_left] at par
  by_cases kk : K = 0
  · simp [kk]
  have e : wedge (w i x) z = 0 := by
    apply (mul_eq_zero.mp (show (K : ℤ) * wedge (w i x) z = 0 from ?_)).resolve_left
      (by omega)
    rw [← par]
    simp only [wedge,Prod.smul_fst,Prod.smul_snd]
    simp only [nsmul_eq_mul]
    ring
  obtain ⟨t,ht⟩ := h.2.2.2.2.1 _ (h.1 i x) z e
  rw [ht,h.2.2.2.1]

end Pose

end EAxes

section ELevel

/-! Normalized transverse coordinates for a finite family of period directions. -/

lemma transverse {D : Finset G} (nz : ∀ v ∈ D, v ≠ 0) (K : ℕ) (pos : 0 < K) :
    ∃ u : G, ∀ v ∈ D, wedge v (K • u) ≠ 0 := by
  have fin := (D.image (fun v => v.2 / v.1)).finite_toSet
  obtain ⟨m,hm⟩ := fin.exists_notMem
  refine ⟨(1,m),fun v hv => ?_⟩
  have n : wedge v (1,m) ≠ 0 := by
    intro eq
    change v.1*m-v.2*1 = 0 at eq
    rw [mul_one,sub_eq_zero] at eq
    have vx : v.1 ≠ 0 := by
      intro z
      exact nz v hv (Prod.ext z (by simpa only [z,zero_mul,Prod.snd_zero] using eq.symm))
    apply hm
    exact mem_image.mpr ⟨v,hv,by simp only [← eq,Int.mul_ediv_cancel_left _ vx]⟩
  have e : wedge v (K • (1,m)) = (K:ℤ) * wedge v (1,m) := by
    simp only [wedge,Prod.smul_fst,Prod.smul_snd]
    simp only [nsmul_eq_mul]
    ring
  rw [e]
  exact mul_ne_zero (by omega) n

def scaledWedge (v : G) (b : ℤ) : G →+ ℤ where
  toFun x := b * wedge v x
  map_zero' := by simp [wedge]
  map_add' := by
    intro x y
    simp only [wedge,Prod.fst_add,Prod.snd_add]
    ring

structure Level (D : Finset G) (K : ℕ) where
  u : G
  L : G → G →+ ℤ
  c : ℤ
  pos : 0 < c
  unit : ∀ v ∈ D, L v (K • u) = c
  kernel : ∀ v ∈ D, ∀ x, L v x = 0 ↔ wedge v x = 0
  same : ∀ v ∈ D, ∀ w ∈ D, wedge v w = 0 → L v = L w

lemma level_exists {D : Finset G} (nz : ∀ v ∈ D, v ≠ 0) (K : ℕ) (pos : 0 < K) :
    Nonempty (Level D K) := by
  obtain ⟨u,trans⟩ := transverse nz K pos
  let T := K • u
  obtain ⟨c,hc,d⟩ := multiples (D.image (fun v => wedge v T))
  let b := fun v => (c:ℤ) / wedge v T
  have den (v) (hv : v ∈ D) : b v * wedge v T = c :=
    Int.ediv_mul_cancel (d _ (mem_image_of_mem _ hv) (trans v hv))
  refine ⟨u,fun v => scaledWedge v (b v),c,by omega,den,?_,?_⟩
  · intro v hv x
    have nb : b v ≠ 0 := by
      intro z
      have hh := den v hv
      rw [z,zero_mul] at hh
      omega
    change b v * wedge v x = 0 ↔ _
    simp only [mul_eq_zero,nb,false_or]
  · intro v hv w hw h
    ext x
    change b v * wedge v x = b w * wedge w x
    apply mul_right_cancel₀ (by omega : (c:ℤ) ≠ 0)
    calc
      _ = (b v * wedge v x) * (b w * wedge w T) := by rw [den w hw]
      _ = (b w * wedge w x) * (b v * wedge v T) := by
        unfold wedge at *
        linear_combination b v * b w * (x.1 * T.2 - x.2 * T.1) * h
      _ = _ := by rw [den v hv]

namespace Level

variable {D : Finset G} {K : ℕ} (l : Level D K)

def axisStep : G := K • l.u

lemma integer (v) (hv : v ∈ D) (k : ℤ) :
    l.L v (k • l.axisStep) = k*l.c := by
  rw [axisStep,map_zsmul,l.unit v hv,smul_eq_mul]

lemma shift {V : Type} {a : V → G → ℝ} {w : V → G → G} (h : Axes a w D K)
    (i : V) (x : G) (k : ℤ) : w i (x+k • l.axisStep) = w i x := by
  rw [axisStep,smul_comm k K,h.shift]

end Level

end ELevel

section EWindows

/-! Matching finite boundary profiles. -/

lemma apart_repeat {A : Type} [Finite A] (f : ℤ → A) (R : ℤ) (hr : 0 ≤ R) :
    ∃ M N : ℤ, R < N ∧ f M = f (M+N) := by
  let g := fun n : ℕ => f (n*(R+1))
  obtain ⟨x,y,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite g
  have step (i j : ℕ) (lt : i < j) (e : g i = g j) :
      ∃ M N : ℤ, R < N ∧ f M = f (M+N) := by
    refine ⟨i*(R+1),(j-i : ℤ)*(R+1),?_,?_⟩
    · have l : (1:ℤ) ≤ j-i := by omega
      have u := mul_le_mul_of_nonneg_right l (by omega : 0 ≤ R+1)
      omega
    · rw [← add_mul,add_sub_cancel]
      exact e
  rcases ne.lt_or_gt with l|l
  · exact step x y l eq
  · exact step y x l eq.symm

namespace Level

variable {V : Type} {a : V → G → ℝ} {w : V → G → G} {D : Finset G} {K : ℕ}
  (l : Level D K)

def Match (a : V → G → ℝ) (w : V → G → G) (R M N : ℤ) : Prop :=
  ∀ i x, |l.L (w i x) x| ≤ R →
    a i (x+M • l.axisStep) = a i (x+(M+N) • l.axisStep)

lemma agree (h : Axes a w D K) {i : V} {x y : G} (cls : InClass K x y)
    (e : l.L (w i x) x = l.L (w i y) y) (n : ℤ) :
    a i (x+n • l.axisStep) = a i (y+n • l.axisStep) := by
  obtain ⟨z,rfl⟩ := cls
  rw [h.shift] at e
  apply Eq.symm
  apply h.along (i:=i) ⟨z,add_right_comm _ _ _⟩
  rw [l.shift h]
  apply (l.kernel _ (h.1 i x) _).mp
  rw [map_sub,map_add,map_add _ x (n • l.axisStep),← e,sub_self]


lemma profiles [Fintype V] (h : Axes a w D K) (pos : 0 < K)
    (bin : ∀ i, Binary (a i)) (R : ℤ) (hr : 0 ≤ R) :
    ∃ M N : ℤ, R < N ∧ l.Match a w R M N := by
  let Code := V × ↥(reps K) × ↥(Icc (-R) R)
  let F := fun n : ℤ => {z : Code | ∃ x : G, InClass K z.2.1.val x ∧
    l.L (w z.1 x) x = z.2.2.val ∧ a z.1 (x+n • l.axisStep) = 1}
  obtain ⟨M,N,big,eq⟩ := apart_repeat F R hr
  refine ⟨M,N,big,fun i x bd => ?_⟩
  obtain ⟨r,hr',cl⟩ := representative pos x
  let z : Code := (i,⟨r,hr'⟩,⟨l.L (w i x) x,mem_Icc.mpr (abs_le.mp bd)⟩)
  have rep (t : ℤ) : z ∈ F t ↔ a i (x+t • l.axisStep) = 1 := by
    constructor
    · rintro ⟨y,cy,lv,one⟩
      exact (l.agree h (by_class cl cy) lv.symm t).trans one
    · intro one
      exact ⟨x,cl,rfl,one⟩
  have iff : a i (x+M • l.axisStep) = 1 ↔ a i (x+(M+N) • l.axisStep) = 1 := by
    rw [← rep,← rep,eq]
  rcases bin i (x+M • l.axisStep) with e|e
  · rcases bin i (x+(M+N) • l.axisStep) with f|f
    · exact e.trans f.symm
    · exact False.elim (zero_ne_one (e.symm.trans (iff.mpr f)))
  · exact e.trans (iff.mp e).symm

end Level

end EWindows

section ECut

/-! A local crossing of a matched boundary can be undone. -/

lemma cross_cut {A : Type} (f : ℤ → A) {x d R n : ℤ} (hd : |d| ≤ R) (big : R < n)
    (e : ∀ j, |x+d-j*n| ≤ R → f j = f (j-1)) : f ((x+d)/n) = f (x/n) := by
  have hh := abs_le.mp hd
  have pos : 0 < n := by omega
  let k := x/n
  have b : k*n ≤ x ∧ x < k*n+n := (Int.ediv_eq_iff_of_pos pos).mp rfl
  by_cases lt : x+d < k*n
  · have p : (x+d)/n = k-1 := by
      rw [Int.ediv_eq_iff_of_pos pos,sub_mul,one_mul]
      omega
    rw [p]
    exact (e k (abs_le.mpr (by omega))).symm
  by_cases gt : k*n+n ≤ x+d
  · have p : (x+d)/n = k+1 := by
      rw [Int.ediv_eq_iff_of_pos pos,add_mul,one_mul]
      omega
    rw [p,e (k+1) (by rw [add_mul,one_mul]; exact abs_le.mpr (by omega)),add_sub_cancel_right]
  · have p : (x+d)/n = k := (Int.ediv_eq_iff_of_pos pos).mpr (by omega)
    rw [p]

namespace Level

variable {V : Type} {a : V → G → ℝ} {w : V → G → G} {D : Finset G} {K : ℕ}
  {M N R : ℤ} (l : Level D K)

def roll (M N : ℤ) (a : V → G → ℝ) (i : V) (x : G) (k : ℤ) :=
  a i (x+(M-k*N) • l.axisStep)

def pump (M N : ℤ) (w : V → G → G) (a : V → G → ℝ) (i : V) (x : G) :=
  l.roll M N a i x (l.L (w i x) x / (N*l.c))

lemma on_edge (h : Axes a w D K) (eq : l.Match a w R M N)
    (i : V) (x : G) (k : ℤ) (bd : |l.L (w i x) x - k*(N*l.c)| ≤ R) :
    l.roll M N a i x k = l.roll M N a i x (k-1) := by
  let y := x+(-(k*N)) • l.axisStep
  have ht : |l.L (w i y) y| ≤ R := by
    unfold y
    rw [l.shift h,map_add,l.integer _ (h.1 i x),neg_mul,mul_assoc,← sub_eq_add_neg]
    exact bd
  have e := eq i y ht
  unfold y at e
  rw [add_assoc,← add_smul,add_assoc,← add_smul] at e
  rw [show -(k*N)+M = M-k*N by ring,
    show -(k*N)+(M+N) = M-(k-1)*N by ring] at e
  exact e

lemma straighten (h : Axes a w D K) (eq : l.Match a w R M N)
    (big : R < N*l.c) (i : V) (x d : G) (bd : |l.L (w i (x+d)) d| ≤ R) :
    l.pump M N w a i (x+d) =
      l.roll M N a i (x+d) (l.L (w i (x+d)) x / (N*l.c)) := by
  unfold pump
  rw [map_add]
  apply cross_cut _ bd big
  intro k r
  rw [← map_add] at r
  exact l.on_edge h eq i (x+d) k r

end Level

end ECut

section ERepeat

/-! The period lattice after cutting. -/

namespace Level

variable {V : Type} {a : V → G → ℝ} {w : V → G → G} {D : Finset G} {K : ℕ}
  {M N : ℤ} (l : Level D K)

def reducePoint (M N : ℤ) (w : V → G → G) (i : V) (x : G) : G :=
  x+(M-(l.L (w i x) x/(N*l.c))*N) • l.axisStep

lemma reduce_mem (M N : ℤ) (w : V → G → G) (i : V) (x : G) :
    InClass K x (l.reducePoint M N w i x) := by
  unfold reducePoint axisStep
  exact ⟨_,by rw [smul_comm _ K]⟩

lemma coordinate (h : Axes a w D K) (M N : ℤ) (i : V) (x : G) :
    l.L (w i (l.reducePoint M N w i x)) (l.reducePoint M N w i x) =
      l.L (w i x) x % (N*l.c) + M*l.c := by
  unfold reducePoint
  rw [l.shift h,map_add,l.integer _ (h.1 i x)]
  have eq := Int.emod_add_ediv_mul (l.L (w i x) x) (N*l.c)
  linear_combination -eq

lemma uniform (h : Axes a w D K) (M N : ℤ) (hn : 0 < N) (i : V) :
    Uniform (l.pump M N w a i) ((N*l.c).natAbs*K) := by
  intro v x
  let z := (N*l.c).natAbs • v
  have mul : ((N*l.c).natAbs*K) • v = K • z := by
    rw [mul_comm,mul_smul]
  rw [mul]
  let y := x+K • z
  have e : l.L (w i y) y % (N*l.c) = l.L (w i x) x % (N*l.c) := by
    unfold y z
    rw [h.shift,map_add,smul_comm K _,map_nsmul,nsmul_eq_mul]
    rw [Int.natAbs_of_nonneg (mul_pos hn l.pos).le,Int.add_mul_emod_self_left]
  have same : InClass K (l.reducePoint M N w i x) (l.reducePoint M N w i y) := by
    obtain ⟨t,r⟩ := l.reduce_mem M N w i y
    rw [r]
    exact by_class (l.reduce_mem M N w i x) (class_add ⟨z,rfl⟩ t)
  have ee := l.agree (i:=i) h same (by rw [l.coordinate h,l.coordinate h,e]) 0
  simpa only [y,reducePoint,pump,roll,zero_smul,add_zero] using ee.symm

end Level

end ERepeat

section EJoin

/-! Parallelism of the possible contributors to a single row. -/

def Alive (K : ℕ) (a : G → ℝ) (x : G) := ∃ t : G, a (x+K • t) = 1

section Join

variable {V I : Type} [Fintype I] {a : V → G → ℝ} {w : V → G → G}
  {D : Finset G} {K : ℕ} {i : I → V} {d : I → G}

lemma Row.alive (row : Row a i d) (bin : ∀ v, Binary (a v)) (x : G) (K : ℕ) :
    ∃ s, Alive K (a (i s)) (x+d s) := by
  by_contra! h
  have z (s) : a (i s) (x+d s) = 0 := (bin _ _).resolve_right
    (fun e => h s ⟨0,by simpa only [smul_zero,add_zero] using e⟩)
  have e := row x
  simp only [z,sum_const_zero,zero_ne_one] at e

lemma Axes.parallel (h : Axes a w D K) (row : Row a i d) (bin : ∀ v, Binary (a v))
    {x : G} {s t : I} (one : Alive K (a (i s)) (x+d s)) (two : Alive K (a (i t)) (x+d t)) :
    wedge (w (i s) (x+d s)) (w (i t) (x+d t)) = 0 := by
  by_contra ne
  have st : s ≠ t := fun eq => ne (by rw [eq,wedge_self])
  obtain ⟨u,hu⟩ := one
  obtain ⟨v,hv⟩ := two
  obtain ⟨j,k,eq⟩ := h.2.2.2.2.2 _ (h.1 _ _) _ (h.1 _ _) ne (v-u)
  let y := x+K • u+j • w (i s) (x+d s)
  have sop : a (i s) (y+d s) = 1 := by
    have e := h.2.2.2.1 (i s) (x+d s+K • u) j
    rw [h.shift,hu] at e
    unfold y
    rw [add_right_comm _ _ (d s),add_right_comm x (K • u)]
    exact e
  have top : a (i t) (y+d t) = 1 := by
    have e := h.2.2.2.1 (i t) (x+d t+K • v) (-k)
    rw [h.shift,hv] at e
    rw [smul_sub] at eq
    have iy : y+d t = x+d t+K • v+(-k) • w (i t) (x+d t) := by
      unfold y
      rw [eq_sub_of_add_eq eq.symm,neg_smul]
      abel
    rw [iy,e]
  have prob : Normal (fun l => a (i l) (y+d l)) := ⟨fun _ => ((bin _).bounds _).1, row y⟩
  have bad := prob.pair st
  change a (i s) (y+d s) + a (i t) (y+d t) ≤ 1 at bad
  linarith

end Join

namespace Level

variable {V : Type} {a : V → G → ℝ} {w : V → G → G} {D : Finset G} {K : ℕ}
  {R M N : ℤ} (l : Level D K)

lemma roll_class (bin : ∀ v, Binary (a v)) {i : V} {x : G} (off : ¬Alive K (a i) x)
    (j : ℤ) : l.roll M N a i x j = 0 := by
  refine (bin i _).resolve_right (fun e => off ⟨(M-j*N) • l.u,?_⟩)
  unfold roll axisStep at e
  rw [smul_comm K _]
  exact e

lemma preserve {I : Type} [Fintype I] {i : I → V} {d : I → G}
    (h : Axes a w D K) (bin : ∀ v, Binary (a v)) (eq : l.Match a w R M N)
    (big : R < N*l.c) (row : Row a i d)
    (bd : ∀ v ∈ D, ∀ t : I, |l.L v (d t)| ≤ R) : Row (l.pump M N w a) i d := by
  intro x
  obtain ⟨s,hs⟩ := row.alive bin x K
  let k := l.L (w (i s) (x+d s)) x / (N*l.c)
  apply Eq.trans _ (row (x+(M-k*N) • l.axisStep))
  apply sum_congr rfl
  intro t _
  rw [l.straighten h eq big (i t) x (d t) (bd _ (h.1 _ _) t),
    add_right_comm x _ (d t)]
  change l.roll M N a (i t) (x+d t) _ = l.roll M N a (i t) (x+d t) k
  by_cases ht : Alive K (a (i t)) (x+d t)
  · rw [l.same _ (h.1 _ _) _ (h.1 _ _) (h.parallel row bin ht hs)]
  · rw [l.roll_class bin ht,l.roll_class bin ht]

end Level

def KeepsOn {V : Type} (F : Finset G) (a b : V → G → ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] (i : I → V) (d : I → G), (∀ t, d t ∈ F) →
    Row a i d → Row b i d

lemma periodic_pieces {V : Type} [Fintype V] {a : V → G → ℝ}
    (bin : ∀ v, Binary (a v)) (pieces : ∀ v, Piece (a v)) (F : Finset G) :
    ∃ b n, KeepsOn F a b ∧ (∀ i, Binary (b i)) ∧ 0 < n ∧ ∀ i, Uniform (b i) n := by
  obtain ⟨w,D,K,pos,h⟩ := axes_exists pieces
  obtain ⟨l⟩ := level_exists h.2.1 K pos
  let g := fun z : G × G => (l.L z.1 z.2).natAbs
  let R : ℤ := ((D ×ˢ F).sup g : ℕ)
  have hr : 0 ≤ R := Int.natCast_nonneg _
  obtain ⟨M,N,big,eq⟩ := l.profiles h pos bin R hr
  have hn : 0 < N := by omega
  have gt : R < N*l.c := big.trans_le (le_mul_of_one_le_right hn.le l.pos)
  refine ⟨l.pump M N w a,_,?_,fun i _ => bin i _,?_,l.uniform h M N hn⟩
  · intro I _ i d sub row
    apply l.preserve h bin eq gt row
    intro v hv t
    have le : (l.L v (d t)).natAbs ≤ (D ×ˢ F).sup g :=
      le_sup (f:=g) (b:=(v,d t)) (mem_product.mpr ⟨hv,sub t⟩)
    unfold R
    exact abs_le.mpr (by omega)
  · exact Nat.mul_pos (Int.natAbs_pos.mpr (mul_pos hn l.pos).ne') pos

/-- Periodic replacement for all bounded-offset exact-one rows, given
a bounded directional decomposition of each binary input. -/
theorem periodic_terms {V J : Type} [Fintype V] [Fintype J] {a : V → G → ℝ}
    {h : J → G} {B : ℝ} (ne : ∃ f, Spec a h B f) (nz : ∀ j, h j ≠ 0)
    (sep : ∀ j k, k ≠ j → wedge (h j) (h k) ≠ 0) (F : Finset G) :
    ∃ b n, KeepsOn F a b ∧ (∀ i, Binary (b i)) ∧ 0 < n ∧ ∀ i, Uniform (b i) n := by
  let D := univ.image h
  obtain ⟨q,hq,_,sp⟩ := cross_multiples D D 1 (by decide)
  have mem (j) : h j ∈ D := mem_image_of_mem _ (mem_univ _)
  obtain ⟨b,rows,bin,pieces⟩ := pick_pieces ne hq nz
    (fun j k nk => sp _ (mem j) _ (mem k) (sep _ _ nk))
  obtain ⟨u,n,r,bu,hn,hu⟩ := periodic_pieces bin pieces F
  exact ⟨u,n,fun I _ i d sub row => r I i d sub (rows I i d row),bu,hn,hu⟩

end EJoin

section EAnn

/-! Frobenius dilation with signed integer coefficients. -/

def RelZ (F : Finset G) (c a : G → ℤ) (n : ℕ) :=
  ∀ x : G, ∑ f ∈ F, c f * a (x-n • f) = 0

def mass (F : Finset G) (c : G → ℤ) : ℕ := (∑ f ∈ F, |c f|).natAbs

section SignedPrime

variable {p : ℕ} [Fact p.Prime]

lemma signed_power (F : Finset G) (c : G → ℤ) (n : ℕ) :
    (∑ f ∈ F, (c f : ZMod p) • shiftOp p (n • f)) ^ p =
      ∑ f ∈ F, (c f : ZMod p) • shiftOp p ((p*n) • f) := by
  have hp : p.Prime := Fact.out
  have vanish : (p : Ops p) = 0 := by
    rw [← nsmul_one]
    ext f x
    simp [nsmul_eq_mul]
  induction F using Finset.induction_on with
  | empty => simp [zero_pow hp.ne_zero]
  | @insert v F hv ih =>
    have com : Commute ((c v : ZMod p) • shiftOp p (n • v))
        (∑ f ∈ F, (c f : ZMod p) • shiftOp p (n • f)) := by
      refine Commute.sum_right _ _ _ fun f _ => ?_
      apply Commute.smul_left
      apply Commute.smul_right
      unfold Commute SemiconjBy
      ext g x
      exact congrArg g (sub_right_comm x (n • v) (n • f))
    rw [sum_insert hv,sum_insert hv,Commute.add_pow_prime_eq hp com,vanish,ih,
      smul_pow,ZMod.pow_card,shift_pow,mul_smul]
    simp

lemma RelZ.prime {F : Finset G} {a c : G → ℤ} {n : ℕ} (h : RelZ F c a n)
    (ha : ∀ x, a x = 0 ∨ a x = 1) (big : mass F c < p) : RelZ F c a (p*n) := by
  have hp : p.Prime := Fact.out
  let b : G → ZMod p := fun x => a x
  let A := ∑ f ∈ F, (c f : ZMod p) • shiftOp p (n • f)
  have zero : A b = 0 := by
    funext x
    have eq := congrArg (fun m : ℤ => (m : ZMod p)) (h x)
    simpa only [A,LinearMap.sum_apply,LinearMap.smul_apply,Finset.sum_apply,Pi.smul_apply,
      smul_eq_mul,shiftOp,LinearMap.coe_mk,AddHom.coe_mk,b,Int.cast_sum,Int.cast_mul,
      Pi.zero_apply,Int.cast_zero] using eq
  have he : (A^p) b = 0 := by
    rw [show A^p = A^(p-1) * A by rw [← pow_succ,Nat.sub_add_cancel hp.pos],
      Module.End.mul_apply,zero,map_zero]
  unfold A at he
  rw [signed_power] at he
  intro x
  have mod : ((∑ f ∈ F, c f * a (x-(p*n) • f) : ℤ) : ZMod p) = 0 := by
    simpa only [LinearMap.sum_apply,LinearMap.smul_apply,Finset.sum_apply,Pi.smul_apply,
      smul_eq_mul,shiftOp,LinearMap.coe_mk,AddHom.coe_mk,b,Int.cast_sum,Int.cast_mul,
      Pi.zero_apply] using congrFun he x
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp mod)
  have bd : |∑ f ∈ F, c f * a (x-(p*n) • f)| ≤ ∑ f ∈ F, |c f| := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun f _ => ?_)
    rcases ha (x-(p*n) • f) with e|e <;> rw [e] <;> simp
  unfold mass at big
  have := abs_le.mp bd
  rw [Int.natAbs_natCast]
  omega

end SignedPrime

lemma RelZ.factor {F : Finset G} {a c : G → ℤ}
    (ha : ∀ x, a x = 0 ∨ a x = 1)
    (m : ℕ) (good : ∀ p : ℕ, p.Prime → p ∣ m → mass F c+2 < p) :
    ∀ n, RelZ F c a n → RelZ F c a (m*n) := by
  induction m using Nat.recOnMul with
  | zero =>
    have := good 2 Nat.prime_two (dvd_zero _)
    omega
  | one => simp
  | prime p hp =>
    have : Fact p.Prime := ⟨hp⟩
    intro n hn
    exact hn.prime ha (by have := good p hp dvd_rfl; omega)
  | mul i j hi hj =>
    intro n hn
    rw [mul_assoc]
    exact hi (fun p hp h => good p hp (dvd_mul_of_dvd_left h j)) _
      (hj (fun p hp h => good p hp (dvd_mul_of_dvd_right h i)) _ hn)

lemma dilation {a : G → ℝ} {F : Finset G} {c : G → ℤ} {r : ℕ}
    (ha : Binary a) (eq : ∀ x : G, ∑ f ∈ F, (c f:ℝ) * a (x-f) = 0)
    (big : mass F c ≤ r) (k : ℕ) (x : G) :
    ∑ f ∈ F, (c f:ℝ) * a (x-(1+k*(r+2).factorial) • f) = 0 := by
  classical
  let b := fun x => if a x = 1 then (1:ℤ) else 0
  have hb (y) : b y = 0 ∨ b y = 1 := by unfold b; split <;> simp
  have eb (y) : (b y:ℝ) = a y := by
    rcases ha y with e|e <;> simp [b,e]
  have base : RelZ F c b 1 := by
    intro y
    apply (Int.cast_injective (α:=ℝ))
    simp only [Int.cast_sum,Int.cast_mul,eb,one_smul,eq,Int.cast_zero]
  have rel : RelZ F c b (1+k*(r+2).factorial) := by
    rw [← mul_one (1+k*(r+2).factorial)]
    apply RelZ.factor hb _ _ _ base
    intro p hp hd
    by_contra! bad
    have hm : p ∣ (r+2).factorial := Nat.dvd_factorial hp.pos (by omega)
    have h1 : p ∣ 1 := by simpa using Nat.dvd_sub hd (dvd_mul_of_dvd_right hm k)
    exact hp.ne_one (Nat.dvd_one.mp h1)
  simpa only [Int.cast_sum,Int.cast_mul,eb,Int.cast_zero] using
    congrArg (fun y : ℤ => (y:ℝ)) (rel x)

def Annihilated (a : G → ℝ) : Prop :=
  ∃ (F : Finset G) (c : G → ℤ), 0 ∈ F ∧ c 0 ≠ 0 ∧
    ∀ x, ∑ f ∈ F, (c f:ℝ) * a (x-f) = 0

lemma common_ann {V : Type} [Fintype V] {a : V → G → ℝ}
    (h : ∀ i, Annihilated (a i)) :
    ∃ (F : Finset G) (c : V → G → ℤ), 0 ∈ F ∧ (∀ i, c i 0 ≠ 0) ∧
      ∀ i x, ∑ f ∈ F, (c i f:ℝ) * a i (x-f) = 0 := by
  classical
  choose S b mem nz r using h
  let F := insert (0:G) (univ.biUnion S)
  let c := fun i z => if z ∈ S i then b i z else 0
  refine ⟨F,c,mem_insert_self _ _,fun i => by simp [c,mem,nz],?_⟩
  intro i x
  have sub : S i ⊆ F := fun z hz =>
    mem_insert_of_mem (mem_biUnion.mpr ⟨i,mem_univ i,hz⟩)
  rw [← sum_subset sub (fun z _ hz => by simp [c,hz])]
  exact (sum_congr rfl fun z hz => by rw [show c i z = b i z from if_pos hz]).trans
    (r i x)

end EAnn

section ETerms

/-! Decomposing all variables along one list of directions. -/

lemma directional {V : Type} [Fintype V] {a : V → G → ℝ}
    (bin : ∀ i, Binary (a i)) (ann : ∀ i, Annihilated (a i)) :
    ∃ (D : Finset G) (n : ℕ) (φ : V → G → G → ℝ) (B : ℝ),
      (∀ z ∈ D, z ≠ 0) ∧ 0 < n ∧
      (∀ i z, Periodic (φ i z) (n • z)) ∧ (∀ i x, ∑ z ∈ D, φ i z x = a i x) ∧
      ∀ i x, ∑ z ∈ D, |φ i z x| ≤ B := by
  obtain ⟨F,c,mem,nz,rel⟩ := common_ann ann
  let r := univ.sup (fun i => mass F (c i))
  let n := (r+2).factorial
  have bd (i y) : |a i y| ≤ 1 := by
    rcases bin i y with e|e <;> simp [e]
  choose b hm bp bb using fun i z => along_mean (bd i) (-(n • z))
  let w := fun i z => -(c i z:ℝ) / (c i 0:ℝ)
  let φ := fun i z x => w i z * b i z (x-z)
  let D := F.erase 0
  let B := ∑ i, ∑ z ∈ D, |w i z|
  refine ⟨D,n,φ,B,fun _ h => (mem_erase.mp h).1,Nat.factorial_pos _,?_,?_,?_⟩
  · intro i z x
    have per : Periodic (b i z) (n • z) := by simpa only [neg_neg] using (bp i z).neg
    unfold φ
    rw [add_sub_right_comm,per _]
  · intro i x
    have e : ∑ z ∈ F, (c i z:ℝ) * b i z (x-z) = 0 := by
      have m := Mean.sum (u:=fun z k => (c i z:ℝ) * a i (x-z + k • (-(n • z))))
        (x:=fun z => (c i z:ℝ) * b i z (x-z)) F (fun z _ => (hm i z _).mul _)
      refine m.eq_const fun k => ?_
      have dl := dilation (bin i) (rel i) (r:=r)
        (le_sup (f:=fun j => mass F (c j)) (mem_univ i)) k x
      simpa only [n,smul_neg,← sub_eq_add_neg,sub_sub,add_smul,one_smul,mul_smul] using dl
    have b0 : b i 0 = a i := (hm i 0).fix (by simp only [smul_zero,neg_zero]; exact fun _ => by simp)
    rw [← add_sum_erase _ _ mem,b0,sub_zero] at e
    have nn : (c i 0:ℝ) ≠ 0 := by exact_mod_cast nz i
    have form (z) : φ i z x = -((c i z:ℝ)*b i z (x-z)) / (c i 0:ℝ) := by
      unfold φ w
      ring
    simp only [form,← sum_div,sum_neg_distrib]
    rw [div_eq_iff nn]
    unfold D
    linarith
  · intro i x
    refine le_trans ?_ (single_le_sum (f:=fun j => ∑ z ∈ D, |w j z|)
      (fun _ _ => sum_nonneg (fun _ _ => abs_nonneg _)) (mem_univ i))
    apply sum_le_sum
    intro z _
    unfold φ
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (bb i z _)

lemma directors {D : Finset G} (nz : ∀ z ∈ D, z ≠ 0) :
    ∃ (r : G → G), (∀ z ∈ D, r z ∈ D ∧ wedge z (r z) = 0) ∧
      ∀ u ∈ D.image r, ∀ v ∈ D.image r, v ≠ u → wedge u v ≠ 0 := by
  let S := fun z => {u | u ∈ D ∧ wedge z u = 0}
  let r := fun z => pick (S z)
  have ok (z) (hz : z ∈ D) : r z ∈ D ∧ wedge z (r z) = 0 :=
    picked (s:=S z) ⟨z,hz,wedge_self z⟩
  have same (z y) (hz : z ∈ D) (hy : y ∈ D) (par : wedge z y = 0) :
      r z = r y := by
    apply congrArg pick
    ext u
    exact ⟨fun e => ⟨e.1,wedge_trans (nz _ hz) (by rw [rev_wedge,par,neg_zero]) e.2⟩,
      fun e => ⟨e.1,wedge_trans (nz _ hy) par e.2⟩⟩
  refine ⟨r,ok,?_⟩
  intro x hx y hy ne par
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  have u' := ok u hu
  have v' := ok v hv
  exact ne ((same v _ hv v'.1 v'.2).trans
    ((same _ _ u'.1 v'.1 par).symm.trans (same u _ hu u'.1 u'.2).symm))

lemma sep_scale {m : ℕ} (pos : 0 < m) {v w : G} (nz : wedge v w ≠ 0) :
    wedge (m • v) (m • w) ≠ 0 := by
  have e : wedge (m • v) (m • w) = (m:ℤ)*m*wedge v w := by
    simp only [wedge,Prod.smul_fst,Prod.smul_snd]
    simp only [nsmul_eq_mul]
    ring
  rw [e]
  exact mul_ne_zero (by positivity) nz

/-- The periodic replacement theorem for any finite binary exact-one system.
One output preserves all the input equations whose offsets lie in F. -/
theorem exact_periodic {V : Type} [Fintype V] {a : V → G → ℝ}
    (bin : ∀ i, Binary (a i)) (ann : ∀ i, Annihilated (a i)) (F : Finset G) :
    ∃ b n, KeepsOn F a b ∧ (∀ i, Binary (b i)) ∧ 0 < n ∧ ∀ i, Uniform (b i) n := by
  obtain ⟨D,n,φ,B,nz,hn,p,e,bnd⟩ := directional bin ann
  obtain ⟨r,ok,sep⟩ := directors nz
  obtain ⟨l,hl,par⟩ := line_multiples D
  let S := D.image r
  let h := fun j : ↥S => (n*l) • j.val
  let f := fun (x : G) (i : V) (j : ↥S) => ∑ z ∈ D with r z = j.val, φ i z x
  have full : total f = a := by
    funext i x
    exact (sum_coe_sort S (fun j => ∑ z ∈ D with r z = j, φ i z x)).trans
      ((sum_fiberwise_of_maps_to (g:=r) (s:=D) (t:=S)
        (fun _ hz => mem_image_of_mem r hz) (fun z => φ i z x)).trans (e i x))
  have s : Spec a h B f := by
    refine ⟨?_,?_,by rw [full]; exact bin,by rw [full]; exact Keeps.refl a⟩
    · intro x i j
      unfold f
      exact (abs_sum_le_sum_abs _ _).trans
        ((sum_le_sum_of_subset_of_nonneg (filter_subset _ D)
          (fun _ _ _ => abs_nonneg _)).trans (bnd i x))
    · intro i j x
      apply sum_congr rfl
      intro z hz
      obtain ⟨mem,eq⟩ := mem_filter.mp hz
      obtain ⟨k,hk⟩ := par _ mem (nz z mem) _ (ok _ mem).2
      unfold h
      rw [← eq,mul_smul,hk,smul_comm n k]
      exact (p i z).zsmul k x
  have nn (j : ↥S) : h j ≠ 0 := by
    obtain ⟨z,hz,e⟩ := mem_image.mp j.property
    exact nonzero_scale (Nat.mul_pos hn hl) (nz _ (e ▸ (ok z hz).1))
  exact periodic_terms ⟨_,s⟩ nn (fun j k ne =>
    sep_scale (Nat.mul_pos hn hl) (sep _ j.property _ k.property (fun v =>
      ne (Subtype.ext v)))) F

end ETerms

section EAlgebra

/-! Integer kernels acting on real configurations. -/

abbrev Kernel := AddMonoidAlgebra ℤ G
abbrev Arr := G → ℝ

def shiftsZ : Multiplicative G →* Module.End ℤ Arr where
  toFun v := {
    toFun := fun a x => a (x-v.toAdd)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  map_one' := by
    ext a x
    exact congrArg a (sub_zero x)
  map_mul' v w := by
    ext a x
    exact congrArg a (sub_sub x v.toAdd w.toAdd).symm

noncomputable def act : Kernel →ₐ[ℤ] Module.End ℤ Arr :=
  (AddMonoidAlgebra.lift ℤ _ G) shiftsZ

def Killed (a : Arr) : Prop := ∃ f : Kernel, f ≠ 0 ∧ act f a = 0

noncomputable def atom (v : G) (n : ℤ) : Kernel := AddMonoidAlgebra.single v n

lemma act_atom (v : G) (n : ℤ) (a : Arr) (x : G) :
    act (atom v n) a x = (n:ℝ) * a (x-v) := by
  rw [act,atom,AddMonoidAlgebra.lift_single,LinearMap.smul_apply,Pi.smul_apply,
    zsmul_eq_mul]
  rfl

lemma act_total {I : Type} (S : Finset I) (q : I → Kernel) (a : Arr) (x : G) :
    act (∑ i ∈ S, q i) a x = ∑ i ∈ S, act (q i) a x := by
  rw [map_sum,LinearMap.sum_apply,Finset.sum_apply]

lemma Killed.to_ann {a : Arr} (h : Killed a) : Annihilated a := by
  obtain ⟨p,np,e⟩ := h
  have n : p.coeff ≠ 0 := fun z => np (AddMonoidAlgebra.ext z)
  obtain ⟨v,hv⟩ := Finsupp.support_nonempty_iff.mpr n
  let D := p.coeff.support.image (· - v)
  refine ⟨D,fun z => p.coeff (z+v),mem_image.mpr ⟨v,hv,sub_self v⟩,
    by simpa only [zero_add] using Finsupp.mem_support_iff.mp hv,?_⟩
  intro x
  have id : ∑ z ∈ p.coeff.support, atom z (p.coeff z) = p := AddMonoidAlgebra.sum_coeff_single p
  have zero := act_total p.coeff.support (fun z => atom z (p.coeff z)) a (x+v)
  rw [id,e,Pi.zero_apply] at zero
  unfold D
  rw [sum_image (fun z _ y _ hy => sub_left_injective hy)]
  have e' (z : G) : x-(z-v) = x+v-z := by abel
  simpa only [act_atom,sub_add_cancel,e'] using zero.symm

lemma Killed.const {a : Arr} (e : ∀ x y, a x = a y) : Killed a := by
  refine ⟨atom 0 1 - atom east 1,sub_ne_zero.mpr ?_,?_⟩
  · intro eq
    have z := congrArg (fun f : Kernel => f.coeff east) eq
    simp [atom,east_nz] at z
  · funext x
    rw [map_sub,LinearMap.sub_apply,Pi.sub_apply,act_atom,act_atom,e (x-east) (x-0),sub_self]
    rfl

lemma Killed.pull {a : Arr} {f : Kernel} (h : Killed (act f a)) (nz : f ≠ 0) : Killed a := by
  obtain ⟨g,ng,e⟩ := h
  exact ⟨g*f,mul_ne_zero ng nz,by rw [map_mul,Module.End.mul_apply,e]⟩

lemma Killed.sub {a b : Arr} (u : Killed a) (v : Killed b) : Killed (a-b) := by
  obtain ⟨f,hf,e⟩ := u
  obtain ⟨g,hg,d⟩ := v
  refine ⟨f*g,mul_ne_zero hf hg,?_⟩
  have z : act (f*g) a = 0 := by rw [mul_comm,map_mul,Module.End.mul_apply,e,map_zero]
  rw [map_sub,z,map_mul,Module.End.mul_apply,d,map_zero,sub_zero]

lemma Killed.sum {I : Type} {f : I → Arr} (S : Finset I)
    (h : ∀ i ∈ S, Killed (f i)) : Killed (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact Killed.const fun x y => by simp
  | @insert i S hi ih =>
    obtain ⟨p,np,e⟩ := h i (mem_insert_self _ _)
    obtain ⟨q,nq,d⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    refine ⟨p*q,mul_ne_zero np nq,?_⟩
    have z : act (p*q) (f i) = 0 := by rw [mul_comm,map_mul,Module.End.mul_apply,e,map_zero]
    rw [sum_insert hi,map_add,z,map_mul,Module.End.mul_apply,d,map_zero,add_zero]

lemma Killed.push {a : Arr} (h : Killed a) (f : Kernel) : Killed (act f a) := by
  obtain ⟨p,np,e⟩ := h
  refine ⟨p,np,?_⟩
  rw [← Module.End.mul_apply,← map_mul,mul_comm,map_mul,Module.End.mul_apply,e,map_zero]

lemma finite_kernel {F : Finset G} {c : G → ℤ} (nz : ∃ d ∈ F, c d ≠ 0) :
    (∑ d ∈ F, atom d (c d)) ≠ 0 := by
  obtain ⟨d,hd,ne⟩ := nz
  intro e
  have z := congrArg (fun f : Kernel => f.coeff d) e
  simp only [atom,AddMonoidAlgebra.coeff_sum,AddMonoidAlgebra.coeff_single,
    Finsupp.finsetSum_apply,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply] at z
  rw [sum_eq_single_of_mem d hd (fun y _ yd => by simp [yd]),Finsupp.single_eq_same] at z
  exact ne z

lemma killed_affine {a : G → Bool} {D : Finset G} {c : G → ℤ}
    (nz : ∃ d ∈ D, c d ≠ 0)
    (h : ∀ x y : G, (∑ d ∈ D, if a (x-d) then c d else 0) =
      ∑ d ∈ D, if a (y-d) then c d else 0) : Killed (bit a) := by
  apply Killed.pull _ (finite_kernel nz)
  apply Killed.const
  intro x y
  have ee (v : G) : act (∑ d ∈ D, atom d (c d)) (bit a) v =
      ((∑ d ∈ D, if a (v-d) then c d else 0 : ℤ):ℝ) := by
    rw [act_total,Int.cast_sum]
    apply sum_congr rfl
    intro i _
    rw [act_atom,bit]
    split <;> simp
  rw [ee,ee,h x y]

lemma kernel_one {I : Type} [Fintype I] [Nonempty I] (d : I → G) :
    (∑ i, atom (d i) 1) ≠ 0 := by
  intro e
  have z := congrArg (fun f : Kernel => act f (fun _ => 1) 0) e
  simp only [act_total,act_atom,Int.cast_one,mul_one,sum_const,card_univ,nsmul_eq_mul,
    map_zero,LinearMap.zero_apply,Pi.zero_apply] at z
  exact (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) z

lemma kill_last {I J : Type} [Fintype I] [Fintype J] [Nonempty J]
    {a : I → Arr} {d : I → J → G}
    (row : ∀ x, ∑ i, ∑ j, a i (x-d i j) = 1)
    (e : I) (h : ∀ i, i ≠ e → Killed (a i)) : ∀ i, Killed (a i) := by
  classical
  let f := fun i => ∑ j, atom (d i j) 1
  let g := fun i => act (f i) (a i)
  have eq : ∑ i, g i = fun _ => (1:ℝ) := by
    funext x
    simp only [g,f,Finset.sum_apply,act_total,act_atom,Int.cast_one,one_mul,row]
  intro i
  by_cases ie : i = e
  · subst i
    apply Killed.pull _ (kernel_one (d e))
    have out := Killed.sum (f:=g) (univ.erase e)
      (fun k hk => (h k (mem_erase.mp hk).1).push _)
    have er : g e = (fun _ => (1:ℝ)) - ∑ i ∈ univ.erase e, g i := by
      rw [eq_sub_iff_add_eq,add_sum_erase _ _ (mem_univ e),eq]
    change Killed (g e)
    rw [er]
    exact (Killed.const (fun _ _ => rfl)).sub out
  · exact h i ie

end EAlgebra

section EShape

/-! Applying periodic replacement to the four rotation variables. -/

def shiftCell {P : Finset G} (z : Fin 4 × ↥P) := -(rot90^[z.1.val] z.2.val)

lemma one_bit {I : Type} [Fintype I] {u : I → Bool} (h : ∃! i, u i = true) :
    (∑ i, if u i then (1:ℝ) else 0) = 1 := by
  obtain ⟨i,hi,e⟩ := h
  rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ ne => if_neg (fun b => ne (e j b))),
    if_pos hi]

lemma input_row {P : Finset G} {a : Fin 4 → G → Bool}
    (one : ∀ x, ∃! z : Fin 4 × ↥P, a z.1 (x-rot90^[z.1.val] z.2.val) = true) :
    Row (fun i => bit (a i)) Prod.fst (shiftCell (P:=P)) := by
  intro x
  simpa only [shiftCell,bit,← sub_eq_add_neg] using
    one_bit (u:=fun z : Fin 4 × ↥P => a z.1 (x-rot90^[z.1.val] z.2.val)) (one x)

lemma columns {P : Finset G} (poly : IsPolyomino P) {a : Fin 4 → G → Bool}
    (one : ∀ x, ∃! z : Fin 4 × ↥P, a z.1 (x-rot90^[z.1.val] z.2.val) = true)
    (e : Fin 4) (aff : ∀ i, i ≠ e → ∃ (D : Finset G) (c : G → ℤ),
        (∃ d ∈ D, c d ≠ 0) ∧ ∀ x y : G,
          (∑ d ∈ D, if a i (x-d) then c d else 0) =
          ∑ d ∈ D, if a i (y-d) then c d else 0) :
    ∀ i, Annihilated (bit (a i)) := by
  have : Nonempty ↥P := poly.1.to_subtype
  have row (x : G) : ∑ i : Fin 4, ∑ j : ↥P, bit (a i) (x-rot90^[i.val] j.val) = 1 := by
    have r := input_row one x
    simpa only [Fintype.sum_prod_type,shiftCell,← sub_eq_add_neg] using r
  have k : ∀ i, Killed (bit (a i)) := by
    apply kill_last (d:=fun (i : Fin 4) (j : ↥P) => rot90^[i.val] j.val) row e
    intro i hi
    obtain ⟨D,c,nz,h⟩ := aff i hi
    exact killed_affine nz h
  exact fun i => (k i).to_ann

lemma one_real {I : Type} [Fintype I] (u : I → ℝ) (bin : ∀ i, u i = 0 ∨ u i = 1)
    (one : ∑ i, u i = 1) : ∃! i, u i = 1 := by
  have p : Normal u := ⟨fun i => by rcases bin i with e|e <;> simp [e],one⟩
  have ex : ∃ i, u i = 1 := by
    by_contra! n
    have z (i) := (bin i).resolve_right (n i)
    simp only [z,sum_const_zero,zero_ne_one] at one
  obtain ⟨i,e⟩ := ex
  refine ⟨i,e,fun j hj => ?_⟩
  by_contra ne
  have b := p.pair ne
  linarith

lemma placement_tiling {P : Finset G} {a : Fin 4 → G → ℝ} {v : G}
    (row : Row a Prod.fst (shiftCell (P:=P))) (bin : ∀ i, Binary (a i))
    (per : ∀ i, Periodic (a i) v) :
    ∃ T : Set (Finset G), (∀ A ∈ T, IsCopy P A) ∧
      (∀ x, ∃! A, A ∈ T ∧ x ∈ A) ∧ ∀ A ∈ T, A.image (· + v) ∈ T := by
  let put := fun (k : Fin 4) (y : G) => P.image fun p => rot90^[k.val] p + y
  let T := {A | ∃ k y, a k y = 1 ∧ A = put k y}
  refine ⟨T,?_,?_,?_⟩
  · rintro _ ⟨k,y,_,rfl⟩
    exact ⟨k.val,y,rfl⟩
  · intro x
    have h : ∃! z : Fin 4 × ↥P, a z.1 (x-rot90^[z.1.val] z.2.val) = 1 := by
      apply one_real _ (fun _ => bin _ _)
      simpa only [shiftCell,← sub_eq_add_neg] using row x
    obtain ⟨⟨k,p⟩,hk,u⟩ := h
    refine ⟨put k (x-rot90^[k.val] p.val),⟨⟨_,_,hk,rfl⟩,
      mem_image.mpr ⟨p.val,p.property,add_sub_cancel _ _⟩⟩,?_⟩
    rintro _ ⟨⟨l,y,hy,rfl⟩,mem⟩
    obtain ⟨s,hs,eq⟩ := mem_image.mp mem
    have ey : y = x-rot90^[l.val] s := by rw [← eq,add_sub_cancel_left]
    have z : (l,(⟨s,hs⟩ : ↥P)) = (k,p) := u (l,⟨s,hs⟩) (by simpa only [ey] using hy)
    rw [ey]
    exact congrArg (fun w : Fin 4 × ↥P => put w.1 (x-rot90^[w.1.val] w.2.val)) z
  · rintro _ ⟨k,y,hy,rfl⟩
    exact ⟨k,y+v,(per k y).trans hy,by simp [put,image_image,comp_def,add_assoc]⟩

end EShape

end LatticeCover

open LatticeCover

theorem OMA.solution : OMA.R_mse_100293_c2_R1_H2_R1.H1 := by
  rintro P poly ⟨a,h,e,aff⟩
  have bin (i : Fin 4) : Binary (bit (a i)) := by
    intro x
    unfold bit
    split <;> simp
  let F := univ.image (shiftCell (P:=P))
  obtain ⟨b,n,keep,bb,hn,per⟩ := exact_periodic bin (columns poly h e aff) F
  have row := keep (Fin 4 × ↥P) Prod.fst shiftCell
    (fun t => mem_image_of_mem _ (mem_univ t)) (input_row h)
  obtain ⟨T,cp,u,p⟩ := placement_tiling row bb (fun i => per i east)
  exact ⟨T,n • east,nonzero_scale hn east_nz,cp,u,p⟩
