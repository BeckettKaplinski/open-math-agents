import OMAReductions.R_oeis_a257881_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @kumagi
namespace OMA.R_oeis_a257881_R1_H2_R1_H1_R1_H1_R1_H2_R1
open OMA.S_oeis_a257881 Finset
open scoped Classical

/-- Compare the signed moves with a core and an outer shell.
The leading terms of both bounds are attained when there are no
exceptions. Use a second threshold u to limit the cost of moderate
exceptions to the first band. -/
def H1 : Prop := ∀ (k r u : ℤ), 0 ≤ r → r ≤ u → u ≤ k → ∀ S : Finset ℤ,
    (S.card : ℤ) = 2*k → 0 ∉ S → (∀ z ∈ S, |z| ≤ 4*k) →
    let holes := fun t : ℤ => (((Icc (t-k) (k-t)).erase 0 \ S).card : ℤ)
    let far := fun t : ℤ => ((S.filter fun z => (k:ℤ)+t < |z|).card : ℤ)
    k*(k+1) + r*holes r + (r+1)*far r ≤ ∑ z ∈ S, |z| ∧
      (∑ z ∈ S, |z|) ≤ k*(k+1) + 2*r^2 + u*(holes r + far r) +
        (k-u)*holes u + (3*(k:ℤ)-u)*far u

/-- Four counts suffice on a subsequence of prefixes. The seed
difference d is not counted as a move. Both widths may vary. -/
def H2 : Prop := ∀ d : ℤ, 0 ≤ d → ∀ M : ℕ, ∃ k ≥ M, ∃ r u : ℤ, 0 ≤ r ∧ r ≤ u ∧ u ≤ k ∧
    let S := (range (2*k)).image fun i => y 0 d (i+1)
    let holes := fun t : ℤ => (((Icc (t-k) (k-t)).erase 0 \ S).card : ℤ)
    let far := fun t : ℤ => ((S.filter fun z => (k:ℤ)+t < |z|).card : ℤ)
    25 * ((k:ℤ) + 2*r^2 + u*(holes r + far r) +
        (k-u)*holes u + (3*(k:ℤ)-u)*far u) ≤ (k:ℤ)^2

lemma interval_mass (b : ℤ) (hb : 0 ≤ b) :
    let C := (Icc (-b) b).erase 0
    (C.card : ℤ) = 2*b ∧ (∑ z ∈ C, |z|) = b*(b+1) := by
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hb
  clear hb
  induction n with
  | zero => simp
  | succ n ih =>
    let C := (Icc (-(n:ℤ)) n).erase 0
    let u := (n:ℤ)+1
    have h : (Icc (-u) u).erase 0 = insert (-u) (insert u C) := by
      ext z
      simp only [C, u, mem_erase, mem_Icc, mem_insert]
      omega
    have hu : u ∉ C := by simp [C,u]
    have hl : -u ∉ insert u C := by
      simp only [C,u,mem_insert,mem_erase,mem_Icc]
      omega
    obtain ⟨hc,hs⟩ := ih
    change (C.card : ℤ) = _ at hc
    change (∑ z ∈ C, |z|) = _ at hs
    change (((Icc (-u) u).erase 0).card : ℤ) = 2*u ∧
      (∑ z ∈ (Icc (-u) u).erase 0, |z|) = u*(u+1)
    rw [h, card_insert_of_notMem hl, card_insert_of_notMem hu,
      sum_insert hl, sum_insert hu, hs, abs_neg, abs_of_nonneg (show 0 ≤ u by unfold u; omega)]
    unfold u
    constructor
    · omega
    · ring

lemma exchange (S T : Finset ℤ) (k : ℤ) (hc : S.card = T.card) :
    (∑ z ∈ S, |z|) - (∑ z ∈ T, |z|) =
      (∑ z ∈ S \ T, (|z|-k)) + ∑ z ∈ T \ S, (k-|z|) := by
  have e (A B : Finset ℤ) :
      (∑ z ∈ A \ B, (|z|-k)) + (∑ z ∈ A ∩ B, (|z|-k)) =
        (∑ z ∈ A, |z|) - (A.card:ℤ)*k := by
    rw [← sum_union (show Disjoint (A \ B) (A ∩ B) by
      exact disjoint_left.mpr fun _ h g => (mem_sdiff.mp h).2 (mem_inter.mp g).2),
      sdiff_union_inter, sum_sub_distrib, sum_const, nsmul_eq_mul]
  have h := e T S
  rw [inter_comm] at h
  have h' := e S T
  rw [hc] at h'
  rw [show (∑ z ∈ T \ S, (k-|z|)) = -(∑ z ∈ T \ S, (|z|-k)) by
    rw [← sum_neg_distrib]; simp]
  linarith

/-- A filled core plus two outer intervals attains the upper bound
with no exceptions. Both the cardinality and mass are exact. -/
lemma extremizer (k r : ℤ) (hr : 0 ≤ r) (hk : r ≤ k) :
    let B := fun b : ℤ => (Icc (-b) b).erase 0
    let T := B (k-r) ∪ (B (k+r) \ B k)
    (T.card : ℤ) = 2*k ∧ (∑ z ∈ T, |z|) = k*(k+1)+2*r^2 := by
  intro B T
  have mono {a b : ℤ} (h : a ≤ b) : B a ⊆ B b := by
    intro z
    simp only [B, mem_erase, mem_Icc]
    omega
  have sub : B k ⊆ B (k+r) := mono (by omega)
  have dis : Disjoint (B (k-r)) (B (k+r) \ B k) :=
    disjoint_left.mpr fun _ h g => (mem_sdiff.mp g).2 (mono (by omega : k-r ≤ k) h)
  have mass (b : ℤ) (hb : 0 ≤ b) :
      ((B b).card : ℤ) = 2*b ∧ (∑ z ∈ B b, |z|) = b*(b+1) := interval_mass b hb
  obtain ⟨a,u⟩ := mass (k-r) (by omega)
  obtain ⟨b,v⟩ := mass k (by omega)
  obtain ⟨c,w⟩ := mass (k+r) (by omega)
  unfold T
  rw [card_union_of_disjoint dis, card_sdiff_of_subset sub, sum_union dis,
    sum_sdiff_eq_sub sub, u, v, w]
  constructor
  · omega
  · ring

lemma pay (A E F : Finset ℤ) (f : ℤ → ℤ) (u b : ℤ) (hu : 0 ≤ u) (hb : u ≤ b)
    (h : ∀ z ∈ A, f z ≤ b) (h' : ∀ z ∈ A, 0 < f z → z ∈ E)
    (h'' : ∀ z ∈ A, u < f z → z ∈ F) :
    (∑ z ∈ A, f z) ≤ u * E.card + (b-u) * F.card := by
  have aux (D : Finset ℤ) (w : ℤ) (hw : 0 ≤ w) :
      (∑ z ∈ A, if z ∈ D then w else 0) ≤ w * D.card := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm w]
    have hc : (A.filter (· ∈ D)).card ≤ D.card :=
      card_le_card fun _ hz => (mem_filter.mp hz).2
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hw
  refine le_trans ?_ (add_le_add (aux E u hu) (aux F (b-u) (by omega)))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro z hz
  specialize h z hz
  specialize h' z hz
  specialize h'' z hz
  split_ifs <;> grind

lemma charge (A E : Finset ℤ) (f : ℤ → ℤ) (w : ℤ) (he : E ⊆ A)
    (h : ∀ z ∈ A, 0 ≤ f z) (h' : ∀ z ∈ E, w ≤ f z) :
    w * E.card ≤ ∑ z ∈ A, f z := by
  calc
    _ = ∑ _z ∈ E, w := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ z ∈ E, f z := sum_le_sum h'
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg he fun z hz _ => h z hz

theorem band : H1 := by
  intro k r u hr hu hub S hs hz hcap holes far
  have hk := hu.trans hub
  let B := fun b : ℤ => (Icc (-b) b).erase 0
  let T := B (k-r) ∪ (B (k+r) \ B k)
  obtain ⟨ht,mt⟩ := extremizer k r hr hk
  change (T.card:ℤ) = _ at ht
  change (∑ z ∈ T, |z|) = _ at mt
  have mem (b z : ℤ) : z ∈ B b ↔ z ≠ 0 ∧ |z| ≤ b := by
    simp only [B, mem_erase, mem_Icc, abs_le]
  have nz (z : ℤ) (h : z ∈ S) : z ≠ 0 := by rintro rfl; contradiction
  constructor
  · obtain ⟨hc,mc⟩ := interval_mass k (by omega)
    change ((B k).card : ℤ) = _ at hc
    change (∑ z ∈ B k, |z|) = _ at mc
    have e := exchange S (B k) k (by omega)
    have f : (r+1)*far r ≤ ∑ z ∈ S \ B k, (|z|-k) := by
      apply charge (S \ B k) (S.filter fun z => k+r < |z|) _ _
      · intro z h
        obtain ⟨h,g⟩ := mem_filter.mp h
        exact mem_sdiff.mpr ⟨h,fun e' => by have := ((mem _ _).mp e').2; omega⟩
      · intro z h
        obtain ⟨h,g⟩ := mem_sdiff.mp h
        exact sub_nonneg.mpr (le_of_not_ge fun hl => g ((mem k z).mpr ⟨nz z h,hl⟩))
      · intro z h
        have := (mem_filter.mp h).2
        omega
    have g : r*holes r ≤ ∑ z ∈ B k \ S, (k-|z|) := by
      apply charge (B k \ S) ((Icc (r-k) (k-r)).erase 0 \ S) _ _
      · intro z
        simp only [mem_sdiff, B, mem_erase, mem_Icc]
        rintro ⟨⟨hz₀,hl,hu₀⟩,hs₀⟩
        exact ⟨⟨hz₀,by omega,by omega⟩,hs₀⟩
      · exact fun z h => sub_nonneg.mpr ((mem k z).mp (mem_sdiff.mp h).1).2
      · intro z h
        obtain ⟨hl,hh⟩ := mem_Icc.mp (mem_erase.mp (mem_sdiff.mp h).1).2
        have : |z| ≤ k-r := abs_le.mpr ⟨by omega,hh⟩
        omega
    linarith only [e,f,g,mc]
  · have e := exchange S T k (by omega)
    have up : (∑ z ∈ S \ T, (|z|-k)) ≤ u*far r + (3*k-u)*far u := by
      apply pay (S \ T) (S.filter fun z => k+r < |z|) (S.filter fun z => k+u < |z|)
        _ u (3*k) (by omega) (by omega)
      · intro z h
        have := hcap z (mem_sdiff.mp h).1
        omega
      · intro z h hp
        obtain ⟨h,g⟩ := mem_sdiff.mp h
        refine mem_filter.mpr ⟨h,lt_of_not_ge fun hl => g (mem_union_right _ ?_)⟩
        exact mem_sdiff.mpr ⟨(mem _ _).mpr ⟨nz z h,hl⟩,
          fun h' => by have := ((mem _ _).mp h').2; omega⟩
      · intro z h hp
        exact mem_filter.mpr ⟨(mem_sdiff.mp h).1,by omega⟩
    have down : (∑ z ∈ T \ S, (k-|z|)) ≤ u*holes r + (k-u)*holes u := by
      apply pay (T \ S) ((Icc (r-k) (k-r)).erase 0 \ S)
        ((Icc (u-k) (k-u)).erase 0 \ S) _ u k (by omega) hub
      · intro z _
        have := abs_nonneg z
        omega
      · intro z h hp
        obtain ⟨h,g⟩ := mem_sdiff.mp h
        rw [show r-k = -(k-r) by ring]
        refine mem_sdiff.mpr ⟨?_,g⟩
        rcases mem_union.mp h with h|h
        · exact h
        obtain ⟨h,j⟩ := mem_sdiff.mp h
        exact (j ((mem k z).mpr ⟨((mem _ _).mp h).1,by omega⟩)).elim
      · intro z h hp
        obtain ⟨h,g⟩ := mem_sdiff.mp h
        have z0 : z ≠ 0 := by
          rcases mem_union.mp h with h|h
          · exact (mem_erase.mp h).1
          · exact (mem_erase.mp (mem_sdiff.mp h).1).1
        have h' := abs_le.mp (show |z| ≤ k-u by omega)
        exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨z0,mem_Icc.mpr ⟨by omega,h'.2⟩⟩,g⟩
    linarith only [e,mt,up,down]

-- Packing, endpoint and injectivity adapted from my earlier
-- reductions/oeis-a257881.R1.H1.R1.H1.R1.lean (PR 422691).
/-- In a forward move, every unvisited positive target below the
destination consumes a different used displacement. In either direction,
each shorter unused displacement of the same sign hits an old position. -/
lemma packing (A D : List ℤ) (ha : 0 ≤ A.headD 0) :
    let s := step A D
    let u := A.headD 0
    s ∉ D ∧ s ≠ 0 ∧ 1 ≤ u+s ∧
    (∀ h : ℤ, (0 < h ∧ h < s ∨ s < h ∧ h < 0) → h ∉ D → u+h ∈ A) ∧
    (0 < s → ∀ z : ℤ, 0 < z → z < u+s → z ∉ A → z-u ∈ D) := by
  intro s u
  have head : u = 0 ∨ u ∈ A := by cases A <;> simp [u]
  unfold s step
  split
  next hex =>
    let S := {h : ℤ | 1 - A.headD 0 ≤ h ∧ h < 0 ∧ h ∉ D ∧ A.headD 0 + h ∉ A}
    have hn : S.Nonempty := hex
    have hb : BddAbove S := ⟨0,fun _ h => h.2.1.le⟩
    obtain ⟨lo,hi,fresh,_⟩ := Int.csSup_mem hn hb
    change 1-A.headD 0 ≤ sSup S at lo
    change sSup S < 0 at hi
    refine ⟨fresh,hi.ne,by unfold u; exact sub_le_iff_le_add'.mp lo,?_,fun h => (hi.not_ge h.le).elim⟩
    intro h ht hd
    change 0 < h ∧ h < sSup S ∨ sSup S < h ∧ h < 0 at ht
    by_contra hbad
    have hle : h ≤ sSup S := le_csSup hb ⟨by omega,by omega,hd,hbad⟩
    omega
  next hn =>
    let S := {h : ℤ | 0 < h ∧ h ∉ D ∧ A.headD 0 + h ∉ A}
    let F := insert 0 (D.toFinset ∪ A.toFinset)
    let b := F.max' ⟨0,mem_insert_self _ _⟩
    have bound (z : ℤ) (hz : z ∈ F) : z ≤ b := le_max' F z hz
    have hb := bound 0 (mem_insert_self _ _)
    have hw : S.Nonempty := by
      refine ⟨b+1,by omega,fun h => ?_,fun h => ?_⟩
      · have := bound (b+1) (by simp [F,h])
        omega
      · have := bound (A.headD 0+(b+1)) (by simp only [F,mem_insert,mem_union,List.mem_toFinset,h,or_true])
        omega
    have hbd : BddBelow S := ⟨0,fun _ h => h.1.le⟩
    obtain ⟨hp,hf,_⟩ := Int.csInf_mem hw hbd
    have cover (z : ℤ) (hz : 0 < z) (hl : z < u+sInf S) (hm : z ∉ A) : z-u ∈ D := by
      by_contra hd
      have he : A.headD 0 + (z-u) ∉ A := by change u + (z-u) ∉ A; simpa using hm
      rcases lt_trichotomy z u with h|h|h
      · exact hn ⟨z-u,by change 1-u ≤ _; omega,by omega,hd,he⟩
      · subst z; rcases head with h|h
        · omega
        · contradiction
      · have := csInf_le hbd (show z-u ∈ S from ⟨by omega,hd,he⟩)
        omega
    change 0 < sInf S at hp
    refine ⟨hf,hp.ne',by change 1 ≤ u+sInf S; unfold u; omega,?_,fun _ => cover⟩
    intro h ht hd
    change 0 < h ∧ h < sInf S ∨ sInf S < h ∧ h < 0 at ht
    by_contra he
    have := csInf_le hbd (show h ∈ S from ⟨by omega,hd,he⟩)
    omega

lemma geometry (d : ℤ) (n : ℕ) :
    let A := (state 0 d n).1
    let D := (state 0 d n).2
    0 ∈ A ∧ A.length = n+1 ∧ D.length = n+1 ∧ 0 ≤ x 0 d n := by
  induction n with
  | zero => exact ⟨by simp [state],rfl,rfl,le_rfl⟩
  | succ n ih =>
    obtain ⟨hz,ha,hd,hx⟩ := ih
    have h := packing (state 0 d n).1 (state 0 d n).2 hx
    refine ⟨List.mem_cons_of_mem _ hz,?_,?_,?_⟩
    · exact congrArg Nat.succ ha
    · exact congrArg Nat.succ hd
    · exact le_trans (by decide) h.2.2.1

lemma jump (d : ℤ) (n : ℕ) :
    let D := (state 0 d n).2.toFinset
    let s := y 0 d (n+1)
    s ∉ D ∧ s ≠ 0 ∧ x 0 d (n+1) = x 0 d n + s ∧
      (state 0 d (n+1)).2.toFinset = insert s D ∧
      (0 < s → x 0 d (n+1) ≤ 2*(n:ℤ)+2 ∧ s ≤ n + ((D.filter (0 < ·)).card : ℤ) + 1) := by
  intro D s
  let A := (state 0 d n).1
  let u := x 0 d n
  obtain ⟨hz,ha,hd,hx⟩ := geometry d n
  obtain ⟨hf,hne,_,_,cover⟩ := packing A (state 0 d n).2 hx
  refine ⟨fun h => hf (List.mem_toFinset.mp h),hne,rfl,List.toFinset_cons,?_⟩
  intro hp
  have cov (z : ℤ) (h : 0 < z) (hl : z < u+s) (hm : z ∉ A) : z-u ∈ D :=
    List.mem_toFinset.mpr (cover hp z h hl hm)
  let B := A.toFinset.erase 0
  have hB : B.card ≤ n := by
    have hb := A.toFinset_card_le
    change A.length = n+1 at ha
    change (0 : ℤ) ∈ A at hz
    unfold B
    rw [card_erase_of_mem (List.mem_toFinset.mpr hz)]
    omega
  have hD : D.card ≤ n+1 := (List.toFinset_card_le _).trans hd.le
  have pack (l : ℤ) (T : Finset ℤ) (h : 0 ≤ l)
      (keep : ∀ z : ℤ, l < z → z-u ∈ D → z-u ∈ T) :
      u+s-l-1 ≤ (n:ℤ) + T.card := by
    have sub : Ioo l (u+s) ⊆ B ∪ T.image (u + ·) := by
      intro z hz
      obtain ⟨h₁,h₂⟩ := mem_Ioo.mp hz
      by_cases hm : z ∈ A
      · exact mem_union_left _ (mem_erase.mpr ⟨by omega,List.mem_toFinset.mpr hm⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨z-u,keep z h₁ (cov z (by omega) h₂ hm),by omega⟩)
    have bound := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add hB card_image_le))
    rw [Int.card_Ioo] at bound
    omega
  have e := pack 0 D le_rfl (fun _ _ h => h)
  have g := pack u (D.filter (0 < ·)) hx (fun _ hl h => mem_filter.mpr ⟨h,by omega⟩)
  change u+s ≤ _ ∧ _
  omega

theorem endpoint : ∀ (d : ℤ) (n : ℕ), 0 ≤ x 0 d n ∧ x 0 d n ≤ 2*(n:ℤ)+1 := by
  intro d n
  refine ⟨(geometry d n).2.2.2,?_⟩
  induction n with
  | zero => change (0:ℤ) ≤ _; norm_num
  | succ n ih =>
    obtain ⟨_,_,he,_,hg⟩ := jump d n
    by_cases h : 0 < y 0 d (n+1)
    · have := (hg h).1
      omega
    · omega

/-- Used differences persist, including across an arbitrary interval. -/
lemma persists (d : ℤ) {i j : ℕ} (h : i ≤ j) : y 0 d i ∈ (state 0 d j).2.toFinset := by
  induction j with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero h
    simp [state,y]
  | succ j ih =>
    rw [(jump d j).2.2.2.1]
    rcases h.eq_or_lt with he|hlt
    · rw [he]; exact mem_insert_self _ _
    · exact mem_insert_of_mem (ih (by omega))

lemma distinct (d : ℤ) : Function.Injective (y 0 d) := by
  intro i j he
  rcases lt_trichotomy i j with hl|h|hl
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    exact ((jump d j).1 (he ▸ persists d (by omega : i ≤ j))).elim
  · exact h
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    exact ((jump d i).1 (he.symm ▸ persists d (by omega : j ≤ i))).elim

/-- The bounds in H1 apply to the actual variation at every even
prefix, with no restriction on the initial difference. -/
theorem sandwich (h : H1) (d : ℤ) (k : ℕ) (r u : ℤ) (hr : 0 ≤ r) (hu : r ≤ u) (hk : u ≤ k) :
    let S := (range (2*k)).image fun i => y 0 d (i+1)
    let holes := fun t : ℤ => (((Icc (t-k) (k-t)).erase 0 \ S).card : ℤ)
    let far := fun t : ℤ => ((S.filter fun z => (k:ℤ)+t < |z|).card : ℤ)
    let V := ∑ i ∈ range (2*k), |y 0 d (i+1)|
    (k:ℤ)*(k+1) + r*holes r + (r+1)*far r ≤ V ∧ V ≤ k*(k+1:ℤ) + 2*r^2 + u*(holes r + far r) +
        (k-u)*holes u + (3*(k:ℤ)-u)*far u := by
  intro S holes far V
  let f := fun i => y 0 d (i+1)
  have inj : Function.Injective f := fun _ _ e => Nat.succ.inj (distinct d e)
  have hc : (S.card : ℤ) = 2*k := by
    rw [show S = (range (2*k)).image f from rfl, card_image_of_injective _ inj, card_range]
    push_cast
    rfl
  have hz : 0 ∉ S := by
    intro h0
    obtain ⟨i,_,e⟩ := mem_image.mp h0
    exact (jump d i).2.1 e
  have bound : ∀ z ∈ S, |z| ≤ 4*(k:ℤ) := by
    intro z hmem
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hmem
    have := mem_range.mp hi
    obtain ⟨_,_,he,_,hg⟩ := jump d i
    obtain ⟨hl,hu⟩ := endpoint d i
    have hp := (endpoint d (i+1)).1
    apply abs_le.mpr
    by_cases hpos : 0 < y 0 d (i+1)
    · have := (hg hpos).1
      omega
    · omega
  have ev : (∑ z ∈ S, |z|) = V := sum_image inj.injOn
  rw [← ev]
  exact h k r u hr hu hk S hc hz bound

theorem main : H1 → H2 → OMA.R_oeis_a257881_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro h dense d hd M
  obtain ⟨k,hm,r,u,hr,hu,hk,hb⟩ := dense d hd M
  refine ⟨2*k,by omega,?_⟩
  have hv := (sandwich h d k r u hr hu hk).2
  push_cast
  linarith only [hb,hv]

end OMA.R_oeis_a257881_R1_H2_R1_H1_R1_H1_R1_H2_R1
