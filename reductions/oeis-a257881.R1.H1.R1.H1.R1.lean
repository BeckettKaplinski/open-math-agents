import OMAReductions.R_oeis_a257881_R1_H1_R1
import Mathlib

-- Credit: @kumagi
namespace OMA.R_oeis_a257881_R1_H1_R1_H1_R1
open OMA.S_oeis_a257881 Finset
open scoped Classical

/-- Quantitative control of the endpoint. -/
def H1 : Prop := ∀ (d : ℤ) (n : ℕ), 0 ≤ x 0 d n ∧ x 0 d n ≤ 2*(n:ℤ)+1

/-- The gap area of S counts pairs consisting of a used magnitude and
a smaller, still absent positive magnitude. Compare the two areas along
arbitrarily late prefixes, with a linear allowance. -/
def H2 : Prop := ∀ d : ℤ, ∃ K : ℕ, ∀ N : ℕ, ∃ n ≥ N,
    let D := (state 0 d n).2.toFinset
    let P := D.filter (0 < ·)
    let Q := (D.filter (· < 0)).image Neg.neg
    let G := fun S : Finset ℤ => ∑ m ∈ S, (((Ioo 0 m) \ S).card : ℤ)
    G P ≤ G Q + K*((n:ℤ)+1)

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

theorem endpoint : H1 := by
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

/-- The excess above triangular packing is the number of missing-smaller
pairs. This identity does not require any recurrence. -/
lemma area (S : Finset ℤ) (h : ∀ z ∈ S, 0 < z) :
    2 * (∑ z ∈ S, z) = (S.card : ℤ)*(S.card+1) +
      2 * ∑ m ∈ S, (((Ioo 0 m) \ S).card : ℤ) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S ha ih =>
    have hS (z : ℤ) (hz : z ∈ S) : 0 < z := h z (mem_insert_of_mem hz)
    have hpos := h a (mem_insert_self _ _)
    have hne : a ∉ S := fun h => (ha a h).false
    have sub : S ⊆ Ioo 0 a := fun z hz => mem_Ioo.mpr ⟨hS z hz,ha z hz⟩
    have same (z : ℤ) (hz : z ≤ a) : Ioo 0 z \ insert a S = Ioo 0 z \ S := by
      ext t
      simp only [mem_sdiff,mem_Ioo,mem_insert]
      grind
    have he : ∑ z ∈ S, (((Ioo 0 z) \ insert a S).card : ℤ) =
        ∑ z ∈ S, (((Ioo 0 z) \ S).card : ℤ) :=
      sum_congr rfl fun z hz => by rw [same z (ha z hz).le]
    have hcard := card_le_card sub
    rw [Int.card_Ioo] at hcard
    have hc : ((Ioo 0 a \ S).card : ℤ) = a-1-S.card := by
      rw [card_sdiff_of_subset sub,Int.card_Ioo]
      omega
    rw [sum_insert hne,sum_insert hne,he,same a le_rfl,hc,card_insert_of_notMem hne]
    push_cast
    linarith [ih hS]

lemma ledger (d : ℤ) (n : ℕ) :
  let D := (state 0 d n).2.toFinset
  let P := D.filter (0 < ·)
  let Q := (D.filter (· < 0)).image Neg.neg
  P.card = ((range (n+1)).filter (fun i => 0 < y 0 d i)).card ∧
  Q.card = ((range (n+1)).filter (fun i => y 0 d i < 0)).card ∧
  n ≤ P.card + Q.card ∧ P.card + Q.card ≤ n+1 ∧
  (∑ z ∈ P, z) - (∑ z ∈ Q, z) = d + x 0 d n ∧
  (∑ z ∈ P, z) ≤ |d| + (P.card : ℤ)*(n+1) := by
  induction n with
  | zero =>
    have hz : (state 0 d 0).2.toFinset = {d} := by simp [state]
    have hy : y 0 d 0 = d := rfl
    have hx : x 0 d 0 = 0 := rfl
    rcases lt_trichotomy d 0 with h|h|h
    · simp [filter_singleton,hz,hy,hx,h,not_lt_of_ge h.le,abs_of_neg h]; omega
    · subst d; simp [filter_singleton,hz,hy,hx]
    · simp [filter_singleton,hz,hy,hx,h,not_lt_of_ge h.le,abs_of_pos h]
  | succ n ih =>
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := ih
    obtain ⟨hf,hne,he,hd,hu⟩ := jump d n
    let s := y 0 d (n+1)
    let D := (state 0 d n).2.toFinset
    let P := D.filter (0 < ·)
    let Q := (D.filter (· < 0)).image Neg.neg
    have hP : s ∉ P := fun h => hf (mem_filter.mp h).1
    have hQ : -s ∉ Q := by
      intro h
      obtain ⟨z,hz,eq⟩ := mem_image.mp h
      have heq : z = s := neg_injective eq
      subst z
      exact hf (mem_filter.mp hz).1
    have htop (p : ℕ → Prop) [DecidablePred p] : n+1 ∉ (range (n+1)).filter p :=
      fun h => (mem_range.mp (mem_filter.mp h).1).false
    unfold P D s at hP
    unfold Q D s at hQ
    dsimp only
    rw [hd,range_add_one (n := n+1)]
    rcases hne.lt_or_gt with h|h
    · simp only [filter_insert,if_pos h,if_neg (not_lt_of_ge h.le),image_insert,
        card_insert_of_notMem hQ,card_insert_of_notMem (htop _),sum_insert hQ]
      refine ⟨h₁,by omega,by omega,by omega,by linarith,?_⟩
      push_cast
      have hn : 0 ≤ (P.card : ℤ) := by positivity
      unfold P D at hn
      linarith
    · have hs := (hu h).2
      simp only [filter_insert,if_pos h,if_neg (not_lt_of_ge h.le),
        card_insert_of_notMem hP,card_insert_of_notMem (htop _),sum_insert hP]
      refine ⟨by omega,h₂,by omega,by omega,by linarith,?_⟩
      push_cast
      linarith

/-- Quantitative bound on every prefix. With p forward and q
backward entries (including the seed), q(q+1) ≤ 2p(n+1)+4|d|. -/
theorem density (d : ℤ) (n : ℕ) :
  let p := ((range (n+1)).filter (fun i => 0 < y 0 d i)).card
  let q := ((range (n+1)).filter (fun i => y 0 d i < 0)).card
  (q:ℤ)*(q+1) ≤ 2*p*(n+1)+4*|d| := by
  intro p q
  obtain ⟨hP,hQ,_,_,he,hf⟩ := ledger d n
  let Q := (((state 0 d n).2.toFinset).filter (· < 0)).image Neg.neg
  have hq : ∀ z ∈ Q, 0 < z := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    exact neg_pos.mpr (mem_filter.mp hw).2
  have hgap : (0:ℤ) ≤ ∑ m ∈ Q, (((Ioo 0 m) \ Q).card : ℤ) :=
    sum_nonneg fun _ _ => Int.natCast_nonneg _
  have h := area Q hq
  change Q.card = q at hQ
  rw [hQ] at h
  unfold Q at h hgap
  rw [hP] at hf
  unfold p
  linarith [(endpoint d n).1,neg_le_abs d]

theorem balance (d : ℤ) (n : ℕ) :
  let D := (state 0 d n).2.toFinset
  let P := D.filter (0 < ·)
  let Q := (D.filter (· < 0)).image Neg.neg
  let G := fun S : Finset ℤ => ∑ m ∈ S, (((Ioo 0 m) \ S).card : ℤ)
  2*(G P - G Q) = 2*(d+x 0 d n) +
    ((Q.card:ℤ)-P.card)*(P.card+Q.card+1:ℤ) := by
  intro D P Q G
  have hp : ∀ z ∈ P, 0 < z := fun _ hz => (mem_filter.mp hz).2
  have hq : ∀ z ∈ Q, 0 < z := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    exact neg_pos.mpr (mem_filter.mp hw).2
  have he : (∑ z ∈ P, z) - (∑ z ∈ Q, z) = d + x 0 d n := (ledger d n).2.2.2.2.1
  unfold G
  linarith [area P hp,area Q hq]

lemma from_gap {p q n K : ℕ} {a b x d : ℤ} (hx : 0 ≤ x) (hn : n ≤ p+q)
    (hb : 2*(a-b) = 2*(d+x) + ((q:ℤ)-p)*(p+q+1:ℤ))
    (hg : a ≤ b + K*((n:ℤ)+1)) : q ≤ p + (2*K + 2*d.natAbs) := by
  by_contra! h
  have h₁ : 2*(K:ℤ)+2*d.natAbs+1 ≤ (q:ℤ)-p := by omega
  have h₂ : (n:ℤ)+1 ≤ (p:ℤ)+q+1 := by omega
  have h₃ := mul_le_mul h₁ h₂ (by positivity) (by omega)
  have hd : -(d.natAbs:ℤ) ≤ d := by omega
  linarith [mul_nonneg (Int.natCast_nonneg d.natAbs) (Int.natCast_nonneg n),Int.natCast_nonneg n]

lemma to_gap {p q n C : ℕ} {a b x d : ℤ} (hx : x ≤ 2*(n:ℤ)+1) (hn : p+q ≤ n+1)
    (hb : 2*(a-b) = 2*(d+x) + ((q:ℤ)-p)*(p+q+1:ℤ))
    (hc : q ≤ p + C) : a ≤ b + ((C+d.natAbs+2:ℕ):ℤ)*((n:ℤ)+1) := by
  have h₁ : (q:ℤ)-p ≤ C := by omega
  have h₂ : (p:ℤ)+q+1 ≤ 2*((n:ℤ)+1) := by omega
  have h₃ := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  push_cast
  linarith [le_abs_self d,mul_nonneg (abs_nonneg d) (Int.natCast_nonneg n)]

theorem main : H1 → H2 → OMA.R_oeis_a257881_R1_H1_R1.H1 := by
  intro h₁ h₂ a d ha hb
  have : a = 0 := by omega
  subst a
  obtain ⟨K,hK⟩ := h₂ d
  refine ⟨2*K + 2*d.natAbs,?_⟩
  intro N
  obtain ⟨n,hn,hg⟩ := hK N
  refine ⟨n,hn,?_⟩
  obtain ⟨hp,hq,hle,_⟩ := ledger d n
  rw [← hp,← hq]
  exact from_gap (h₁ d n).1 hle (balance d n) hg

theorem exact_test : OMA.R_oeis_a257881_R1_H1_R1.H1 ↔ H2 := by
  refine ⟨?_,main endpoint⟩
  intro h d
  obtain ⟨C,hC⟩ := h 0 d le_rfl le_rfl
  refine ⟨C + d.natAbs + 2,?_⟩
  intro N
  obtain ⟨n,hn,hg⟩ := hC N
  obtain ⟨hp,hq,_,hle,_⟩ := ledger d n
  rw [← hp,← hq] at hg
  exact ⟨n,hn,to_gap (endpoint d n).2 hle (balance d n) hg⟩

/-- In particular at least a quarter of a long prefix is positive.
The quadratic inequality above is sharper. -/
theorem quarter (d : ℤ) (n : ℕ) (hn : 8*|d| ≤ (n:ℤ)) :
    n ≤ 4*((range (n+1)).filter fun i => 0 < y 0 d i).card := by
  let p := ((range (n+1)).filter (fun i => 0 < y 0 d i)).card
  let q := ((range (n+1)).filter (fun i => y 0 d i < 0)).card
  obtain ⟨h₁,h₂,h₃,_⟩ := ledger d n
  rw [h₁,h₂] at h₃
  change n ≤ p+q at h₃
  have hu : (q:ℤ)*(q+1) ≤ 2*p*(n+1)+4*|d| := density d n
  change n ≤ 4*p
  by_contra! h
  have hp : 4*(p:ℤ)+1 ≤ n := by omega
  have hq : 3*(n:ℤ)+1 ≤ 4*q := by omega
  have hsq := mul_le_mul hq hq (by positivity) (by positivity)
  linarith [mul_le_mul_of_nonneg_right hp (by positivity : (0:ℤ) ≤ n+1),sq_nonneg (n:ℤ)]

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

/-- Every smaller gap contributing on either side of the area identity
under a noninitial jump points to an actual earlier vertex. -/
lemma old_vertex (d : ℤ) {i n : ℕ} (hi : i < n) {h : ℤ}
    (hshort : 0 < h ∧ h < y 0 d (i+1) ∨ y 0 d (i+1) < h ∧ h < 0)
    (hgap : h ∉ (state 0 d n).2.toFinset) :
    x 0 d i + h ∈ (state 0 d i).1 := by
  have mono : (state 0 d i).2.toFinset ⊆ (state 0 d n).2.toFinset := by
    clear hgap
    induction n with
    | zero => omega
    | succ n ih =>
      rw [(jump d n).2.2.2.1]
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with h|hlt
      · subst n; exact subset_insert _ _
      · exact (ih hlt).trans (subset_insert _ _)
  exact (packing _ _ (geometry d i).2.2.2).2.2.2.1 h hshort
    (fun hm => hgap (mono (List.mem_toFinset.mpr hm)))

/-- A constant-sign run of t actual moves starting at index n has
triangular cost. It fits in the linear position bound, even far out. -/
theorem run_bound (d : ℤ) (n t : ℕ) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (run : ∀ j < t, 0 < s * y 0 d (n+j+1)) :
    (t:ℤ)*(t+1) ≤ 4*((n:ℤ)+t)+2 := by
  let f := fun j : ℕ => s * y 0 d (n+j+1)
  have inj : Function.Injective f := by
    intro i j he
    have h := distinct d (mul_left_cancel₀ (by omega : s ≠ 0) he)
    omega
  have tel (u : ℕ) : ∑ j ∈ range u, f j = s*(x 0 d (n+u)-x 0 d n) := by
    induction u with
    | zero => simp
    | succ u ih =>
      rw [sum_range_succ,ih,← add_assoc,(jump d (n+u)).2.2.1]
      unfold f
      ring
  let S := (range t).image f
  have pos (z : ℤ) (hz : z ∈ S) : 0 < z := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    exact run j (mem_range.mp hj)
  have gap : (0:ℤ) ≤ ∑ m ∈ S, (((Ioo 0 m) \ S).card : ℤ) :=
    sum_nonneg fun _ _ => Int.natCast_nonneg _
  have hb : (S.card:ℤ)*(S.card+1) ≤ 2*(∑ z ∈ S, z) := by
    rw [area S pos]
    omega
  unfold S at hb
  rw [card_image_of_injective _ inj,card_range,sum_image inj.injOn] at hb
  change (t:ℤ)*(t+1) ≤ 2*(∑ j ∈ range t, f j) at hb
  rw [tel] at hb
  have h₁ := endpoint d n
  have h₂ := endpoint d (n+t)
  rcases hs with rfl|rfl <;> simp only [one_mul,neg_mul] at hb <;> omega

end OMA.R_oeis_a257881_R1_H1_R1_H1_R1
