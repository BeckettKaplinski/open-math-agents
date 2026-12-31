import OMAStatements.S_mo_203957
import Mathlib

-- Credit: @kumagi

namespace OMA.R_mo_203957_R2

open scoped Classical

/-!
# Decidability via occasional accuracy of prefix counts

Write A(n) for the number of represented targets in [0,n). A computable
upper estimate may be arbitrarily bad on long intervals. It suffices
for its excess over A to be bounded infinitely often. Neither the
bound nor any good index has to be effectively given.

This works for any computably enumerable set given by a primitive
recursive witness relation. The converse uses the exact prefix count.
-/

/-- Enumerate nonnegative targets, keeping all three summands signed. -/
def H1 : Prop :=
  ∃ R : ℕ → ℕ → Prop, PrimrecRel R ∧ ∀ n : ℕ,
    (∃ t, R t n) ↔ ∃ x y z : ℤ, x^3 + y^3 + z^3 = (n : ℤ)

/-- One-sided estimate with finite liminf of the error. -/
def H2 : Prop :=
  let A := fun n : ℕ => ((Finset.range n).filter
    (fun m : ℕ => ∃ x y z : ℤ, x^3 + y^3 + z^3 = (m : ℤ))).card
  ∃ U : ℕ → ℕ, Computable U ∧ (∀ n, A n ≤ U n) ∧
    ∃ C : ℕ, ∀ k : ℕ, ∃ n ≥ k, U n ≤ A n + C

lemma parts :
    ∃ f g : ℤ → ℕ, Primrec f ∧ Primrec g ∧
      ∀ z, ((f z : ℤ)^3 - (g z : ℤ)^3 = z^3) ∧ f z + g z = z.natAbs := by
  let f := fun z : ℤ => bif Nat.bodd (Encodable.encode z) then 0
    else Nat.div2 (Encodable.encode z)
  let g := fun z : ℤ => bif Nat.bodd (Encodable.encode z) then
    (Nat.div2 (Encodable.encode z)).succ else 0
  have odd := Primrec.nat_bodd.comp (Primrec.encode (α := ℤ))
  have half := Primrec.nat_div2.comp (Primrec.encode (α := ℤ))
  refine ⟨f,g,Primrec.cond odd (.const _) half,Primrec.cond odd (Primrec.succ.comp half)
    (.const _),?_⟩
  intro z
  cases z with
  | ofNat n =>
    have e : Encodable.encode (Int.ofNat n) = 2*n := rfl
    simp only [f,g,e]
    simp [Nat.div2_val]
  | negSucc n =>
    have e : Encodable.encode (Int.negSucc n) = 2*n+1 := rfl
    simp only [f,g,e]
    simp [Nat.div2_val]
    simp [Int.negSucc_eq]
    ring

lemma cube {α : Type} [Primcodable α] {f : α → ℕ} (hf : Primrec f) :
    Primrec (fun a => f a ^ 3) :=
  (Primrec.nat_mul.comp (Primrec.nat_mul.comp hf hf) hf).of_eq
    (fun _ => by simp only [pow_succ, pow_zero, one_mul])

theorem enumeration : H1 := by
  obtain ⟨f,g,hf,hg,fg⟩ := parts
  let D := Denumerable.ofNat (ℤ × ℤ × ℤ)
  let F := fun (u : ℤ → ℕ) t => u (D t).1 ^ 3 + u (D t).2.1 ^ 3 + u (D t).2.2 ^ 3
  have pr (u : ℤ → ℕ) (hu : Primrec u) : Primrec (F u) := by
    have hd : Primrec D := Primrec.ofNat _
    exact Primrec.nat_add.comp (Primrec.nat_add.comp (cube (hu.comp (Primrec.fst.comp hd)))
      (cube (hu.comp (Primrec.fst.comp (Primrec.snd.comp hd))))) (cube (hu.comp (Primrec.snd.comp (Primrec.snd.comp hd))))
  refine ⟨fun t n => F f t = F g t + n,
    Primrec.eq.comp ((pr f hf).comp Primrec.fst)
      (Primrec.nat_add.comp ((pr g hg).comp Primrec.fst) Primrec.snd),?_⟩
  intro n
  have aux (t : ℕ) : F f t = F g t + n ↔
      (D t).1 ^ 3 + (D t).2.1 ^ 3 + (D t).2.2 ^ 3 = (n : ℤ) := by
    rw [← Int.natCast_inj (m := F f t)]
    unfold F
    push_cast
    rw [← (fg (D t).1).1, ← (fg (D t).2.1).1, ← (fg (D t).2.2).1]
    omega
  constructor
  · rintro ⟨t,h⟩
    exact ⟨_,_,_,(aux t).mp h⟩
  · rintro ⟨x,y,z,h⟩
    refine ⟨Encodable.encode (x,y,z),(aux _).mpr ?_⟩
    simpa only [D,Denumerable.ofNat_encode] using h

lemma pullback {α β : Type} [Primcodable α] [Primcodable β]
    {P : β → Prop} {f : α → β} (h : ComputablePred P) (hf : Computable f) :
    ComputablePred (fun x => P (f x)) :=
  Computable.computablePred (h.decide.comp hf)

/-- Uniform counting with an auxiliary parameter, used both for
bounded witness searches and for the converse. -/
lemma count_prefix {P : ℕ → ℕ → Prop} (h : ComputablePred fun x : ℕ × ℕ => P x.1 x.2) :
    Computable fun x : ℕ × ℕ => ((Finset.range x.1).filter (fun i => P x.2 i)).card := by
  let step := fun (x : ℕ × ℕ) (s : ℕ × ℕ) =>
    bif decide (P x.2 s.1) then s.2 + 1 else s.2
  have hs : Computable₂ step := by
    have c : Computable fun t : (ℕ × ℕ) × (ℕ × ℕ) =>
        decide (P t.1.2 t.2.1) :=
      h.decide.comp ((Computable.snd.comp Computable.fst).pair (Computable.fst.comp Computable.snd))
    exact (Computable.cond c (Primrec.succ.to_comp.comp (Computable.snd.comp Computable.snd))
      (Computable.snd.comp Computable.snd)).to₂
  refine (Computable.nat_rec Computable.fst (Computable.const 0) hs).of_eq ?_
  rintro ⟨n,b⟩
  change Nat.rec (motive := fun _ => ℕ) 0
    (fun i acc => bif decide (P b i) then acc + 1 else acc) n =
    ((Finset.range n).filter (fun i => P b i)).card
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : n ∉ (Finset.range n).filter (fun i => P b i) := by simp
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases hp : P b n <;> simp [hp,ih,Finset.card_insert_of_notMem hn]

/-- Choose the least slack attained arbitrarily far out. Below it
only finitely many exceptional lengths remain. -/
lemma frequent_gap (A U : ℕ → ℕ) (upper : ∀ n, A n ≤ U n)
    (near : ∃ C : ℕ, ∀ k : ℕ, ∃ n ≥ k, U n ≤ A n + C) :
    ∃ d N : ℕ, (∀ n ≥ N, A n + d ≤ U n) ∧
      ∀ k, ∃ n ≥ k, U n = A n + d := by
  let d := Nat.find near
  have low : ∃ N, ∀ n ≥ N, A n + d ≤ U n := by
    by_contra! bad
    have hpos : 0 < d := by
      obtain ⟨n,_,h⟩ := bad 0
      have := upper n
      omega
    apply Nat.find_min near (show d-1 < d by omega)
    intro k
    obtain ⟨n,hn,h⟩ := bad k
    exact ⟨n,hn,by omega⟩
  obtain ⟨N,hN⟩ := low
  refine ⟨d,N,hN,?_⟩
  intro k
  obtain ⟨n,hn,h⟩ := Nat.find_spec near (max N k)
  exact ⟨n,by omega,le_antisymm h (hN n (by omega))⟩

lemma stage_complete {R : ℕ → ℕ → Prop} {P : ℕ → Prop}
    (e : ∀ i, (∃ t, R t i) ↔ P i) (n : ℕ) :
    ∃ s, (Finset.range n).filter (fun i => ∃ t < s, R t i) = (Finset.range n).filter P := by
  have h : ∀ k : ℕ, ∃ s, ∀ i < k, P i → ∃ t < s, R t i := by
    intro k
    induction k with
    | zero => exact ⟨0,fun _ h => by omega⟩
    | succ k ih =>
      obtain ⟨s,hs⟩ := ih
      by_cases hk : P k
      · obtain ⟨t,ht⟩ := (e k).mpr hk
        refine ⟨s+t+1,?_⟩
        intro i hi hp
        by_cases eq : i = k
        · exact ⟨t,by omega,eq.symm ▸ ht⟩
        obtain ⟨u,hu,r⟩ := hs i (by omega) hp
        exact ⟨u,by omega,r⟩
      · exact ⟨s,fun i hi hp => hs i
          (lt_of_le_of_ne (Nat.le_of_lt_succ hi) (fun he => hk (he ▸ hp))) hp⟩
  obtain ⟨s,hs⟩ := h n
  refine ⟨s,?_⟩
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  exact and_congr_right fun hi => ⟨fun ⟨t,_,r⟩ => (e i).mp ⟨t,r⟩,hs i hi⟩

/-- A search over lengths and stages. No oracle for the successful
lengths, and no convergence rate for the enumeration, is assumed. -/
theorem from_counts {P : ℕ → Prop} {R : ℕ → ℕ → Prop} (pr : PrimrecRel R)
    (e : ∀ i, (∃ t, R t i) ↔ P i)
    (U : ℕ → ℕ) (hu : Computable U)
    (upper : ∀ n, ((Finset.range n).filter P).card ≤ U n)
    (near : ∃ C : ℕ, ∀ k, ∃ n ≥ k, U n ≤ ((Finset.range n).filter P).card + C) :
    ComputablePred P := by
  let F := fun n => (Finset.range n).filter P
  let G := fun n s => (Finset.range n).filter (fun i => ∃ t < s, R t i)
  obtain ⟨d,N,low,hit⟩ := frequent_gap (fun n => (F n).card) U upper near
  let len := fun (x t : ℕ) => x + N + 1 + t.unpair.1
  let ok := fun (x t : ℕ) => U (len x t) ≤ (G (len x t) t.unpair.2).card + d
  have total : ∀ x : ℕ, ∃ t, ok x t := by
    intro x
    obtain ⟨n,hn,eq⟩ := hit (x+N+1)
    obtain ⟨s,hs⟩ := stage_complete e n
    refine ⟨Nat.pair (n-(x+N+1)) s,?_⟩
    unfold ok len
    rw [Nat.unpair_pair]
    change U (x+N+1+(n-(x+N+1))) ≤ (G (x+N+1+(n-(x+N+1))) s).card + d
    rw [Nat.add_sub_of_le hn, show G n s = F n from hs]
    exact eq.le
  have complete (x t : ℕ) (h : ok x t) : G (len x t) t.unpair.2 = F (len x t) := by
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨m,⟨u,_,r⟩⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨m,(e i).mp ⟨u,r⟩⟩
    · exact Nat.le_of_add_le_add_right ((low (len x t) (by unfold len; omega)).trans h)
  have dec : ComputablePred (fun w : ℕ × ℕ => ok w.1 w.2) := by
    have l : Computable (fun w : ℕ × ℕ => len w.1 w.2) :=
      Primrec.nat_add.to_comp.comp
        (Primrec.succ.to_comp.comp
          (Primrec.nat_add.to_comp.comp Computable.fst (Computable.const N)))
        (Computable.fst.comp (Computable.unpair.comp Computable.snd))
    have st : Computable (fun w : ℕ × ℕ => w.2.unpair.2) :=
      Computable.snd.comp (Computable.unpair.comp Computable.snd)
    have cnt : Computable (fun w : ℕ × ℕ => (G w.1 w.2).card) := by
      refine (count_prefix (P := fun s i => ∃ t < s, R t i) pr.exists_lt.computablePred).of_eq ?_
      intro w
      apply congrArg Finset.card
      ext i
      simp [G]
    exact pullback Primrec.nat_le.computablePred ((hu.comp l).pair
      (Primrec.nat_add.to_comp.comp (cnt.comp (l.pair st)) (Computable.const d)))
  let pick := fun x => Nat.find (total x)
  have cp : Computable pick := Computable.find (P := ok) dec total
  have bnd : Computable (fun x => (pick x).unpair.2) :=
    Computable.snd.comp (Computable.unpair.comp cp)
  refine (pullback pr.exists_lt.computablePred (bnd.pair Computable.id)).of_eq ?_
  intro x
  have hx : x ∈ Finset.range (len x (pick x)) := Finset.mem_range.mpr (by unfold len; omega)
  have hh := complete x (pick x) (Nat.find_spec (total x))
  have eq := Finset.ext_iff.mp hh x
  simp only [G,F,Finset.mem_filter,hx,true_and] at eq
  exact eq

lemma signed_iff (c : ℤ) :
    (∃ x y z : ℤ, x^3 + y^3 + z^3 = (c.natAbs : ℤ)) ↔
    ∃ x y z : ℤ, x^3 + y^3 + z^3 = c := by
  rcases Int.natAbs_eq c with hc | hc
  · rw [← hc]
  constructor
  · rintro ⟨x,y,z,h⟩
    refine ⟨-x,-y,-z,?_⟩
    linear_combination -h - hc
  · rintro ⟨x,y,z,h⟩
    refine ⟨-x,-y,-z,?_⟩
    linear_combination -h - hc

theorem main : H1 → H2 → type_of% @OMA.S_mo_203957.main := by
  rintro ⟨R,pr,e⟩ ⟨U,hu,upper,near⟩
  obtain ⟨f,g,pf,pg,fg⟩ := parts
  have mag : Computable Int.natAbs :=
    ((Primrec.nat_add.comp pf pg).of_eq fun c => (fg c).2).to_comp
  exact (pullback (from_counts pr e U hu upper near) mag).of_eq signed_iff

lemma nat_cast : Computable (fun n : ℕ => (n : ℤ)) := by
  have mul := Primrec.nat_mul.comp (Primrec.const 2) (Primrec.id (α := ℕ))
  refine ((Primrec.ofNat ℤ).comp mul).to_comp.of_eq ?_
  intro n
  exact Denumerable.ofNat_encode (n : ℤ)

theorem exact_split :
    ComputablePred (fun c : ℤ => ∃ x y z : ℤ, x^3 + y^3 + z^3 = c) ↔ H2 := by
  refine ⟨?_,main enumeration⟩
  intro dec
  let P := fun n : ℕ => ∃ x y z : ℤ, x^3 + y^3 + z^3 = (n : ℤ)
  have dp : ComputablePred P := pullback (P := fun c : ℤ => ∃ x y z : ℤ, x^3 + y^3 + z^3 = c) dec nat_cast
  have cnt := count_prefix (P := fun _ i => P i) (pullback dp Computable.snd)
  refine ⟨_,cnt.comp (Computable.id.pair (Computable.const 0)),?_,0,?_⟩
  · intro n; exact le_rfl
  · intro k; exact ⟨k,le_rfl,le_rfl⟩

/-! Relating the criterion to the exceptional set in the question's
discussion. The admissible classes lift to every power of three. -/

lemma cube_class (z : ℤ) :
    z^3 % 9 = 0 ∨ z^3 % 9 = 1 ∨ z^3 % 9 = 8 := by
  have h : z^3 % 9 = (z%9)^3 % 9 :=
    Int.ModEq.pow 3 (show z ≡ z%9 [ZMOD 9] from (Int.emod_emod z 9).symm)
  rw [h]
  have lo := Int.emod_nonneg z (by decide : (9:ℤ) ≠ 0)
  have hi := Int.emod_lt_of_pos z (by decide : (0:ℤ) < 9)
  interval_cases z%9 <;> decide

lemma admissible {c : ℤ} (h : ∃ x y z : ℤ, x^3+y^3+z^3 = c) :
    c%9 ≠ 4 ∧ c%9 ≠ 5 := by
  obtain ⟨x,y,z,rfl⟩ := h
  have hx := cube_class x
  have hy := cube_class y
  have hz := cube_class z
  omega

lemma lift_start {c : ℤ} (h : c%9 ≠ 4 ∧ c%9 ≠ 5) :
    ∃ x y z : ℤ, 3 ∣ x^2-1 ∧ 9 ∣ c-(x^3+y^3+z^3) := by
  have r : c%9 = 0 ∨ c%9 = 1 ∨ c%9 = 2 ∨ c%9 = 3 ∨
      c%9 = 6 ∨ c%9 = 7 ∨ c%9 = 8 := by omega
  rcases r with r|r|r|r|r|r|r
  · exact ⟨1,-1,0,by decide,by norm_num; omega⟩
  · exact ⟨1,0,0,by decide,by norm_num; omega⟩
  · exact ⟨1,1,0,by decide,by norm_num; omega⟩
  · exact ⟨1,1,1,by decide,by norm_num; omega⟩
  · exact ⟨-1,-1,-1,by decide,by norm_num; omega⟩
  · exact ⟨-1,-1,0,by decide,by norm_num; omega⟩
  · exact ⟨-1,0,0,by decide,by norm_num; omega⟩

lemma lift_three {c : ℤ} (h : c%9 ≠ 4 ∧ c%9 ≠ 5) (n : ℕ) :
    ∃ x y z : ℤ, 3 ∣ x^2-1 ∧ 9*3^n ∣ c-(x^3+y^3+z^3) := by
  induction n with
  | zero => simpa using lift_start h
  | succ n ih =>
    obtain ⟨x,y,z,⟨w,hw⟩,⟨k,hk⟩⟩ := ih
    let t : ℤ := 3^n
    change c-(x^3+y^3+z^3) = 9*t*k at hk
    rw [pow_succ]
    refine ⟨x+3*t*k,y,z,⟨w+2*x*t*k+3*t^2*k^2,?_⟩,
      ⟨-w*k-x*t*k^2-t^2*k^3,?_⟩⟩
    · linear_combination hw
    · change c-((x+3*t*k)^3+y^3+z^3) = 9*(t*3)*(-w*k-x*t*k^2-t^2*k^3)
      linear_combination hk - 9*t*k*hw

theorem local_three (c : ℤ) :
    (∀ n : ℕ, ∃ x y z : ℤ, 3^n ∣ c-(x^3+y^3+z^3)) ↔ c%9 ≠ 4 ∧ c%9 ≠ 5 := by
  constructor
  · intro h
    obtain ⟨x,y,z,hd⟩ := h 2
    have eq : (x^3+y^3+z^3)%9 = c%9 := Int.modEq_iff_dvd.mpr hd
    rw [← eq]
    exact admissible ⟨x,y,z,rfl⟩
  · intro h n
    obtain ⟨x,y,z,_,hd⟩ := lift_three h n
    exact ⟨x,y,z,dvd_trans (dvd_mul_left _ _) hd⟩

/-- Equivalent formulation in terms of lower estimates for counts
of locally admissible failures. The estimate need not identify any
particular nonrepresentable value. -/
theorem exceptional_counts :
    let adm := fun m : ℕ => m%9 ≠ 4 ∧ m%9 ≠ 5
    let E := fun n : ℕ => (((Finset.range n).filter adm).filter
      (fun m : ℕ => ¬ ∃ x y z : ℤ, x^3+y^3+z^3 = (m : ℤ))).card
    ComputablePred (fun c : ℤ => ∃ x y z : ℤ, x^3+y^3+z^3 = c) ↔
      ∃ L : ℕ → ℕ, Computable L ∧ (∀ n, L n ≤ E n) ∧
        ∃ C : ℕ, ∀ k, ∃ n ≥ k, E n ≤ L n + C := by
  intro adm E
  let P := fun m : ℕ => ∃ x y z : ℤ, x^3+y^3+z^3 = (m : ℤ)
  let A := fun n => ((Finset.range n).filter P).card
  let B := fun n => ((Finset.range n).filter adm).card
  have pa : ∀ m, P m → adm m := by
    intro m h
    have := admissible h
    unfold adm
    omega
  have sum (n : ℕ) : A n + E n = B n := by
    have filt : (Finset.range n).filter P = ((Finset.range n).filter adm).filter P := by
      ext m
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨hm,hp⟩ => ⟨⟨hm,pa m hp⟩,hp⟩,fun h => ⟨h.1.1,h.2⟩⟩
    unfold A
    rw [filt]
    exact Finset.card_filter_add_card_filter_not P
  have cb : Computable B := by
    have r : Primrec (fun i : ℕ => i%9) := Primrec.nat_mod.comp Primrec.id (.const 9)
    have ha : PrimrecPred adm :=
      (Primrec.eq.comp r (.const 4)).not.and (Primrec.eq.comp r (.const 5)).not
    have cnt := count_prefix (P := fun _ i => adm i)
      (pullback ha.computablePred Computable.snd)
    refine (cnt.comp (Computable.id.pair (Computable.const 0))).of_eq ?_
    intro n
    apply congrArg Finset.card
    ext i
    simp
  rw [exact_split]
  change (∃ U : ℕ → ℕ, Computable U ∧ (∀ n, A n ≤ U n) ∧
    ∃ C : ℕ, ∀ k, ∃ n ≥ k, U n ≤ A n + C) ↔ _
  constructor
  · rintro ⟨U,hu,upper,C,hc⟩
    refine ⟨fun n => B n - U n, Primrec.nat_sub.to_comp.comp cb hu,?_,C,?_⟩
    · intro n; have := upper n; have := sum n; dsimp only; omega
    · intro k
      obtain ⟨n,hn,he⟩ := hc k
      exact ⟨n,hn,by have := sum n; dsimp only; omega⟩
  · rintro ⟨L,hl,lower,C,hc⟩
    refine ⟨fun n => B n - L n, Primrec.nat_sub.to_comp.comp cb hl,?_,C,?_⟩
    · intro n; have := lower n; have := sum n; dsimp only; omega
    · intro k
      obtain ⟨n,hn,he⟩ := hc k
      exact ⟨n,hn,by have := sum n; dsimp only; omega⟩

/-- If decidability fails, every computable lower estimate for the
number of exceptions must eventually underestimate by more than
any fixed constant, on *all* sufficiently long prefixes. -/
theorem divergence
    (bad : ¬ ComputablePred (fun c : ℤ => ∃ x y z : ℤ, x^3+y^3+z^3 = c)) :
    let E := fun n : ℕ =>
      (((Finset.range n).filter (fun m : ℕ => m%9 ≠ 4 ∧ m%9 ≠ 5)).filter
        (fun m : ℕ => ¬ ∃ x y z : ℤ, x^3+y^3+z^3 = (m : ℤ))).card
    ∀ L : ℕ → ℕ, Computable L → (∀ n, L n ≤ E n) →
      ∀ C : ℕ, ∃ k, ∀ n ≥ k, L n + C < E n := by
  intro E L hl le C
  by_contra! h
  exact bad (exceptional_counts.mpr ⟨L,hl,le,C,h⟩)

end OMA.R_mo_203957_R2
