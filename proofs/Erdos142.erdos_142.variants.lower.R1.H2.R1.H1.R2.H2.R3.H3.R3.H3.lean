import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R3_H3_R3

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R2.H2.R3.H3.R3.H3: hypothesis H3 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R2.H2.R3.H3.R3
-- Credit: @PythonProgrammer77
-- H3 := ∀ (S : Finset ℕ) (k : ℕ), 0 < k → 2 * ((S.powersetCard 3).filter (fun A => ∃ a d : ℕ, 0 < d ∧ A = {a, a + d, a + 2 * d})).card ≤ k ^ 3 * (k + 1) → ∃ B : Fin (k + k) → Finset ℕ, S ⊆ Finset.univ.biUnion B ∧ ∀ i, B i ⊆ S ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3

/-!
First select an independent subset greedily in increasing order. Every rejected
integer is charged to a different pair of smaller selected integers. Then use
double counting to colour all except a set small enough for the greedy bound.
-/
namespace TriangularCover
open Finset

lemma free {B : Finset ℕ} (h : ∀ a d : ℕ, 0 < d →
    a ∈ B → a+d ∈ B → a+2*d ∉ B) : (B : Set ℕ).IsAPOfLengthFree 3 := by
  rintro T _hT ⟨a,d,hcard,he⟩
  by_cases hd : d = 0
  · subst d
    rw [← hcard]
    apply (ENat.card_le_one_iff_subsingleton T).mpr
    have same (x : T) : x.val = a := by
      obtain ⟨i,_,e⟩ := (Set.ext_iff.mp he x.val).mp x.property
      simpa using e.symm
    exact ⟨fun x y => Subtype.ext ((same x).trans (same y).symm)⟩
  have mem (i : ℕ) (hi : i < 3) : a + i*d ∈ B := by
    apply _hT
    rw [he]
    exact ⟨i, by exact_mod_cast hi, by simp⟩
  exact (h a d (by omega) (by simpa using mem 0 (by decide))
    (by simpa using mem 1 (by decide)) (mem 2 (by decide))).elim

lemma greedy (S : Finset ℕ) :
    ∃ A : Finset ℕ, A ⊆ S ∧
      (∀ a d : ℕ, 0 < d → a ∈ A → a+d ∈ A → a+2*d ∉ A) ∧
      ∀ x ∈ S, x ∉ A → ∃ a b : ℕ, a ∈ A ∧ b ∈ A ∧ a < b ∧ x+a = 2*b := by
  induction S using Finset.induction_on_max with
  | empty => exact ⟨∅,by simp,by simp,by simp⟩
  | insert x S lt ih =>
    obtain ⟨A,sub,hf,prev⟩ := ih
    by_cases h : ∃ a b : ℕ, a ∈ A ∧ b ∈ A ∧ a < b ∧ x+a = 2*b
    · refine ⟨A,sub.trans (subset_insert _ _),hf,?_⟩
      intro y hy hn
      rcases mem_insert.mp hy with rfl | hy
      · exact h
      · exact prev y hy hn
    · refine ⟨insert x A,insert_subset_insert x sub,?_,?_⟩
      · intro a d hd ha hb hc
        have top : a+2*d ≤ x := by
          rcases mem_insert.mp hc with he | he
          · omega
          · exact (lt _ (sub he)).le
        have ha' := (mem_insert.mp ha).resolve_left (by omega)
        have hb' := (mem_insert.mp hb).resolve_left (by omega)
        have last := (mem_insert.mp hc).resolve_right (hf a d hd ha' hb')
        exact h ⟨a,a+d,ha',hb',by omega,by omega⟩
      · intro y hy hn
        have ny : y ≠ x := fun e => hn (mem_insert.mpr (.inl e))
        obtain ⟨a,b,ha,hb,lt',eq⟩ := prev y ((mem_insert.mp hy).resolve_left ny)
          (fun hy' => hn (mem_insert_of_mem hy'))
        exact ⟨a,b,mem_insert_of_mem ha,mem_insert_of_mem hb,lt',eq⟩

lemma layer (S : Finset ℕ) (k : ℕ) (hc : 2 * S.card ≤ (k+1)*(k+2)) :
    ∃ A : Finset ℕ, A ⊆ S ∧ (A : Set ℕ).IsAPOfLengthFree 3 ∧
      2 * (S \ A).card ≤ k*(k+1) := by
  obtain ⟨A,sub,hf,hr⟩ := greedy S
  refine ⟨A,sub,free hf,?_⟩
  by_cases ha : k < A.card
  · rw [card_sdiff_of_subset sub]
    have : S.card ≥ A.card := card_le_card sub
    have eq : (k+1)*(k+2) = k*(k+1) + 2*(k+1) := by ring
    omega
  let f : Finset ℕ → ℕ := fun P => 3 * P.sup id - P.sum id
  have cov : S \ A ⊆ (A.powersetCard 2).image f := by
    intro x hx
    obtain ⟨hs,hn⟩ := mem_sdiff.mp hx
    obtain ⟨a,b,h1,h2,h3,h4⟩ := hr x hs hn
    refine mem_image.mpr ⟨{a,b},mem_powersetCard.mpr ⟨?_,by simp [h3.ne]⟩,?_⟩
    · exact insert_subset h1 (singleton_subset_iff.mpr h2)
    · have hs : ({a,b} : Finset ℕ).sup id = b := by
        rw [Finset.sup_insert, Finset.sup_singleton]
        exact max_eq_right h3.le
      simp only [f, hs, sum_insert (by simp [h3.ne] : a ∉ ({b} : Finset ℕ)),sum_singleton,id_eq]
      omega
  have h := (card_le_card cov).trans card_image_le
  rw [card_powersetCard,Nat.choose_two_right] at h
  have := Nat.mul_le_mul (show A.card ≤ k by omega) (show A.card - 1 ≤ k+1 by omega)
  omega

lemma cover (k : ℕ) (S : Finset ℕ) (hc : 2*S.card ≤ k*(k+1)) :
    ∃ B : Fin k → Finset ℕ, S ⊆ univ.biUnion B ∧
      ∀ i, B i ⊆ S ∧ (B i : Set ℕ).IsAPOfLengthFree 3 := by
  induction k generalizing S with
  | zero =>
    have h := card_eq_zero.mp (show S.card = 0 by omega)
    subst S
    exact ⟨Fin.elim0, empty_subset _, fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨A,sub,hf,ha⟩ := layer S k hc
    obtain ⟨B,cov,hb⟩ := ih _ ha
    refine ⟨Fin.cons A B, ?_, ?_⟩
    · intro x hx
      by_cases h : x ∈ A
      · exact mem_biUnion.mpr ⟨0,mem_univ _,by simpa using h⟩
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp (cov (mem_sdiff.mpr ⟨hx,h⟩))
      exact mem_biUnion.mpr ⟨i.succ,mem_univ _,by simpa using hi⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using And.intro sub hf
      | succ i =>
        rw [Fin.cons_succ]
        exact ⟨(hb i).1.trans sdiff_subset, (hb i).2⟩

/-- Recolour the last two members independently. The original colour of
both can be recovered from the first member of the triple. -/
lemma two_slots {α : Type} [Fintype α] [DecidableEq α] {k : ℕ} (x y z : α)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    (univ.filter (fun f : α → Fin k => f x = f y ∧ f y = f z)).card * k^2 ≤
      Fintype.card (α → Fin k) := by
  classical
  let M := univ.filter (fun f : α → Fin k => f x = f y ∧ f y = f z)
  let put (u : ↥M × Fin k × Fin k) (i : α) :=
    if i = y then u.2.1 else if i = z then u.2.2 else u.1.val i
  have recover (u : ↥M × Fin k × Fin k) (i : α) :
      u.1.val i = if i = y ∨ i = z then put u x else put u i := by
    have h := (mem_filter.mp u.1.property).2
    by_cases hi : i = y
    · subst i
      simpa [put,xy,xz] using h.1.symm
    by_cases hj : i = z
    · subst i
      simpa [put,xy,xz] using (h.1.trans h.2).symm
    simp [put,hi,hj]
  have inj : Function.Injective put := by
    intro u v h
    refine Prod.ext (Subtype.ext (funext (fun i => ?_))) (Prod.ext ?_ ?_)
    · rw [recover u i, recover v i, h]
    · simpa [put] using congrFun h y
    · simpa [put,yz.symm] using congrFun h z
  simpa only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, pow_two] using Fintype.card_le_of_injective put inj

/-- Count pairs of a colouring and a monochromatic triple in both orders. -/
lemma averaging {α : Type} [Fintype α] [DecidableEq α] (k : ℕ) (hk : 0 < k)
    (E : Finset (Finset ℕ)) (hE : 2 * E.card ≤ k^3*(k+1))
    (mono : (α → Fin k) → Finset ℕ → Prop)
    [∀ f A, Decidable (mono f A)]
    (pointwise : ∀ A ∈ E, (univ.filter (fun f => mono f A)).card * k^2 ≤
      Fintype.card (α → Fin k)) :
    ∃ f : α → Fin k, 2 * (E.filter (mono f)).card ≤ k*(k+1) := by
  classical
  let _ : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  let U := (univ : Finset (α → Fin k))
  have sum : (∑ f ∈ U, (E.filter (mono f)).card) * k^2 ≤ E.card * U.card := by
    have swap : (∑ f ∈ U, (E.filter (mono f)).card) =
        ∑ A ∈ E, (U.filter fun f => mono f A).card := by
      simp only [Finset.card_filter]
      exact sum_comm
    rw [swap, Finset.sum_mul]
    exact (sum_le_sum pointwise).trans_eq (by simp [U])
  have hsum : (∑ f ∈ U, 2 * (E.filter (mono f)).card) ≤ ∑ _f ∈ U, k*(k+1) := by
    rw [← Finset.mul_sum, sum_const, smul_eq_mul]
    apply le_of_mul_le_mul_right _ (show 0 < k^2 by positivity)
    calc
      _ = 2 * ((∑ f ∈ U, (E.filter (mono f)).card) * k^2) := by ring
      _ ≤ 2 * (E.card * U.card) := Nat.mul_le_mul_left _ sum
      _ = 2 * E.card * U.card := by ring
      _ ≤ k^3*(k+1)*U.card := Nat.mul_le_mul_right _ hE
      _ = _ := by ring
  obtain ⟨f,_,h⟩ := exists_le_of_sum_le (show U.Nonempty from univ_nonempty) hsum
  exact ⟨f,h⟩

end TriangularCover

open Finset TriangularCover

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R3_H3_R3.H3 := by
  classical
  intro S k hk hE
  let E := (S.powersetCard 3).filter (fun A => ∃ a d : ℕ, 0 < d ∧ A = {a,a+d,a+2*d})
  let val (f : ↥S → Fin k) (x : ℕ) := if hx : x ∈ S then f ⟨x,hx⟩ else ⟨0,hk⟩
  let mono (f : ↥S → Fin k) (A : Finset ℕ) :=
    ∀ x ∈ A, ∀ y ∈ A, val f x = val f y
  have pointwise (A : Finset ℕ) (hA : A ∈ E) :
      (univ.filter (fun f => mono f A)).card * k^2 ≤ Fintype.card (↥S → Fin k) := by
    obtain ⟨hs, a,d,hd,rfl⟩ := mem_filter.mp hA
    have sub := (mem_powersetCard.mp hs).1
    have ha : a ∈ S := sub (by simp)
    have hb : a+d ∈ S := sub (by simp)
    have hc : a+2*d ∈ S := sub (by simp)
    apply le_trans _ (two_slots (k := k) (⟨a,ha⟩ : ↥S) ⟨a+d,hb⟩ ⟨a+2*d,hc⟩
      (by simp; omega) (by simp; omega) (by simp; omega))
    apply Nat.mul_le_mul_right
    apply card_le_card
    intro f hf
    have H := (mem_filter.mp hf).2
    refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
    · simpa [val,ha,hb] using H a (by simp) (a+d) (by simp)
    · simpa [val,hb,hc] using H (a+d) (by simp) (a+2*d) (by simp)
  obtain ⟨f,avg⟩ := averaging k hk E hE mono pointwise
  -- Delete the middle element of each monochromatic progression.
  let bad := (E.filter (mono f)).image (fun A => A.sum id / 3)
  let T := S ∩ bad
  have small : 2*T.card ≤ k*(k+1) :=
    le_trans (Nat.mul_le_mul_left 2 ((card_le_card inter_subset_right).trans card_image_le)) avg
  obtain ⟨B,cov,hB⟩ := cover k T small
  let C (i : Fin k) := S.filter fun x => x ∉ bad ∧ val f x = i
  have good (i : Fin k) : (C i : Set ℕ).IsAPOfLengthFree 3 := by
    apply free
    intro a d hd ha hb hc
    obtain ⟨ha,_,ea⟩ := mem_filter.mp ha
    obtain ⟨hb,hout,eb⟩ := mem_filter.mp hb
    obtain ⟨hc,_,ec⟩ := mem_filter.mp hc
    let A : Finset ℕ := {a,a+d,a+2*d}
    have ha' : a ∉ ({a+d,a+2*d} : Finset ℕ) := by simp; omega
    have hb' : a+d ∉ ({a+2*d} : Finset ℕ) := by simp; omega
    have hA : A ∈ E := by
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,?_⟩,a,d,hd,rfl⟩
      · exact insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))
      · unfold A
        rw [card_insert_of_notMem ha',card_insert_of_notMem hb',card_singleton]
    have eq (x : ℕ) (hx : x ∈ A) : val f x = i := by
      simp only [A,mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hmono : mono f A := fun x hx y hy => (eq x hx).trans (eq y hy).symm
    apply hout
    refine mem_image.mpr ⟨A,mem_filter.mpr ⟨hA,hmono⟩,?_⟩
    simp only [A,sum_insert ha',sum_insert hb',sum_singleton,id_eq]
    omega
  refine ⟨Fin.addCases (motive := fun _ => Finset ℕ) C B,?_,?_⟩
  · intro x hx
    by_cases h : x ∈ bad
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp (cov (mem_inter.mpr ⟨hx,h⟩))
      exact mem_biUnion.mpr ⟨Fin.natAdd k i,mem_univ _,by rw [Fin.addCases_right]; exact hi⟩
    · refine mem_biUnion.mpr ⟨Fin.castAdd k (val f x),mem_univ _,?_⟩
      rw [Fin.addCases_left]
      exact mem_filter.mpr ⟨hx,h,rfl⟩
  · intro i
    cases i using Fin.addCases with
    | left i =>
      rw [Fin.addCases_left]
      exact ⟨filter_subset _ _,good i⟩
    | right i =>
      rw [Fin.addCases_right]
      exact ⟨(hB i).1.trans inter_subset_left,(hB i).2⟩
