import OMAReductions.R_mo_16382_R1_H2_R1
open OMA.S_mo_16382
namespace SerreCut
open Module
variable {n : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

lemma extendOn {c : Fin n → V} (hc : LinearIndependent ℂ c) (d : Fin n → W) :
    ∃ f : V →ₗ[ℂ] W, ∀ i, f (c i) = d i := by
  obtain ⟨f,hf⟩ := ((Finsupp.linearCombination ℂ d).comp hc.repr).exists_extend
  refine ⟨f, fun i => ?_⟩
  let x : Submodule.span ℂ (Set.range c) := ⟨c i,Submodule.subset_span ⟨i,rfl⟩⟩
  have hh := DFunLike.congr_fun hf x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hc.repr_eq_single i x rfl] at hh
  simpa [x] using hh

lemma onto [Module.Finite ℂ V] {a : Fin n → Dual ℂ V} (ha : LinearIndependent ℂ a) :
    Function.Surjective (LinearMap.pi a) := by
  intro y
  obtain ⟨g,hg⟩ := extendOn ha y
  refine ⟨(Module.evalEquiv ℂ V).symm g, ?_⟩
  ext i
  exact (Module.apply_evalEquiv_symm_apply ℂ V (a i) g).trans (hg i)
variable {L : Type} [LieRing L] [LieAlgebra ℂ L]
def op (x : L) : Module.End ℂ L where
  toFun y := ⁅x,y⁆
  map_add' _ _ := lie_add _ _ _
  map_smul' _ _ := lie_smul _ _ _

inductive Up (e : Fin n → L) (z : L) : L → Prop
  | start : Up e z z
  | more (i : Fin n) {x : L} : Up e z x → Up e z ⁅e i,x⁆

lemma vanish {H : Submodule ℂ L} {e f : Fin n → L} {z : L}
    (gen : LieSubalgebra.lieSpan ℂ L ((H : Set L) ∪ Set.range e ∪ Set.range f) = ⊤)
    (mini : ∀ I : LieIdeal ℂ L, (∀ x ∈ I, x ∈ H → x = 0) → I = ⊥)
    (hh : ∀ y w : H, ⁅(y : L),(w : L)⁆ = 0)
    (he : ∀ h : H, ∀ i, ∃ t : ℂ, ⁅(h : L),e i⁆ = t • e i)
    (hz : ∀ h : H, ∃ t : ℂ, ⁅(h : L),z⁆ = t • z)
    (hf : ∀ i, ⁅f i,z⁆ = 0) (hfe : ∀ i j, ⁅f i,e j⁆ ∈ H)
    (t : H) (te : ∀ i, ⁅(t : L),e i⁆ = e i)
    (tz : ∃ k : ℕ, 0 < k ∧ ⁅(t : L),z⁆ = (k:ℂ) • z) : z = 0 := by
  let S := Submodule.span ℂ {y | Up e z y}
  have act (x : L) (h : ∀ y, Up e z y → ⁅x,y⁆ ∈ S) : ∀ y ∈ S, ⁅x,y⁆ ∈ S := by
    intro y hy
    exact show y ∈ S.comap (op x) from (Submodule.span_le.mpr fun w hw => h w hw) hy
  have ep (i) := act (e i) (fun _ hw => Submodule.subset_span (Up.more i hw))
  have scale (h : H) (y) (hy : Up e z y) : ∃ r : ℂ, ⁅(h : L),y⁆ = r • y := by
    induction hy with
    | start => exact hz h
    | more i _ ih =>
      obtain ⟨a,ha⟩ := he h i
      obtain ⟨b,hb⟩ := ih
      exact ⟨a+b,by rw [leibniz_lie,ha,hb,smul_lie,lie_smul,add_smul]⟩
  have ha (h : H) : ∀ y ∈ S, ⁅(h : L),y⁆ ∈ S := by
    apply act
    intro y hy
    obtain ⟨r,hr⟩ := scale h y hy
    rw [hr]
    exact S.smul_mem r (Submodule.subset_span hy)
  have fp (i) : ∀ y ∈ S, ⁅f i,y⁆ ∈ S := by
    apply act
    intro y hy
    induction hy with
    | start => rw [hf]; exact S.zero_mem
    | @more j y hy ih =>
      rw [leibniz_lie]
      exact S.add_mem (ha ⟨_,hfe i j⟩ y (Submodule.subset_span hy)) (ep j _ ih)
  have stable (x : L) : ∀ y ∈ S, ⁅x,y⁆ ∈ S := by
    have hx : x ∈ LieSubalgebra.lieSpan ℂ L ((H : Set L) ∪ Set.range e ∪ Set.range f) := by
      rw [gen]; trivial
    induction hx using LieSubalgebra.lieSpan_induction with
    | mem y hy =>
      rcases hy with (hy|⟨i,rfl⟩)|⟨i,rfl⟩
      · exact ha ⟨y,hy⟩
      · exact ep i
      · exact fp i
    | zero => intro y _; rw [zero_lie]; exact S.zero_mem
    | add x y _ _ u v => intro w hw; rw [add_lie]; exact S.add_mem (u w hw) (v w hw)
    | smul a x _ u => intro w hw; rw [smul_lie]; exact S.smul_mem _ (u w hw)
    | lie x y _ _ u v => intro w hw; rw [lie_lie]; exact S.sub_mem (u _ (v w hw)) (v _ (u w hw))
  let I : LieIdeal ℂ L := { S with lie_mem := fun {x y} hy => stable x y hy }
  have ne : S ≤ ⨆ a ∈ {a : ℂ | a ≠ 0}, (op (t : L)).eigenspace a := by
    refine Submodule.span_le.mpr ?_
    intro y hy
    change Up e z y at hy
    have w : ∃ k : ℕ, 0 < k ∧ ⁅(t : L),y⁆ = (k:ℂ) • y := by
      induction hy with
      | start => exact tz
      | more i _ ih =>
        obtain ⟨k,hk,h⟩ := ih
        refine ⟨k+1,by omega,?_⟩
        rw [leibniz_lie,te,h,lie_smul,Nat.cast_add,Nat.cast_one,add_smul,one_smul,add_comm]
    obtain ⟨k,hk,h⟩ := w
    have hn : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    exact (le_iSup₂ (f := fun a (_ : a ∈ {r : ℂ | r ≠ 0}) => (op (t:L)).eigenspace a)
      (k:ℂ) hn : (op (t:L)).eigenspace (k:ℂ) ≤ _) (Module.End.mem_eigenspace_iff.mpr h)
  have ib : I = ⊥ := by
    apply mini
    intro x hx hx'
    have h0 : x ∈ (op (t:L)).eigenspace 0 :=
      Module.End.mem_eigenspace_iff.mpr (by rw [zero_smul]; exact hh t ⟨x,hx'⟩)
    have hd := (op (t:L)).eigenspaces_iSupIndep.disjoint_biSup
      (show (0:ℂ) ∉ {r : ℂ | r ≠ 0} by simp)
    exact Submodule.disjoint_def.mp hd x h0 (ne hx)
  have hzi : z ∈ I := show z ∈ S from Submodule.subset_span (Up.start (e := e) (z := z))
  rw [ib] at hzi
  exact (LieSubmodule.mem_bot _).mp hzi
end SerreCut
open SerreCut
set_option maxHeartbeats 2600000 in
theorem OMA.solution : OMA.R_mo_16382_R1_H2_R1.H1 := by
  intro n A hA L _ _ e h i j hij
  obtain ⟨H,a,c,f,⟨hfin,_⟩,ha,hc,hp,hh,hef,he,hf,gen,mini⟩ := h
  let z (m : ℕ) := (fun x : L => ⁅e i,x⁆)^[m] (e j)
  have z0 : z 0 = e j := rfl
  have zs (m) : z (m+1) = ⁅e i,z m⁆ := Function.iterate_succ_apply' _ _ _
  have weight (u : H) (m : ℕ) :
      ⁅(u:L),z m⁆ = (a j u + (m:ℂ)*a i u) • z m := by
    induction m with
    | zero => simp [z0,he]
    | succ m ih =>
      rw [zs,leibniz_lie,he,ih,smul_lie,lie_smul,← add_smul]
      congr 1
      push_cast
      ring
  have fe (r s) : ⁅f r,e s⁆ = -(if s = r then (c s:L) else 0) := by
    rw [← lie_skew (f r) (e s),hef]
  have low (m : ℕ) : ⁅f i,z (m+1)⁆ =
      (-((m:ℂ)+1)*((A i j:ℂ)+m)) • z m := by
    induction m with
    | zero =>
      rw [zs,leibniz_lie,fe,if_pos rfl,neg_lie,weight,hp,hp,z0,fe,if_neg hij.symm]
      simp
    | succ m ih =>
      rw [zs (m+1),leibniz_lie,fe,if_pos rfl,neg_lie,weight,hp,hp,hA.1,ih,lie_smul,← zs,
        ← neg_smul,← add_smul]
      congr 1
      push_cast
      ring
  let d := (-A i j).toNat
  have hnon := hA.2.1 i j hij
  have hd : (d:ℤ) = -A i j := Int.toNat_of_nonneg (by omega)
  have hcpx : (A i j : ℂ) + (d : ℂ) = 0 := by
    exact_mod_cast (show A i j + (d:ℤ) = 0 by omega)
  have zero_other (r) (hr : r ≠ i) (m : ℕ) :
      ⁅f r,z (m+1)⁆ = ⁅e i,⁅f r,z m⁆⁆ := by
    rw [zs m,leibniz_lie,fe,if_neg hr.symm,neg_zero,zero_lie,zero_add]
  have allzero (r) : ⁅f r,z (d+1)⁆ = 0 := by
    by_cases hri : r = i
    · subst r
      rw [low,hcpx,mul_zero,zero_smul]
    have first : ⁅f r,z 1⁆ = (if j = r then (A j i:ℂ) else 0) • e i := by
      rw [zero_other r hri 0,z0,fe]
      split
      · rw [lie_neg,← lie_skew (e i) (c j : L),neg_neg,he,hp]
      · simp
    cases hdd : d with
    | zero =>
      have hji := hA.2.2 i j (by omega)
      rw [first,hji]
      simp
    | succ k =>
      have hz (m : ℕ) : ⁅f r,z (m+1+1)⁆ = 0 := by
        induction m with
        | zero => rw [zero_other r hri 1,first,lie_smul,lie_self,smul_zero]
        | succ m ih => rw [zero_other r hri,ih,lie_zero]
      exact hz k
  obtain ⟨t,ht⟩ := onto ha (fun _ => 1)
  have ht' (s) : a s t = 1 := congrFun ht s
  have topzero : z (d+1) = 0 := by
    refine vanish (e := e) (f := f) (H := H) gen mini hh
      (fun u r => ⟨_,he u r⟩) (fun u => ⟨_,weight u _⟩) allzero ?_ t ?_ ?_
    · intro r s
      rw [fe]
      apply H.neg_mem
      split
      · exact (c s).property
      · exact H.zero_mem
    · intro r; rw [he,ht',one_smul]
    · refine ⟨d+2,by omega,?_⟩
      rw [weight,ht',ht']
      congr 1
      push_cast
      ring
  have nonzero (m : ℕ) (hm : m ≤ d) : z m ≠ 0 := by
    induction m with
    | zero =>
      rw [z0]
      intro h0
      have hh0 := hef j j
      rw [h0,zero_lie,if_pos rfl] at hh0
      exact hc.ne_zero j (Subtype.ext hh0.symm)
    | succ m ih =>
      intro h0
      have eq := low m
      rw [h0,lie_zero] at eq
      have hn : (A i j:ℂ) + (m:ℂ) ≠ 0 := by
        exact_mod_cast (show A i j + (m:ℤ) ≠ 0 by omega)
      have hm' : (m:ℂ)+1 ≠ 0 := by exact_mod_cast (show m+1 ≠ 0 by omega)
      exact (smul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hm') hn) (ih (by omega))) eq.symm
  intro k
  change z k = 0 ↔ _
  constructor
  · intro hk
    by_contra! hle
    exact nonzero k (by omega) hk
  · intro hk
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show d+1 ≤ k by omega)
    induction r with
    | zero => exact topzero
    | succ r ih =>
      rw [← Nat.add_assoc,zs,ih (by omega),lie_zero]
