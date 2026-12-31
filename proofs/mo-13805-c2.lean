import OMAStatements.S_mo_13805_c2

namespace OMA.S_mo_13805_c2
open scoped UpperHalfPlane
open EisensteinSeries Finset

variable {N : ℕ} [NeZero N] {k : ℤ}

private lemma injPoint (τ : ℍ) : Function.Injective (point τ) := by
  intro v w h
  have hi := congrArg Complex.im h
  simp [point] at hi
  have h0 : v 0 = w 0 := by
    exact hi.resolve_right τ.im_pos.ne'
  have h1 : v 1 = w 1 := by simpa [point, h0] using h
  funext i
  fin_cases i
  · exact h0
  · exact h1

private lemma order_iff (τ : ℍ) (L M : Lat N) :
    lattice τ L ⊆ lattice τ M ↔ L ≤ M := by
  constructor
  · intro h a ha
    let v : Vec := fun i => (a i).val
    have hv : red N v = a := by funext i; simp [red, v]
    obtain ⟨w, hw, he⟩ := h (show point τ v ∈ lattice τ L from
      ⟨v, show red N v ∈ L by rwa [hv], rfl⟩)
    change red N w ∈ M at hw
    rwa [injPoint τ he, hv] at hw
  · intro h
    exact Set.image_mono (fun _ hv => h hv)

open Classical in
private lemma expandSeries (hk : 3 ≤ k) (P : Res N → Prop) (τ : ℍ) :
    series k P τ = ∑ a ∈ univ.filter P, eisensteinSeries a k τ := by
  let f := fun a : Res N => (gammaSet N 1 a).indicator (fun v => eisSummand k v τ)
  have hs : ∀ a ∈ univ.filter P, Summable (f a) := fun a _ =>
    (summable_norm_eisSummand hk τ).of_norm.indicator _
  have he (a : Res N) : eisensteinSeries a k τ = ∑' v, f a v :=
    tsum_subtype (gammaSet N 1 a) (fun v => eisSummand k v τ)
  simp_rw [he]
  rw [← Summable.tsum_finsetSum hs]
  apply tsum_congr
  intro v
  rw [sum_filter, sum_eq_single (red N v)]
  · have hr : (Int.cast : ℤ → ZMod N) ∘ v = red N v := rfl
    by_cases hp : P (red N v)
    · simp [f, Set.indicator, gammaSet, hr, hp, point, eisSummand]
    · simp [hp]
  · intro b _ hb
    have hn : v ∉ gammaSet N 1 b := fun h => hb h.1.symm
    simp [f, hn]
  · intro h
    exact (h (mem_univ _)).elim

open Classical in
private lemma modular (hk : 3 ≤ k) (P : Res N → Prop) :
    ∃ F : ModularForm (CongruenceSubgroup.Gamma N) k, ∀ τ, F τ = series k P τ := by
  refine ⟨∑ a ∈ univ.filter P, ModularForm.eisensteinSeriesMF hk a, fun τ => ?_⟩
  rw [expandSeries hk]
  generalize univ.filter P = s
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty]; rfl
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, add_apply, ih]
    rfl

private lemma invert (hk : 3 ≤ k) (A B : Lat N) (τ : ℍ) :
    exactSum k A B τ = ∑ L ∈ Icc A B,
      IncidenceAlgebra.mu ℂ L B * restricted k L τ := by
  classical
  unfold exactSum restricted
  simp_rw [expandSeries hk, sum_filter, mul_sum]
  rw [sum_comm (s := Icc A B)]
  refine sum_congr rfl fun a _ => ?_
  have hf : (Icc A B).filter (fun L => a ∈ L) = Icc (generated A a) B := by
    ext L
    simp [generated, sup_le_iff, Submodule.span_le, and_assoc, and_left_comm,
      and_comm]
  simp_rw [mul_ite_zero]
  rw [← sum_filter, hf, ← sum_mul, IncidenceAlgebra.sum_Icc_mu_left]
  simp [ite_mul]

end OMA.S_mo_13805_c2

open OMA.S_mo_13805_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_13805_c2.main := by
  intro N inst k hk
  refine ⟨order_iff, fun L => modular hk (fun a => a ∈ L), ?_⟩
  intro A B _
  exact ⟨modular hk (fun a => generated A a = B), invert hk A B⟩

