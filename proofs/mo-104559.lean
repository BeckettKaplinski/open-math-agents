import OMAStatements.S_mo_104559
import Mathlib
-- Credit: @pankajarm
-- Each ultrafilter U on the circle gives the prime of all f whose Fourier series vanishes U-almost everywhere.
-- An ultrafilter converging to 1 from outside {1} gives a prime strictly inside that of evaluation at 1.
open OMA.S_mo_104559 Filter Topology

lemma N {f : Seq} (z : Circle) (a : Summable f) : Summable fun n ↦ ‖f n * z ^ n‖ := by simpa [z.norm_coe] using a.norm

lemma M {f g : Seq} (a : Summable f) (b : Summable g) (z : Circle) : HasSum (fun n ↦ conv f g n * z ^ n) ((∑' n, f n * z ^ n) * ∑' n, g n * z ^ n) := by
  have h := ((Equiv.prodComm ..).trans (.prodShear (.refl ℤ) .subRight)).hasSum_iff.2 (summable_mul_of_summable_norm (N z a) (N z b)).hasSum
  rw [← tsum_mul_tsum_of_summable_norm (N z a) (N z b)] at h
  refine h.prod_fiberwise fun n ↦ (h.summable.prod_factor n).hasSum_iff.2 ?_
  rw [OMA.S_mo_104559.conv, ← tsum_mul_right]
  congr! 2 with k
  simp [zpow_sub₀]
  field_simp

lemma P (U : Ultrafilter Circle) : OMA.S_mo_104559.Prime {f | Summable f ∧ ∀ᶠ z : Circle in U, ∑' n, f n * z ^ n = (0 : ℂ)} where
  inside f h := h.1
  zero := ⟨summable_zero, by simp⟩
  sub f a g b := ⟨a.1.sub b.1, by
    filter_upwards [a.2, b.2] with z c d
    simp [sub_mul, (N z a.1).of_norm.tsum_sub (N z b.1).of_norm, c, d]⟩
  absorb f a g b := ⟨⟨by simpa using (M a.1 b 1).summable, a.2.mono fun z c ↦ by simp [(M a.1 b z).tsum_eq, c]⟩,
    by simpa using (M b a.1 1).summable, a.2.mono fun z c ↦ by simp [(M b a.1 z).tsum_eq, c]⟩
  proper h := by simpa [delta, U.neBot.ne] using h.2
  prime f g a b h := by
    simpa [a, b, ← Ultrafilter.eventually_or, (M a b _).tsum_eq] using h.2

theorem OMA.solution : type_of% @OMA.S_mo_104559.main := by
  have : Nontrivial Circle := ⟨1, -1, by simp [Circle.ext_iff]; norm_num⟩
  let U := Ultrafilter.of (𝓝[≠] (1 : Circle))
  have u : U ≤ 𝓝[≠] (1 : Circle) := Ultrafilter.of_le _
  have C : ∃ P Q : Spec, P.1 ⊂ Q.1 := by
    refine ⟨(⟨_, P U⟩ : Spec), (⟨_, P (pure 1)⟩ : Spec), fun f h ↦ ⟨h.1, ?_⟩, fun h ↦ ?_⟩
    · by_contra k
      have c : Continuous fun z : Circle ↦ ∑' n, f n * (z : ℂ) ^ n :=
        continuous_tsum (fun n ↦ by fun_prop (disch := simp)) h.1.norm (by simp [Circle.norm_coe])
      have ⟨z, i, j⟩ := (h.2.and (u.trans nhdsWithin_le_nhds (c.continuousAt.eventually_ne k))).exists
      exact j i
    · have s a : Summable (delta a) := (hasSum_ite_eq a 1).summable
      have k (z : Circle) : ∑' n, (delta 1 - delta 0) n * z ^ n = (z - 1 : ℂ) := by
        simp [sub_mul, (N z (s _)).of_norm.tsum_sub (N z (s _)).of_norm]
        simp [delta]
      have ⟨z, i, j⟩ := ((@h (delta 1 - delta 0) ⟨(s 1).sub (s 0), (k 1).trans (by simp)⟩).2.and (u self_mem_nhdsWithin)).exists
      exact j (Circle.ext (sub_eq_zero.1 ((k z).symm.trans i)))
  refine ⟨inferInstance, by simp, C, fun _ ↦ ?_⟩
  have ⟨P, Q, h⟩ := C
  refine h.ne congr($(Specializes.eq (?_ : 𝓝 P ≤ 𝓝 Q)).1)
  rw [TopologicalSpace.nhds_generateFrom, TopologicalSpace.nhds_generateFrom]
  refine biInf_mono fun s ⟨a, f, b⟩ ↦ ⟨?_, f, b⟩
  grind [h.1]
