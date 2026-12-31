import OMAStatements.S_mo_368174
import Mathlib
-- Credit: @PianothShaveck
-- Source: https://mathoverflow.net/questions/368174
-- Permutations from Buser-Conway-Doyle-Semmler, section 4.
-- V unpacks the 42 vertices from one base-(53*57) numeral; F is an integer linear functional.
-- The kernel searches for the separating functionals, edge functionals and side walks.
open OMA.S_mo_368174
def V : Atlas := fun b i k => let p : ℕ := 0x1d30cf225e8efcaf13a58b6e3271c0e9fe28af5195a7ec496304d7c68a561df659ac47558c24f172a3b8182c6e827bc2200a7e42859db9b5e3e54fd27c / 3021^(k+3*i+21*b : ℕ); (p%53-16, p/53%57-20)
def F (x y : Fin 23) (p : Z) := (x-9 : ℤ)*p.1+(y-9)*p.2
theorem OMA.solution : type_of% @OMA.S_mo_368174.main := by
  have ⟨c, f, g, r⟩ : (∀ b i c k, k ≠ c → V b i k = V b (side b c i) k) ∧ (∀ b i k, ∃ x y l, ∀ m, F x y (V b i m) = F x y (V b i l) ↔ m ≠ k) ∧
    (∀ b i j, ∃ x y l, ∀ k, F x y (V b i k) ≤ F x y (V b j l) ∧ F x y (V b j l) ≤ F x y (V b j k) ∧ (F x y (V b i k) = F x y (V b j l) → V b i k = V b j k)) ∧ ∀ b i j, ∃ n : Fin 5, ∃ f : Fin n → C, (∀ k ∈ List.ofFn f, V b i k ≠ V b j k) ∧ (List.ofFn f).foldl (fun x c => side b c x) i = j := by and_intros <;> decide +kernel
  have D (p q : Z) : dist (⟨p.1, p.2⟩ : ℂ) ⟨q.1, q.2⟩ ^ 2 = d2 p q := by simp [Real.sq_sqrt, add_nonneg, sq_nonneg, d2]
  have K {b u i j} : linked b u i j → pt (V b i) u = pt (V b j) u := by
    rintro ⟨w, h, rfl⟩
    induction w generalizing i with
    | nil => rfl
    | cons d w t =>
      refine .trans (Finset.sum_congr rfl fun k _ => ?_) (t fun k r => h k (by simp [r]))
      by_cases r : k = d
      · simp [h k (by simp [r])]
      · rw [c _ _ _ _ r]
  have E {a d u v} (p : simplex u) (q : simplex v) (e : pt a u = pt d v) x y (c : ℤ) : ∑ m, (u m * (c - F x y (a m)) + v m * (F x y (d m) - c)) = (0 : ℝ) := by
    have := congrArg (fun z => (x-9:ℝ)*z.re+(y-9)*z.im) e
    simp [pt, simplex, Fin.sum_univ_three, F] at this p q ⊢
    linear_combination c*(p.2-q.2) - this
  have S k : simplex (Pi.single k 1) := by simp [simplex, Pi.single_apply]; grind
  refine ⟨V, by decide +kernel, by decide +kernel, c, fun b i j u v p q => ⟨fun e => ?_, fun ⟨e, h⟩ => e ▸ K h⟩, ⟨3, 6, _, _, S 1, S 2, ?_⟩, fun i j u v p q => ?_, fun i j => ![1,0,0,1,0,1,1] (i+j), by constructor <;> decide +kernel⟩
  · obtain ⟨x, y, l, h⟩ := g b i j
    obtain ⟨n, w, r, s⟩ := r b i j
    have s : linked b u i j := ⟨_, fun k s => by_contra fun t => (E p q e x y (F x y (V b j l))).not_gt (Finset.sum_pos' (fun m _ => ?_) ⟨k, by simp, ?_⟩), s⟩
    · refine ⟨funext fun k => ?_, s⟩
      obtain ⟨x, y, l, h⟩ := f b j k
      have := E p q ((K s).symm.trans e) x y (F x y (V b j l))
      rw [Finset.sum_eq_single k (fun m _ g => by simp [(h m).2 g]) (by simp)] at this
      have : (u k - v k) * (F x y (V b j k) - F x y (V b j l)) = (0:ℝ) := by linear_combination -this
      simpa [sub_eq_zero, h k] using this
    all_goals have i m := mul_nonneg (p.1 m) (sub_nonneg.2 (Int.cast_le (R := ℝ).2 (h m).1)); have j m := mul_nonneg (q.1 m) (sub_nonneg.2 (Int.cast_le (R := ℝ).2 (h m).2.1))
    · exact add_nonneg (i m) (j m)
    · exact add_pos_of_pos_of_nonneg (mul_pos ((p.1 k).lt_of_ne' t) (sub_pos.2 (Int.cast_lt.2 ((h k).1.lt_of_ne fun t => r k s ((h k).2.2 t))))) (j k)
  · simp [pt, Pi.single_apply, ite_smul, D, -Complex.dist_mk]
    exact_mod_cast (by decide +kernel : 3330 ≤ d2 (V 0 3 1) (V 0 6 2))
  · have t i u (p : simplex u) : pt (V 1 i) u ∈ convexHull ℝ (Set.range fun k => (⟨(V 1 i k).1, (V 1 i k).2⟩ : ℂ)) := (convex_convexHull ℝ _).sum_mem (fun k _ => p.1 k) p.2 fun k _ => subset_convexHull ℝ _ ⟨k, rfl⟩
    obtain ⟨_, ⟨k, rfl⟩, _, ⟨l, rfl⟩, h⟩ := convexHull_exists_dist_ge2 (t i u p) (t j v q)
    refine (pow_le_pow_left₀ dist_nonneg h 2).trans ?_
    rw [D]
    exact_mod_cast (by decide +kernel : ∀ i j k l, d2 (V 1 i k) (V 1 j l) ≤ 3280) i j k l
