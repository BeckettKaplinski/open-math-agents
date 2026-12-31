import OMAReductions.R_oeis_a006512_R2

-- Credit: @PythonProgrammer77
-- Counting step for the progression chosen by @econman-aristotle.
-- The bound counts individual proper powers and assumes no distribution theorem.

namespace ProperPowers
open Finset

lemma blocked {e : ℕ} (m : ℕ) (hm : 5 < m) (hd : m ∣ 17864)
    (table : ∀ a : Fin m, a.val ^ e % m ≠ 3 ∧ a.val ^ e % m ≠ 5)
    (p : ℕ) (h : p^e % 17864 = 3 ∨ p^e % 17864 = 5) : False := by
  have t := table ⟨p%m,Nat.mod_lt _ (by omega)⟩
  change (p%m)^e % m ≠ 3 ∧ (p%m)^e % m ≠ 5 at t
  rw [← Nat.pow_mod, ← Nat.mod_mod_of_dvd _ hd] at t
  rcases h with h|h
  · exact t.1 (by rw [h,Nat.mod_eq_of_lt (by omega)])
  · exact t.2 (by rw [h,Nat.mod_eq_of_lt hm])

/-- The factors 8, 7, 11, 29 respectively exclude multiples of 2, 3, 5, 7
among the exponents. Here only the first nine exclusions are needed. -/
lemma large (p e : ℕ) (he : 2 ≤ e)
    (h : p^e % 17864 = 3 ∨ p^e % 17864 = 5) : 11 ≤ e := by
  by_contra! small
  interval_cases e
  · exact blocked 8 (by decide) (by decide) (by decide) p h
  · exact blocked 7 (by decide) (by decide) (by decide) p h
  · exact blocked 8 (by decide) (by decide) (by decide) p h
  · exact blocked 11 (by decide) (by decide) (by decide) p h
  · exact blocked 8 (by decide) (by decide) (by decide) p h
  · exact blocked 29 (by decide) (by decide) (by decide) p h
  · exact blocked 8 (by decide) (by decide) (by decide) p h
  · exact blocked 7 (by decide) (by decide) (by decide) p h
  · exact blocked 8 (by decide) (by decide) (by decide) p h

end ProperPowers

open Finset

theorem OMA.solution : OMA.R_oeis_a006512_R2.H2 := by
  intro k
  let box := range (2^k+1) ×ˢ range (11*k+1)
  let values := box.image (fun u => u.1 ^ u.2)
  have bound : values.card ≤ (2^k+1)*(11*k+1) := by
    simpa only [box,card_product,card_range] using
      (card_image_le (s := box) (f := fun u => u.1 ^ u.2))
  refine le_trans (card_le_card ?_) bound
  intro n hn
  obtain ⟨lo,res,pow,comp⟩ := mem_filter.mp hn
  obtain ⟨p,e,hp,he,rfl⟩ := (isPrimePow_nat_iff n).mp pow
  have ne : e ≠ 1 := by rintro rfl; exact comp (by simpa using hp)
  have big := ProperPowers.large p e (by omega) res
  have cut : p^e ≤ 2^(11*k) := Nat.le_of_lt_succ (mem_range.mp lo)
  have exp : e ≤ 11*k := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.pow_le_pow_left hp.two_le e).trans cut)
  have base : p ≤ 2^k := by
    apply (Nat.pow_le_pow_iff_left (by decide : 11 ≠ 0)).mp
    rw [← pow_mul, Nat.mul_comm k]
    exact (Nat.pow_le_pow_right hp.pos big).trans cut
  exact mem_image.mpr ⟨(p,e),mem_product.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le base),mem_range.mpr (Nat.lt_succ_of_le exp)⟩, rfl⟩
