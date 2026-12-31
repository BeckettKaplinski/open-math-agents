import OMAStatements.S_mo_9996_c2

open OMA.S_mo_9996_c2

namespace EmbeddingSearch

variable {S : Type} (f : S → S → S)

/- 在所有实际出现的和上，碰撞条件恰好保证解码函数定义良好。 -/
private theorem decode (G : Type) [AddCommGroup G] :
    Realizes f G ↔ Nonempty S ∧ ∃ g : S → G, Separates f g := by
  constructor
  · rintro ⟨g, h, he⟩
    refine ⟨⟨h 0⟩, g, ?_⟩
    intro x y u v eq
    rw [he x y, he u v, eq]
  · rintro ⟨⟨s⟩, g, hg⟩
    let σ : S × S → G := fun a => g a.1 + g a.2
    have hf : Function.FactorsThrough (Function.uncurry f) σ :=
      fun {a b} => hg a.1 a.2 b.1 b.2
    exact ⟨g, Function.extend σ (Function.uncurry f) (fun _ => s),
      fun x y => (hf.extend_apply (fun _ => s) (x, y)).symm⟩

variable [Fintype S]

private theorem necessary {n : ℕ} (hn : AtOrder f n) :
    0 < Fintype.card S ∧ ∀ x y, f x y = f y x := by
  obtain ⟨G, _, _, _, g, h, he⟩ := hn
  refine ⟨Fintype.card_pos_iff.mpr ⟨h 0⟩, ?_⟩
  intro x y
  rw [he x y, he y x, add_comm]

/- 奇特征下，和与平方和唯一确定一对元素，允许交换次序。 -/
private theorem pair_eq {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    {a b c d : ZMod p} (hs : a + b = c + d) (hq : a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have two : (2 : ZMod p) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_two_eq_two_mod, Nat.mod_eq_of_lt hp, ZMod.val_zero] at hv
    contradiction
  have hprod : 2 * ((a - c) * (a - d)) = 0 := by
    linear_combination hq + (a - b - c - d) * hs
  have h := (mul_eq_zero.mp hprod).resolve_left two
  rcases mul_eq_zero.mp h with hac | had
  · have e := sub_eq_zero.mp hac
    rw [e] at hs
    exact Or.inl ⟨e, add_left_cancel hs⟩
  · have e := sub_eq_zero.mp had
    rw [e, add_comm c d] at hs
    exact Or.inr ⟨e, add_left_cancel hs⟩

private theorem bounded (hS : 0 < Fintype.card S) (hs : ∀ x y, f x y = f y x) :
    ∃ m ≤ searchBound S, AtOrder f m := by
  obtain ⟨p, hp, hlt, hle⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (max 2 (Fintype.card S)) (by omega)
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨e⟩ : Nonempty (S ↪ ZMod p) :=
    Function.Embedding.nonempty_of_card_le (by rw [ZMod.card]; omega)
  refine ⟨p ^ 2, Nat.pow_le_pow_left hle 2, ZMod p × ZMod p, inferInstance,
    inferInstance, ?_, ?_⟩
  · rw [Fintype.card_prod, ZMod.card, pow_two]
  · apply (decode f _).mpr
    refine ⟨Fintype.card_pos_iff.mp hS, fun x => (e x, e x ^ 2), ?_⟩
    intro x y u v he
    have h₁ : e x + e y = e u + e v := congrArg Prod.fst he
    have h₂ : e x ^ 2 + e y ^ 2 = e u ^ 2 + e v ^ 2 := congrArg Prod.snd he
    rcases pair_eq (by omega) h₁ h₂ with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [e.injective hx, e.injective hy]
    · rw [e.injective hx, e.injective hy, hs]

variable [DecidableEq S]

/- 由非平凡循环群直积分解把任意有限见证转成有限搜索中的因子表。
   因子数的界来自每个因子的阶至少为二。 -/
private theorem test_iff (n : ℕ) : testOrder f n = true ↔ AtOrder f n := by
  unfold testOrder
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨hS, k, d, hcard, g, hg⟩
    refine ⟨(i : Fin k.val) → ZMod ((d i).val + 2), inferInstance, inferInstance,
      ?_, (decode f _).mpr ⟨Fintype.card_pos_iff.mp hS, g, hg⟩⟩
    simpa only [Fintype.card_pi, ZMod.card] using hcard
  · rintro ⟨G, _, _, hG, hf⟩
    obtain ⟨hS, g, hg⟩ := (decode f G).mp hf
    obtain ⟨I, _, m, hm, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' G
    classical
    let E := e.trans (DirectSum.addEquivProd (fun i => ZMod (m i)))
    let : ∀ i, NeZero (m i) := fun i => ⟨(Nat.zero_lt_of_lt (hm i)).ne'⟩
    have prod : (∏ i, m i) = n := by
      rw [← hG, Fintype.card_congr E.toEquiv, Fintype.card_pi]
      simp only [ZMod.card]
    have len : Fintype.card I ≤ Nat.log 2 n := by
      apply Nat.le_log_of_pow_le (by decide)
      calc
        2 ^ Fintype.card I = ∏ _i : I, (2 : ℕ) := by simp
        _ ≤ ∏ i, m i := Finset.prod_le_prod' (fun i _ => hm i)
        _ = n := prod
    have small (i : I) : m i ≤ n := by
      rw [← prod]
      exact Finset.single_le_prod' (f := m) (fun j _ => (hm j).le) (Finset.mem_univ i)
    let r := (Fintype.equivFin I).symm
    let d : Fin (Fintype.card I) → Fin n := fun j =>
      ⟨m (r j) - 2, by have := hm (r j); have := small (r j); omega⟩
    have hd : (fun j => (d j).val + 2) = (fun j => m (r j)) := by
      funext j
      exact Nat.sub_add_cancel (hm (r j))
    refine ⟨Fintype.card_pos_iff.mpr hS, ⟨Fintype.card I, Nat.lt_succ_of_le len⟩, d, ?_⟩
    let P (a : Fin (Fintype.card I) → ℕ) : Prop :=
      (∏ j, a j) = n ∧ ∃ t : S → ((j : Fin (Fintype.card I)) → ZMod (a j)), Separates f t
    change P (fun j => (d j).val + 2)
    rw [hd]
    unfold P
    refine ⟨(r.prod_comp m).trans prod, fun x j => E (g x) (r j), ?_⟩
    intro x y u v he
    apply hg x y u v
    apply E.injective
    rw [map_add, map_add]
    funext i
    obtain ⟨j, rfl⟩ := r.surjective i
    exact congrFun he j

/- 一旦界内有解，按升序搜索的首个命中在所有自然数中也最小。 -/
private theorem first_iff (p : ℕ → Bool) (B n : ℕ) (h : ∃ m ≤ B, p m = true) :
    (List.range (B + 1)).find? p = some n ↔ IsLeast {m | p m = true} n := by
  rw [List.find?_eq_some_iff_getElem]
  constructor
  · rintro ⟨hn, i, hi, hin, prev⟩
    rw [List.getElem_range] at hin
    subst i
    refine ⟨hn, ?_⟩
    intro j (hj : p j = true)
    by_contra! hjn
    have hprev := prev j hjn
    simp [hj] at hprev
  · rintro ⟨hn, hmin⟩
    obtain ⟨m, hm, hp⟩ := h
    have hnb : n ≤ B := (hmin hp).trans hm
    refine ⟨hn, n, by simpa using hnb, List.getElem_range _, ?_⟩
    intro j hj
    have hjp : p j ≠ true := fun he => (not_le_of_gt hj) (hmin he)
    simpa using hjp

private theorem search_correct :
    (∀ n, leastOrder f = some n ↔ IsLeast {m | AtOrder f m} n) ∧
    (leastOrder f = none ↔ ¬ (Nonempty S ∧ ∀ x y, f x y = f y x)) := by
  unfold leastOrder
  rw [← Fintype.card_pos_iff]
  split
  · rename_i h
    obtain ⟨m, hm, hm'⟩ := bounded f h.1 h.2
    have ht := (test_iff f m).mpr hm'
    constructor
    · intro n
      rw [first_iff _ _ _ ⟨m, hm, ht⟩]
      simp_rw [test_iff f]
    · rw [List.find?_eq_none]
      exact ⟨fun he => (he m (List.mem_range.mpr (Nat.lt_succ_of_le hm)) ht).elim,
        fun he => (he h).elim⟩
  · rename_i h
    refine ⟨?_, iff_of_true rfl h⟩
    intro n
    constructor
    · intro he
      cases he
    · exact fun hmin => (h (necessary f hmin.1)).elim

/- 无穷群也在原题的比较范围内。 -/
omit [Fintype S] [DecidableEq S] in
private theorem minimum_iff (n : ℕ) :
    IsLeast {m | AtOrder f m} n ↔
      AtOrder f n ∧ ∀ (G : Type) [AddCommGroup G], Realizes f G → (n : Cardinal) ≤ Cardinal.mk G := by
  constructor
  · rintro ⟨hn, hmin⟩
    refine ⟨hn, ?_⟩
    intro G _ hg
    rcases finite_or_infinite G with hfin | hinf
    · let := Fintype.ofFinite G
      rw [Cardinal.mk_fintype, Nat.cast_le]
      exact hmin (show AtOrder f (Fintype.card G) from ⟨G, inferInstance, inferInstance, rfl, hg⟩)
    · exact Cardinal.natCast_le_aleph0.trans (Cardinal.aleph0_le_mk G)
  · rintro ⟨hn, hmin⟩
    refine ⟨hn, ?_⟩
    rintro m ⟨G, _, _, hG, hg⟩
    have h := hmin G hg
    rwa [Cardinal.mk_fintype, hG, Nat.cast_le] at h

end EmbeddingSearch

open EmbeddingSearch

theorem OMA.solution : type_of% @OMA.S_mo_9996_c2.main := by
  intro S _ _ f
  obtain ⟨hmin, hnone⟩ := search_correct f
  exact ⟨fun n => (hmin n).trans (minimum_iff f n), hnone, test_iff f, decode f⟩
