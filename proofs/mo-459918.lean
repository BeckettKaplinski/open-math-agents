import OMAStatements.S_mo_459918
open Cardinal Filter OMA.S_mo_459918
-- Counterexample with p = 2: pairs (a, g), a a sequence in Q/Z with 2^m a_m = 0 and g a germ at infinity with 2g = [a].
-- G_omega is the set of pairs with a = 0, it is killed by 2 and uncountable; the finite layers only see the finitely
-- supported sequences a, so they are countable.
abbrev B := AddCircle (1:ℚ)
abbrev E := (ℕ → B) × Germ (atTop : Filter ℕ) B
def G : AddSubgroup E where
  carrier := {x | (x.1 = 2 • x.2 ∧ ∀ m, 2 ^ m • x.1 m = 0) ∧ ∃ k, 2 ^ k • x = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨a, k, c⟩ ⟨b, l, f⟩
    exact ⟨by simp [a, b], k + l, by simp [pow_add, mul_smul, f, smul_comm (2 ^ k) _ x, c]⟩
  neg_mem' := by
    rintro x ⟨a, k, c⟩
    exact ⟨by simp [a], k, by simp [c]⟩

lemma Z {x : G} (h : x.1.1 = 0) : 2 • x = 0 :=
  Subtype.ext (Prod.ext (by simp [h]) (x.2.1.1.symm.trans (h ▸ rfl)))

lemma W (x : G) : x ∈ omegaSub 2 G ↔ x.1.1 = 0 := by
  classical
  refine AddSubgroup.mem_iInf.trans ⟨fun h => funext fun m => ?_, fun h n => ?_⟩
  · obtain ⟨y, rfl⟩ := h m
    exact y.2.1.2 m
  · obtain ⟨⟨a, g⟩, ⟨o, v⟩, w⟩ := x
    subst h
    induction g using Germ.inductionOn with | _ c
    obtain ⟨d, rfl⟩ : ∃ d, 2 ^ n • d = c := ⟨_, (natCast_zsmul _ _).symm.trans (DivisibleBy.div_cancel c (by simp))⟩
    have e : 2 ^ n • ((fun m => if n ≤ m ∧ 0 = 2 • 2 ^ n • d m then 2 • d m else 0, .ofFun d) : E) = (0, .ofFun (2 ^ n • d)) := 
      Prod.ext (funext fun m => by simp; intro _ h; rw [h, smul_comm]) rfl
    refine ⟨⟨_, ⟨Germ.coe_eq.2 ?_, fun m => ?_⟩, n + 1, by rw [pow_succ', mul_smul, e]; exact Prod.ext (smul_zero 2) o.symm⟩, Subtype.ext e⟩
    · filter_upwards [Germ.coe_eq.1 o, eventually_ge_atTop n] with m h i using if_pos ⟨i, h⟩
    · dsimp
      split_ifs with h
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h.1
        rw [pow_add, mul_smul, smul_comm (2 ^ n), ← h.2, smul_zero]
      · simp

lemma R {V} [AddCommGroup V] [Module (ZMod 2) V] (h : Module.rank (ZMod 2) V ≤ ℵ₀) : Countable V :=
  have b := Module.Free.chooseBasis (ZMod 2) V
  have := mk_le_aleph0_iff.1 (b.mk_eq_rank''.trans_le h)
  b.repr.injective.countable

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_459918.main) := by
  intro h
  classical
  obtain ⟨g, i⟩ := R (h 2 G (fun x => x.2.2.imp fun _ => Subtype.ext) (fun D h => (AddSubgroup.eq_bot_iff_forall _).2 fun x i => by
      obtain ⟨y, j, rfl⟩ := h 2 two_pos x i
      exact Z (funext fun m => by
        obtain ⟨z, _, rfl⟩ := h (2 ^ m) (by simp) y j
        exact z.2.1.2 m)) fun n => (rank_le_card ..).trans (mk_le_aleph0_iff.2 (by
    have : Countable B := Quotient.countable
    refine Function.Injective.countable (β := ℕ →₀ B) (f := fun x => .ofSupportFinite x.out.out.1.1.1 (Nat.cofinite_eq_atTop.le (Germ.coe_eq.1 (x.out.out.1.2.1.1.trans (congrArg (·.1.2) x.out.out.2.1))))) fun x y h => ?_
    rw [← x.out_eq, ← y.out_eq, ← x.out.out_eq, ← y.out.out_eq]
    exact congrArg _ (QuotientAddGroup.eq.2 ⟨add_mem ((socle 2 G).neg_mem x.out.out.2.1) y.out.out.2.1, AddSubgroup.mem_iInf.1 ((W _).2 (neg_add_eq_zero.2 (congrArg (⇑) h))) _⟩))))
  obtain ⟨q, a, b⟩ : ∃ q : B, 2 • q = 0 ∧ q ≠ 0 := ⟨_, addOrderOf_eq_prime_iff.1 (AddCircle.addOrderOf_period_div two_pos)⟩
  let f (s : Set ℕ) (m : ℕ) : B := if m.unpair.1 ∈ s then q else 0
  have u s : 2 • Germ.ofFun (l := atTop) (f s) = 0 := congrArg Germ.ofFun (funext fun m => by simp [f, a])
  refine Function.cantor_injective (fun s => g (Submodule.Quotient.mk (QuotientAddGroup.mk ⟨⟨(0, .ofFun (f s)), ⟨(u s).symm, by simp⟩, 1, by simp [u]⟩, Z rfl, (W _).2 rfl⟩))) fun s t h => ?_
  obtain ⟨⟨z⟩, e⟩ := (Submodule.Quotient.eq _).1 (i h)
  have : (2:ℤ) • z = 0 := Subtype.ext ((natCast_zsmul _ 2).trans z.2.1)
  obtain ⟨w, i, e⟩ := (QuotientAddGroup.eq.1 (sub_eq_zero.1 (e.symm.trans (congrArg QuotientAddGroup.mk this)))).2
  obtain ⟨N, e⟩ := eventually_atTop.1 (Germ.coe_eq.1 (congrArg (·.1.2) (neg_add_eq_zero.1 (e.symm.trans (Z ((W _).1 i))))))
  ext j
  have := e (j.pair N) (Nat.right_le_pair j N)
  by_cases j ∈ s <;> by_cases j ∈ t <;> simp_all [f]
