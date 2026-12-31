import OMAStatements.S_mo_300050

-- Problem: mo-300050 (statement written in this run, statements/mo-300050.lean)
-- Credit: @julianibarz

open Filter Submodule

lemma X {A V : Type} [CommRing A] [AddCommGroup V] [Module A V] [p : Module.Projective A V]
    (f : (⊤ : Submodule A V).FG) (P : Ideal A) (h : ∀ x : V, ∃ a ∈ P, a • x = x) :
    ∃ e ∈ P, e * (1 - e) = 0 ∧ ∀ x : V, e • x = x := by
  obtain ⟨s, r⟩ := p
  obtain ⟨e, ⟨i, j⟩, k⟩ := exists_mem_and_smul_eq_self_of_fg_of_le_smul (P ⊓ (⊤ : Submodule A V).annihilator.annihilator) ⊤ f fun x _ => by
    rw [← r x, Finsupp.linearCombination_apply]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul ⟨?_, mem_annihilator.2 fun a h => ?_⟩ mem_top
    · obtain ⟨n, m, h⟩ := h x
      rw [← h, map_smul]
      exact P.mul_mem_right _ m
    · rw [smul_eq_mul, mul_comm]
      change (a • s x) i = 0
      rw [← map_smul, mem_annihilator.1 h x trivial, map_zero]
      rfl
  exact ⟨e, i, mem_annihilator.1 j _ (mem_annihilator.2 fun x _ => by rw [sub_smul, k x trivial, one_smul, sub_self]), fun x => k x trivial⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_300050.main) := fun H => by
  let c (n : ℕ) : C(ℝ, ℝ) := ⟨fun t => max 0 (min 1 (n - |t|)), by fun_prop⟩
  have C {i j} (h : i < j) : c i * c j = c i := by
    ext t
    have : (i + 1 : ℝ) ≤ j := by exact_mod_cast h
    change max 0 (min 1 (i - |t|)) * max 0 (min 1 (j - |t|)) = max 0 (min 1 (i - |t|))
    obtain h | h := le_total (i : ℝ) |t|
    · rw [max_eq_left (min_le_of_right_le (by linarith)), zero_mul]
    · rw [min_eq_left (b := j - |t|) (by linarith)]
      simp
  let P : Ideal C(ℝ, ℝ) :=
    { carrier := {f | ∀ᶠ m in atTop, c m * f = f}
      add_mem' := fun h g => by
        filter_upwards [h, g] with m h g
        rw [mul_add, h, g]
      zero_mem' := by simp
      smul_mem' := fun a f h => h.mono fun m h => by rw [smul_eq_mul, mul_left_comm, h] }
  have M n : c n ∈ P := (eventually_gt_atTop n).mono fun m h => by rw [mul_comm, C h]
  have z : c 0 = 0 := by ext; simp [c]
  have S (f : P) : ∃ n, c n * f.1 = f.1 ∧ ∀ i, (c (i + 1) - c i) * f.1 ≠ 0 → i ∈ Finset.range n := (eventually_atTop.1 f.2).imp fun n h => ⟨h n le_rfl, fun i g => by
    by_contra k
    simp at k
    exact g (by rw [sub_mul, h _ k, h _ (by omega), sub_self])⟩
  obtain ⟨Q, f, _, l⟩ := H C(ℝ, ℝ) P (.of_split
    { toFun f := .ofSupportFinite (fun i => (c (i + 1) - c i) * f.1) ((S f).elim fun n h => (Finset.finite_toSet _).subset h.2)
      map_add' _ _ := Finsupp.ext fun _ => mul_add _ _ _
      map_smul' _ _ := Finsupp.ext fun _ => mul_left_comm _ _ _ }
    (Finsupp.linearCombination _ fun i => ⟨c (i + 2), M _⟩) (LinearMap.ext fun f => Subtype.ext (by
      obtain ⟨n, h, g⟩ := S f
      change (Finsupp.sum _ _ : P).1 = f.1
      rw [Finsupp.sum_of_support_subset _ (s := .range n) (fun i h => g i (Finsupp.mem_support_iff.1 h)) _ (by simp), coe_sum]
      trans ∑ i ∈ .range n, (c (i + 1) * f.1 - c i * f.1)
      · refine Finset.sum_congr rfl fun i _ => ?_
        change (c (i + 1) - c i) * f.1 * c (i + 2) = _
        linear_combination f.1 * C (i := i + 1) (j := i + 2) (by omega) - f.1 * C (i := i) (j := i + 2) (by omega)
      · rw [Finset.sum_range_sub (c · * f.1), z, zero_mul, sub_zero, h]))) (span _ {⟨c 1, M 1⟩}) (fg_span_singleton _)
  obtain ⟨e, i, q, k⟩ := X (Q.fg_top.2 f) P fun x : Q => let ⟨n, h, _⟩ := S x.1; ⟨c n, M n, Subtype.ext (Subtype.ext h)⟩
  obtain ⟨m, z⟩ := i.exists
  have o := congr(($(k ⟨_, l (mem_span_singleton_self _)⟩)).1.1 0)
  have w := congr($z m)
  simp [c] at o w
  obtain ⟨u, v⟩ := mem_range_of_exists_le_of_exists_ge e.continuous (c := 1 / 2) ⟨m, by simp [← w]⟩ ⟨0, by norm_num [o]⟩
  have := congr($q u)
  norm_num [v] at this
