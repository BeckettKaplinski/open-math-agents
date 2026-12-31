import OMAStatements.S_mo_127229_c2

open OMA.S_mo_127229_c2

namespace AntiholeReduction

variable {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Node n)}

lemma full_labels {V : Type} {T : Finset V} {k : ℕ} {label : V → Fin k}
    (hc : T.card = k) (hi : Set.InjOn label (↑T : Set V)) :
    Set.BijOn label (↑T : Set V) Set.univ := by
  refine ⟨fun _ _ => Set.mem_univ _, hi, ?_⟩
  have hu : T.image label = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_iff.mpr hi, hc, Fintype.card_fin]
  intro y _
  have hy : y ∈ T.image label := hu.symm ▸ Finset.mem_univ y
  exact Finset.mem_image.mp hy

lemma check_iff (V : Type) [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (x : V → ℚ) (T : Finset V) :
    Violates H x T ↔ ∃ label, checkCertificate H x T label = true := by
  simp only [checkCertificate, decide_eq_true_eq]
  constructor
  · rintro ⟨hw, k, hk, hodd, label, bij, cycle⟩
    have hc : T.card = k := by
      simpa only [Set.ncard_coe_finset, Set.ncard_univ, Nat.card_eq_fintype_card,
        Fintype.card_fin] using bij.ncard_eq
    subst k
    obtain ⟨m, hm⟩ := hodd
    refine ⟨label, hk, by omega, hw, ?_⟩
    intro u hu v hv huv
    exact ⟨fun he => huv (bij.2.1 hu hv he), cycle u hu v hv huv⟩
  · rintro ⟨label, hk, ho, hw, hp⟩
    refine ⟨hw, T.card, hk, ⟨T.card / 2, by omega⟩, label, full_labels rfl ?_, ?_⟩
    · intro u hu v hv he
      by_contra hne
      exact (hp u hu v hv hne).1 he
    · exact fun u hu v hv hne => (hp u hu v hv hne).2

lemma projected (G : SimpleGraph (Fin n)) (u v : Node n) :
    (target G).Adj u v ↔ readWire G (wire u v) := by
  change (u ≠ v ∧ ¬ (Consecutive (pos u) (pos v) ∨ Conflict G u v)) ↔ _
  unfold wire
  split
  · simp only [readWire, Bool.false_eq_true]
    tauto
  · rename_i h
    rw [not_or] at h
    simp only [h.1, h.2, ne_eq, not_false_eq_true, true_and, false_or]
    rcases u with a | ⟨i, c⟩ <;> rcases v with b | ⟨j, d⟩
    · simp [Conflict, readWire]
    · simp [Conflict, readWire]
    · simp [Conflict, readWire]
    · by_cases hcd : c = d <;> simp [Conflict, hcd, readWire]

lemma inBox (v : Node n) : weight v ∈ Set.Icc (0 : ℚ) 1 := by
  rcases v with a | p
  · change 0 ≤ 2 / (3 * (n : ℚ) + 4) ∧ 2 / (3 * (n : ℚ) + 4) ≤ 1
    exact ⟨by positivity, (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℚ) n])⟩
  · simp [weight]

def anchors (n : ℕ) : Finset (Node n) :=
  Finset.univ.image Sum.inl

lemma anchor_mem (a : Fin (3 * n + 5)) : Sum.inl a ∈ anchors n := by
  simp [anchors]

lemma anchor_count : (anchors n).card = 3 * n + 5 := by
  unfold anchors
  rw [Finset.card_image_of_injective _ Sum.inl_injective]
  simp

/-- 恰好缺少一个固定顶点时权重和等于 2，严格违规要求所有固定顶点都在集合中。 -/
lemma heavy_iff : (2 < ∑ v ∈ S, weight v) ↔ anchors n ⊆ S := by
  have hw (v : Node n) :
      weight v = if v ∈ anchors n then 2 / (3 * (n : ℚ) + 4) else 0 := by
    cases v <;> simp [anchors, weight]
  have he : S.filter (· ∈ anchors n) = S ∩ anchors n := by
    ext v
    simp
  simp_rw [hw]
  rw [← Finset.sum_filter, he, Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc,
    lt_div_iff₀ (by positivity)]
  have hcast : 2 * (3 * (n : ℚ) + 4) < ((S ∩ anchors n).card : ℚ) * 2 ↔
      3 * n + 4 < (S ∩ anchors n).card := by
    rw [mul_comm _ (2 : ℚ), mul_lt_mul_iff_right₀ (by norm_num : (0 : ℚ) < 2)]
    norm_cast
  rw [hcast]
  constructor
  · intro h
    by_contra hmiss
    have hlt := Finset.card_lt_card (show S ∩ anchors n ⊂ anchors n from
      ⟨Finset.inter_subset_right, fun hs => hmiss (hs.trans Finset.inter_subset_left)⟩)
    rw [anchor_count] at hlt
    omega
  · intro h
    rw [Finset.inter_eq_right.mpr h, anchor_count]
    omega

def chosen (f : Fin n → Fin 3) : Finset (Node n) :=
  anchors n ∪ Finset.univ.image (fun i => Sum.inr (i, f i))

lemma chosen_color (f : Fin n → Fin 3) (i : Fin n) (c : Fin 3) :
    Sum.inr (i, c) ∈ chosen f ↔ f i = c := by
  simp [chosen, anchors]

lemma chosen_count (f : Fin n → Fin 3) : (chosen f).card = 4 * n + 5 := by
  have hi : Function.Injective (fun i => (Sum.inr (i, f i) : Node n)) := by
    intro i j h
    exact congrArg Prod.fst (Sum.inr.inj h)
  unfold chosen
  rw [Finset.card_union_of_disjoint, anchor_count, Finset.card_image_of_injective _ hi,
    Finset.card_univ, Fintype.card_fin]
  · omega
  · simp [Finset.disjoint_left, anchors]

lemma pos_inj (f : Fin n → Fin 3) : Set.InjOn pos (↑(chosen f) : Set (Node n)) := by
  rintro (a | ⟨i, c⟩) ha (b | ⟨j, d⟩) hb he
  · apply congrArg Sum.inl
    apply Fin.ext
    simp only [pos, Fin.mk.injEq] at he
    omega
  · simp only [pos, Fin.mk.injEq] at he
    omega
  · simp only [pos, Fin.mk.injEq] at he
    omega
  · simp only [pos, Fin.mk.injEq] at he
    have hij : i = j := by omega
    subst j
    rw [← (chosen_color f i c).mp ha, ← (chosen_color f i d).mp hb]

lemma encode {f : Fin n → Fin 3} (hf : Proper G f) :
    Violates (target G) weight (chosen f) := by
  refine ⟨heavy_iff.mpr Finset.subset_union_left, 4 * n + 5, by omega,
    ⟨2 * n + 2, by omega⟩, pos, full_labels (chosen_count f) (pos_inj f), ?_⟩
  intro u hu v hv hne
  have hc : ¬ Conflict G u v := by
    rcases u with a | ⟨i, c⟩ <;> rcases v with b | ⟨j, d⟩ <;> simp [Conflict]
    intro hcd hij
    exact hf i j hij (((chosen_color f i c).mp hu).trans
      (hcd.trans ((chosen_color f j d).mp hv).symm))
  change (¬ (u ≠ v ∧ ¬ (Consecutive (pos u) (pos v) ∨ Conflict G u v))) ↔ _
  simp [hne, hc]

/-- 环上每个标号有两个邻居，分别处理首尾两个标号。 -/
lemma two_labels {k : ℕ} (hk : 5 ≤ k) (x : Fin k) :
    ∃ a b : Fin k, a ≠ b ∧ ∀ y, Consecutive x y ↔ y = a ∨ y = b := by
  by_cases hzero : x.val = 0
  · refine ⟨⟨k - 1, by omega⟩, ⟨1, by omega⟩, by simp only [ne_eq, Fin.mk.injEq]; omega, ?_⟩
    intro y
    simp only [Consecutive, Fin.ext_iff]
    omega
  by_cases hlast : x.val + 1 = k
  · refine ⟨⟨k - 2, by omega⟩, ⟨0, by omega⟩, by simp only [ne_eq, Fin.mk.injEq]; omega, ?_⟩
    intro y
    simp only [Consecutive, Fin.ext_iff]
    omega
  refine ⟨⟨x.val - 1, by omega⟩, ⟨x.val + 1, by omega⟩, by simp only [ne_eq, Fin.mk.injEq]; omega, ?_⟩
  intro y
  simp only [Consecutive, Fin.ext_iff]
  omega

lemma no_loop {k : ℕ} (hk : 5 ≤ k) (x : Fin k) : ¬ Consecutive x x := by
  unfold Consecutive
  omega

/-- 任意证书都可重新排列环标号，解码只需使用补图中的诱导度数。 -/
lemma two_neighbors (h : Violates (target G) weight S) {u : Node n} (hu : u ∈ S) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ∀ v ∈ S, Link G u v ↔ v = a ∨ v = b := by
  obtain ⟨_, k, hk, _, label, bij, cycle⟩ := h
  obtain ⟨x, y, hxy, hn⟩ := two_labels hk (label u)
  obtain ⟨a, ha, hax⟩ := bij.2.2 (Set.mem_univ x)
  obtain ⟨b, hb, hby⟩ := bij.2.2 (Set.mem_univ y)
  refine ⟨a, ha, b, hb, ?_, ?_⟩
  · intro hab
    exact hxy (hax.symm.trans ((congrArg label hab).trans hby))
  intro v hv
  have hlink : Link G u v ↔ Consecutive (label u) (label v) := by
    by_cases he : u = v
    · subst v
      have hnconf : ¬ Conflict G u u := by
        rcases u with a | ⟨i, c⟩ <;> simp [Conflict]
      simp only [Link, no_loop hk (label u), no_loop (by omega : 5 ≤ 4 * n + 5) (pos u),
        hnconf, or_self]
    · have hc := cycle u hu v hv he
      change (¬ (u ≠ v ∧ ¬ Link G u v)) ↔ _ at hc
      simpa only [he, ne_eq, not_false_eq_true, true_and, not_not] using hc
  rw [hlink, hn, ← hax, ← hby]
  exact or_congr ⟨fun e => bij.2.1 hv ha e, congrArg label⟩
    ⟨fun e => bij.2.1 hv hb e, congrArg label⟩

def leftAnchor (i : Fin n) : Fin (3 * n + 5) := ⟨3 * i.val + 1, by omega⟩
def rightAnchor (i : Fin n) : Fin (3 * n + 5) := ⟨3 * i.val + 2, by omega⟩

/-- 每组选项左侧的固定顶点在该组之外只有一个可能的邻居。 -/
lemma left_options (i : Fin n) (v : Node n) (h : Link G (.inl (leftAnchor i)) v) :
    v = .inl ⟨3 * i.val, by omega⟩ ∨ ∃ c, v = .inr (i, c) := by
  rcases v with a | ⟨j, c⟩
  · left
    simp only [Link, Conflict, or_false, Consecutive, pos, leftAnchor] at h
    simp only [Sum.inl.injEq, Fin.ext_iff]
    omega
  · right
    refine ⟨c, ?_⟩
    simp only [Link, Conflict, or_false, Consecutive, pos, leftAnchor] at h
    have he : j = i := by omega
    rw [he]

lemma some_color (h : Violates (target G) weight S) (i : Fin n) :
    ∃ c, Sum.inr (i, c) ∈ S := by
  have hl := heavy_iff.mp h.1 (anchor_mem (leftAnchor i))
  obtain ⟨a, ha, b, hb, hab, hn⟩ := two_neighbors h hl
  have hla := (hn a ha).mpr (.inl rfl)
  have hlb := (hn b hb).mpr (.inr rfl)
  rcases left_options i a hla with ea | ⟨c, rfl⟩
  · rcases left_options i b hlb with eb | ⟨c, rfl⟩
    · exact (hab (ea.trans eb.symm)).elim
    · exact ⟨c, hb⟩
  · exact ⟨c, ha⟩

lemma decoded_mem (h : Violates (target G) weight S) (i : Fin n) :
    Sum.inr (i, decode S i) ∈ S := by
  obtain ⟨c, hc⟩ := some_color h i
  unfold decode
  split
  · assumption
  split
  · assumption
  fin_cases c <;> simp_all

/-- 每个被选的颜色顶点在补图中已经与左右两个固定顶点相邻，不能再与其他被选颜色相邻。 -/
lemma no_color_link {i j : Fin n} {c d : Fin 3} (h : Violates (target G) weight S)
    (hi : Sum.inr (i, c) ∈ S) (hj : Sum.inr (j, d) ∈ S) :
    ¬ Link G (.inr (i, c)) (.inr (j, d)) := by
  have hl := heavy_iff.mp h.1 (anchor_mem (leftAnchor i))
  have hr := heavy_iff.mp h.1 (anchor_mem (rightAnchor i))
  obtain ⟨a, ha, b, hb, hab, hn⟩ := two_neighbors h hi
  have el := (hn _ hl).mp (Or.inl (by
    simp only [Consecutive, pos, leftAnchor]
    omega))
  have er := (hn _ hr).mp (Or.inl (by
    simp only [Consecutive, pos, rightAnchor]
    omega))
  have hne : leftAnchor i ≠ rightAnchor i := by
    simp only [leftAnchor, rightAnchor, ne_eq, Fin.mk.injEq]
    omega
  intro hlink
  have ej := (hn _ hj).mp hlink
  rcases el with rfl | rfl
  · rcases er with e | rfl
    · exact hne (Sum.inl.inj e.symm)
    · simp at ej
  · rcases er with rfl | e
    · simp at ej
    · exact hne (Sum.inl.inj e.symm)

lemma decode_proper (h : Violates (target G) weight S) : Proper G (decode S) := by
  intro i j hij he
  exact no_color_link h (decoded_mem h i) (decoded_mem h j) (.inr ⟨he, hij⟩)

end AntiholeReduction

open AntiholeReduction

theorem OMA.solution : type_of% @OMA.S_mo_127229_c2.main := by
  refine ⟨check_iff, ?_⟩
  intro n
  refine ⟨?_, inBox, ?_⟩
  · simp only [Node, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  intro G
  refine ⟨projected G, ?_, fun _ h => decode_proper h⟩
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨chosen f, encode hf⟩
  · rintro ⟨S, hS⟩
    exact ⟨decode S, decode_proper hS⟩
