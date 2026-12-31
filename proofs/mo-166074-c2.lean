import OMAStatements.S_mo_166074_c2

namespace OMA.S_mo_166074_c2

open Finset

variable {k n : ℕ}

private def hit (u : Placement k n) : Finset (Mask n) :=
  univ.filter fun b => ∀ p, u.1 p = b (place u.2 p)

private lemma mem_hit (u : Placement k n) (b : Mask n) :
    b ∈ hit u ↔ ∀ p, u.1 p = b (place u.2 p) := by
  simp [hit]

/- 固定若干放置后，不同无序对的取值可以独立选择。 -/
private lemma simultaneous (J : Finset (Placement k n)) :
    J.inf hit = Fintype.piFinset (choices J) := by
  ext b
  simp only [Finset.mem_inf, mem_hit, Fintype.mem_piFinset, choices,
    mem_filter, mem_univ, true_and]
  constructor
  · intro h q u hu p hp
    rw [← hp]
    exact h u hu p
  · intro h u hu p
    exact h _ u hu p rfl

private lemma injections_eq (k n : ℕ) : injections k n = univ := by
  ext e
  let E := Equiv.subtypeInjectiveEquivEmbedding (Fin k) (Fin n)
  exact iff_of_true (mem_map.mpr ⟨E.symm e, mem_univ _, E.apply_symm_apply e⟩) (mem_univ _)

private lemma count_avoiding (n : ℕ) (A : Finset (Mask k)) :
    avoidance n A =
      (((A ×ˢ (univ : Finset (Fin k ↪ Fin n))).inf fun u => (hit u)ᶜ).card : ℤ) := by
  rw [inclusion_exclusion_card_inf_compl, avoidance, injections_eq]
  apply sum_congr rfl
  intro J _
  rw [simultaneous, Fintype.card_piFinset]

private lemma cover_iff (n : ℕ) (A : Finset (Mask k)) :
    avoidance n A = 0 ↔
      ∀ b : Mask n, ∃ a ∈ A, ∃ e : Fin k ↪ Fin n, ∀ p, a p = b (place e p) := by
  rw [count_avoiding, Nat.cast_eq_zero, card_eq_zero, eq_empty_iff_forall_notMem]
  simp only [Finset.mem_inf, mem_compl, mem_product, mem_univ, and_true,
    Prod.forall, not_forall, not_not]
  simp only [mem_hit]
  constructor
  · intro h b
    obtain ⟨a, e, ha, he⟩ := h b
    exact ⟨a, ha, e, he⟩
  · intro h b
    obtain ⟨a, ha, e, he⟩ := h b
    exact ⟨a, e, ha, he⟩

private def graph (b : Mask k) : SimpleGraph (Fin k) :=
  SimpleGraph.fromEdgeSet {p | ∃ h : ¬ p.IsDiag, b ⟨p, h⟩ = true}

private noncomputable def bits (G : SimpleGraph (Fin k)) : Mask k := by
  classical
  exact fun p => decide (p.val ∈ G.edgeSet)

private lemma bits_true (G : SimpleGraph (Fin k)) (p : Pair k) :
    bits G p = true ↔ p.val ∈ G.edgeSet := by
  classical
  simp [bits]

private lemma bits_graph (b : Mask k) : bits (graph b) = b := by
  funext p
  apply Bool.eq_iff_iff.mpr
  rw [bits_true, graph, SimpleGraph.edgeSet_fromEdgeSet]
  exact ⟨fun h => by obtain ⟨hp, he⟩ := h.1; exact he,
    fun h => ⟨⟨p.property, h⟩, p.property⟩⟩

private lemma bits_injective : Function.Injective (@bits k) := by
  intro G H h
  ext x y
  by_cases hxy : x = y
  · subst y
    simp
  let p : Pair k := ⟨s(x, y), hxy⟩
  change p.val ∈ G.edgeSet ↔ p.val ∈ H.edgeSet
  rw [← bits_true, ← bits_true, h]

private lemma bits_embedding {H : SimpleGraph (Fin k)} {G : SimpleGraph (Fin n)}
    (e : H ↪g G) (p : Pair k) :
    bits H p = bits G (place e.toEmbedding p) := by
  apply Bool.eq_iff_iff.mpr
  rw [bits_true, bits_true]
  exact (SimpleGraph.Embedding.map_mem_edgeSet_iff e).symm

private lemma induced_iff (H : SimpleGraph (Fin k)) (G : SimpleGraph (Fin n)) :
    Nonempty (H ↪g G) ↔
      ∃ e : Fin k ↪ Fin n, ∀ p, bits H p = bits G (place e p) := by
  constructor
  · rintro ⟨f⟩
    exact ⟨f.toEmbedding, bits_embedding f⟩
  · rintro ⟨e, he⟩
    have hh : H = G.comap e := by
      apply bits_injective
      funext p
      exact (he p).trans (bits_embedding (SimpleGraph.Embedding.comap e G) p).symm
    rw [hh]
    exact ⟨SimpleGraph.Embedding.comap e G⟩

private lemma avoidance_eq_zero_iff (n : ℕ) (F : Finset (SimpleGraph (Fin k))) :
    avoidance n (F.image bits) = 0 ↔ Unavoidable n F := by
  rw [cover_iff]
  constructor
  · intro h G
    obtain ⟨a, ha, he⟩ := h (bits G)
    obtain ⟨H, hH, rfl⟩ := mem_image.mp ha
    exact ⟨H, hH, (induced_iff H G).mpr he⟩
  · intro h b
    obtain ⟨H, hH, he⟩ := h (graph b)
    refine ⟨bits H, mem_image_of_mem _ hH, ?_⟩
    rw [induced_iff, bits_graph] at he
    exact he

private lemma le_of_family {F : Finset (SimpleGraph (Fin k))} (h : Unavoidable n F) :
    S k n ≤ ↑F.card := by
  apply Finset.min_le
  exact mem_image.mpr ⟨F.image bits, mem_filter.mpr
    ⟨mem_powerset.mpr (subset_univ _), (avoidance_eq_zero_iff n F).mpr h⟩,
    card_image_of_injective _ bits_injective⟩

/- 若两个代表同构，删除其中一个仍能覆盖所有宿主，违背最小性。 -/
private lemma distinct_types {F : Finset (SimpleGraph (Fin k))}
    (h : Unavoidable n F) (hm : S k n = ↑F.card) :
    (F : Set (SimpleGraph (Fin k))).Pairwise (fun G H => ¬ Nonempty (G ≃g H)) := by
  classical
  rintro G hG H hH hne ⟨e⟩
  have hu : Unavoidable n (F.erase H) := by
    intro X
    obtain ⟨Y, hY, ⟨f⟩⟩ := h X
    by_cases hy : Y = H
    · subst Y
      exact ⟨G, mem_erase.mpr ⟨hne, hG⟩, ⟨e.toRelEmbedding.trans f⟩⟩
    · exact ⟨Y, mem_erase.mpr ⟨hy, hY⟩, ⟨f⟩⟩
  have hl := le_of_family hu
  rw [hm] at hl
  exact (card_erase_lt_of_mem hH).not_ge (WithTop.coe_le_coe.mp hl)

private lemma optimal (hkn : k ≤ n) :
    ∃ F : Finset (SimpleGraph (Fin k)), Unavoidable n F ∧ S k n = ↑F.card := by
  classical
  let T := (univ.powerset.filter (fun A : Finset (Mask k) => avoidance n A = 0)).image
    Finset.card
  have hT : T.Nonempty := by
    have hu : avoidance n (univ : Finset (Mask k)) = 0 := by
      rw [cover_iff]
      intro b
      let e := Fin.castLEEmb hkn
      exact ⟨fun p => b (place e p), mem_univ _, e, fun p => rfl⟩
    exact ⟨_, mem_image.mpr ⟨univ, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hu⟩, rfl⟩⟩
  obtain ⟨A, hA, hcard⟩ := mem_image.mp (T.min'_mem hT)
  let F := A.image graph
  have hb : F.image bits = A := by
    simp [F, image_image, Function.comp_def, bits_graph]
  refine ⟨F, (avoidance_eq_zero_iff n F).mp ?_, ?_⟩
  · rw [hb]
    exact (mem_filter.mp hA).2
  · change T.min = ↑F.card
    rw [← coe_min' hT, ← hcard, ← hb, card_image_of_injective _ bits_injective]
    rfl

/- 空宿主和完全宿主分别迫使族中出现空图和完全图。 -/
private lemma threshold {F : Finset (SimpleGraph (Fin k))}
    (hF : Unavoidable n F) (hm : S k n = ↑F.card) (hk : 2 ≤ k) :
    (Ramsey k n → F.card = 2) ∧ (¬ Ramsey k n → 3 ≤ F.card) := by
  classical
  let : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr hk
  let B : Finset (SimpleGraph (Fin k)) := {⊥, ⊤}
  have hcard : B.card = 2 := card_pair bot_ne_top
  have hempty : (⊥ : SimpleGraph (Fin k)) ∈ F := by
    obtain ⟨H, hH, ⟨e⟩⟩ := hF ⊥
    have h : H = ⊥ := (SimpleGraph.Embedding.comap_eq e).symm
    exact h ▸ hH
  have hfull : (⊤ : SimpleGraph (Fin k)) ∈ F := by
    obtain ⟨H, hH, ⟨e⟩⟩ := hF ⊤
    have h : H = ⊤ := (SimpleGraph.Embedding.comap_eq e).symm.trans
      (SimpleGraph.comap_top e.injective)
    exact h ▸ hH
  have hsub : B ⊆ F := by
    intro H hH
    rcases mem_insert.mp hH with rfl | h
    · exact hempty
    · rwa [mem_singleton.mp h]
  have hr : Unavoidable n B ↔ Ramsey k n := by
    simp [Unavoidable, B, Ramsey]
  constructor
  · intro h
    have hl := le_of_family (hr.mpr h)
    rw [hm] at hl
    exact (le_antisymm (WithTop.coe_le_coe.mp hl) (card_le_card hsub)).trans hcard
  · intro h
    have hlt : B.card < F.card := by
      by_contra! hle
      apply h
      apply hr.mp
      rw [eq_of_subset_of_card_le hsub hle]
      exact hF
    rw [hcard] at hlt
    exact hlt

private lemma oversized (hn : n < k) :
    S k n = ⊤ ∧ ∀ F : Finset (SimpleGraph (Fin k)), ¬ Unavoidable n F := by
  have noMap (e : Fin k ↪ Fin n) : False := by
    have h := Fintype.card_le_of_embedding e
    simp only [Fintype.card_fin] at h
    exact hn.not_ge h
  constructor
  · apply Finset.min_eq_top.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro t ht
    obtain ⟨A, hA, _⟩ := mem_image.mp ht
    obtain ⟨_, _, e, _⟩ := (cover_iff n A).mp (mem_filter.mp hA).2 (fun _ => false)
    exact noMap e
  · intro F h
    obtain ⟨_, _, ⟨e⟩⟩ := h ⊥
    exact noMap e.toEmbedding

/- 一次放置在恰好 k.choose 2 个无序对上固定布尔值。 -/
private lemma count_hit (u : Placement k n) :
    (hit u).card * 2 ^ k.choose 2 ≤ Fintype.card (Mask n) := by
  let D := (univ : Finset (Pair k)).image (place u.2)
  have hinj : Function.Injective (place u.2) := by
    intro a b h
    exact Subtype.ext (Sym2.map.injective u.2.injective (congrArg Subtype.val h))
  have hd : D.card = k.choose 2 := by
    unfold D
    rw [card_image_of_injective _ hinj, card_univ]
    simp only [Pair, Sym2.card_subtype_not_diag, Fintype.card_fin]
  have hprod : (∏ q : Pair n, if q ∈ D then 2 else 1) = 2 ^ k.choose 2 := by
    rw [Fintype.prod_ite_mem D (fun _ => (2 : ℕ)), prod_const, hd]
  have hh : (hit u).card = ∏ q : Pair n, (choices {u} q).card := by
    simpa only [inf_singleton, Fintype.card_piFinset] using
      congrArg Finset.card (simultaneous {u})
  rw [hh, ← hprod, ← prod_mul_distrib]
  calc
    _ ≤ ∏ _q : Pair n, (2 : ℕ) := by
      apply prod_le_prod (fun _ _ => Nat.zero_le _)
      intro q _
      by_cases hq : q ∈ D
      · rw [if_pos hq]
        obtain ⟨p, _, hp⟩ := mem_image.mp hq
        have hsub : choices {u} q ⊆ {u.1 p} := by
          intro b hb
          exact mem_singleton.mpr ((mem_filter.mp hb).2 u (mem_singleton_self _) p hp).symm
        have hc := card_le_card hsub
        rw [card_singleton] at hc
        omega
      · rw [if_neg hq, mul_one]
        simpa using card_le_univ (choices {u} q)
    _ = Fintype.card (Mask n) := by simp [Mask]

/- 对所有图案和单射应用并集上界，再约去宿主图总数。 -/
private lemma estimate {A : Finset (Mask k)} (h : avoidance n A = 0) :
    2 ^ k.choose 2 ≤ A.card * n.descFactorial k := by
  let J := A ×ˢ (univ : Finset (Fin k ↪ Fin n))
  have hc : J.card = A.card * n.descFactorial k := by
    simp [J, Fintype.card_embedding_eq]
  have hu : J.biUnion hit = univ := by
    apply eq_univ_of_forall
    intro b
    obtain ⟨a, ha, e, he⟩ := (cover_iff n A).mp h b
    exact mem_biUnion.mpr ⟨(a, e), mem_product.mpr ⟨ha, mem_univ _⟩,
      (mem_hit _ _).mpr he⟩
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := Mask n))
  calc
    _ = (J.biUnion hit).card * 2 ^ k.choose 2 := by rw [hu, card_univ, mul_comm]
    _ ≤ (∑ u ∈ J, (hit u).card) * 2 ^ k.choose 2 :=
      Nat.mul_le_mul_right _ card_biUnion_le
    _ = ∑ u ∈ J, (hit u).card * 2 ^ k.choose 2 := sum_mul _ _ _
    _ ≤ ∑ _u ∈ J, Fintype.card (Mask n) := sum_le_sum fun u _ => count_hit u
    _ = _ := by rw [sum_const, smul_eq_mul, hc]

private lemma small_hosts {t : ℕ} (ht : 2 ^ k.choose 2 ≤ t * n.descFactorial k)
    (hk : 2 ≤ k) (hn : n ^ 4 ≤ 2 ^ k) :
    2 ^ (k * (k - 2)) ≤ t ^ 4 := by
  have hc : k.choose 2 * 4 = k * (k - 2) + k * k := by
    have hd := Nat.descFactorial_eq_factorial_mul_choose k 2
    rw [Nat.descFactorial_succ, Nat.descFactorial_one, show Nat.factorial 2 = 2 by rfl,
      Nat.sub_mul, one_mul] at hd
    rw [Nat.mul_sub, mul_two]
    have hkk := Nat.mul_le_mul_right k hk
    omega
  have hpow := ht.trans (Nat.mul_le_mul_left t (Nat.descFactorial_le_pow n k))
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2 ^ (k * k) by positivity)
  calc
    _ = (2 ^ k.choose 2) ^ 4 := by rw [← pow_add, ← hc, pow_mul]
    _ ≤ (t * n ^ k) ^ 4 := Nat.pow_le_pow_left hpow _
    _ = t ^ 4 * (n ^ 4) ^ k := by rw [mul_pow, ← pow_mul, mul_comm k 4, pow_mul]
    _ ≤ t ^ 4 * (2 ^ k) ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _)
    _ = _ := by rw [pow_mul]

end OMA.S_mo_166074_c2

open OMA.S_mo_166074_c2

theorem OMA.solution : type_of% @OMA.S_mo_166074_c2.main := by
  intro k n
  refine ⟨?_, oversized⟩
  intro hkn
  obtain ⟨F, hF, hm⟩ := optimal hkn
  have he := estimate ((avoidance_eq_zero_iff n F).mpr hF)
  rw [Finset.card_image_of_injective _ bits_injective] at he
  refine ⟨F.card, hm, ⟨⟨F, rfl, distinct_types hF hm, hF⟩, ?_⟩, he, threshold hF hm, small_hosts he⟩
  rintro t ⟨A, rfl, _, ha⟩
  have h := le_of_family ha
  rw [hm] at h
  exact WithTop.coe_le_coe.mp h
