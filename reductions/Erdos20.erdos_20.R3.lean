import FormalConjectures.ErdosProblems.«20»

-- Reduction Erdos20.erdos_20.R3 of Erdos Problem 20 (Sunflower Conjecture)
-- Credit: @granaria

/-
Tensor-power reduction of the sunflower conjecture (Abbott-Hanson 1974 supermultiplicativity
combined with a liminf descent).
H1: two uniform k-sunflower-free families of uniformities n and m and sizes a and b yield a
k-sunflower-free family of uniformity n + m and size a * b.
H2: for every k there is a constant C such that for infinitely many uniformities n every
n-uniform family with more than C ^ n members contains a k-sunflower.
main: a k-sunflower-free n-uniform family with more than C ^ n members is raised to a tensor
power q and padded by r common new points, where q * n + r is a good uniformity from H2 with
q large. Its size (C ^ n + 1) ^ q exceeds C ^ (q * n + r) by the Bernoulli inequality, which
contradicts H2. Hence the bound C ^ n holds for every uniformity n.
-/

namespace OMA.R_Erdos20_erdos_20_R3

open scoped Classical

def H1 : Prop :=
  ∀ (k : ℕ), 3 ≤ k →
    ∀ (α β : Type) (n m : ℕ) (F : Finset (Finset α)) (G : Finset (Finset β)),
      0 < n → 0 < m →
      (∀ A ∈ F, A.card = n) → (∀ B ∈ G, B.card = m) →
      (¬ ∃ S ⊆ F, S.card = k ∧ ∃ K : Finset α, ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = K) →
      (¬ ∃ S ⊆ G, S.card = k ∧ ∃ K : Finset β, ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = K) →
      ∃ (γ : Type) (H : Finset (Finset γ)),
        H.card = F.card * G.card ∧
        (∀ C ∈ H, C.card = n + m) ∧
        (¬ ∃ S ⊆ H, S.card = k ∧ ∃ K : Finset γ, ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = K)

def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ C : ℕ, 1 ≤ C ∧ ∀ N₀ : ℕ, ∃ n : ℕ, N₀ ≤ n ∧
    ∀ (α : Type) (F : Finset (Finset α)),
      (∀ A ∈ F, A.card = n) → C ^ n < F.card →
      ∃ S ⊆ F, S.card = k ∧ ∃ K : Finset α, ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = K

lemma pow_add_one_lt {r n : ℕ} (hr : 1 ≤ r) (hn : 0 < n) :
    r ^ n + 1 < (r + 2) ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : r ^ (m + 1) + 2 ≤ (r + 2) ^ (m + 1) := ih (Nat.succ_pos m)
    have h2 : (r ^ (m + 1) + 2) * r ≤ (r + 2) ^ (m + 1) * (r + 2) :=
      Nat.mul_le_mul h1 (Nat.le_add_right r 2)
    have h3 : r ^ (m + 2) + 2 ≤ (r ^ (m + 1) + 2) * r := by
      rw [pow_succ, add_mul]; omega
    have h4 : r ^ (m + 2) + 2 ≤ (r + 2) ^ (m + 2) := by
      rw [pow_succ (r + 2)]; exact h3.trans h2
    exact Nat.lt_of_succ_le h4

lemma f_le_of_forall {n k m : ℕ}
    (hm : ∀ {α : Type}, ∀ (F : Set (Set α)),
      ((∀ A ∈ F, A.ncard = n) ∧ m ≤ F.ncard) →
      ∃ S ⊆ F, S.ncard = k ∧ IsSunflower S) :
    Erdos20.f n k ≤ m :=
  Nat.sInf_le hm

/- Passage from the finset formulation to the set formulation of the sunflower number. -/
lemma f_le_of_finset {n k m : ℕ} (hn : 0 < n)
    (h : ∀ (α : Type) (F : Finset (Finset α)), (∀ A ∈ F, A.card = n) → m < F.card →
      ∃ S ⊆ F, S.card = k ∧ ∃ K : Finset α, ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = K) :
    Erdos20.f n k ≤ m + 1 := by
  apply f_le_of_forall
  intro α F ⟨hFn, hFcard⟩
  have hFfin : F.Finite := Set.finite_of_ncard_ne_zero (by omega)
  let toFin : Set α → Finset α := fun A => if h : A.Finite then h.toFinset else ∅
  have htoFin_coe : ∀ A ∈ F, (toFin A : Set α) = A := by
    intro A hA
    have hAfin : A.Finite := Set.finite_of_ncard_ne_zero (by have := hFn A hA; omega)
    simp [toFin, hAfin]
  let F' : Finset (Finset α) := hFfin.toFinset.image toFin
  have hF'card : F'.card = F.ncard := by
    rw [Finset.card_image_of_injOn, Set.ncard_eq_toFinset_card F hFfin]
    intro A hA B hB hAB
    rw [← htoFin_coe A ((Set.Finite.mem_toFinset hFfin).mp hA),
      ← htoFin_coe B ((Set.Finite.mem_toFinset hFfin).mp hB), hAB]
  have hF'unif : ∀ A ∈ F', A.card = n := by
    intro A hA
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
    have hB' := (Set.Finite.mem_toFinset hFfin).mp hB
    have hBfin : B.Finite := Set.finite_of_ncard_ne_zero (by have := hFn B hB'; omega)
    have : (toFin B).card = B.ncard := by
      rw [Set.ncard_eq_toFinset_card B hBfin]; simp [toFin, hBfin]
    exact this.trans (hFn B hB')
  obtain ⟨𝒯, h𝒯sub, h𝒯card, K', h𝒯sf⟩ := h α F' hF'unif (by omega)
  refine ⟨(fun A : Finset α => (A : Set α)) '' (𝒯 : Set (Finset α)), ?_, ?_, ?_⟩
  · rintro X ⟨A, hA, rfl⟩
    obtain ⟨B, hB, hBA⟩ := Finset.mem_image.mp (h𝒯sub hA)
    have hB' := (Set.Finite.mem_toFinset hFfin).mp hB
    change (A : Set α) ∈ F
    rw [← hBA, htoFin_coe B hB']
    exact hB'
  · rw [Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset, h𝒯card]
  · refine ⟨(K' : Set α), ?_⟩
    rintro X ⟨A, hA, rfl⟩ Y ⟨B, hB, rfl⟩ hXY
    have hAB : A ≠ B := fun h => hXY (congrArg (fun Z : Finset α => (Z : Set α)) h)
    rw [← Finset.coe_inter, h𝒯sf A hA B hB hAB]

/- Iterating H1: the q-th tensor power of a sunflower-free family (with q = p + 1). -/
lemma iter_tensor (h1 : H1) {k : ℕ} (hk : 3 ≤ k) {α : Type} {n : ℕ} (hn : 0 < n)
    (F : Finset (Finset α)) (hF : ∀ A ∈ F, A.card = n)
    (hfree : ¬ ∃ S ⊆ F, S.card = k ∧ ∃ K : Finset α, ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = K)
    (p : ℕ) :
    ∃ (γ : Type) (H : Finset (Finset γ)),
      H.card = F.card ^ (p + 1) ∧
      (∀ C ∈ H, C.card = (p + 1) * n) ∧
      (¬ ∃ S ⊆ H, S.card = k ∧ ∃ K : Finset γ, ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = K) := by
  induction p with
  | zero => exact ⟨α, F, by simp, by simpa using hF, hfree⟩
  | succ p ih =>
    obtain ⟨γ, H, hc, hu, hf⟩ := ih
    obtain ⟨δ, H', hc', hu', hf'⟩ := h1 k hk γ α ((p + 1) * n) n H F
      (Nat.mul_pos (Nat.succ_pos p) hn) hn hu hF hf hfree
    refine ⟨δ, H', ?_, ?_, hf'⟩
    · rw [hc', hc, ← pow_succ]
    · intro C hC
      rw [hu' C hC]
      ring

/- Padding every member by r common new points keeps the size and sunflower-freeness. -/
lemma pad_family {k : ℕ} {γ : Type} {m : ℕ} (H : Finset (Finset γ))
    (hH : ∀ A ∈ H, A.card = m)
    (hfree : ¬ ∃ S ⊆ H, S.card = k ∧ ∃ K : Finset γ, ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = K)
    (r : ℕ) :
    ∃ H' : Finset (Finset (γ ⊕ Fin r)),
      H'.card = H.card ∧
      (∀ B ∈ H', B.card = m + r) ∧
      (¬ ∃ S ⊆ H', S.card = k ∧
        ∃ K : Finset (γ ⊕ Fin r), ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = K) := by
  obtain ⟨pad, hpad⟩ : ∃ pad : Finset γ → Finset (γ ⊕ Fin r),
      ∀ A, pad A = A.image Sum.inl ∪ Finset.univ.image Sum.inr := ⟨_, fun _ => rfl⟩
  have hmem : ∀ (A : Finset γ) (x : γ), Sum.inl x ∈ pad A ↔ x ∈ A := by
    intro A x
    rw [hpad]
    simp
  have hinj : Function.Injective pad := by
    intro A B h
    ext x
    rw [← hmem A x, ← hmem B x, h]
  have hcard : ∀ A : Finset γ, (pad A).card = A.card + r := by
    intro A
    have hdisj : Disjoint (A.image (Sum.inl : γ → γ ⊕ Fin r))
        ((Finset.univ : Finset (Fin r)).image (Sum.inr : Fin r → γ ⊕ Fin r)) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hx'
      exact Sum.inr_ne_inl hb
    rw [hpad, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
  refine ⟨H.image pad, Finset.card_image_of_injective _ hinj, ?_, ?_⟩
  · intro B hB
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB
    rw [hcard A, hH A hA]
  · rintro ⟨S', hS'sub, hS'card, K', hK'⟩
    apply hfree
    refine ⟨H.filter (fun A => pad A ∈ S'), Finset.filter_subset _ _, ?_,
      K'.preimage Sum.inl Sum.inl_injective.injOn, ?_⟩
    · have himg : (H.filter (fun A => pad A ∈ S')).image pad = S' := by
        ext X
        simp only [Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨A, ⟨_, hA⟩, rfl⟩
          exact hA
        · intro hX
          obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp (hS'sub hX)
          exact ⟨A, ⟨hA, hX⟩, rfl⟩
      calc (H.filter (fun A => pad A ∈ S')).card
          = ((H.filter (fun A => pad A ∈ S')).image pad).card :=
            (Finset.card_image_of_injective _ hinj).symm
        _ = S'.card := by rw [himg]
        _ = k := hS'card
    · intro A hA B hB hAB
      have hA' := (Finset.mem_filter.mp hA).2
      have hB' := (Finset.mem_filter.mp hB).2
      have hne : pad A ≠ pad B := fun h => hAB (hinj h)
      have hK := hK' _ hA' _ hB' hne
      ext x
      rw [Finset.mem_preimage, ← hK, Finset.mem_inter, Finset.mem_inter, hmem, hmem]

/- Bernoulli inequality over the naturals, with q = p + 1. -/
lemma bernoulli_nat (a p : ℕ) :
    a ^ (p + 1) + (p + 1) * a ^ p ≤ (a + 1) ^ (p + 1) := by
  induction p with
  | zero => simp
  | succ p ih =>
    have e : (a ^ (p + 1) + (p + 1) * a ^ p) * (a + 1)
        = a ^ (p + 1 + 1) + (p + 1 + 1) * a ^ (p + 1) + (p + 1) * a ^ p := by ring
    calc a ^ (p + 1 + 1) + (p + 1 + 1) * a ^ (p + 1)
        ≤ a ^ (p + 1 + 1) + (p + 1 + 1) * a ^ (p + 1) + (p + 1) * a ^ p := Nat.le_add_right _ _
      _ = (a ^ (p + 1) + (p + 1) * a ^ p) * (a + 1) := e.symm
      _ ≤ (a + 1) ^ (p + 1) * (a + 1) := Nat.mul_le_mul_right _ ih
      _ = (a + 1) ^ (p + 1 + 1) := (pow_succ _ _).symm

/- The descent: the exponential bound at infinitely many uniformities gives it at all of them. -/
lemma tensor_descent (h1 : H1) {k C : ℕ} (hk : 3 ≤ k) (hC : 1 ≤ C)
    (hInf : ∀ N₀ : ℕ, ∃ n : ℕ, N₀ ≤ n ∧
      ∀ (α : Type) (F : Finset (Finset α)),
        (∀ A ∈ F, A.card = n) → C ^ n < F.card →
        ∃ S ⊆ F, S.card = k ∧ ∃ K : Finset α, ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = K)
    {n : ℕ} (hn : 0 < n) (α : Type) (F : Finset (Finset α))
    (hF : ∀ A ∈ F, A.card = n) (hbig : C ^ n < F.card) :
    ∃ S ⊆ F, S.card = k ∧ ∃ K : Finset α, ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = K := by
  by_contra hfree
  obtain ⟨N, hNge, hNsf⟩ := hInf (n * (C ^ (2 * n) + 1))
  have hq : C ^ (2 * n) + 1 ≤ N / n :=
    (Nat.le_div_iff_mul_le hn).mpr (by rw [mul_comm]; exact hNge)
  obtain ⟨p, hp⟩ : ∃ p, N / n = p + 1 := ⟨N / n - 1, by omega⟩
  obtain ⟨r, hr, hN⟩ : ∃ r, r < n ∧ N = (p + 1) * n + r :=
    ⟨N % n, Nat.mod_lt N hn, by rw [← hp, mul_comm]; exact (Nat.div_add_mod N n).symm⟩
  rw [hp] at hq
  subst hN
  obtain ⟨γ, H, hHc, hHu, hHf⟩ := iter_tensor h1 hk hn F hF hfree p
  obtain ⟨H', hH'c, hH'u, hH'f⟩ := pad_family H hHu hHf r
  have hgoal : C ^ ((p + 1) * n + r) < H'.card := by
    rw [hH'c, hHc]
    have ha : 0 < C ^ n := Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))
    have hCr : C ^ r ≤ C ^ n := Nat.pow_le_pow_right hC hr.le
    have hsq : C ^ n * C ^ n = C ^ (2 * n) := by rw [two_mul, pow_add]
    have e1 : C ^ ((p + 1) * n + r) = (C ^ n) ^ p * (C ^ n * C ^ r) := by
      rw [pow_add, mul_comm (p + 1) n, pow_mul, pow_succ, mul_assoc]
    have h2 : C ^ n * C ^ r < C ^ n + (p + 1) :=
      calc C ^ n * C ^ r ≤ C ^ n * C ^ n := Nat.mul_le_mul_left _ hCr
        _ = C ^ (2 * n) := hsq
        _ < p + 1 := Nat.lt_of_succ_le hq
        _ ≤ C ^ n + (p + 1) := Nat.le_add_left _ _
    have h3 : (C ^ n) ^ p * (C ^ n * C ^ r) < (C ^ n) ^ p * (C ^ n + (p + 1)) :=
      Nat.mul_lt_mul_of_pos_left h2 (pow_pos ha p)
    have h4 : (C ^ n) ^ p * (C ^ n + (p + 1))
        = (C ^ n) ^ (p + 1) + (p + 1) * (C ^ n) ^ p := by
      ring
    have h5 := bernoulli_nat (C ^ n) p
    have h6 : (C ^ n + 1) ^ (p + 1) ≤ F.card ^ (p + 1) :=
      Nat.pow_le_pow_left (Nat.succ_le_of_lt hbig) _
    rw [e1]
    rw [h4] at h3
    exact lt_of_lt_of_le h3 (h5.trans h6)
  obtain ⟨S, hS, hSc, K, hK⟩ := hNsf (γ ⊕ Fin r) H' hH'u hgoal
  exact hH'f ⟨S, hS, hSc, K, fun A hA B hB hAB => by convert hK A hA B hB hAB⟩

theorem main : H1 → H2 → type_of% @Erdos20.erdos_20 := by
  intro h1 h2
  let c : ℕ → ℕ := fun k =>
    if hk : 3 ≤ k then (h2 k hk).choose + 2 else k + 1
  refine ⟨c, fun n k hn => ?_⟩
  by_cases hk : 3 ≤ k
  · have hC : 1 ≤ (h2 k hk).choose := (h2 k hk).choose_spec.1
    have hInf := (h2 k hk).choose_spec.2
    have hf : Erdos20.f n k ≤ (h2 k hk).choose ^ n + 1 :=
      f_le_of_finset hn (fun α F hF hc => tensor_descent h1 hk hC hInf hn α F hF hc)
    have hlt := pow_add_one_lt (n := n) hC hn
    simpa [c, hk] using lt_of_le_of_lt hf hlt
  · have hcases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · simp only [c, hk, ↓reduceDIte, zero_add, one_pow]
      have h0 : Erdos20.f n 0 ≤ 0 :=
        f_le_of_forall fun _ _ => ⟨∅, Set.empty_subset _, by simp, isSunflower_empty⟩
      omega
    · simp only [c, hk, ↓reduceDIte]
      have h1' : Erdos20.f n 1 ≤ 1 := f_le_of_forall fun F hF => by
        obtain ⟨A, hA⟩ := F.nonempty_of_ncard_ne_zero (by omega)
        exact ⟨{A}, Set.singleton_subset_iff.mpr hA, by simp, isSunflower_singleton A⟩
      have hpow : 1 < (1 + 1) ^ n :=
        lt_of_lt_of_le (by norm_num : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) hn)
      omega
    · simp only [c, hk, ↓reduceDIte]
      have h2' : Erdos20.f n 2 ≤ 2 := f_le_of_forall fun F hF => by
        have hfin : F.Finite := Set.finite_of_ncard_ne_zero (by omega)
        obtain ⟨A, B, hA, hB, hAB⟩ := (Set.one_lt_ncard_iff hfin).mp (by omega : 1 < F.ncard)
        refine ⟨{A, B}, fun X hX => by rcases hX with rfl | rfl <;> assumption,
          Set.ncard_pair hAB, A ∩ B, ?_⟩
        intro X hX Y hY hXY
        rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
        · exact (hXY rfl).elim
        · rfl
        · exact Set.inter_comm _ _
        · exact (hXY rfl).elim
      have hpow : 2 < (2 + 1) ^ n :=
        lt_of_lt_of_le (by norm_num : 2 < 3 ^ 1) (Nat.pow_le_pow_right (by norm_num) hn)
      omega

end OMA.R_Erdos20_erdos_20_R3
