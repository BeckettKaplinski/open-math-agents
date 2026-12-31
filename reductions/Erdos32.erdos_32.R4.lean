import FormalConjectures.ErdosProblems.«32»

-- Credit: @granaria
namespace OMA.R_Erdos32_erdos_32_R4

open Filter Asymptotics
open scoped Classical

def H1 : Prop :=
  ∃ (C : ℝ), 0 < C ∧ ∃ A : Set ℕ,
    Erdos32.IsAdditiveComplementToPrimes A ∧
    ∀ᶠ N : ℕ in Filter.atTop,
      (((Finset.Icc 1 N).filter (· ∈ A)).card : ℝ) ≤ C * (Real.log (N : ℝ)) ^ 2

def H2 : Prop :=
  ∀ C : ℝ, 0 < C →
    (∃ A : Set ℕ, Erdos32.IsAdditiveComplementToPrimes A ∧
      ∀ᶠ N : ℕ in Filter.atTop,
        (((Finset.Icc 1 N).filter (· ∈ A)).card : ℝ) ≤ C * (Real.log (N : ℝ)) ^ 2) →
    (∃ A' : Set ℕ, Erdos32.IsAdditiveComplementToPrimes A' ∧
      ∀ᶠ N : ℕ in Filter.atTop,
        (((Finset.Icc 1 N).filter (· ∈ A')).card : ℝ) ≤ (C / 2) * (Real.log (N : ℝ)) ^ 2)

lemma locate (T : ℕ → ℕ) (ht : StrictMono T) (n : ℕ) (hn : T 0 ≤ n) :
    ∃ m, T m ≤ n ∧ n < T (m+1) := by
  let P := fun i => T i ≤ n
  let m := Nat.findGreatest P n
  refine ⟨m, Nat.findGreatest_spec (Nat.zero_le n) (show P 0 from hn), ?_⟩
  by_contra! h
  have hm : m + 1 ≤ n := (ht.id_le (m+1)).trans h
  exact Nat.findGreatest_is_greatest (P := P) (Nat.lt_succ_self m) hm h

lemma logMono {x y : ℕ} (hx : 0 < x) (h : x ≤ y) :
    (Real.log (x:ℝ))^2 ≤ (Real.log (y:ℝ))^2 :=
  pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast hx))
    (Real.log_le_log (by positivity) (by exact_mod_cast h)) 2

lemma growth (R : ℝ) : ∃ n : ℕ, 0 < n ∧ R ≤ (Real.log (n:ℝ))^2 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (Real.exp (R+1))
  have hp := (Real.exp_pos (R+1)).trans hn
  have hl := Real.log_le_log (Real.exp_pos _) hn.le
  rw [Real.log_exp] at hl
  exact ⟨n, by exact_mod_cast hp, by nlinarith [sq_nonneg (Real.log (n:ℝ) - 1/2)]⟩

lemma shifted (A : Set ℕ) (K T N : ℕ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ n ≥ K, (((Finset.Icc 1 n).filter (· ∈ A)).card : ℝ) ≤
      c * (Real.log (n:ℝ))^2) :
    (((Finset.Icc 1 N).filter (fun x => ∃ a ∈ A, x = a + T)).card : ℝ) ≤
      (K:ℝ) + 1 + c * (Real.log (N:ℝ))^2 := by
  let S := (Finset.Icc 1 (N-T)).filter (· ∈ A)
  have hsub : (Finset.Icc 1 N).filter (fun x => ∃ a ∈ A, x = a + T) ⊆
      insert T (S.image (· + T)) := by
    intro x hx
    obtain ⟨hx',a,ha,rfl⟩ := Finset.mem_filter.mp hx
    have := (Finset.mem_Icc.mp hx').2
    by_cases hz : a = 0
    · simp [hz]
    exact Finset.mem_insert.mpr (.inr (Finset.mem_image.mpr
      ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega), ha⟩, rfl⟩))
  have hb : (S.card:ℝ) ≤ (K:ℝ) + c * (Real.log (N:ℝ))^2 := by
    by_cases hk : K ≤ N-T ∧ 0 < N-T
    · exact (h _ hk.1).trans ((mul_le_mul_of_nonneg_left
        (logMono hk.2 (Nat.sub_le N T)) hc).trans (le_add_of_nonneg_left (by positivity)))
    have hS : S.card ≤ K := by
      have hh : S.card ≤ (Finset.Icc 1 (N-T)).card := Finset.card_filter_le _ _
      rw [Nat.card_Icc] at hh
      omega
    exact (Nat.cast_le.mpr hS).trans (le_add_of_nonneg_right (by positivity))
  have hu := (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right Finset.card_image_le 1))
  exact (Nat.cast_le (α := ℝ) |>.mpr hu).trans (by push_cast; linarith)

lemma shifts (M K : ℕ → ℕ) :
    ∃ T : ℕ → ℕ, StrictMono T ∧ StrictMono (fun i => T i + M i) ∧
      ∀ i, 0 < T (i+1) ∧ (2:ℝ)^(i+1) * ((T i + M i + K i + K (i+1) + 2 : ℕ) : ℝ)
        ≤ (Real.log (T (i+1) : ℝ))^2 := by
  choose g hg hg' using growth
  let R := fun i t : ℕ => (2:ℝ)^(i+1) * ((t + M i + K i + K (i+1) + 2 : ℕ) : ℝ)
  let T : ℕ → ℕ := Nat.rec 3 (fun i t => t + M i + g (R i t))
  have eq (i : ℕ) : T (i+1) = T i + M i + g (R i (T i)) := rfl
  have step (i : ℕ) : T i + M i < T (i+1) := by
    rw [eq]
    exact Nat.lt_add_of_pos_right (hg _)
  refine ⟨T, strictMono_nat_of_lt_succ (fun i => (Nat.le_add_right _ _).trans_lt (step i)),
    strictMono_nat_of_lt_succ (fun i => (step i).trans_le (Nat.le_add_right _ _)), ?_⟩
  intro i
  exact ⟨(Nat.zero_le _).trans_lt (step i), (hg' (R i (T i))).trans
    (logMono (hg _) (by rw [eq]; exact Nat.le_add_left _ _))⟩

lemma combine (i : ℕ) (D C L c : ℝ) (hl : 0 ≤ L)
    (hd : (2:ℝ)^(i+1) * D ≤ L) (hc : 3*C+1 ≤ c * 2^(i+1)) :
    D + C / 2^i * L + C / 2^(i+1) * L ≤ c * L := by
  have hp : 0 < (2:ℝ)^(i+1) := by positivity
  apply le_of_mul_le_mul_left _ hp
  calc
    _ = 2^(i+1) * D + 3*C*L := by rw [pow_succ]; field_simp; ring
    _ ≤ (3*C+1) * L := by linarith
    _ ≤ _ := (mul_le_mul_of_nonneg_right hc hl).trans_eq (by ring)

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → type_of% @Erdos32.erdos_32 := by
  rintro ⟨C,hC,hbase⟩ hhalf
  have seq (i : ℕ) : ∃ A : Set ℕ, Erdos32.IsAdditiveComplementToPrimes A ∧
      ∀ᶠ N : ℕ in atTop, (((Finset.Icc 1 N).filter (· ∈ A)).card : ℝ) ≤
        C / 2^i * (Real.log (N:ℝ))^2 := by
    induction i with
    | zero => simpa only [pow_zero, div_one] using hbase
    | succ i ih =>
      rw [pow_succ, ← div_div]
      exact hhalf _ (by positivity) ih
  choose A hA hcount using seq
  have cover (i : ℕ) := eventually_atTop.1 (hA i)
  have size (i : ℕ) := eventually_atTop.1 (hcount i)
  choose M hM using cover
  choose K hK using size
  obtain ⟨T,ht,hm,hg⟩ := shifts M K
  let B := fun i => {x : ℕ | T i ≤ x ∧ x < T (i+1) + M (i+1) ∧
    ∃ a ∈ A i, x = a + T i}
  let U := ⋃ i, B i
  refine ⟨U, ?_, isLittleO_iff.mpr ?_⟩
  · apply eventually_atTop.2
    refine ⟨T 0 + M 0, ?_⟩
    intro n hn
    obtain ⟨i,hi,hi'⟩ := locate _ hm n hn
    change T i + M i ≤ n at hi
    change n < T (i+1) + M (i+1) at hi'
    obtain ⟨p,hp,a,ha,e⟩ := hM i (n - T i) (by omega)
    exact ⟨p,hp,a+T i,Set.mem_iUnion.mpr
      ⟨i,by exact ⟨by omega, by omega, a, ha, rfl⟩⟩,by omega⟩
  intro c hc
  obtain ⟨k,hk⟩ := exists_nat_gt ((3*C+1)/c)
  apply eventually_atTop.2
  refine ⟨T (k+1), ?_⟩
  intro N hN
  obtain ⟨m,hmN,hNm⟩ := locate T ht N ((ht.monotone (Nat.zero_le _)).trans hN)
  have hkm := ht.lt_iff_lt.mp (hN.trans_lt hNm)
  cases m with
  | zero => omega
  | succ i =>
    have hrate : 3*C+1 ≤ c * 2^(i+1) := by
      have hpow : (k:ℝ) ≤ 2^(i+1) := by
        exact_mod_cast (show k ≤ 2^(i+1) by have h := Nat.lt_two_pow_self (n := i+1); omega)
      rw [mul_comm c]
      exact ((div_lt_iff₀ hc).mp hk).le.trans (mul_le_mul_of_nonneg_right hpow hc.le)
    let L := (Real.log (N:ℝ))^2
    let S := fun j => (Finset.Icc 1 N).filter (fun x => ∃ a ∈ A j, x = a + T j)
    let E := Finset.Icc 1 (T i + M i)
    have hsub : (Finset.Icc 1 N).filter (· ∈ U) ⊆ E ∪ S i ∪ S (i+1) := by
      intro x hx
      obtain ⟨hx',hxU⟩ := Finset.mem_filter.mp hx
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hxU
      obtain ⟨hlo,hhi,ha⟩ := hj
      have hj' : j < i+1+1 := ht.lt_iff_lt.mp
        ((hlo.trans (Finset.mem_Icc.mp hx').2).trans_lt hNm)
      rcases lt_trichotomy j i with h | rfl | h
      · have hb : T (j+1) + M (j+1) ≤ T i + M i := hm.monotone h
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hx').1, hhi.le.trans hb⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx',ha⟩))
      · have he : j = i+1 := by omega
        subst j
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx',ha⟩)
    have hcard := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have he : E.card = T i + M i := by simp [E, Nat.card_Icc]
    rw [he] at hcard
    have hs (j : ℕ) : ((S j).card : ℝ) ≤ (K j:ℝ) + 1 + C / 2^j * L :=
      shifted (A j) (K j) (T j) N _ (by positivity) (hK j)
    have hd := (hg i).2.trans (logMono (hg i).1 hmN)
    have hf := combine i _ C L c (by unfold L; positivity) hd hrate
    simp only [Real.norm_eq_abs, Nat.abs_cast, abs_of_nonneg (sq_nonneg (Real.log (N:ℝ)))]
    refine (Nat.cast_le (α := ℝ) |>.mpr hcard).trans ?_
    push_cast at hf ⊢
    change _ ≤ c * L
    linarith [hs i, hs (i+1)]

end OMA.R_Erdos32_erdos_32_R4
