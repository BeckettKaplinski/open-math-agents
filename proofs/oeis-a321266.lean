import OMAStatements.S_oeis_a321266

namespace SqProof

open OMA.S_oeis_a321266

/-- The conjectured set of terms: `2^k`, `3 * 2^k`, `17 * 2^k`. -/
def InS (x : ℕ) : Prop := ∃ k : ℕ, x = 2 ^ k ∨ x = 3 * 2 ^ k ∨ x = 17 * 2 ^ k

theorem InS.pos {x : ℕ} (h : InS x) : 0 < x := by
  obtain ⟨k, h | h | h⟩ := h <;> subst h <;> positivity

lemma mult (x : ℕ) (h : InS x) : InS (2*x) := by
  obtain ⟨k,p⟩ := h
  exact ⟨k+1,by rw [pow_succ];omega⟩

theorem InS.half {y : ℕ} (h : InS (2 * y)) : InS y := by
  obtain ⟨_|k,p⟩ := h
  · norm_num at p; omega
  · rw [pow_succ] at p; exact ⟨k,by omega⟩

theorem InS.odd {x : ℕ} (h : InS x) (ho : x % 2 = 1) : x = 1 ∨ x = 3 ∨ x = 17 := by
  obtain ⟨_|k,p⟩ := h
  · simpa using p
  · rw [pow_succ] at p; omega

-- The first nine values determine the increasing enumeration by rescaling.
def e : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 4
  | 4 => 6
  | 5 => 8
  | 6 => 12
  | 7 => 16
  | 8 => 17
  | n+9 => 2 * e (n+6)

lemma e_shift (k : ℕ) (hk : 6 ≤ k) : e (k+3) = 2 * e k := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [e]

lemma e_mono : StrictMono e := by
  apply strictMono_nat_of_lt_succ
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n<9
    · interval_cases n <;> decide
    · obtain ⟨i,rfl⟩ : ∃ i,n=i+9 := ⟨n-9,by omega⟩
      rw [e_shift (i+6) (by omega),e_shift (i+7) (by omega)]
      have h := ih (i+6) (by omega)
      simp [Nat.add_assoc] at h
      omega

lemma e_inS (n : ℕ) : InS (e n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n<9
    · have v : ∀ i<9, ∃ k<5, e i=2^k ∨ e i=3*2^k ∨ e i=17*2^k := by decide +kernel
      obtain ⟨k,_,p⟩ := v n hn
      exact ⟨k,p⟩
    · obtain ⟨i,rfl⟩ : ∃ i,n=i+9 := ⟨n-9,by omega⟩
      rw [e]
      exact mult _ (ih (i+6) (by omega))

lemma e_surj (x : ℕ) (h : InS x) : ∃ i, e i=x := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    obtain ⟨k,p⟩ := h
    by_cases z : x<24
    · have v : ∀ y<24, (∃ i<5, y=2^i ∨ y=3*2^i ∨ y=17*2^i) →
          ∃ i<9, e i=y := by decide +kernel
      have u : k<5 := by
        by_contra! w
        have := Nat.pow_le_pow_right (by decide : 0 < 2) w
        omega
      obtain ⟨i,_,e⟩ := v x z ⟨k,u,p⟩
      exact ⟨i,e⟩
    · cases k with
      | zero => norm_num at p; omega
      | succ k =>
        rw [pow_succ] at p
        obtain ⟨i,u⟩ := ih (x/2) (by omega) ⟨k,by omega⟩
        have h6 : 6 ≤ i := e_mono.le_iff_le.mp (by rw [u]; change 12 ≤ x/2; omega)
        exact ⟨i+3,by rw [e_shift i h6,u]; omega⟩

theorem below17 {z : ℕ} (h : InS z) (hz : z < 17) :
    z ∈ ({1, 2, 3, 4, 6, 8, 12, 16} : Finset ℕ) := by
  obtain ⟨i,rfl⟩ := e_surj z h
  have r : i < 8 := e_mono.lt_iff_lt.mp (by change e i < 17; assumption)
  interval_cases i <;> decide

/-- `N` is a sum of squares of distinct members of the set. -/
def RepS (N : ℕ) : Prop := ∃ t : Finset ℕ, (∀ x ∈ t, InS x) ∧ ∑ x ∈ t, x ^ 2 = N


theorem rep_step (u : Finset ℕ) (hu : u ⊆ {1, 3, 17}) {M : ℕ} (h : RepS M) :
    RepS (4 * M + ∑ x ∈ u, x ^ 2) := by
  obtain ⟨t, ht, rfl⟩ := h
  refine ⟨t.image (fun x => 2 * x) ∪ u, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      exact mult _ (ht y hy)
    · have h3 := hu hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at h3
      rcases h3 with rfl | rfl | rfl
      · exact ⟨0, Or.inl rfl⟩
      · exact ⟨0, Or.inr (Or.inl rfl)⟩
      · exact ⟨0, Or.inr (Or.inr rfl)⟩
  · have hd : Disjoint (t.image (fun x => 2 * x)) u := by
      rw [Finset.disjoint_left]
      intro x hx hxu
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      have h3 := hu hxu
      simp only [Finset.mem_insert, Finset.mem_singleton] at h3
      omega
    have hinj : ∀ a ∈ t, ∀ b ∈ t, (fun x => 2 * x) a = (fun x => 2 * x) b → a = b := by
      intro a _ b _ hab
      have hab' : 2 * a = 2 * b := hab
      omega
    rw [Finset.sum_union hd, Finset.sum_image hinj, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    ring

def offs : List ℕ := [0, 1, 9, 289, 10, 290, 298, 299]

theorem rep_o {M o : ℕ} (h : RepS M) (ho : o ∈ offs) : RepS (4 * M + o) := by
  simp only [offs, List.mem_cons, List.mem_nil_iff, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa using rep_step ∅ (by decide) h
  · simpa using rep_step {1} (by decide) h
  · simpa using rep_step {3} (by decide) h
  · simpa using rep_step {17} (by decide) h
  · simpa using rep_step {1, 3} (by decide) h
  · simpa using rep_step {1, 17} (by decide) h
  · simpa using rep_step {3, 17} (by decide) h
  · simpa using rep_step {1, 3, 17} (by decide) h

-- The bit at n records a subset with total weight n.
def weights : List ℕ := [1, 2, 3, 4, 6, 8, 12, 16, 17, 24, 32, 34, 48, 64, 68, 96, 128]

def bits : List ℕ → ℕ
  | [] => 1
  | x::l => let b := bits l; b ||| b <<< (x^2)

theorem cert : ∀ l : List ℕ, l.Nodup → ∀ n, (bits l).testBit n →
    ∃ s : Finset ℕ, (∀ x ∈ s, x ∈ l) ∧ ∑ x ∈ s, x^2 = n
  | [],_,0,_ => ⟨∅,by simp,by simp⟩
  | [],_,n+1,h => by simp [bits,Nat.testBit_succ] at h
  | x::l,h,n,e => by
    obtain ⟨u,v⟩ := List.nodup_cons.mp h
    simp only [bits,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,
      Bool.and_eq_true,decide_eq_true_eq] at e
    rcases e with w|⟨p,w⟩
    · obtain ⟨s,r,a⟩ := cert l v _ w
      exact ⟨s,fun k hk => List.mem_cons_of_mem _ (r k hk),a⟩
    · obtain ⟨s,r,a⟩ := cert l v _ w
      refine ⟨insert x s,by simp; grind,?_⟩
      rw [Finset.sum_insert (fun hx => u (r _ hx)),a]
      omega

theorem getRep {n : ℕ} (h : (bits weights).testBit n) : RepS n := by
  obtain ⟨s,r,a⟩ := cert weights (by decide) _ h
  have e : ∀ x ∈ weights, ∃ k < 8, x=2^k ∨ x=3*2^k ∨ x=17*2^k := by decide +kernel
  refine ⟨s,fun x hx => ?_,a⟩
  obtain ⟨k,_,p⟩ := e x (r x hx)
  exact ⟨k,p⟩

-- Duplicate the pattern 0110, selecting residues 1 and 2 modulo four.
def band : ℕ → ℕ
  | 0 => 6
  | k+1 => let b := band k; b ||| b <<< (4*2^k)

theorem onBand (k : ℕ) : ∀ n < 4*2^k, n%4=1 ∨ n%4=2 → (band k).testBit n := by
  induction k with
  | zero => decide
  | succ k ih =>
    intro n hn e
    rw [pow_succ] at hn
    simp only [band,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    by_cases h : n < 4*2^k
    · exact Or.inl (ih _ h e)
    · exact Or.inr ⟨by omega,ih _ (by omega) (by omega)⟩

theorem small (n : ℕ) (h : 4182<n) (e : n<18000) (r : n%4=1 ∨ n%4=2) : RepS n := by
  have b : (band 12 <<< 4184) &&& bits weights = band 12 <<< 4184 := by decide +kernel
  have u : (band 12 <<< 4184).testBit n = true := by
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨by omega, onBand _ _ (by norm_num; omega) (by omega)⟩
  rw [← b,Nat.testBit_and,Bool.and_eq_true] at u
  exact getRep u.2

theorem big : ∀ n : ℕ, (n%4=1 ∨ n%4=2) → 4182<n → RepS n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro r h
    by_cases e : n<18000
    · exact small _ h e r
    have step (d : ℕ) (hd : d ∈ offs) (p : (n-d)%4=0)
        (q : (n-d)/4%4=1 ∨ (n-d)/4%4=2) (z : d≤290) : RepS n := by
      have u := rep_o (ih ((n-d)/4) (by omega) q (by omega)) hd
      rwa [show 4*((n-d)/4)+d=n by omega] at u
    rcases r with r|r
    · by_cases w : (n-1)/4%4=1 ∨ (n-1)/4%4=2
      · exact step 1 (by decide) (by omega) w (by decide)
      · exact step 9 (by decide) (by omega) (by omega) (by decide)
    · by_cases w : (n-10)/4%4=1 ∨ (n-10)/4%4=2
      · exact step 10 (by decide) (by omega) w (by decide)
      · exact step 290 (by decide) (by omega) (by omega) (by decide)

theorem rep_sq (j : ℕ) : RepS (j^2) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    by_cases h : j<65
    · have f : ∀ i < 65, (bits weights).testBit (i^2) = true := by decide +kernel
      exact getRep (f j h)
    obtain ⟨i,rfl|rfl⟩ := Nat.even_or_odd' j
    · have u := rep_o (o:=0) (ih i (by omega)) (by decide)
      rwa [show 4*i^2+0=(2*i)^2 by ring] at u
    · apply big
      · left; ring_nf; omega
      · nlinarith

theorem finite_check : ∀ t ∈ ({1, 2, 3, 4, 6, 8, 12, 16} : Finset ℕ).powerset,
    ∀ x ∈ ({1, 3, 17} : Finset ℕ), (∀ z ∈ t, z < x) → ∑ z ∈ t, z ^ 2 ≠ x ^ 2 := by
  decide +kernel

theorem odd_key : ∀ u ∈ ({1, 3, 17} : Finset ℕ).powerset, (∑ z ∈ u, z ^ 2) % 4 = 0 → u = ∅ := by
  decide +kernel

/-- (B) the square of a member is not a sum of distinct squares of smaller members. -/
theorem noRepB : ∀ x : ℕ, InS x → ∀ t : Finset ℕ, (∀ z ∈ t, InS z ∧ z < x) →
    ∑ z ∈ t, z ^ 2 ≠ x ^ 2 := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hx t ht hsum
    rcases Nat.even_or_odd' x with ⟨y, hy | hy⟩
    · subst hy
      have hodd : t.filter (fun z => z % 2 = 1) ⊆ {1, 3, 17} := by
        intro z hz
        rw [Finset.mem_filter] at hz
        have h3 := (ht z hz.1).1.odd hz.2
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact h3
      have hsplit := Finset.sum_filter_add_sum_filter_not t (fun z => z % 2 = 1) (fun z => z ^ 2)
      have hev : ∃ q, ∑ z ∈ t.filter (fun z => ¬ z % 2 = 1), z ^ 2 = 4 * q := by
        refine ⟨∑ z ∈ t.filter (fun z => ¬ z % 2 = 1), (z / 2) ^ 2, ?_⟩
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z hz
        rw [Finset.mem_filter] at hz
        obtain ⟨w, rfl⟩ : ∃ w, z = 2 * w := ⟨z / 2, by omega⟩
        rw [Nat.mul_div_cancel_left _ (by norm_num)]
        ring
      obtain ⟨q, hq⟩ := hev
      have e4 : (2 * y) ^ 2 = 4 * (y * y) := by ring
      have hu0 : t.filter (fun z => z % 2 = 1) = ∅ :=
        odd_key _ (Finset.mem_powerset.2 hodd) (by omega)
      have hall : ∀ z ∈ t, z % 2 = 0 := by
        intro z hz
        by_contra hc
        have h5 : z ∈ t.filter (fun z => z % 2 = 1) := Finset.mem_filter.2 ⟨hz, by omega⟩
        rw [hu0] at h5
        simp at h5
      have hypos := hx.pos
      refine ih y (by omega) hx.half (t.image (fun z => z / 2)) ?_ ?_
      · intro w hw
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hw
        have h2 := hall z hz
        have hz' := ht z hz
        have e : 2 * (z / 2) = z := by omega
        refine ⟨InS.half (by rw [e]; exact hz'.1), by omega⟩
      · have hinj : ∀ a ∈ t, ∀ b ∈ t, (fun z => z / 2) a = (fun z => z / 2) b → a = b := by
          intro a ha b hb hab
          have hab' : a / 2 = b / 2 := hab
          have := hall a ha
          have := hall b hb
          omega
        rw [Finset.sum_image hinj]
        have h6 : ∑ z ∈ t, z ^ 2 = 4 * ∑ z ∈ t, (z / 2) ^ 2 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro z hz
          obtain ⟨w, rfl⟩ : ∃ w, z = 2 * w := ⟨z / 2, by have := hall z hz; omega⟩
          rw [Nat.mul_div_cancel_left _ (by norm_num)]
          ring
        have e5 : (2 * y) ^ 2 = 4 * y ^ 2 := by ring
        omega
    · have hx3 := hx.odd (by omega)
      have hx17 : x ≤ 17 := by omega
      have htL : t ∈ ({1, 2, 3, 4, 6, 8, 12, 16} : Finset ℕ).powerset := by
        rw [Finset.mem_powerset]
        intro z hz
        exact below17 (ht z hz).1 (by have := (ht z hz).2; omega)
      have hxm : x ∈ ({1, 3, 17} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact hx3
      exact finite_check t htL x hxm (fun z hz => (ht z hz).2) hsum

theorem a_eq_e : ∀ n, a n = e n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [a]
    have hset : ∀ m : ℕ, (∃ s : Finset (Fin n), ∑ i ∈ s, (a i) ^ 2 = m ^ 2) ↔
        (∃ s : Finset (Fin n), ∑ i ∈ s, (e i) ^ 2 = m ^ 2) := by
      intro m
      have hcongr : ∀ s : Finset (Fin n), ∑ i ∈ s, (a i) ^ 2 = ∑ i ∈ s, (e i) ^ 2 := by
        intro s
        apply Finset.sum_congr rfl
        intro i _
        rw [ih i i.isLt]
      constructor
      · rintro ⟨s, hs⟩
        exact ⟨s, by rw [← hcongr]; exact hs⟩
      · rintro ⟨s, hs⟩
        exact ⟨s, by rw [hcongr]; exact hs⟩
    have hinj : ∀ s : Finset (Fin n), ∀ i ∈ s, ∀ j ∈ s,
        (fun i : Fin n => e i) i = (fun i : Fin n => e i) j → i = j := by
      intro s i _ j _ hij
      exact Fin.ext (e_mono.injective hij)
    have hmem : e n ∈ {m : ℕ | 0 < m ∧ ¬ ∃ s : Finset (Fin n), ∑ i ∈ s, (a i) ^ 2 = m ^ 2} := by
      refine ⟨(e_inS n).pos, ?_⟩
      rw [hset]
      rintro ⟨s, hs⟩
      refine noRepB (e n) (e_inS n) (s.image (fun i : Fin n => e i)) ?_ ?_
      · intro z hz
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hz
        exact ⟨e_inS i, e_mono i.isLt⟩
      · rw [Finset.sum_image (hinj s)]
        exact hs
    apply le_antisymm (Nat.sInf_le hmem)
    apply le_csInf ⟨_, hmem⟩
    rintro m ⟨hm0, hm⟩
    by_contra hlt
    have hlt' : m < e n := by omega
    apply hm
    rw [hset]
    by_cases hS : InS m
    · obtain ⟨j, rfl⟩ := e_surj m hS
      have hj : j < n := e_mono.lt_iff_lt.1 hlt'
      exact ⟨{⟨j, hj⟩}, by simp⟩
    · obtain ⟨t, ht, hsum⟩ := rep_sq m
      refine ⟨Finset.univ.filter (fun i : Fin n => e i ∈ t), ?_⟩
      have himg : (Finset.univ.filter (fun i : Fin n => e i ∈ t)).image (fun i : Fin n => e i)
          = t := by
        ext x
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi, rfl⟩
          exact hi
        · intro hx
          have h1 : x ^ 2 ≤ ∑ z ∈ t, z ^ 2 :=
            Finset.single_le_sum (f := fun z => z ^ 2) (fun _ _ => Nat.zero_le _) hx
          rw [hsum] at h1
          have hxm : x ≤ m := by
            by_contra hc
            have : m + 1 ≤ x := by omega
            have : (m + 1) ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left this 2
            nlinarith
          obtain ⟨j, rfl⟩ := e_surj x (ht x hx)
          have hj : j < n := e_mono.lt_iff_lt.1 (lt_of_le_of_lt hxm hlt')
          exact ⟨⟨j, hj⟩, hx, rfl⟩
      rw [← hsum]
      conv_rhs => rw [← himg]
      rw [Finset.sum_image (hinj _)]

end SqProof

theorem OMA.solution : type_of% @OMA.S_oeis_a321266.main := by
  intro n hn
  rw [SqProof.a_eq_e, SqProof.a_eq_e]
  rw [show n-1=n-4+3 by omega,SqProof.e_shift _ (by omega)]
