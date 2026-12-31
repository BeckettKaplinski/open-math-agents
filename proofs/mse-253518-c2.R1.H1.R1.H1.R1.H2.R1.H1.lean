import OMAReductions.R_mse_253518_c2_R1_H1_R1_H1_R1_H2_R1

-- Step mse-253518-c2.R1.H1.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction mse-253518-c2.R1.H1.R1.H1.R1.H2.R1
-- Credit: @PythonProgrammer77
-- H1 := ∀ A : Finset Cell, A.Nonempty → edgeConnected A → IsConnected (shape A)ᶜ →     (¬ ∃ x y : ℤ, {(x,y),(x+1,y),(x,y+1),(x+1,y+1)} ⊆ A) →     let u := fun i : Fin 4 =>       ((if i = 1 ∨ i = 2 then 1 else 0, if i = 2 ∨ i = 3 then 1 else 0) : Cell)     let V := A.biUnion fun p => (univ : Finset (Fin 4)).image fun i => p + u i     2*A.card+2 ≤ V.card

open Finset OMA.S_mse_253518_c2 Filter Topology
namespace DiagonalCount

/- A predicate shared by edge-neighboring empty squares propagates over the
   whole exterior. Near any exterior point, all floor cells have that point
   in their closure, as does the intermediate cell in a coordinatewise walk. -/
private lemma near_floor (t : ℝ) :
    ∀ᶠ s in 𝓝 t, ⌊s⌋ = ⌊t⌋ ∨ (⌊s⌋ + 1 = ⌊t⌋ ∧ t = (⌊t⌋ : ℝ)) := by
  by_cases h : t = (⌊t⌋ : ℝ)
  · have h₁ : (↑(⌊t⌋ - 1 : ℤ) : ℝ) < t := by push_cast; linarith
    filter_upwards [lt_mem_nhds h₁, gt_mem_nhds (Int.lt_floor_add_one t)] with s h₂ h₃
    have ha : ⌊t⌋ - 1 ≤ ⌊s⌋ := Int.le_floor.mpr (le_of_lt h₂)
    have hb : ⌊s⌋ < ⌊t⌋ + 1 := Int.floor_lt.mpr (by push_cast; exact h₃)
    exact or_iff_not_imp_left.mpr fun hn => ⟨by omega,h⟩
  · filter_upwards [lt_mem_nhds (lt_of_le_of_ne (Int.floor_le t) (Ne.symm h)),
      gt_mem_nhds (Int.lt_floor_add_one t)] with s h₂ h₃
    exact Or.inl (Int.floor_eq_iff.mpr ⟨le_of_lt h₂,h₃⟩)

private theorem outside {A : Finset Cell} (hc : IsConnected (shape A)ᶜ)
    (P : ℤ → ℤ → Prop)
    (hx : ∀ x y, (x,y) ∉ A → (x+1,y) ∉ A → (P x y ↔ P (x+1) y))
    (hy : ∀ x y, (x,y) ∉ A → (x,y+1) ∉ A → (P x y ↔ P x (y+1)))
    {a b : ℤ} (ha : (a,b) ∉ A) (hp : P a b) :
    ∀ x y, (x,y) ∉ A → P x y := by
  have mid : ∀ i j : ℤ, (i,j) ∉ A →
      (⟨i + (1/2 : ℝ), j + (1/2 : ℝ)⟩ : ℂ) ∈ (shape A)ᶜ := by
    rintro i j h ⟨⟨u,v⟩,hm,h₁,h₂,h₃,h₄⟩
    dsimp at h₁ h₂ h₃ h₄
    have hi : u = i := by
      have : u < i+1 := by exact_mod_cast (show (u : ℝ) < i+1 by linarith)
      have : i < u+1 := by exact_mod_cast (show (i : ℝ) < u+1 by linarith)
      omega
    have hj : v = j := by
      have : v < j+1 := by exact_mod_cast (show (v : ℝ) < j+1 by linarith)
      have : j < v+1 := by exact_mod_cast (show (j : ℝ) < v+1 by linarith)
      omega
    exact h (by rwa [hi,hj] at hm)
  let Q := fun z : ℂ => P ⌊z.re⌋ ⌊z.im⌋
  have localEq : ∀ z ∈ (shape A)ᶜ, ∀ᶠ w in 𝓝[(shape A)ᶜ] z, Q z ↔ Q w := by
    intro z hz
    apply Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [(Complex.continuous_re.tendsto z).eventually (near_floor z.re),
      (Complex.continuous_im.tendsto z).eventually (near_floor z.im)] with w hr hi
    have bound : ∀ (t : ℝ) (i : ℤ), i = ⌊t⌋ ∨ (i+1 = ⌊t⌋ ∧ t = (⌊t⌋ : ℝ)) →
        (i : ℝ) ≤ t ∧ t ≤ i + 1 := by
      rintro t i (rfl|⟨h,e⟩)
      · exact ⟨Int.floor_le t,(Int.lt_floor_add_one t).le⟩
      · have : (i : ℝ)+1 = ↑⌊t⌋ := by exact_mod_cast h
        constructor <;> linarith
    have missing : ∀ i j : ℤ, (↑i ≤ z.re ∧ z.re ≤ ↑i+1) →
        (↑j ≤ z.im ∧ z.im ≤ ↑j+1) → (i,j) ∉ A :=
      fun i j r s h => hz ⟨(i,j),h,r.1,r.2,s⟩
    have hz' := missing _ _ (bound z.re _ (.inl rfl)) (bound z.im _ (.inl rfl))
    have hm := missing _ _ (bound z.re _ hr) (bound z.im _ (.inl rfl))
    have hw := missing _ _ (bound z.re _ hr) (bound z.im _ hi)
    apply Iff.trans (b := P ⌊w.re⌋ ⌊z.im⌋)
    · change P ⌊z.re⌋ ⌊z.im⌋ ↔ _
      rcases hr with h|⟨h,_⟩
      · rw [h]
      · rw [← h] at hz' ⊢
        exact (hx _ _ hm hz').symm
    · change _ ↔ P ⌊w.re⌋ ⌊w.im⌋
      rcases hi with h|⟨h,_⟩
      · rw [h]
      · rw [← h] at hm ⊢
        exact (hy _ _ hw hm).symm
  intro x y h
  have e := hc.isPreconnected.induction₂ (fun z w => Q z ↔ Q w) localEq
    (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) (fun _ _ _ _ h₁ => h₁.symm) (mid a b ha) (mid x y h)
  have hf (i : ℤ) : ⌊(i : ℝ) + 1/2⌋ = i := Int.floor_eq_iff.mpr (by constructor <;> linarith)
  simp only [Q,hf] at e
  exact e.mp hp

/- Integrate along diagonals of slope 1 starting to the left of the shape.
   The conservation law supplies the differences along the other diagonals. -/
private def prim (q : Cell → ℚ) (l : ℤ) : ℕ → ℤ → ℚ
  | 0, _ => 0
  | n+1, y => prim q l n (y-1) + q (l+n,y-1)

private lemma potential (p q : Cell → ℚ) (l : ℤ)
    (hl : ∀ x y, x < l → p (x,y) = 0 ∧ q (x,y) = 0)
    (hc : ∀ x y : ℤ, p (x,y) - p (x-1,y-1) + q (x-1,y) - q (x,y-1) = 0) :
    ∃ F : ℤ → ℤ → ℚ, (∀ x y, x ≤ l → F x y = 0) ∧
      (∀ x y, q (x,y) = F (x+1) (y+1) - F x y) ∧
      (∀ x y, p (x,y) = F (x+1) y - F x (y+1)) := by
  let F := fun x y : ℤ => prim q l (x-l).toNat y
  have hF (x y : ℤ) (h : x ≤ l) : F x y = 0 := by
    simp [F,show (x-l).toNat = 0 by omega,prim]
  have hq (x y : ℤ) : q (x,y) = F (x+1) (y+1) - F x y := by
    by_cases h : x < l
    · rw [(hl x y h).2,hF _ _ (by omega), hF _ _ (by omega),sub_zero]
    · simp [F,show (x+1-l).toNat = (x-l).toNat + 1 by omega,prim,
        show l + max (x-l) 0 = x by omega]
  refine ⟨F,hF,hq,?_⟩
  have start (x y : ℤ) (h : x < l) : p (x,y) = F (x+1) y - F x (y+1) := by
    rw [(hl x y h).1,hF _ _ (by omega),hF _ _ (by omega),sub_zero]
  intro x y
  by_cases h : x < l
  · exact start x y h
  have h' : l - 1 ≤ x := by omega
  clear h
  induction x, h' using Int.leInduction generalizing y with
  | base => exact start _ _ (by omega)
  | succ i _ ih =>
    have e := hc (i+1) y
    rw [add_sub_cancel_right, hq, hq, sub_add_cancel] at e
    have f := ih (y-1)
    rw [sub_add_cancel] at f
    linarith

private theorem noFlow {A : Finset Cell} (hn : A.Nonempty)
    (hh : IsConnected (shape A)ᶜ)
    (hs : ¬ ∃ x y : ℤ, {(x,y),(x+1,y),(x,y+1),(x+1,y+1)} ⊆ A)
    (p q : Cell → ℚ) (hz : ∀ c ∉ A, p c = 0 ∧ q c = 0)
    (hc : ∀ x y : ℤ, p (x,y) - p (x-1,y-1) + q (x-1,y) - q (x,y-1) = 0) :
    ∀ c, p c = 0 ∧ q c = 0 := by
  obtain ⟨t,_,ht⟩ := A.exists_min_image Prod.fst hn
  have empty (x y : ℤ) (h : x < t.1) : (x,y) ∉ A :=
    fun m => h.not_ge (ht (x,y) m)
  obtain ⟨F,hF,hq,hp⟩ := potential p q t.1 (fun x y h => hz _ (empty x y h)) hc
  have pair (x y : ℤ) (h : (x,y) ∉ A) :
      F (x+1) (y+1) = F x y ∧ F (x+1) y = F x (y+1) := by
    obtain ⟨a,b⟩ := hz _ h
    rw [hp] at a
    rw [hq] at b
    exact ⟨sub_eq_zero.mp b,sub_eq_zero.mp a⟩
  let P := fun x y => F x y = 0 ∧ F (x+1) y = 0
  have propX : ∀ x y, (x,y) ∉ A → (x+1,y) ∉ A → (P x y ↔ P (x+1) y) := by
    intro x y e f
    dsimp [P]
    rw [(pair _ _ f).2, (pair _ _ e).1, and_comm]
  have propY : ∀ x y, (x,y) ∉ A → (x,y+1) ∉ A → (P x y ↔ P x (y+1)) := by
    intro x y e _
    dsimp [P]
    rw [(pair _ _ e).1, ← (pair _ _ e).2, and_comm]
  have vanish := outside hh P propX propY (empty (t.1-1) 0 (by omega))
    ⟨hF _ _ (by omega), hF _ _ (by omega)⟩
  have zero (x y : ℤ) : F x y = 0 := by
    by_contra h
    have bot : (x,y) ∈ A := Classical.byContradiction fun n => h (vanish _ _ n).1
    have left : (x-1,y) ∈ A := by
      by_contra n
      exact h (by simpa using (vanish _ _ n).2)
    have low : (x,y-1) ∈ A := by
      by_contra n
      apply h
      simpa using ((pair _ _ n).2.symm.trans (vanish _ _ n).2)
    have diag : (x-1,y-1) ∈ A := by
      by_contra n
      apply h
      simpa using ((pair _ _ n).1.trans (vanish _ _ n).1)
    apply hs
    refine ⟨x-1,y-1,?_⟩
    simp [Finset.insert_subset_iff,bot,left,low,diag]
  rintro ⟨x,y⟩
  simp [hp,hq,zero]

/- The sum of the boundary on each color is zero, since every diagonal
   has its two endpoints on the same color. -/
private def divD (p q : Cell → ℚ) (v : Cell) : ℚ :=
  p v - p (v - (1,1)) + q (v - (1,0)) - q (v - (0,1))

private def corners (A V : Finset Cell) : Prop :=
  ∀ a ∈ A, a ∈ V ∧ a + (1,1) ∈ V ∧ a + (1,0) ∈ V ∧ a + (0,1) ∈ V

private lemma shiftSum {A V : Finset Cell} (f w : Cell → ℚ) (d : Cell)
    (hd : ∀ a ∈ A, a + d ∈ V) (hz : ∀ a ∉ A, f a = 0) :
    ∑ v ∈ V, w v * f (v - d) = ∑ a ∈ A, w (a+d) * f a := by
  symm
  apply Finset.sum_of_injOn (fun a => a + d)
  · exact fun _ _ _ _ e => add_right_cancel e
  · exact fun a h => hd a h
  · intro i _ h
    have hn : i - d ∉ A := fun m => h ⟨i-d,m,sub_add_cancel i d⟩
    simp [hz _ hn]
  · intro a _
    simp

private lemma weighted {A V : Finset Cell} (hv : corners A V)
    (p q w : Cell → ℚ) (hz : ∀ a ∉ A, p a = 0 ∧ q a = 0)
    (hd : ∀ a, w (a+(1,1)) = w a)
    (he : ∀ a, w (a+(1,0)) = w (a+(0,1))) :
    ∑ v ∈ V, w v * divD p q v = 0 := by
  have h₀ := shiftSum (A := A) (V := V) p w 0
    (fun a ha => by simpa using (hv a ha).1) (fun a h => (hz a h).1)
  simp only [add_zero,sub_zero] at h₀
  simp only [divD,mul_sub,mul_add,sum_add_distrib,sum_sub_distrib]
  rw [h₀,shiftSum (A := A) p w _ (fun a h => (hv a h).2.1) (fun a h => (hz a h).1),
    shiftSum (A := A) q w (1,0) (fun a h => (hv a h).2.2.1) (fun a h => (hz a h).2),
    shiftSum (A := A) q w (0,1) (fun a h => (hv a h).2.2.2) (fun a h => (hz a h).2)]
  simp only [hd,he,sub_self,zero_add]

private def aug (a : Cell) (p q : Cell → ℚ) (s t : ℚ) (v : Cell) :=
  divD p q v + (if v = a then s else 0) + (if v = a+(1,0) then t else 0)

private lemma auxZero {A V : Finset Cell} (hv : corners A V)
    (a : Cell) (ha : a ∈ A) (p q : Cell → ℚ) (s t : ℚ)
    (hz : ∀ c ∉ A, p c = 0 ∧ q c = 0)
    (h : ∀ v ∈ V, aug a p q s t v = 0) : s = 0 ∧ t = 0 := by
  have test (w : Cell → ℚ) (hd : ∀ c, w (c+(1,1)) = w c)
      (he : ∀ c, w (c+(1,0)) = w (c+(0,1))) :
      w a * s + w (a+(1,0)) * t = 0 := by
    have hh : ∑ v ∈ V, w v * aug a p q s t v = 0 :=
      sum_eq_zero (fun v hv' => by rw [h v hv',mul_zero])
    simp only [aug,mul_add,mul_ite,mul_zero,sum_add_distrib,weighted hv p q w hz hd he,
      sum_ite_eq',if_pos (hv a ha).1,if_pos (hv a ha).2.2.1,zero_add] at hh
    exact hh
  have h₁ := test (fun _ => 1) (fun _ => rfl) (fun _ => rfl)
  let w := fun c : Cell => if (c.1+c.2-a.1-a.2)%2 = 0 then (1 : ℚ) else 0
  have h₂ := test w (by
      intro c
      simp only [w,Prod.fst_add,Prod.snd_add]
      split_ifs <;> first | rfl | omega)
    (by
      intro c
      simp only [w,Prod.fst_add,Prod.snd_add]
      split_ifs <;> first | rfl | omega)
  have wa : w a = 1 := if_pos (by omega)
  have wb : w (a+(1,0)) = 0 := if_neg (by simp only [Prod.fst_add,Prod.snd_add]; omega)
  rw [wa,wb] at h₂
  constructor <;> linarith

private def pad {A : Finset Cell} (f : ↥A → ℚ) (a : Cell) : ℚ :=
  if h : a ∈ A then f ⟨a,h⟩ else 0

private def pack (A V : Finset Cell) (a : Cell) :
    ((↥A → ℚ) × (↥A → ℚ) × ℚ × ℚ) →ₗ[ℚ] (↥V → ℚ) where
  toFun f v := aug a (pad f.1) (pad f.2.1) f.2.2.1 f.2.2.2 v.val
  map_add' f g := by
    funext v
    have hp (u w : ↥A → ℚ) (x : Cell) : pad (u+w) x = pad u x + pad w x := by
      by_cases h : x ∈ A <;> simp [pad,h]
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,aug,divD,hp]
    split_ifs <;> ring
  map_smul' r f := by
    funext v
    have hp (u : ↥A → ℚ) (x : Cell) : pad (r • u) x = r * pad u x := by
      by_cases h : x ∈ A <;> simp [pad,h]
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,aug,divD,hp,
      RingHom.id_apply,smul_eq_mul]
    split_ifs <;> ring

private lemma lower {A V : Finset Cell} (hn : A.Nonempty)
    (hh : IsConnected (shape A)ᶜ)
    (hs : ¬ ∃ x y : ℤ, {(x,y),(x+1,y),(x,y+1),(x+1,y+1)} ⊆ A)
    (hv : corners A V) : 2 * A.card + 2 ≤ V.card := by
  obtain ⟨a,ha⟩ := hn
  have hker : (pack A V a).ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨p,q,s,t⟩ e
    have onV (v : Cell) (h : v ∈ V) : aug a (pad p) (pad q) s t v = 0 :=
      congrFun e ⟨v,h⟩
    have hout (v : Cell) (h : v ∉ A) : pad p v = 0 ∧ pad q v = 0 := by simp [pad,h]
    obtain ⟨rfl,rfl⟩ := auxZero hv a ha _ _ s t hout onV
    have law (v : Cell) : divD (pad p) (pad q) v = 0 := by
      by_cases h : v ∈ V
      · simpa [aug] using onV v h
      · have h₀ : v ∉ A := fun m => h (hv v m).1
        have h₁ : v-(1,1) ∉ A := fun m => h (by simpa using (hv _ m).2.1)
        have h₂ : v-(1,0) ∉ A := fun m => h (by simpa using (hv _ m).2.2.1)
        have h₃ : v-(0,1) ∉ A := fun m => h (by simpa using (hv _ m).2.2.2)
        simp [divD,pad,h₀,h₁,h₂,h₃]
    have z := noFlow ⟨a,ha⟩ hh hs (pad p) (pad q) hout (fun x y => by
      simpa [divD,Prod.mk_sub_mk] using law (x,y))
    have zp : p = 0 := by
      funext i
      simpa [pad,i.property] using (z i.val).1
    have zq : q = 0 := by
      funext i
      simpa [pad,i.property] using (z i.val).2
    rw [zp,zq]
    rfl
  have d := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hker)
  simp only [Module.finrank_prod,Module.finrank_pi,Fintype.card_coe,
    Module.finrank_self] at d
  omega

end DiagonalCount

open DiagonalCount
theorem OMA.solution : OMA.R_mse_253518_c2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro A hn _ hh hs u V
  apply lower hn hh hs
  intro a ha
  have h (i : Fin 4) : a + u i ∈ V :=
    mem_biUnion.mpr ⟨a,ha,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩
  exact ⟨by simpa only [add_zero] using (show a + (0 : Cell) ∈ V from h 0), h 2, h 1, h 3⟩
